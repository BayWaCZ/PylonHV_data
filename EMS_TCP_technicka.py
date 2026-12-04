#!/usr/bin/env python3
"""
GoodWe Samostatný Webový Dashboard, Multi-Měničový Přehled & Řízení EMS
(MODBUS V1.1.1 · Pevné Slave ID 247 · čistý Python 3 bez externích knihoven).

Po spuštění:
  1) Spustí lokální webový server na http://127.0.0.1:8765 a otevře prohlížeč.
  2) Skenuje lokální síť na portu 502 výhradně pro Slave / Unit ID 247.
  3) Ihned po naskenování zobrazí nahoře přehledové karty (ikonky) všech dostupných
     měničů s živým SoC (%), výkonem baterie, výkonem na AC straně a PV výkonem.
  4) Teprve po rozkliknutí vybraného měniče otevře jeho kompletní detailní parametry
     (tok energie, třífázový Smart Meter R/S/T, teploty, graf, HEX registry)
     a ovládání EMS režimu + výkonu přes Modbus FC 0x10 (včetně Keep-Alive).
"""

from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import ipaddress
import json
import math
import os
import re
import socket
import struct
import sys
import threading
import time
import webbrowser
from typing import Optional

HTTP_PORT = 8766
FIXED_UNIT_ID = 247
KEEPALIVE_INTERVAL_SEC = 8.0

EMS_MODES = {
    0x0001: ("Auto (Self-use)", "Vlastní spotřeba (Self-use)", "PBattery = PInv − Pmeter − Ppv"),
    0x0002: ("Charge-PV", "Nabíjení baterie s prioritou FVE", "PBattery = Xmax + PV (Charge)"),
    0x0003: ("Dischg+PV", "Řízené vybíjení + FVE", "PBattery = Xmax (Discharge)"),
    0x0004: ("Import-AC", "Řízený nákup ze sítě do baterie", "PBattery = Xset + PV (Charge)"),
    0x0005: ("Export-AC", "Řízená dodávka do sítě (prodej)", "PBattery = Xset (Discharge)"),
    0x0006: ("Conserve", "Rezerva pro záložní provoz (Off-grid)", "PBattery = PV (Charge only on-grid)"),
    0x0007: ("Off-Grid", "Vynucený ostrovní provoz", "PBattery = Pbackup − Ppv"),
    0x0008: ("Battery Standby", "Baterie v klidu (Standby)", "PBattery = 0 W"),
    0x0009: ("Buy Power", "Udržování stálého odběru ze sítě", "PBattery = PInv − (Pmeter + Xset) − Ppv"),
    0x000A: ("Sell Power", "Udržování stálé dodávky do sítě", "PBattery = PInv − (Pmeter − Xset) − Ppv"),
    0x000B: ("Charge-BAT", "Vynucené nabíjení pevným výkonem", "PBattery = Xset (Charge)"),
    0x000C: ("Discharge-BAT", "Vynucené vybíjení pevným výkonem", "PBattery = Xset (Discharge)"),
    0x00FF: ("Stopped", "Systém zastaven (Wait)", "Přechod do stavu Wait"),
}

WORK_MODES = {
    0x00: "Čekání / Odpojeno (Wait)",
    0x01: "Přifázováno k síti (On-Grid)",
    0x02: "Ostrovní záložní provoz (Off-Grid)",
    0x03: "Poruchový stav (Fault)",
    0x04: "Aktualizace firmwaru (Flash)",
    0x05: "Samotest při startu (Check)",
}

MODBUS_EXCEPTIONS = {
    0x01: "Nepodporovaný funkční kód (0x01 Illegal Function)",
    0x02: "Nepodporovaná adresa nebo délka registru (0x02 Illegal Data Address)",
    0x03: "Hodnota mimo povolený rozsah střídače (0x03 Illegal Data Value)",
    0x04: "Interní chyba provedení v měniči (0x04 Slave Device Failure)",
    0x06: "Měnič je zaneprázdněn (0x06 Slave Device Busy)",
}

# Zámky po jednotlivých (IP, port), aby se čtení a zápisy nikdy nekřížily na portu 502
_HOST_LOCKS_GUARD = threading.Lock()
_HOST_LOCKS: dict[tuple[str, int], threading.Lock] = {}

# Aktivní Keep-Alive úlohy (klíč "ip:port:247")
_KEEPALIVE_GUARD = threading.Lock()
_KEEPALIVE_JOBS: dict[str, dict] = {}

# Plánovač časových oken EMS řízení (klíč "ip:port:247") + cache posledního známého SoC
_SCHEDULES_GUARD = threading.Lock()
_EMS_SCHEDULES: dict[str, dict] = {}
_LAST_KNOWN_SOC: dict[str, int] = {}


# Statistika Modbus TCP paketů + cache nepodporovaných volitelných registrů po (IP, port)
_STATS_GUARD = threading.Lock()
_PACKET_STATS: dict[tuple[str, int], dict] = {}
_UNSUPPORTED_REGS: dict[tuple[str, int], dict[int, float]] = {}

CACHEABLE_OPTIONAL_BLOCKS = {
    33001, 35301, 36015, 36005, 37003, 37076,
    45264, 45352, 45353, 45355, 45356, 45358,
    47505, 47531, 47545, 47603, 42000,
}


def _ensure_host_stats_unlocked(key: tuple[str, int]) -> dict:
    st = _PACKET_STATS.get(key)
    if st is None:
        st = {
            "since": datetime.now(timezone.utc).isoformat(),
            "sentPackets": 0,
            "okPackets": 0,
            "exceptionPackets": 0,
            "timeoutPackets": 0,
            "corruptPackets": 0,
            "connErrorPackets": 0,
            "lastRttMs": None,
            "rttSumMs": 0.0,
            "rttCount": 0,
            "maxRttMs": None,
            "recentErrors": [],
        }
        _PACKET_STATS[key] = st
    return st


def _record_packet_event(
    host_key: Optional[tuple[str, int]],
    outcome: str,
    fc: str,
    addr: int,
    count: int,
    rtt_ms: Optional[float] = None,
    detail: str = "",
    sent_inc: int = 1,
) -> None:
    if host_key is None:
        return
    with _STATS_GUARD:
        st = _ensure_host_stats_unlocked(host_key)
        if sent_inc:
            st["sentPackets"] += sent_inc
        if rtt_ms is not None and outcome in ("ok", "exception"):
            r = round(float(rtt_ms), 1)
            st["lastRttMs"] = r
            st["rttSumMs"] += r
            st["rttCount"] += 1
            st["maxRttMs"] = r if st["maxRttMs"] is None else max(st["maxRttMs"], r)

        if outcome == "ok":
            st["okPackets"] += 1
            return

        if outcome == "exception":
            st["exceptionPackets"] += 1
        elif outcome == "timeout":
            st["timeoutPackets"] += 1
        elif outcome == "corrupt":
            st["corruptPackets"] += 1
        elif outcome == "conn_error":
            st["connErrorPackets"] += 1

        ev = {
            "timestamp": datetime.now(timezone.utc).isoformat(),
            "kind": outcome,
            "fc": fc,
            "register": addr,
            "count": count,
            "detail": detail,
        }
        st["recentErrors"].insert(0, ev)
        if len(st["recentErrors"]) > 15:
            del st["recentErrors"][15:]


def mark_optional_reg_unsupported(host_key: Optional[tuple[str, int]], addr: int) -> None:
    if host_key is None or addr not in CACHEABLE_OPTIONAL_BLOCKS:
        return
    with _STATS_GUARD:
        rmap = _UNSUPPORTED_REGS.setdefault(host_key, {})
        rmap[addr] = time.monotonic() + 300.0


def is_optional_reg_unsupported(host_key: Optional[tuple[str, int]], addr: int) -> bool:
    if host_key is None or addr not in CACHEABLE_OPTIONAL_BLOCKS:
        return False
    with _STATS_GUARD:
        rmap = _UNSUPPORTED_REGS.get(host_key)
        if not rmap:
            return False
        exp = rmap.get(addr)
        if exp is None:
            return False
        if time.monotonic() > exp:
            rmap.pop(addr, None)
            return False
        return True


def reset_packet_stats(ip: str, port: int) -> dict:
    key = (ip.strip(), int(port))
    with _STATS_GUARD:
        _PACKET_STATS.pop(key, None)
        _UNSUPPORTED_REGS.pop(key, None)
    return get_packet_stats_snapshot(ip, port)


def get_packet_stats_snapshot(ip: str, port: int) -> dict:
    key = (ip.strip(), int(port))
    with _STATS_GUARD:
        st = _ensure_host_stats_unlocked(key)
        sent = st["sentPackets"]
        ok_p = st["okPackets"]
        exc_p = st["exceptionPackets"]
        to_p = st["timeoutPackets"]
        cor_p = st["corruptPackets"]
        con_p = st["connErrorPackets"]
        failed = to_p + cor_p + con_p
        total_attempts = sent + con_p
        delivered = ok_p + exc_p
        deliv_pct = round((delivered / total_attempts) * 100.0, 1) if total_attempts > 0 else 100.0
        clean_pct = round((ok_p / total_attempts) * 100.0, 1) if total_attempts > 0 else 100.0
        avg_rtt = round(st["rttSumMs"] / st["rttCount"], 1) if st["rttCount"] > 0 else None
        return {
            "since": st["since"],
            "sentPackets": sent,
            "okPackets": ok_p,
            "exceptionPackets": exc_p,
            "timeoutPackets": to_p,
            "corruptPackets": cor_p,
            "connErrorPackets": con_p,
            "failedTotal": failed,
            "deliveryRatePct": deliv_pct,
            "cleanReadRatePct": clean_pct,
            "lastRttMs": st["lastRttMs"],
            "avgRttMs": avg_rtt,
            "maxRttMs": st["maxRttMs"],
            "recentErrors": list(st["recentErrors"]),
        }


def get_host_lock(ip: str, port: int) -> threading.Lock:
    key = (ip, port)
    with _HOST_LOCKS_GUARD:
        lk = _HOST_LOCKS.get(key)
        if lk is None:
            lk = threading.Lock()
            _HOST_LOCKS[key] = lk
        return lk


def target_key(ip: str, port: int) -> str:
    return f"{ip}:{port}:{FIXED_UNIT_ID}"


def get_local_subnet() -> tuple[str, str]:
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))
            local_ip = s.getsockname()[0]
        net = ipaddress.IPv4Network(f"{local_ip}/24", strict=False)
        return local_ip, str(net)
    except OSError:
        return "127.0.0.1", "192.168.1.0/24"


class IncompleteFrameError(ConnectionError):
    def __init__(self, got_bytes: int, expected_bytes: int) -> None:
        super().__init__(f"Neúplný rámec ({got_bytes}/{expected_bytes} B)")
        self.got_bytes = got_bytes
        self.expected_bytes = expected_bytes


def recv_exact(sock: socket.socket, length: int) -> bytes:
    data = b""
    while len(data) < length:
        try:
            chunk = sock.recv(length - len(data))
        except socket.timeout as exc:
            if data:
                raise IncompleteFrameError(len(data), length) from exc
            raise
        if not chunk:
            if data:
                raise IncompleteFrameError(len(data), length)
            raise ConnectionError("Spojení ukončeno protistranou")
        data += chunk
    return data


def read_holding(
    sock: socket.socket,
    unit_id: int,
    addr: int,
    count: int,
    tx_id: int = 1,
    stats_key: Optional[tuple[str, int]] = None,
) -> Optional[bytes]:
    if stats_key is not None and is_optional_reg_unsupported(stats_key, addr):
        return None

    req = struct.pack(">HHHBBHH", tx_id & 0xFFFF, 0, 6, unit_id & 0xFF, 0x03, addr & 0xFFFF, count & 0xFFFF)
    t0 = time.perf_counter()
    try:
        sock.sendall(req)
    except OSError as exc:
        _record_packet_event(stats_key, "conn_error", "0x03", addr, count, detail=f"Chyba odeslání: {exc}", sent_inc=0)
        raise

    try:
        mbap = recv_exact(sock, 7)
    except IncompleteFrameError as exc:
        _record_packet_event(stats_key, "corrupt", "0x03", addr, count, detail=str(exc))
        raise
    except socket.timeout:
        _record_packet_event(stats_key, "timeout", "0x03", addr, count, detail="Měnič neodpověděl v časovém limitu")
        raise
    except (ConnectionError, OSError) as exc:
        _record_packet_event(stats_key, "conn_error", "0x03", addr, count, detail=f"Spojení přerušeno: {exc}")
        raise

    rx_tx, proto, pdu_len, _ = struct.unpack(">HHHB", mbap)
    if proto != 0 or pdu_len < 2 or pdu_len > 260:
        _record_packet_event(
            stats_key, "corrupt", "0x03", addr, count, detail=f"Poškozená MBAP hlavička (proto={proto}, len={pdu_len})"
        )
        raise ConnectionError("Neplatná MBAP hlavička")

    try:
        pdu = recv_exact(sock, pdu_len - 1)
    except IncompleteFrameError as exc:
        _record_packet_event(stats_key, "corrupt", "0x03", addr, count, detail=str(exc))
        raise
    except socket.timeout as exc:
        _record_packet_event(stats_key, "corrupt", "0x03", addr, count, detail="Timeout uprostřed čtení PDU dat")
        raise IncompleteFrameError(7, 6 + pdu_len) from exc
    except (ConnectionError, OSError) as exc:
        _record_packet_event(stats_key, "conn_error", "0x03", addr, count, detail=f"Chyba čtení PDU: {exc}")
        raise

    rtt_ms = (time.perf_counter() - t0) * 1000.0

    if rx_tx != (tx_id & 0xFFFF):
        _record_packet_event(
            stats_key, "corrupt", "0x03", addr, count, detail=f"Nesouhlasí TX ID ({rx_tx} != {tx_id & 0xFFFF})"
        )
        raise ConnectionError("Nesouhlasí Transaction ID")

    if pdu[0] == 0x83:
        exc_code = pdu[1] if len(pdu) > 1 else 0
        if exc_code in (0x01, 0x02):
            mark_optional_reg_unsupported(stats_key, addr)
        _record_packet_event(
            stats_key,
            "exception",
            "0x03",
            addr,
            count,
            rtt_ms=rtt_ms,
            detail=MODBUS_EXCEPTIONS.get(exc_code, f"Modbus výjimka 0x{exc_code:02X}"),
        )
        return None

    if pdu[0] != 0x03 or len(pdu) < 2:
        _record_packet_event(stats_key, "corrupt", "0x03", addr, count, detail=f"Neočekávaný FC 0x{pdu[0]:02X}")
        return None

    bc = pdu[1]
    payload = pdu[2 : 2 + bc]
    if len(payload) != count * 2:
        _record_packet_event(
            stats_key,
            "corrupt",
            "0x03",
            addr,
            count,
            detail=f"Nesouhlasí délka dat ({len(payload)} B místo {count * 2} B)",
        )
        return None

    _record_packet_event(stats_key, "ok", "0x03", addr, count, rtt_ms=rtt_ms)
    return payload


def write_multiple_fc10(
    sock: socket.socket,
    unit_id: int,
    addr: int,
    words: list[int],
    tx_id: int = 501,
    stats_key: Optional[tuple[str, int]] = None,
) -> tuple[bool, Optional[str]]:
    """Zápis registrů pomocí Function Code 0x10 dle sekce 3.2 protokolu GoodWe MODBUS V1.1.1."""
    count = len(words)
    byte_count = count * 2
    payload = b"".join(struct.pack(">H", w & 0xFFFF) for w in words)
    req = (
        struct.pack(
            ">HHHBBHHB",
            tx_id & 0xFFFF,
            0,
            7 + byte_count,
            unit_id & 0xFF,
            0x10,
            addr & 0xFFFF,
            count & 0xFFFF,
            byte_count & 0xFF,
        )
        + payload
    )
    t0 = time.perf_counter()
    try:
        sock.sendall(req)
        mbap = recv_exact(sock, 7)
        rx_tx, proto, pdu_len, _ = struct.unpack(">HHHB", mbap)
        if rx_tx != (tx_id & 0xFFFF) or proto != 0 or pdu_len < 2 or pdu_len > 260:
            _record_packet_event(stats_key, "corrupt", "0x10", addr, count, detail="Neplatná MBAP hlavička při zápisu")
            return False, "Neplatná MBAP hlavička odpovědi při zápisu"
        pdu = recv_exact(sock, pdu_len - 1)
    except IncompleteFrameError as exc:
        _record_packet_event(stats_key, "corrupt", "0x10", addr, count, detail=str(exc))
        raise
    except socket.timeout:
        _record_packet_event(stats_key, "timeout", "0x10", addr, count, detail="Timeout při zápisu FC 0x10")
        raise
    except (ConnectionError, OSError) as exc:
        _record_packet_event(stats_key, "conn_error", "0x10", addr, count, detail=f"Chyba spojení při zápisu: {exc}")
        raise

    rtt_ms = (time.perf_counter() - t0) * 1000.0
    if pdu[0] == 0x90:
        exc = pdu[1] if len(pdu) > 1 else 0
        err_msg = MODBUS_EXCEPTIONS.get(exc, f"Modbus výjimka 0x{exc:02X}")
        _record_packet_event(stats_key, "exception", "0x10", addr, count, rtt_ms=rtt_ms, detail=err_msg)
        return False, err_msg
    if pdu[0] != 0x10 or len(pdu) < 5:
        _record_packet_event(stats_key, "corrupt", "0x10", addr, count, detail=f"Neočekávaný FC 0x{pdu[0]:02X}")
        return False, f"Neočekávaná odpověď FC 0x{pdu[0]:02X}"

    _record_packet_event(stats_key, "ok", "0x10", addr, count, rtt_ms=rtt_ms)
    return True, None


def write_ems_registers_raw(
    ip: str,
    port: int,
    unit_id: int,
    mode_code: int,
    power_watts: int,
    bank_pref: str = "auto",
    timeout: float = 2.0,
) -> dict:
    """Zapíše EMS Power Mode a EMS Power Set do střídače GoodWe (Slave ID 247) přes FC 0x10."""
    uid = FIXED_UNIT_ID
    skey = (ip.strip(), int(port))
    safe_power = max(0, min(500000, int(power_watts)))
    if bank_pref == "42000":
        banks = ["42000"]
    elif bank_pref == "47511":
        banks = ["47511"]
    elif safe_power > 65535:
        banks = ["42000", "47511"]
    else:
        banks = ["47511", "42000"]

    last_err = "Zápis EMS selhal."
    lock = get_host_lock(ip, port)

    with lock:
        for bank in banks:
            try:
                try:
                    sock_ctx = socket.create_connection((ip, port), timeout=timeout)
                except OSError as exc:
                    _record_packet_event(skey, "conn_error", "TCP", 0, 0, detail=f"TCP {port}: {exc}", sent_inc=0)
                    raise
                with sock_ctx as sock:
                    sock.settimeout(timeout)
                    if bank == "47511":
                        ok_m, err_m = write_multiple_fc10(sock, uid, 47511, [mode_code & 0xFFFF], tx_id=601, stats_key=skey)
                        if not ok_m:
                            last_err = f"Registr 47511: {err_m}"
                            continue
                        time.sleep(0.03)
                        p_u16 = min(65535, safe_power)
                        ok_p, err_p = write_multiple_fc10(sock, uid, 47512, [p_u16 & 0xFFFF], tx_id=602, stats_key=skey)
                        if not ok_p:
                            last_err = f"Registr 47512: {err_p}"
                            continue
                        return {"writtenBank": "47511", "modeReg": 47511, "powerReg": 47512, "writtenPower": p_u16}
                    else:
                        ok_m, err_m = write_multiple_fc10(sock, uid, 42000, [mode_code & 0xFFFF], tx_id=603, stats_key=skey)
                        if not ok_m:
                            last_err = f"Registr 42000: {err_m}"
                            continue
                        time.sleep(0.03)
                        hi = (safe_power >> 16) & 0xFFFF
                        lo = safe_power & 0xFFFF
                        ok_p, err_p = write_multiple_fc10(sock, uid, 42001, [hi, lo], tx_id=604, stats_key=skey)
                        if not ok_p:
                            last_err = f"Registr 42001: {err_p}"
                            continue
                        return {"writtenBank": "42000", "modeReg": 42000, "powerReg": 42001, "writtenPower": safe_power}
            except (OSError, ConnectionError, struct.error) as exc:
                last_err = f"Chyba TCP spojení s {ip}:{port} při zápisu EMS: {exc}"

    raise RuntimeError(last_err)


def write_battery_limits_once(
    ip: str,
    port: int,
    charge_max_a: Optional[float] = None,
    discharge_max_a: Optional[float] = None,
    charge_volt_max_v: Optional[float] = None,
    soc_min_ongrid_pct: Optional[int] = None,
    soc_min_offgrid_pct: Optional[int] = None,
    force_start_soc_pct: Optional[float] = None,
    force_stop_soc_pct: Optional[float] = None,
    timeout: float = 2.0,
) -> dict:
    """Jednorázový zápis ochranných limitů baterie (45352, 45353, 45355, 45356, 45358, 47531, 47532, Flash Save = Y).
    Zapíše přes FC 0x10 výhradně registr, jehož hodnota se skutečně liší od aktuálního stavu v měniči!"""
    uid = FIXED_UNIT_ID
    skey = (ip.strip(), int(port))
    lock = get_host_lock(ip, port)
    written: list[int] = []
    skipped: list[int] = []
    details: list[str] = []

    ops: list[tuple[int, int, str, str]] = []
    if charge_volt_max_v is not None:
        rv = max(400, min(7200, int(round(float(charge_volt_max_v) * 10))))
        ops.append((45352, rv, "Max nabíjecí napětí", f"45352 = {rv / 10.0:.1f} V"))
    if charge_max_a is not None:
        rc = max(0, min(3000, int(round(float(charge_max_a) * 10))))
        ops.append((45353, rc, "Max nabíjecí proud", f"45353 = {rc / 10.0:.1f} A"))
    if discharge_max_a is not None:
        rd = max(0, min(3000, int(round(float(discharge_max_a) * 10))))
        ops.append((45355, rd, "Max vybíjecí proud", f"45355 = {rd / 10.0:.1f} A"))
    if soc_min_ongrid_pct is not None:
        ron = max(0, min(100, int(round(float(soc_min_ongrid_pct)))))
        ops.append((45356, ron, "On-Grid Min SoC", f"45356 = {ron} % (DoD {100 - ron} %)"))
    if soc_min_offgrid_pct is not None:
        roff = max(0, min(100, int(round(float(soc_min_offgrid_pct)))))
        ops.append((45358, roff, "Off-Grid Min SoC", f"45358 = {roff} % (DoD {100 - roff} %)"))
    if force_start_soc_pct is not None:
        rst = max(0, min(1000, int(round(float(force_start_soc_pct) * 10))))
        ops.append((47531, rst, "Start Force Charge SoC", f"47531 = {rst / 10.0:.1f} %"))
    if force_stop_soc_pct is not None:
        rsp = max(0, min(1000, int(round(float(force_stop_soc_pct) * 10))))
        ops.append((47532, rsp, "Stop Force Charge SoC", f"47532 = {rsp / 10.0:.1f} %"))

    with lock:
        try:
            sock_ctx = socket.create_connection((ip, port), timeout=timeout)
        except OSError as exc:
            _record_packet_event(skey, "conn_error", "TCP", 0, 0, detail=f"TCP {port}: {exc}", sent_inc=0)
            raise
        with sock_ctx as sock:
            sock.settimeout(timeout)
            tx = 610
            for reg_addr, target_word, lbl, desc in ops:
                tx += 1
                cur_b = read_holding(sock, uid, reg_addr, 1, tx_id=tx, stats_key=skey)
                cur_raw = struct.unpack_from(">H", cur_b, 0)[0] if cur_b else None
                if cur_raw is not None and cur_raw == target_word:
                    skipped.append(reg_addr)
                else:
                    tx += 1
                    ok, err = write_multiple_fc10(sock, uid, reg_addr, [target_word & 0xFFFF], tx_id=tx, stats_key=skey)
                    if not ok:
                        raise RuntimeError(f"Registr {reg_addr} ({lbl}): {err}")
                    written.append(reg_addr)
                    details.append(desc)
                    time.sleep(0.03)

    if not written:
        msg = "Hodnoty v měniči již odpovídají zadání — zápis do Flash paměti nebyl proveden."
    else:
        skip_txt = f" · beze změny přeskočeno: {', '.join(map(str, skipped))}" if skipped else ""
        msg = f"Jednorázově zapsáno přes FC 0x10 (ochrana Flash): {', '.join(details)}{skip_txt}."

    return {"writtenRegisters": written, "skippedRegisters": skipped, "message": msg}


def write_fast_charge_settings(
    ip: str,
    port: int,
    enabled: bool,
    stop_soc_pct: int,
    power_pct: Optional[int] = None,
    timeout: float = 2.0,
) -> dict:
    """Zápis rychlého nabíjení a horního Stop SoC (47545, 47546, volitelně 47603 · Flash Save = N)."""
    uid = FIXED_UNIT_ID
    skey = (ip.strip(), int(port))
    lock = get_host_lock(ip, port)
    en_word = 1 if enabled else 0
    stop_word = max(1, min(100, int(round(stop_soc_pct))))
    written = [47545, 47546]

    with lock:
        try:
            sock_ctx = socket.create_connection((ip, port), timeout=timeout)
        except OSError as exc:
            _record_packet_event(skey, "conn_error", "TCP", 0, 0, detail=f"TCP {port}: {exc}", sent_inc=0)
            raise
        with sock_ctx as sock:
            sock.settimeout(timeout)
            ok, err = write_multiple_fc10(sock, uid, 47545, [en_word, stop_word], tx_id=631, stats_key=skey)
            if not ok:
                raise RuntimeError(f"Registry 47545/47546 (Rychlé nabíjení / Stop SoC): {err}")
            if power_pct is not None:
                time.sleep(0.03)
                pwr_word = max(0, min(100, int(round(power_pct))))
                ok_p, _ = write_multiple_fc10(sock, uid, 47603, [pwr_word], tx_id=632, stats_key=skey)
                if ok_p:
                    written.append(47603)

    pwr_txt = f", výkon {max(0, min(100, int(round(power_pct))))} %" if (power_pct is not None and 47603 in written) else ""
    msg = (
        f"Rychlé nabíjení ze sítě (47545/47546) aktivováno: cílové SoC {stop_word} %{pwr_txt}."
        if enabled
        else f"Rychlé nabíjení ze sítě vypnuto (47545 = 0 · horní Stop SoC 47546 = {stop_word} %)."
    )
    return {"writtenRegisters": written, "message": msg}


def write_power_limit_once(
    ip: str,
    port: int,
    enabled: bool,
    limit_watts: int,
    bank_pref: str = "auto",
    timeout: float = 2.0,
) -> dict:
    """Jednorázový zápis Power Limitu (47509+47510 S16 nebo 42003+42004 S32, Flash Save = Y).
    Zapíše přes FC 0x10 pouze registry, které se liší od aktuálně uložené hodnoty."""
    uid = FIXED_UNIT_ID
    skey = (ip.strip(), int(port))
    safe_w = max(-500000, min(500000, int(round(limit_watts))))
    if bank_pref == "42003":
        banks = ["42003"]
    elif bank_pref == "47509":
        banks = ["47509"]
    elif abs(safe_w) > 30000:
        banks = ["42003", "47509"]
    else:
        banks = ["47509", "42003"]

    last_err = "Zápis Power Limitu selhal."
    target_en = 1 if enabled else 0
    lock = get_host_lock(ip, port)

    with lock:
        for bank in banks:
            try:
                try:
                    sock_ctx = socket.create_connection((ip, port), timeout=timeout)
                except OSError as exc:
                    _record_packet_event(skey, "conn_error", "TCP", 0, 0, detail=f"TCP {port}: {exc}", sent_inc=0)
                    raise
                with sock_ctx as sock:
                    sock.settimeout(timeout)
                    written: list[int] = []
                    skipped: list[int] = []

                    if bank == "47509":
                        clamped_s16 = max(-30000, min(30000, safe_w))
                        word_s16 = clamped_s16 & 0xFFFF
                        cur_b = read_holding(sock, uid, 47509, 2, tx_id=621, stats_key=skey)
                        cur_en = struct.unpack_from(">H", cur_b, 0)[0] if cur_b else None
                        cur_w = struct.unpack_from(">h", cur_b, 2)[0] if cur_b else None

                        if cur_en is not None and cur_en == target_en:
                            skipped.append(47509)
                        else:
                            ok_e, err_e = write_multiple_fc10(sock, uid, 47509, [target_en], tx_id=622, stats_key=skey)
                            if not ok_e:
                                last_err = f"Registr 47509: {err_e}"
                                continue
                            written.append(47509)
                            time.sleep(0.03)

                        if cur_w is not None and cur_w == clamped_s16:
                            skipped.append(47510)
                        else:
                            ok_w, err_w = write_multiple_fc10(sock, uid, 47510, [word_s16], tx_id=623, stats_key=skey)
                            if not ok_w:
                                last_err = f"Registr 47510: {err_w}"
                                continue
                            written.append(47510)

                        msg = (
                            "Power Limit v měniči již odpovídá zadání — zápis do Flash paměti nebyl proveden."
                            if not written
                            else f"Power Limit jednorázově zapsán ({', '.join(map(str, written))}): "
                            + (f"Aktivní · {clamped_s16} W." if enabled else "Vypnuto (0).")
                        )
                        return {
                            "writtenBank": "47509",
                            "writtenRegisters": written,
                            "skippedRegisters": skipped,
                            "message": msg,
                        }
                    else:
                        packed_s32 = struct.pack(">i", safe_w)
                        hi, lo = struct.unpack(">HH", packed_s32)
                        cur_b = read_holding(sock, uid, 42003, 3, tx_id=624, stats_key=skey)
                        cur_en = struct.unpack_from(">H", cur_b, 0)[0] if cur_b else None
                        cur_w = struct.unpack_from(">i", cur_b, 2)[0] if cur_b else None

                        if cur_en is not None and cur_en == target_en:
                            skipped.append(42003)
                        else:
                            ok_e, err_e = write_multiple_fc10(sock, uid, 42003, [target_en], tx_id=625, stats_key=skey)
                            if not ok_e:
                                last_err = f"Registr 42003: {err_e}"
                                continue
                            written.append(42003)
                            time.sleep(0.03)

                        if cur_w is not None and cur_w == safe_w:
                            skipped.append(42004)
                        else:
                            ok_w, err_w = write_multiple_fc10(sock, uid, 42004, [hi, lo], tx_id=626, stats_key=skey)
                            if not ok_w:
                                last_err = f"Registr 42004: {err_w}"
                                continue
                            written.append(42004)

                        msg = (
                            "Power Limit v měniči již odpovídá zadání — zápis do Flash paměti nebyl proveden."
                            if not written
                            else f"Power Limit jednorázově zapsán ({', '.join(map(str, written))}): "
                            + (f"Aktivní · {safe_w} W." if enabled else "Vypnuto (0).")
                        )
                        return {
                            "writtenBank": "42003",
                            "writtenRegisters": written,
                            "skippedRegisters": skipped,
                            "message": msg,
                        }
            except (OSError, ConnectionError, struct.error) as exc:
                last_err = f"Chyba TCP spojení s {ip}:{port} při zápisu Power Limitu: {exc}"

    raise RuntimeError(last_err)


def _get_schedules_file_path() -> str:
    base_dir = os.path.dirname(os.path.abspath(__file__)) if "__file__" in globals() else os.getcwd()
    candidate = os.path.join(base_dir, "goodwe_ems_schedules.json")
    if os.access(base_dir, os.W_OK):
        return candidate
    return os.path.join(os.path.expanduser("~"), ".goodwe_ems_schedules.json")


def _parse_hhmm_minutes(val: str) -> Optional[int]:
    m = re.match(r"^(\d{1,2}):(\d{2})$", str(val or "").strip())
    if not m:
        return None
    hh, mm = int(m.group(1)), int(m.group(2))
    if not (0 <= hh <= 23 and 0 <= mm <= 59):
        return None
    return hh * 60 + mm


def _format_local_hhmm(dt: Optional[datetime] = None) -> str:
    now = dt or datetime.now()
    return f"{now.hour:02d}:{now.minute:02d}"


def _js_weekday(dt: datetime) -> int:
    # Python weekday(): Po=0..Ne=6 -> převod na JS konvenci: 0=Ne, 1=Po..6=So
    return (dt.weekday() + 1) % 7


def _slot_matches_now(slot: dict, dt: datetime) -> bool:
    if not slot.get("enabled", True):
        return False
    days = slot.get("days") or []
    if not days:
        return False
    start_m = _parse_hhmm_minutes(slot.get("startTime", "00:00"))
    end_m = _parse_hhmm_minutes(slot.get("endTime", "00:00"))
    if start_m is None or end_m is None:
        return False
    cur_m = dt.hour * 60 + dt.minute
    today_js = _js_weekday(dt)
    prev_js = (today_js + 6) % 7
    if start_m == end_m:
        return today_js in days
    if start_m < end_m:
        return (today_js in days) and (start_m <= cur_m < end_m)
    # Okno přes půlnoc (např. 22:00 - 06:00)
    if cur_m >= start_m:
        return today_js in days
    return prev_js in days


def sanitize_schedule_slot(raw: dict, idx: int) -> dict:
    sm = _parse_hhmm_minutes(str(raw.get("startTime", "00:00")))
    em = _parse_hhmm_minutes(str(raw.get("endTime", "06:00")))
    if sm is None:
        sm = 0
    if em is None:
        em = 360
    raw_days = raw.get("days")
    if isinstance(raw_days, list):
        days = sorted({int(d) for d in raw_days if isinstance(d, (int, float)) and 0 <= int(d) <= 6})
    else:
        days = [0, 1, 2, 3, 4, 5, 6]
    mcode = int(raw.get("modeCode", 0x0001))
    if mcode not in EMS_MODES:
        mcode = 0x0001
    pset = max(0, min(500000, int(round(float(raw.get("powerSet", 0) or 0)))))
    soc_lim_raw = raw.get("socLimitPct")
    soc_lim: Optional[int] = None
    if soc_lim_raw is not None and str(soc_lim_raw).strip() != "":
        try:
            soc_lim = max(0, min(100, int(round(float(soc_lim_raw)))))
        except (TypeError, ValueError):
            soc_lim = None
    lbl = str(raw.get("label") or "").strip()[:48] or f"Okno {idx + 1}"
    sid = str(raw.get("id") or "").strip()[:40] or f"win-{idx + 1}"
    return {
        "id": sid,
        "enabled": bool(raw.get("enabled", True)),
        "label": lbl,
        "startTime": f"{sm // 60:02d}:{sm % 60:02d}",
        "endTime": f"{em // 60:02d}:{em % 60:02d}",
        "days": days,
        "modeCode": mcode,
        "powerSet": pset,
        "socLimitPct": soc_lim,
    }


def save_schedules_to_disk() -> None:
    try:
        with _SCHEDULES_GUARD:
            payload = {}
            for k, v in _EMS_SCHEDULES.items():
                payload[k] = {
                    "ip": v["ip"],
                    "port": v["port"],
                    "unitId": FIXED_UNIT_ID,
                    "enabled": v["enabled"],
                    "registerBank": v["registerBank"],
                    "fallbackModeCode": v["fallbackModeCode"],
                    "fallbackPowerSet": v["fallbackPowerSet"],
                    "windows": v["windows"],
                }
        with open(_get_schedules_file_path(), "w", encoding="utf-8") as fh:
            json.dump(payload, fh, ensure_ascii=False, indent=2)
    except OSError:
        pass


def load_schedules_from_disk() -> None:
    path = _get_schedules_file_path()
    if not os.path.exists(path):
        return
    try:
        with open(path, "r", encoding="utf-8") as fh:
            parsed = json.load(fh)
        if not isinstance(parsed, dict):
            return
        with _SCHEDULES_GUARD:
            for k, item in parsed.items():
                if not isinstance(item, dict) or not item.get("ip"):
                    continue
                wins_raw = item.get("windows") if isinstance(item.get("windows"), list) else []
                wins = [sanitize_schedule_slot(w, i) for i, w in enumerate(wins_raw[:24]) if isinstance(w, dict)]
                fb_mode = int(item.get("fallbackModeCode", 0x0001))
                if fb_mode not in EMS_MODES:
                    fb_mode = 0x0001
                bank = str(item.get("registerBank", "auto"))
                if bank not in ("auto", "47511", "42000"):
                    bank = "auto"
                _EMS_SCHEDULES[k] = {
                    "ip": str(item["ip"]).strip(),
                    "port": int(item.get("port", 502)),
                    "unitId": FIXED_UNIT_ID,
                    "enabled": bool(item.get("enabled", False)),
                    "registerBank": bank,
                    "fallbackModeCode": fb_mode,
                    "fallbackPowerSet": max(0, min(500000, int(item.get("fallbackPowerSet", 0) or 0))),
                    "windows": wins,
                    "activeWindowId": None,
                    "activeWindowLabel": None,
                    "effectiveModeCode": None,
                    "effectiveModeName": None,
                    "effectivePowerSet": None,
                    "socGuardTriggered": False,
                    "writeCount": 0,
                    "lastAppliedAt": None,
                    "lastError": None,
                }
    except (OSError, ValueError, TypeError):
        pass


def get_schedule_status_snapshot(ip: str, port: int) -> dict:
    key = target_key(ip, port)
    now_str = _format_local_hhmm()
    with _SCHEDULES_GUARD:
        entry = _EMS_SCHEDULES.get(key)
        if not entry:
            return {
                "enabled": False,
                "registerBank": "auto",
                "fallbackModeCode": 0x0001,
                "fallbackPowerSet": 0,
                "windows": [],
                "activeWindowId": None,
                "activeWindowLabel": None,
                "effectiveModeCode": None,
                "effectiveModeName": None,
                "effectivePowerSet": None,
                "socGuardTriggered": False,
                "writeCount": 0,
                "lastAppliedAt": None,
                "lastError": None,
                "serverLocalTime": now_str,
            }
        return {
            "enabled": entry["enabled"],
            "registerBank": entry["registerBank"],
            "fallbackModeCode": entry["fallbackModeCode"],
            "fallbackPowerSet": entry["fallbackPowerSet"],
            "windows": list(entry["windows"]),
            "activeWindowId": entry["activeWindowId"],
            "activeWindowLabel": entry["activeWindowLabel"],
            "effectiveModeCode": entry["effectiveModeCode"],
            "effectiveModeName": entry["effectiveModeName"],
            "effectivePowerSet": entry["effectivePowerSet"],
            "socGuardTriggered": entry["socGuardTriggered"],
            "writeCount": entry["writeCount"],
            "lastAppliedAt": entry["lastAppliedAt"],
            "lastError": entry["lastError"],
            "serverLocalTime": now_str,
        }


def _read_quick_soc(ip: str, port: int) -> Optional[int]:
    key = target_key(ip, port)
    cached = _LAST_KNOWN_SOC.get(key)
    if cached is not None:
        return cached
    lock = get_host_lock(ip, port)
    with lock:
        sess = ResilientModbusSession(ip, port, FIXED_UNIT_ID, timeout=1.2, track_stats=True)
        try:
            b = sess.read_optional(37007, 1)
            if b:
                sr = struct.unpack_from(">H", b, 0)[0]
                if sr <= 100:
                    _LAST_KNOWN_SOC[key] = sr
                    return sr
        finally:
            sess.close()
    return None


def evaluate_and_apply_schedule_key(key: str, force_write: bool = False) -> None:
    with _SCHEDULES_GUARD:
        entry = _EMS_SCHEDULES.get(key)
        if not entry or not entry.get("enabled"):
            return
        snap = dict(entry)
        wins = list(entry["windows"])

    now = datetime.now()
    matched = next((w for w in wins if _slot_matches_now(w, now)), None)
    eff_mode = matched["modeCode"] if matched else snap["fallbackModeCode"]
    eff_power = matched["powerSet"] if matched else snap["fallbackPowerSet"]
    soc_guard = False

    if matched and matched.get("socLimitPct") is not None:
        cur_soc = _read_quick_soc(snap["ip"], snap["port"])
        if cur_soc is not None:
            is_chg = matched["modeCode"] in (0x0002, 0x0004, 0x000B)
            is_dis = matched["modeCode"] in (0x0003, 0x0005, 0x000A, 0x000C)
            if (is_chg and cur_soc >= matched["socLimitPct"]) or (is_dis and cur_soc <= matched["socLimitPct"]):
                soc_guard = True
                eff_mode = snap["fallbackModeCode"]
                eff_power = snap["fallbackPowerSet"]

    mode_changed = (snap["effectiveModeCode"] != eff_mode) or (snap["effectivePowerSet"] != eff_power)
    need_write = force_write or mode_changed or (eff_mode != 0x0001)
    eff_name = EMS_MODES.get(eff_mode, (f"0x{eff_mode:04X}", "", ""))[0]

    if not need_write:
        with _SCHEDULES_GUARD:
            if key in _EMS_SCHEDULES:
                _EMS_SCHEDULES[key]["activeWindowId"] = matched["id"] if matched else None
                _EMS_SCHEDULES[key]["activeWindowLabel"] = matched["label"] if matched else None
                _EMS_SCHEDULES[key]["effectiveModeCode"] = eff_mode
                _EMS_SCHEDULES[key]["effectiveModeName"] = eff_name
                _EMS_SCHEDULES[key]["effectivePowerSet"] = eff_power
                _EMS_SCHEDULES[key]["socGuardTriggered"] = soc_guard
        return

    try:
        res = write_ems_registers_raw(
            snap["ip"],
            snap["port"],
            FIXED_UNIT_ID,
            eff_mode,
            eff_power,
            bank_pref=snap["registerBank"],
            timeout=1.8,
        )
        with _SCHEDULES_GUARD:
            if key in _EMS_SCHEDULES:
                _EMS_SCHEDULES[key]["activeWindowId"] = matched["id"] if matched else None
                _EMS_SCHEDULES[key]["activeWindowLabel"] = matched["label"] if matched else None
                _EMS_SCHEDULES[key]["effectiveModeCode"] = eff_mode
                _EMS_SCHEDULES[key]["effectiveModeName"] = eff_name
                _EMS_SCHEDULES[key]["effectivePowerSet"] = res["writtenPower"]
                _EMS_SCHEDULES[key]["socGuardTriggered"] = soc_guard
                _EMS_SCHEDULES[key]["writeCount"] += 1
                _EMS_SCHEDULES[key]["lastAppliedAt"] = datetime.now(timezone.utc).isoformat()
                _EMS_SCHEDULES[key]["lastError"] = None
    except Exception as exc:
        with _SCHEDULES_GUARD:
            if key in _EMS_SCHEDULES:
                _EMS_SCHEDULES[key]["lastError"] = str(exc)


def keepalive_worker_loop() -> None:
    """Vlákno na pozadí: každých 8 s obnovuje aktivní EMS Keep-Alive příkazy a vyhodnocuje časová okna."""
    while True:
        time.sleep(KEEPALIVE_INTERVAL_SEC)
        with _SCHEDULES_GUARD:
            sched_keys = [k for k, v in _EMS_SCHEDULES.items() if v.get("enabled")]
        for sk in sched_keys:
            evaluate_and_apply_schedule_key(sk, force_write=False)

        with _KEEPALIVE_GUARD:
            snapshot = list(_KEEPALIVE_JOBS.items())
        for key, job in snapshot:
            if key in sched_keys:
                continue
            try:
                write_ems_registers_raw(
                    job["ip"],
                    job["port"],
                    FIXED_UNIT_ID,
                    job["modeCode"],
                    job["powerSet"],
                    bank_pref=job["registerBank"],
                    timeout=1.8,
                )
                with _KEEPALIVE_GUARD:
                    if key in _KEEPALIVE_JOBS:
                        _KEEPALIVE_JOBS[key]["writeCount"] += 1
                        _KEEPALIVE_JOBS[key]["lastRefreshAt"] = datetime.now(timezone.utc).isoformat()
                        _KEEPALIVE_JOBS[key]["lastError"] = None
            except Exception as exc:
                with _KEEPALIVE_GUARD:
                    if key in _KEEPALIVE_JOBS:
                        _KEEPALIVE_JOBS[key]["lastError"] = str(exc)


def decode_ascii(raw: bytes) -> str:
    out: list[str] = []
    for b in raw:
        if b == 0:
            if out:
                break
            continue
        if 32 <= b <= 126:
            out.append(chr(b))
    return "".join(out).strip()


def is_placeholder_model_name(name: Optional[str]) -> bool:
    if not name:
        return True
    s = name.strip()
    if len(s) < 3:
        return True
    # Měniče GoodWe s názvem delším než 10 B (např. GW10K-ETA-G20) mají v 35011 (STR[5]) placeholder "GWGWGW"
    if re.fullmatch(r"(GW)+", s, re.I):
        return True
    if re.fullmatch(r"[F0\s_-]+", s, re.I):
        return True
    return False


def select_preferred_model(short_35011: Optional[str], ext_35060: Optional[str]) -> str:
    ext = (ext_35060 or "").strip()
    short_m = (short_35011 or "").strip()
    if ext and not is_placeholder_model_name(ext):
        return ext
    if short_m and not is_placeholder_model_name(short_m):
        return short_m
    return ext or short_m or "GoodWe Hybrid"


def hex_words(raw: bytes, off: int, cnt: int) -> str:
    sub = raw[off * 2 : (off + cnt) * 2]
    return " ".join(f"0x{int.from_bytes(sub[i:i+2], 'big'):04X}" for i in range(0, len(sub), 2))


def clean_temp(raw_tenths: Optional[int]) -> Optional[float]:
    if raw_tenths is None:
        return None
    deg = raw_tenths / 10.0
    return round(deg, 1) if -45.0 <= deg <= 150.0 else None


def decode_bat_mode(bmode: int, pbat: int) -> tuple[str, str]:
    if bmode == 0:
        return "Odpojeno / Bez baterie", "disconnected"
    if bmode == 3:
        return "Nabíjení (Charging)", "charging"
    if bmode == 2:
        return "Vybíjení (Discharging)", "discharging"
    if bmode == 1:
        return "Pohotovost (Standby)", "standby"
    if pbat < -25:
        return "Nabíjení (Charging)", "charging"
    if pbat > 25:
        return "Vybíjení (Discharging)", "discharging"
    return "Pohotovost (Standby)", "standby"


def decode_fallback_label(code: Optional[int]) -> Optional[str]:
    if code is None:
        return None
    if code == 2:
        return "2 · Vypnout při výpadku EMS (>30 s)"
    if code == 3:
        return "3 · Přepnout na Self-use (>30 s)"
    if code == 10:
        return "10 · Ponechat poslední režim (výchozí)"
    return f"Kód {code}"


class ResilientModbusSession:
    """Udržuje TCP spojení k měniči a při timeoutu volitelného bloku automaticky obnoví socket."""

    def __init__(
        self,
        ip: str,
        port: int,
        unit_id: int = FIXED_UNIT_ID,
        timeout: float = 1.8,
        track_stats: bool = True,
    ) -> None:
        self.ip = ip.strip()
        self.port = int(port)
        self.unit_id = FIXED_UNIT_ID
        self.timeout = timeout
        self.track_stats = track_stats
        self.sock: Optional[socket.socket] = None
        self.tx_id = 10

    @property
    def stats_key(self) -> Optional[tuple[str, int]]:
        return (self.ip, self.port) if self.track_stats else None

    def _ensure(self) -> socket.socket:
        if self.sock is None:
            try:
                s = socket.create_connection((self.ip, self.port), timeout=self.timeout)
            except OSError as exc:
                _record_packet_event(
                    self.stats_key,
                    "conn_error",
                    "TCP",
                    0,
                    0,
                    detail=f"TCP spojení {self.port} selhalo: {exc}",
                    sent_inc=0,
                )
                raise
            s.settimeout(self.timeout)
            self.sock = s
        return self.sock

    def read_optional(self, addr: int, count: int) -> Optional[bytes]:
        if self.track_stats and is_optional_reg_unsupported((self.ip, self.port), addr):
            return None
        self.tx_id = (self.tx_id + 1) & 0x7FFF
        try:
            s = self._ensure()
            return read_holding(s, self.unit_id, addr, count, tx_id=self.tx_id, stats_key=self.stats_key)
        except (OSError, ConnectionError, struct.error):
            self.close()
            return None

    def close(self) -> None:
        if self.sock is not None:
            try:
                self.sock.close()
            except OSError:
                pass
            self.sock = None


def _read_summary_via_session(sess: ResilientModbusSession) -> Optional[dict]:
    """Rychlé čtení přehledových metrik (SoC, BAT výkon, AC výkon, PV výkon) pro kartu měniče."""
    main_b = sess.read_optional(35103, 85)
    if not main_b:
        return None

    u16 = lambda b, reg, base: struct.unpack_from(">H", b, (reg - base) * 2)[0]
    u32 = lambda b, reg, base: struct.unpack_from(">I", b, (reg - base) * 2)[0]
    s32 = lambda b, reg, base: struct.unpack_from(">i", b, (reg - base) * 2)[0]

    pv_sum = 0
    for vr, ir, pr in [(35103, 35104, 35105), (35107, 35108, 35109), (35111, 35112, 35113), (35115, 35116, 35117)]:
        v = u16(main_b, vr, 35103) / 10.0
        i = u16(main_b, ir, 35103) / 10.0
        p = u32(main_b, pr, 35103)
        if p > 500000:
            p = 0
        if p == 0 and 20 < v < 6500 and 0.1 < i < 6500:
            p = round(v * i)
        pv_sum += p

    pv_power = pv_sum
    pv_tot_b = sess.read_optional(35301, 2)
    if pv_tot_b:
        p35301 = u32(pv_tot_b, 35301, 35301)
        if 0 < p35301 < 500000:
            pv_power = p35301

    ac_power = s32(main_b, 35137, 35103)
    bat_power = s32(main_b, 35182, 35103)
    bmode = u16(main_b, 35184, 35103)
    bat_lbl, bat_dir = decode_bat_mode(bmode, bat_power)
    wmode = u16(main_b, 35187, 35103)

    soc: Optional[int] = None
    soc_b = sess.read_optional(37007, 1)
    if soc_b:
        sr = u16(soc_b, 37007, 37007)
        if sr <= 100:
            soc = sr

    return {
        "online": True,
        "soc": soc,
        "batteryPower": bat_power,
        "batteryAbsPower": abs(bat_power),
        "batteryDirection": bat_dir,
        "batteryModeLabel": bat_lbl,
        "acPower": ac_power,
        "pvPower": pv_power,
        "workModeLabel": WORK_MODES.get(wmode, f"0x{wmode:02X}"),
        "updatedAt": datetime.now(timezone.utc).isoformat(),
    }


def read_inverter_summary(ip: str, port: int, timeout: float = 1.4) -> dict:
    lock = get_host_lock(ip, port)
    with lock:
        sess = ResilientModbusSession(ip, port, FIXED_UNIT_ID, timeout=timeout, track_stats=True)
        try:
            res = _read_summary_via_session(sess)
            if res is not None:
                return res
        finally:
            sess.close()
    return {
        "online": False,
        "soc": None,
        "batteryPower": 0,
        "batteryAbsPower": 0,
        "batteryDirection": "disconnected",
        "batteryModeLabel": "Nedostupný",
        "acPower": 0,
        "pvPower": 0,
        "workModeLabel": "Offline",
        "updatedAt": datetime.now(timezone.utc).isoformat(),
    }


def probe_host(
    ip: str,
    port: int,
    unit_ids: Optional[list[int]] = None,
    timeout: float = 0.95,
    track_stats: bool = False,
) -> list[dict]:
    """Ověří IP adresu výhradně na Slave ID 247, přečte i 35060 (plný model např. GW10K-ETA-G20) a přehled."""
    found = []
    lock = get_host_lock(ip, port)
    with lock:
        sess = ResilientModbusSession(ip, port, FIXED_UNIT_ID, timeout=timeout, track_stats=track_stats)
        try:
            id_b = sess.read_optional(35001, 15)
            rated_power = None
            sn = ""
            raw_model = ""
            if id_b:
                rp = struct.unpack_from(">H", id_b, 0)[0]
                if 0 < rp < 65535:
                    rated_power = rp
                sn = decode_ascii(id_b[4:20])
                raw_model = decode_ascii(id_b[20:30])
            else:
                sn_b = sess.read_optional(35003, 8)
                if not sn_b:
                    return []
                sn = decode_ascii(sn_b)
                mod_b = sess.read_optional(35011, 5)
                if mod_b:
                    raw_model = decode_ascii(mod_b)

            if sn:
                sess.track_stats = True
                sess.timeout = max(1.2, timeout)
                if sess.sock is not None:
                    sess.sock.settimeout(sess.timeout)
                ext_b = sess.read_optional(35060, 16)
                raw_ext = decode_ascii(ext_b) if ext_b else ""
                ext_model = raw_ext if (raw_ext and not is_placeholder_model_name(raw_ext)) else None
                resolved_model = select_preferred_model(raw_model, ext_model)

                summary = _read_summary_via_session(sess)
                item = {
                    "ip": ip,
                    "port": port,
                    "unitId": FIXED_UNIT_ID,
                    "sn": sn,
                    "model": resolved_model,
                    "rawModel": raw_model or None,
                    "externalModel": ext_model,
                }
                if rated_power:
                    item["ratedPower"] = rated_power
                if summary:
                    item["summary"] = summary
                found.append(item)
        except Exception:
            pass
        finally:
            sess.close()
    return found


def read_telemetry(ip: str, port: int, unit_id: int = FIXED_UNIT_ID, timeout: float = 1.8) -> dict:
    uid = FIXED_UNIT_ID
    lock = get_host_lock(ip, port)
    with lock:
        sess = ResilientModbusSession(ip, port, uid, timeout=timeout, track_stats=True)
        try:
            id_b = sess.read_optional(35001, 15)
            rated_power = None
            sn = ""
            raw_model_35011 = ""
            if id_b:
                rp = struct.unpack_from(">H", id_b, 0)[0]
                rated_power = rp if 0 < rp < 65535 else None
                sn = decode_ascii(id_b[4:20])
                raw_model_35011 = decode_ascii(id_b[20:30])

            if not sn:
                sn_b = sess.read_optional(35003, 8)
                if not sn_b:
                    raise RuntimeError(
                        f"Měnič na {ip}:{port} (Slave ID 247) neodpověděl na registr 35003. "
                        "Zkontrolujte, zda je v aplikaci SolarGo / SEMS+ povolena funkce Modbus TCP."
                    )
                sn = decode_ascii(sn_b) or "N/A"
                mod_b = sess.read_optional(35011, 5)
                if mod_b:
                    raw_model_35011 = decode_ascii(mod_b)

            ext_b = sess.read_optional(35060, 16)
            raw_ext = decode_ascii(ext_b) if ext_b else ""
            ext_model = raw_ext if (raw_ext and not is_placeholder_model_name(raw_ext)) else None
            model = select_preferred_model(raw_model_35011, ext_model)

            lim_b = sess.read_optional(33001, 7)
            main_b = sess.read_optional(35103, 92)
            if not main_b:
                raise RuntimeError(f"Měnič {ip} odpověděl na SN ({sn}), ale nevrátil provozní blok 35103–35194.")

            pv_ext_b = sess.read_optional(35301, 48)
            meter_b = sess.read_optional(36015, 43)
            meter_legacy_b = sess.read_optional(36005, 10) if not meter_b else None
            bms_b = sess.read_optional(37003, 6)
            bms_cap_b = sess.read_optional(37076, 1)
            asym_b = sess.read_optional(45264, 1)
            bat_volt_max_b = sess.read_optional(45352, 1)
            bat_chg_max_b = sess.read_optional(45353, 1)
            bat_dis_max_b = sess.read_optional(45355, 1)
            bat_soc_min_on_b = sess.read_optional(45356, 1)
            bat_soc_min_off_b = sess.read_optional(45358, 1)
            ems47_b = sess.read_optional(47505, 8)
            force_soc_b = sess.read_optional(47531, 2)
            fast_chg_b = sess.read_optional(47545, 2)
            fast_pwr_b = sess.read_optional(47603, 1)
            ems42_b = sess.read_optional(42000, 6)
        finally:
            sess.close()

    u16 = lambda b, reg, base: struct.unpack_from(">H", b, (reg - base) * 2)[0]
    s16 = lambda b, reg, base: struct.unpack_from(">h", b, (reg - base) * 2)[0]
    u32 = lambda b, reg, base: struct.unpack_from(">I", b, (reg - base) * 2)[0]
    s32 = lambda b, reg, base: struct.unpack_from(">i", b, (reg - base) * 2)[0]
    f32 = lambda b, reg, base: struct.unpack_from(">f", b, (reg - base) * 2)[0]

    max_chg_p = u32(lim_b, 33001, 33001) if lim_b else None
    max_dis_p = u32(lim_b, 33004, 33001) if lim_b else None
    max_pv_p = u32(lim_b, 33006, 33001) if lim_b else None
    if max_chg_p and max_chg_p > 500000:
        max_chg_p = None
    if max_dis_p and max_dis_p > 500000:
        max_dis_p = None
    if max_pv_p and max_pv_p > 500000:
        max_pv_p = None

    pv_defs = [
        (1, 35103, 35104, 35105, 35345),
        (2, 35107, 35108, 35109, 35346),
        (3, 35111, 35112, 35113, 35347),
        (4, 35115, 35116, 35117, 35348),
    ]
    pv_strings = []
    for idx, vr, ir, pr, mr in pv_defs:
        v = u16(main_b, vr, 35103) / 10.0
        i = u16(main_b, ir, 35103) / 10.0
        p = u32(main_b, pr, 35103)
        v = v if v < 6500 else 0.0
        i = i if i < 6500 else 0.0
        p = p if p < 500000 else 0
        if p == 0 and v > 20 and i > 0.1:
            p = round(v * i)
        mc = (u16(pv_ext_b, mr, 35301) / 10.0) if pv_ext_b else None
        if mc is not None and mc >= 6500:
            mc = None
        if idx <= 2 or v > 15 or p > 5:
            pv_strings.append({
                "id": idx,
                "label": f"PV{idx} / MPPT{idx}",
                "voltage": v,
                "current": i,
                "power": p,
                "mpptCurrent": mc,
                "active": True,
            })

    sum_pv = sum(s["power"] for s in pv_strings)
    ppv_total = sum_pv
    if pv_ext_b:
        p35301 = u32(pv_ext_b, 35301, 35301)
        if 0 < p35301 < 500000:
            ppv_total = p35301

    inv_phases = []
    for ph, lbl, vr, ir, fr, pr in [
        ("R", "Fáze R (L1)", 35121, 35122, 35123, 35124),
        ("S", "Fáze S (L2)", 35126, 35127, 35128, 35129),
        ("T", "Fáze T (L3)", 35131, 35132, 35133, 35134),
    ]:
        v = u16(main_b, vr, 35103) / 10.0
        i = u16(main_b, ir, 35103) / 10.0
        f = u16(main_b, fr, 35103) / 100.0
        inv_phases.append({
            "phase": ph,
            "phaseLabel": lbl,
            "voltage": v if v < 1000 else 0.0,
            "current": i if i < 1000 else 0.0,
            "frequency": f if f < 100 else 50.0,
            "activePower": s32(main_b, pr, 35103),
        })

    total_inv = s32(main_b, 35137, 35103)
    ac_act = s32(main_b, 35139, 35103)
    ac_react = s32(main_b, 35141, 35103)
    ac_app = s32(main_b, 35143, 35103)
    backup_load = max(0, s32(main_b, 35169, 35103))
    ongrid_load = max(0, s32(main_b, 35171, 35103))

    t_air = clean_temp(s16(main_b, 35174, 35103))
    t_mod = clean_temp(s16(main_b, 35175, 35103))
    t_rad = clean_temp(s16(main_b, 35176, 35103))

    vbat_raw = u16(main_b, 35180, 35103)
    vbat = (vbat_raw / 10.0) if vbat_raw < 20000 else 0.0
    ibat = s16(main_b, 35181, 35103) / 10.0
    pbat = s32(main_b, 35182, 35103)
    bmode = u16(main_b, 35184, 35103)
    scountry = u16(main_b, 35186, 35103)
    wmode = u16(main_b, 35187, 35103)
    e_total = u32(main_b, 35191, 35103) / 10.0
    e_day = u32(main_b, 35193, 35103) / 10.0

    bat_lbl, bat_dir = decode_bat_mode(bmode, pbat)

    t_bms, bms_max_c, bms_max_d, bat_soc, bat_soh, bat_cap = None, None, None, None, None, None
    if bms_b:
        t_bms = clean_temp(s16(bms_b, 37003, 37003))
        bms_max_c = u16(bms_b, 37004, 37003)
        bms_max_d = u16(bms_b, 37005, 37003)
        soc_r = u16(bms_b, 37007, 37003)
        soh_r = u16(bms_b, 37008, 37003)
        bat_soc = soc_r if soc_r <= 100 else None
        bat_soh = soh_r if soh_r <= 100 else None
        if bat_soc is not None:
            _LAST_KNOWN_SOC[target_key(ip, port)] = bat_soc
    if bms_cap_b:
        cr = u16(bms_cap_b, 37076, 37076)
        if 0 < cr < 50000:
            bat_cap = round(cr / 10.0, 1)

    meter_conn = False
    meter_phases = [
        {"phase": "R", "phaseLabel": "Fáze R (L1)", "voltage": 0.0, "current": 0.0, "activePower": 0, "reactivePower": 0, "apparentPower": 0, "powerFactor": 1.0},
        {"phase": "S", "phaseLabel": "Fáze S (L2)", "voltage": 0.0, "current": 0.0, "activePower": 0, "reactivePower": 0, "apparentPower": 0, "powerFactor": 1.0},
        {"phase": "T", "phaseLabel": "Fáze T (L3)", "voltage": 0.0, "current": 0.0, "activePower": 0, "reactivePower": 0, "apparentPower": 0, "powerFactor": 1.0},
    ]
    m_tot_p, m_tot_q, m_tot_s, m_sell, m_buy = 0, 0, 0, None, None

    if meter_b:
        sell_f = f32(meter_b, 36015, 36015)
        buy_f = f32(meter_b, 36017, 36015)
        if math.isfinite(sell_f) and 0 <= sell_f < 1e8:
            m_sell = round(sell_f, 1)
        if math.isfinite(buy_f) and 0 <= buy_f < 1e8:
            m_buy = round(buy_f, 1)

        m_tot_p = s32(meter_b, 36025, 36015)
        m_tot_q = s32(meter_b, 36033, 36015)
        m_tot_s = s32(meter_b, 36041, 36015)

        parsed_mp = []
        for ph, lbl, pr, qr, sr, vr, ir in [
            ("R", "Fáze R (L1)", 36019, 36027, 36035, 36052, 36055),
            ("S", "Fáze S (L2)", 36021, 36029, 36037, 36053, 36056),
            ("T", "Fáze T (L3)", 36023, 36031, 36039, 36054, 36057),
        ]:
            v = u16(meter_b, vr, 36015) / 10.0
            i = u16(meter_b, ir, 36015) / 10.0
            ap = s32(meter_b, pr, 36015)
            rp = s32(meter_b, qr, 36015)
            sp = s32(meter_b, sr, 36015)
            pf = min(1.0, round(abs(ap) / abs(sp), 2)) if abs(sp) > 10 else 1.0
            parsed_mp.append({
                "phase": ph,
                "phaseLabel": lbl,
                "voltage": v if v < 1000 else 0.0,
                "current": i if i < 1000 else 0.0,
                "activePower": ap,
                "reactivePower": rp,
                "apparentPower": sp,
                "powerFactor": pf,
            })
        if any(x["voltage"] > 50 or abs(x["activePower"]) > 5 for x in parsed_mp):
            meter_conn = True
            meter_phases = parsed_mp
    elif meter_legacy_b:
        pr = s16(meter_legacy_b, 36005, 36005)
        ps = s16(meter_legacy_b, 36006, 36005)
        pt = s16(meter_legacy_b, 36007, 36005)
        m_tot_p = pr + ps + pt
        meter_conn = True
        meter_phases = [
            {"phase": "R", "phaseLabel": "Fáze R (L1)", "voltage": inv_phases[0]["voltage"], "current": 0.0, "activePower": pr, "reactivePower": 0, "apparentPower": abs(pr), "powerFactor": 1.0},
            {"phase": "S", "phaseLabel": "Fáze S (L2)", "voltage": inv_phases[1]["voltage"], "current": 0.0, "activePower": ps, "reactivePower": 0, "apparentPower": abs(ps), "powerFactor": 1.0},
            {"phase": "T", "phaseLabel": "Fáze T (L3)", "voltage": inv_phases[2]["voltage"], "current": 0.0, "activePower": pt, "reactivePower": 0, "apparentPower": abs(pt), "powerFactor": 1.0},
        ]

    total_load = ongrid_load + backup_load
    if total_load == 0 and meter_conn:
        total_load = max(0, total_inv - m_tot_p)

    inv_volt_max_v, inv_chg_max_a, inv_dis_max_a = None, None, None
    soc_min_on, soc_min_off = None, None
    force_start_soc, force_stop_soc = None, None
    fast_chg_en, fast_stop_soc, fast_pwr_pct = None, None, None

    if bat_volt_max_b:
        rv = u16(bat_volt_max_b, 45352, 45352)
        if 400 <= rv <= 10000:
            inv_volt_max_v = round(rv / 10.0, 1)
    if bat_chg_max_b:
        rc = u16(bat_chg_max_b, 45353, 45353)
        if rc <= 5000:
            inv_chg_max_a = round(rc / 10.0, 1)
    if bat_dis_max_b:
        rd = u16(bat_dis_max_b, 45355, 45355)
        if rd <= 5000:
            inv_dis_max_a = round(rd / 10.0, 1)
    if bat_soc_min_on_b:
        ron = u16(bat_soc_min_on_b, 45356, 45356)
        if ron <= 100:
            soc_min_on = ron
    if bat_soc_min_off_b:
        roff = u16(bat_soc_min_off_b, 45358, 45358)
        if roff <= 100:
            soc_min_off = roff
    if force_soc_b:
        fst = u16(force_soc_b, 47531, 47531)
        fsp = u16(force_soc_b, 47532, 47531)
        if fst <= 1000:
            force_start_soc = round(fst / 10.0, 1)
        if fsp <= 1000:
            force_stop_soc = round(fsp / 10.0, 1)
    if fast_chg_b:
        fce = u16(fast_chg_b, 47545, 47545)
        fcs = u16(fast_chg_b, 47546, 47545)
        if fce <= 3:
            fast_chg_en = fce == 1
        if 1 <= fcs <= 100:
            fast_stop_soc = fcs
    if fast_pwr_b:
        fpp = u16(fast_pwr_b, 47603, 47603)
        if fpp <= 100:
            fast_pwr_pct = fpp

    ems_code, ems_pset, ems_src = 0x0001, 0, 47511
    fb_code = None
    exp_en, exp_w, exp_bank = False, None, 47509
    if ems47_b:
        fb_code = u16(ems47_b, 47505, 47505)
        exp_en = u16(ems47_b, 47509, 47505) == 1
        exp_w = s16(ems47_b, 47510, 47505)
        exp_bank = 47509
        m47 = u16(ems47_b, 47511, 47505)
        if 0 < m47 != 0xFFFF:
            ems_code = m47
            ems_pset = u16(ems47_b, 47512, 47505)
    if ems42_b:
        m42 = u16(ems42_b, 42000, 42000)
        if 0 < m42 != 0xFFFF and (not ems47_b or ems_code == 0):
            ems_code = m42
            ems_pset = u32(ems42_b, 42001, 42000)
            ems_src = 42000
        if not ems47_b or (not exp_en and u16(ems42_b, 42003, 42000) == 1):
            exp_en = u16(ems42_b, 42003, 42000) == 1
            exp_w = s32(ems42_b, 42004, 42000)
            exp_bank = 42003

    ems_name, ems_cs, ems_form = EMS_MODES.get(ems_code, (f"Mode 0x{ems_code:04X}", f"Režim {ems_code}", "Dle EMS"))
    unbal = (u16(asym_b, 45264, 45264) == 1) if asym_b else None

    with _KEEPALIVE_GUARD:
        ka_job = _KEEPALIVE_JOBS.get(target_key(ip, port))
        ka_info = dict(ka_job) if ka_job else None
    sched_info = get_schedule_status_snapshot(ip, port)

    raw_35011_lbl = (
        f"{raw_model_35011} (zástupný 10B kód → plný model v 35060)"
        if (raw_model_35011 and is_placeholder_model_name(raw_model_35011) and ext_model)
        else (raw_model_35011 or model)
    )
    raw_regs = [
        {"address": 35003, "hexAddress": "0x88BB", "category": "ID", "name": "Inverter SN", "dataType": "STR[8]", "rawHex": hex_words(id_b, 2, 8) if id_b else "", "decodedValue": sn},
        {"address": 35011, "hexAddress": "0x88C3", "category": "ID", "name": "Model Name (10 B)", "dataType": "STR[5]", "rawHex": hex_words(id_b, 10, 5) if id_b else "", "decodedValue": raw_35011_lbl},
    ]
    if ext_b and ext_model:
        raw_regs.append(
            {"address": 35060, "hexAddress": "0x88F4", "category": "ID", "name": "External Model Name (32 B)", "dataType": "STR[16]", "rawHex": hex_words(ext_b, 0, 8), "decodedValue": ext_model}
        )
    raw_regs.extend([
        {"address": 35103, "hexAddress": "0x891F", "category": "PV", "name": "PV1 V / I / P", "dataType": "U16, U32", "rawHex": hex_words(main_b, 0, 4), "decodedValue": f"{pv_strings[0]['voltage']:.1f} V · {pv_strings[0]['current']:.1f} A · {pv_strings[0]['power']} W"},
        {"address": 35121, "hexAddress": "0x8931", "category": "AC", "name": "AC R/S/T Voltage", "dataType": "U16 / 10", "rawHex": hex_words(main_b, 18, 1), "decodedValue": f"{inv_phases[0]['voltage']:.1f} / {inv_phases[1]['voltage']:.1f} / {inv_phases[2]['voltage']:.1f} V"},
        {"address": 35137, "hexAddress": "0x8941", "category": "AC", "name": "Total Inverter Power", "dataType": "S32", "rawHex": hex_words(main_b, 34, 2), "decodedValue": f"{total_inv} W"},
        {"address": 35169, "hexAddress": "0x8961", "category": "LOAD", "name": "Back-Up / On-Grid Load", "dataType": "2× S32", "rawHex": hex_words(main_b, 66, 4), "decodedValue": f"{backup_load} W / {ongrid_load} W"},
        {"address": 35174, "hexAddress": "0x8966", "category": "TEMP", "name": "Air / Module / Rad Temp", "dataType": "3× S16 / 10", "rawHex": hex_words(main_b, 71, 3), "decodedValue": f"{t_air} / {t_mod} / {t_rad} °C"},
        {"address": 35182, "hexAddress": "0x896E", "category": "BAT", "name": "Battery1 Power & Mode", "dataType": "S32, U16", "rawHex": hex_words(main_b, 79, 3), "decodedValue": f"{pbat} W · {bat_lbl}"},
    ])
    if meter_b and meter_conn:
        raw_regs.append({"address": 36019, "hexAddress": "0x8CB3", "category": "METER", "name": "Meter Active R / S / T", "dataType": "3× S32", "rawHex": hex_words(meter_b, 4, 6), "decodedValue": f"{meter_phases[0]['activePower']} / {meter_phases[1]['activePower']} / {meter_phases[2]['activePower']} W"})
        raw_regs.append({"address": 36025, "hexAddress": "0x8CB9", "category": "METER", "name": "Meter Total Active Power", "dataType": "S32", "rawHex": hex_words(meter_b, 10, 2), "decodedValue": f"{m_tot_p} W"})
    if bms_b and bat_soc is not None:
        raw_regs.append({"address": 37007, "hexAddress": "0x908F", "category": "BMS", "name": "BMS1 SOC / SOH", "dataType": "2× U16", "rawHex": hex_words(bms_b, 4, 2), "decodedValue": f"{bat_soc} % · SOH {bat_soh} %"})
    if bat_volt_max_b and inv_volt_max_v is not None:
        raw_regs.append({"address": 45352, "hexAddress": "0xB128", "category": "BAT", "name": "Battery1 Charge Voltage Max (Flash)", "dataType": "U16 / 10", "rawHex": hex_words(bat_volt_max_b, 0, 1), "decodedValue": f"{inv_volt_max_v:.1f} V"})
    if bat_chg_max_b and inv_chg_max_a is not None:
        raw_regs.append({"address": 45353, "hexAddress": "0xB129", "category": "BAT", "name": "Battery1 Charge Current Max (Flash)", "dataType": "U16 / 10", "rawHex": hex_words(bat_chg_max_b, 0, 1), "decodedValue": f"{inv_chg_max_a:.1f} A"})
    if bat_dis_max_b and inv_dis_max_a is not None:
        raw_regs.append({"address": 45355, "hexAddress": "0xB12B", "category": "BAT", "name": "Battery1 Discharge Current Max (Flash)", "dataType": "U16 / 10", "rawHex": hex_words(bat_dis_max_b, 0, 1), "decodedValue": f"{inv_dis_max_a:.1f} A"})
    if bat_soc_min_on_b and soc_min_on is not None:
        raw_regs.append({"address": 45356, "hexAddress": "0xB12C", "category": "BAT", "name": "Battery1 SOC Under Min On-Grid (Flash)", "dataType": "U16", "rawHex": hex_words(bat_soc_min_on_b, 0, 1), "decodedValue": f"{soc_min_on} % (DoD {100 - soc_min_on} %)"})
    if bat_soc_min_off_b and soc_min_off is not None:
        raw_regs.append({"address": 45358, "hexAddress": "0xB12E", "category": "BAT", "name": "Battery1 Offline SOC Under Min (Flash)", "dataType": "U16", "rawHex": hex_words(bat_soc_min_off_b, 0, 1), "decodedValue": f"{soc_min_off} % (DoD {100 - soc_min_off} %)"})
    if ems47_b:
        raw_regs.append({"address": 47509, "hexAddress": "0xB995", "category": "EMS", "name": "Export Power Limit Enable & Param", "dataType": "U16, S16", "rawHex": hex_words(ems47_b, 4, 2), "decodedValue": f"{'Zapnuto' if exp_en else 'Vypnuto'} · {exp_w or 0} W"})
        raw_regs.append({"address": 47511, "hexAddress": "0xB997", "category": "EMS", "name": "EMS Power Mode & Set", "dataType": "2× U16", "rawHex": hex_words(ems47_b, 6, 2), "decodedValue": f"0x{ems_code:04X} ({ems_name}) · {ems_pset} W"})
    if force_soc_b and (force_start_soc is not None or force_stop_soc is not None):
        raw_regs.append({"address": 47531, "hexAddress": "0xB9AB", "category": "BAT", "name": "Force Charge Start / Stop SOC (Flash)", "dataType": "2× U16 / 10", "rawHex": hex_words(force_soc_b, 0, 2), "decodedValue": f"Start {force_start_soc} % · Stop {force_stop_soc} %"})
    if fast_chg_b and (fast_chg_en is not None or fast_stop_soc is not None):
        raw_regs.append({"address": 47545, "hexAddress": "0xB9B9", "category": "BAT", "name": "Fast Charge Enable & Stop SOC", "dataType": "2× U16", "rawHex": hex_words(fast_chg_b, 0, 2), "decodedValue": f"{'Zapnuto' if fast_chg_en else 'Vypnuto'} · Stop {fast_stop_soc} %"})
    if fast_pwr_b and fast_pwr_pct is not None:
        raw_regs.append({"address": 47603, "hexAddress": "0xB9F3", "category": "BAT", "name": "Fast Charge Power Percent", "dataType": "U16", "rawHex": hex_words(fast_pwr_b, 0, 1), "decodedValue": f"{fast_pwr_pct} %"})
    if asym_b:
        raw_regs.append({"address": 45264, "hexAddress": "0xB0D0", "category": "EMS", "name": "Three Phase Unbalanced Output", "dataType": "U16", "rawHex": hex_words(asym_b, 0, 1), "decodedValue": "1 (Asymetrický výstup)" if unbal else "0 (Symetrický výstup)"})

    return {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "ip": ip, "port": port, "unitId": uid,
        "sn": sn, "model": model, "rawModel": raw_model_35011 or None, "externalModel": ext_model,
        "ratedPower": rated_power, "maxPvPower": max_pv_p, "safetyCountry": scountry,
        "workModeCode": wmode, "workModeHex": f"0x{wmode:02X}", "workModeLabel": WORK_MODES.get(wmode, f"0x{wmode:02X}"),
        "pvStrings": pv_strings, "ppvTotal": ppv_total, "eDay": e_day, "eTotal": e_total,
        "inverterPhases": inv_phases, "totalInverterPower": total_inv,
        "acActivePower": ac_act, "acReactivePower": ac_react, "acApparentPower": ac_app,
        "backupLoadPower": backup_load, "onGridLoadPower": ongrid_load, "totalLoadPower": total_load,
        "meterConnected": meter_conn, "meterPhases": meter_phases,
        "meterTotalActivePower": m_tot_p, "meterTotalReactivePower": m_tot_q, "meterTotalApparentPower": m_tot_s,
        "meterEnergySellKwh": m_sell, "meterEnergyBuyKwh": m_buy,
        "battery": {
            "modeCode": bmode, "modeLabel": bat_lbl, "direction": bat_dir,
            "voltage": vbat, "current": ibat, "power": pbat, "absPower": abs(pbat),
            "soc": bat_soc, "soh": bat_soh, "ratedCapacityKwh": bat_cap,
            "bmsMaxChargeCurrent": bms_max_c, "bmsMaxDischargeCurrent": bms_max_d,
            "inverterChargeVoltageMax": inv_volt_max_v,
            "inverterChargeCurrentMax": inv_chg_max_a, "inverterDischargeCurrentMax": inv_dis_max_a,
            "socUnderMinOnGridPct": soc_min_on, "socUnderMinOffGridPct": soc_min_off,
            "forceChargeStartSocPct": force_start_soc, "forceChargeStopSocPct": force_stop_soc,
            "fastChargeEnabled": fast_chg_en, "fastChargeStopSocPct": fast_stop_soc, "fastChargePowerPct": fast_pwr_pct,
            "maxChargePowerLimit": max_chg_p, "maxDischargePowerLimit": max_dis_p,
        },
        "temperatures": {"air": t_air, "module": t_mod, "radiator": t_rad, "bms": t_bms},
        "ems": {
            "modeCode": ems_code, "modeHex": f"0x{ems_code:04X}", "modeName": ems_name, "modeLabelCs": ems_cs,
            "modeFormula": ems_form, "powerSet": ems_pset, "sourceRegister": ems_src,
            "fallbackModeCode": fb_code, "fallbackModeLabel": decode_fallback_label(fb_code),
            "exportLimitEnabled": exp_en, "exportLimitWatts": exp_w, "exportLimitBank": exp_bank,
            "unbalancedOutputEnabled": unbal,
            "keepAlive": ka_info,
            "schedule": sched_info,
        },
        "rawRegisters": raw_regs,
        "packetStats": get_packet_stats_snapshot(ip, port),
    }


STANDALONE_DASHBOARD_HTML = r"""<!doctype html>
<html lang="cs">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<title>GoodWe Lokální Dashboard · Slave ID 247 (MODBUS V1.1.1)</title>
<script>
(function(){
  try{
    var s = localStorage.getItem('goodwe_theme');
    var d = s ? s === 'dark' : (window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches);
    if(d) document.documentElement.classList.add('dark');
  }catch(e){}
})();
</script>
<link rel="preconnect" href="https://fonts.googleapis.com"/>
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin/>
<link href="https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@400;600;700&family=Plus+Jakarta+Sans:wght@400;600;700&display=swap" rel="stylesheet"/>
<style>
  :root{
    color-scheme:light;
    --sans:"Plus Jakarta Sans",system-ui,sans-serif;
    --mono:"JetBrains Mono",monospace;
    --bg:#f8fafc;
    --header-bg:rgba(255,255,255,.95);
    --surface:#ffffff;
    --surface-sub:#f8fafc;
    --border:#e2e8f0;
    --border-sub:#f1f5f9;
    --border-hover:#94a3b8;
    --text:#0f172a;
    --text-sub:#334155;
    --text-lbl:#475569;
    --muted:#64748b;
    --muted-faint:#94a3b8;
    --btn-bg:#0f172a;
    --btn-fg:#ffffff;
    --btn-hover:#1e293b;
    --btn-sec-bg:#f1f5f9;
    --btn-sec-hover:#e2e8f0;
    --seg-bg:#f1f5f9;
    --seg-on:#ffffff;
    --inp-bg:#ffffff;
    --inp-border:#cbd5e1;
    --inp-dis-bg:#f1f5f9;
    --bar-bg:#e2e8f0;
    --temp-norm:#334155;
    --svg-track:#e2e8f0;
    --sel-border:#0f172a;
    --sel-ring:rgba(15,23,42,.14);
    --ok:#047857;
    --cyan:#0e7490;
    --warn:#b45309;
    --bad:#b91c1c;
    --blue:#1d4ed8;
    --ok-bg:#ecfdf5;--ok-border:#a7f3d0;--ok-fg:#065f46;
    --err-bg:#fef2f2;--err-border:#fecaca;--err-fg:#b91c1c;
    --warn-bg:#fffbeb;--warn-border:#fcd34d;--warn-fg:#78350f;
  }
  html.dark{
    color-scheme:dark;
    --bg:#020617;
    --header-bg:rgba(15,23,42,.95);
    --surface:#0f172a;
    --surface-sub:#162033;
    --border:#1e293b;
    --border-sub:#1e293b;
    --border-hover:#475569;
    --text:#f1f5f9;
    --text-sub:#cbd5e1;
    --text-lbl:#cbd5e1;
    --muted:#94a3b8;
    --muted-faint:#64748b;
    --btn-bg:#10b981;
    --btn-fg:#020617;
    --btn-hover:#34d399;
    --btn-sec-bg:#1e293b;
    --btn-sec-hover:#334155;
    --seg-bg:#1e293b;
    --seg-on:#334155;
    --inp-bg:#020617;
    --inp-border:#334155;
    --inp-dis-bg:#0f172a;
    --bar-bg:#1e293b;
    --temp-norm:#64748b;
    --svg-track:#334155;
    --sel-border:#34d399;
    --sel-ring:rgba(52,211,153,.22);
    --ok:#34d399;
    --cyan:#22d3ee;
    --warn:#fbbf24;
    --bad:#f87171;
    --blue:#60a5fa;
    --ok-bg:rgba(6,78,59,.45);--ok-border:#065f46;--ok-fg:#a7f3d0;
    --err-bg:rgba(127,29,29,.45);--err-border:#991b1b;--err-fg:#fecaca;
    --warn-bg:rgba(120,53,15,.45);--warn-border:#92400e;--warn-fg:#fde68a;
  }
  *{box-sizing:border-box}
  body{margin:0;background:var(--bg);color:var(--text);font-family:var(--sans);-webkit-font-smoothing:antialiased;transition:background .15s,color .15s}
  .mono{font-family:var(--mono);font-variant-numeric:tabular-nums}
  header{position:sticky;top:0;z-index:20;background:var(--header-bg);backdrop-filter:blur(8px);border-bottom:1px solid var(--border)}
  .hdr-in{max-width:1440px;margin:0 auto;padding:12px 24px;display:flex;align-items:center;justify-content:space-between;gap:16px;flex-wrap:wrap}
  .wrap{max-width:1440px;margin:0 auto;padding:24px;display:flex;flex-direction:column;gap:20px}
  .card{background:var(--surface);border:1px solid var(--border);border-radius:12px}
  .subcard{background:var(--surface);border:1px solid var(--border);border-radius:12px}
  .pad{padding:20px 24px}
  .btn{background:var(--btn-bg);color:var(--btn-fg);border:1px solid var(--btn-bg);border-radius:8px;padding:8px 14px;font-size:12px;font-weight:600;cursor:pointer;font-family:var(--sans);transition:background .15s,border-color .15s}
  .btn:hover{background:var(--btn-hover);border-color:var(--btn-hover)}
  .btn:disabled{opacity:.5;cursor:not-allowed}
  .btn-sec{background:var(--btn-sec-bg);color:var(--text);border:1px solid var(--border)}
  .btn-sec:hover{background:var(--btn-sec-hover);border-color:var(--border-hover)}
  .btn-inv{background:var(--surface-sub);color:var(--text-sub);border:1px solid var(--border);border-radius:8px;padding:7px 12px;font-size:12px;cursor:pointer;font-family:var(--sans)}
  .btn-inv:hover{background:var(--btn-sec-hover)}
  .btn-inv.active{background:var(--btn-bg);color:var(--btn-fg);border-color:var(--btn-bg)}
  .chip{background:var(--surface-sub);color:var(--text-sub);border:1px solid var(--border);border-radius:6px;padding:4px 8px;font-size:11px;cursor:pointer;font-family:var(--mono)}
  .chip:hover{background:var(--btn-sec-hover)}
  .chip.on{background:var(--btn-bg);color:var(--btn-fg);border-color:var(--btn-bg)}
  input[type="text"],input[type="number"],input[type="time"],select{padding:8px 10px;border:1px solid var(--inp-border);border-radius:8px;font-size:12px;background:var(--inp-bg);color:var(--text)}
  input[type="text"],input[type="number"],input[type="time"]{font-family:var(--mono);font-variant-numeric:tabular-nums}
  select{font-family:var(--sans);font-weight:500}
  input:disabled,select:disabled{background:var(--inp-dis-bg);color:var(--muted-faint)}
  .row-bar{display:flex;flex-wrap:wrap;align-items:center;justify-content:space-between;gap:12px}
  .seg{display:inline-flex;background:var(--seg-bg);padding:3px;border-radius:8px;gap:2px}
  .seg button{border:0;background:transparent;padding:5px 10px;border-radius:6px;font-size:12px;font-weight:600;color:var(--text-lbl);cursor:pointer;font-family:var(--sans)}
  .seg button.on{background:var(--seg-on);color:var(--text);box-shadow:0 1px 2px rgba(0,0,0,.08)}
  .err{background:var(--err-bg);border:1px solid var(--err-border);color:var(--err-fg);padding:11px 14px;border-radius:8px;font-size:12px}
  .okbox{background:var(--ok-bg);border:1px solid var(--ok-border);color:var(--ok-fg);padding:11px 14px;border-radius:8px;font-size:12px}
  .warnbox{background:var(--warn-bg);border:1px solid var(--warn-border);color:var(--warn-fg);padding:12px 16px;border-radius:8px;font-size:12px}
  /* 1..4 měniče v jednom řádku, až od 5. měniče další řádek (po 4) */
  .fleet-grid{display:grid;gap:14px}
  .fleet-grid.cols-1{grid-template-columns:1fr}
  .fleet-grid.cols-2{grid-template-columns:repeat(2,minmax(0,1fr))}
  .fleet-grid.cols-3{grid-template-columns:repeat(3,minmax(0,1fr))}
  .fleet-grid.cols-4{grid-template-columns:repeat(4,minmax(0,1fr))}
  .inv-card{background:var(--surface);border:1px solid var(--border);border-radius:12px;padding:15px 16px;cursor:pointer;text-align:left;transition:border-color .15s,box-shadow .15s;display:flex;flex-direction:column;gap:12px;font-family:var(--sans);color:var(--text);width:100%;min-width:0}
  .inv-card:hover{border-color:var(--border-hover)}
  .inv-card.selected{border-color:var(--sel-border);box-shadow:0 0 0 2px var(--sel-ring)}
  .inv-icon{width:40px;height:40px;border-radius:10px;display:flex;align-items:center;justify-content:center;background:var(--surface-sub);border:1px solid var(--border);color:var(--text-sub);flex-shrink:0}
  .inv-card.selected .inv-icon{background:var(--btn-bg);border-color:var(--btn-bg);color:var(--btn-fg)}
  .inv-metrics{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:8px;padding-top:10px;border-top:1px solid var(--border-sub)}
  /* Záhlaví záložek dole */
  .tab-bar{display:flex;align-items:center;gap:6px;padding:0 20px;border-bottom:1px solid var(--border);background:var(--surface-sub);overflow-x:auto;border-radius:12px 12px 0 0}
  .tab-btn{border:0;border-bottom:2px solid transparent;background:transparent;padding:14px 14px;font-size:12px;font-weight:600;color:var(--text-lbl);cursor:pointer;font-family:var(--sans);white-space:nowrap;transition:color .15s,border-color .15s}
  .tab-btn:hover{color:var(--text);border-bottom-color:var(--border-hover)}
  .tab-btn.active{color:var(--text);border-bottom-color:var(--sel-border);background:var(--surface)}
  .topology{position:relative;display:grid;grid-template-columns:1fr 1fr 1fr;gap:24px;align-items:stretch}
  .node{background:var(--surface-sub);border:1px solid var(--border);border-radius:12px;padding:16px;z-index:2;display:flex;flex-direction:column;gap:10px}
  .core{background:#0f172a;color:#fff;border-radius:12px;padding:20px;max-width:280px;width:100%;margin:auto;z-index:2;border:1px solid #334155}
  .big{font-size:24px;font-weight:700;font-family:var(--mono);font-variant-numeric:tabular-nums}
  .muted{font-size:12px;color:var(--muted)}
  .ems-grid{display:grid;grid-template-columns:5fr 4fr 3fr;gap:18px;align-items:start}
  .grid4{display:grid;grid-template-columns:repeat(4,1fr);border:1px solid var(--border);border-radius:12px}
  .grid4 > div{padding:18px 20px;border-right:1px solid var(--border)}
  .grid4 > div:last-child{border-right:0}
  .grid2{display:grid;grid-template-columns:1fr 1fr;gap:20px}
  .grid-pv{display:grid;grid-template-columns:7fr 5fr;gap:20px}
  table{width:100%;border-collapse:collapse;font-size:12px}
  th{text-align:left;padding:9px 8px;border-bottom:1px solid var(--border);color:var(--muted);font-weight:600}
  td{padding:10px 8px;border-bottom:1px solid var(--border-sub);font-family:var(--mono);font-variant-numeric:tabular-nums}
  tfoot td{border-top:2px solid var(--border);background:var(--surface-sub);font-weight:600}
  .r{text-align:right}
  .ok{color:var(--ok);font-weight:600}
  .cyan{color:var(--cyan);font-weight:600}
  .warn{color:var(--warn);font-weight:600}
  .bad{color:var(--bad);font-weight:600}
  .bar-bg{width:100%;height:6px;background:var(--bar-bg);border-radius:99px;overflow:hidden}
  .bar-fg{height:100%;transition:width .25s}
  .trunc{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
  .sn-copy-btn{display:inline-flex;align-items:center;gap:6px;background:transparent;border:1px solid transparent;border-radius:6px;padding:2px 7px;margin:-2px -5px;font-family:var(--mono);font-size:13px;color:var(--muted);cursor:pointer;transition:background .15s,color .15s,border-color .15s}
  .sn-copy-btn:hover{background:var(--surface-sub);border-color:var(--border);color:var(--text)}
  .sn-copy-hint{font-family:var(--sans);font-size:11px;font-weight:500;color:var(--text-sub);opacity:0;transition:opacity .15s}
  .sn-copy-btn:hover .sn-copy-hint,.sn-copy-btn:focus-visible .sn-copy-hint{opacity:.65}
  .sn-copy-ok{font-family:var(--sans);font-size:11px;font-weight:600;color:var(--ok);opacity:.95}
  .pkt-grid{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:10px}
  .pkt-kpi{background:var(--surface);border:1px solid var(--border);border-radius:8px;padding:11px 13px}
  @keyframes flowF{from{stroke-dashoffset:24}to{stroke-dashoffset:0}}
  @keyframes flowR{from{stroke-dashoffset:0}to{stroke-dashoffset:24}}
  .ff{stroke-dasharray:6 6;animation:flowF .85s linear infinite}
  .fr{stroke-dasharray:6 6;animation:flowR .85s linear infinite}
  @media(max-width:1024px){.fleet-grid.cols-3,.fleet-grid.cols-4{grid-template-columns:repeat(2,minmax(0,1fr))}.topology{grid-template-columns:1fr}.svg-lines{display:none}.ems-grid{grid-template-columns:1fr}.grid4{grid-template-columns:1fr 1fr}.grid4>div{border-bottom:1px solid var(--border)}.grid2,.grid-pv{grid-template-columns:1fr}.pkt-grid{grid-template-columns:repeat(2,minmax(0,1fr))}}
  @media(max-width:640px){.fleet-grid.cols-2,.fleet-grid.cols-3,.fleet-grid.cols-4{grid-template-columns:1fr}.pkt-grid{grid-template-columns:1fr}}
</style>
</head>
<body>
<header>
  <div class="hdr-in">
    <div style="font-weight:700;font-size:16px">GoodWe Lokální Dashboard &amp; Přehled Měničů</div>
    <div style="display:flex;align-items:center;gap:12px;flex-wrap:wrap">
      <div class="muted mono" id="netBadge">Pevné Slave ID 247 · Port 502 · MODBUS V1.1.1</div>
      <button type="button" class="btn btn-sec" id="themeBtn" onclick="toggleTheme()" style="display:inline-flex;align-items:center;gap:6px;padding:7px 12px" title="Přepnout světlý a tmavý vzhled"></button>
    </div>
  </div>
</header>

<div class="wrap">
  <!-- 1. Vyhledání v síti nebo přidání IP (výhradně Slave ID 247) -->
  <div class="card pad" style="display:flex;flex-direction:column;gap:14px">
    <div class="row-bar">
      <div style="display:flex;flex-wrap:wrap;align-items:center;gap:8px">
        <label class="muted" style="font-weight:600;color:var(--text-sub)">Podsíť LAN:</label>
        <input id="subnetInp" type="text" value="192.168.1.0/24" style="width:142px"/>
        <button class="btn" id="scanBtn" onclick="scanSubnet()">Proskenovat síť (ID 247)</button>
        <span class="muted mono" style="margin-left:4px">Slave ID: <strong style="color:var(--text)">247</strong></span>
      </div>

      <div style="display:flex;flex-wrap:wrap;align-items:center;gap:8px">
        <span class="muted">Obnovování:</span>
        <div class="seg" id="pollSeg">
          <button onclick="setPoll(0)" id="pBtn0">Ručně</button>
          <button onclick="setPoll(1)" id="pBtn1">1 s</button>
          <button onclick="setPoll(2)" id="pBtn2" class="on">2 s</button>
          <button onclick="setPoll(5)" id="pBtn5">5 s</button>
        </div>
      </div>
    </div>

    <div style="padding-top:12px;border-top:1px solid var(--border-sub);display:flex;flex-wrap:wrap;align-items:center;gap:10px">
      <span style="font-size:12px;font-weight:600;color:var(--text-lbl)">Nebo přidat IP ručně:</span>
      <input id="ipInp" type="text" placeholder="např. 192.168.1.50" style="width:155px"/>
      <input id="portInp" type="number" value="502" style="width:78px" title="TCP Port"/>
      <span class="mono muted" style="background:var(--surface-sub);padding:6px 10px;border-radius:8px;border:1px solid var(--border)">ID 247</span>
      <button class="btn btn-sec" id="probeBtn" onclick="probeManual()">Přidat měnič</button>
      <span class="muted" id="scanMsg"></span>
    </div>
    <div id="errBox" class="err" style="display:none"></div>
  </div>

  <!-- Prázdný stav před naskenováním -->
  <div id="emptyState" class="card pad" style="text-align:center;padding:48px 24px">
    <div style="font-size:17px;font-weight:600;margin-bottom:6px">Proskenujte lokální síť pro zobrazení dostupných měničů GoodWe (Slave ID 247)</div>
    <div class="muted" style="max-width:660px;margin:0 auto;line-height:1.6">
      Ihned po naskenování se v jednom řádku zobrazí nalezené střídače včetně jejich živého
      <strong style="color:var(--text)">SoC baterie, výkonu baterie, výkonu na AC straně a PV výkonu</strong>.
      Po rozkliknutí měniče uvidíte jeho detail a záložky hodnot i nastavení.
    </div>
  </div>

  <!-- 2. HORNÍ PŘEHLED VŠECH MĚNIČŮ V JEDNOM ŘÁDKU (při 5+ měničích další řádek) -->
  <div id="fleetSection" style="display:none;flex-direction:column;gap:10px">
    <div class="row-bar" style="padding:0 2px">
      <div>
        <strong style="font-size:14px" id="fleetTitle">Dostupné měniče v síti</strong>
        <span class="muted" style="margin-left:6px">— kliknutím na měnič otevřete nebo skryjete jeho detail</span>
      </div>
      <div id="fleetTotals" class="mono muted" style="font-size:12px"></div>
    </div>
    <div id="fleetGrid" class="fleet-grid cols-1"></div>
  </div>

  <!-- Výzva, pokud jsou měniče naskenované, ale žádný zatím není rozkliknutý -->
  <div id="clickHintBox" class="card pad" style="display:none;text-align:center;color:var(--text-lbl);font-size:13px">
    Klikněte na libovolný měnič v řádku výše pro zobrazení jeho detailu toku energie a záložek s aktuálním EMS stavem, Smart Meterem a nastavením limitů.
  </div>

  <!-- 3A. DETAIL ROZKLIKNUTÉHO MĚNIČE: Hlavička + Schéma toku energie (zůstává nahoře) -->
  <div id="flowRoot" style="display:none"></div>

  <!-- 3B. SPODNÍ ZÁLOŽKY S PŘEKLIKÁVÁNÍM HODNOT A NASTAVENÍ -->
  <div id="detailTabsCard" class="card" style="display:none">
    <div class="tab-bar" id="detailTabBar">
      <button type="button" class="tab-btn active" id="tabBtn_overview" onclick="switchDetailTab('overview')">Aktuální EMS, Teploty &amp; Bilance</button>
      <button type="button" class="tab-btn" id="tabBtn_meter_ac" onclick="switchDetailTab('meter_ac')">Smart Meter &amp; AC fáze (R/S/T)</button>
      <button type="button" class="tab-btn" id="tabBtn_pv_bms" onclick="switchDetailTab('pv_bms')">FVE Stringy &amp; Baterie BMS</button>
      <button type="button" class="tab-btn" id="tabBtn_settings" onclick="switchDetailTab('settings')">Nastavení EMS &amp; Limitů</button>
      <button type="button" class="tab-btn" id="tabBtn_registers" onclick="switchDetailTab('registers')">Surové registry (HEX)</button>
    </div>

    <div class="pad">
      <!-- ZÁLOŽKA 1 (VÝCHOZÍ): Aktuální EMS, Asymetrie, Teploty, Energetická bilance + Graf -->
      <div id="tabPane_overview"></div>

      <!-- ZÁLOŽKA 2: Smart Meter & AC výstup po fázích R/S/T -->
      <div id="tabPane_meter_ac" style="display:none"></div>

      <!-- ZÁLOŽKA 3: FVE Stringy & Baterie BMS -->
      <div id="tabPane_pv_bms" style="display:none"></div>

      <!-- ZÁLOŽKA 4: Nastavení EMS režimu, Limitů proudu baterie (45353/45355) a Power Limitu -->
      <div id="tabPane_settings" style="display:none;flex-direction:column;gap:20px">
        <!-- 4.1 Nastavení EMS Mode & Power Set (RAM · FC 0x10) -->
        <div class="subcard">
          <div class="pad row-bar" style="border-bottom:1px solid var(--border)">
            <div>
              <div style="font-weight:700;font-size:14px">1. Řízení EMS režimu a výkonu (RAM · Modbus FC 0x10)</div>
              <div class="muted" style="margin-top:2px">Registry <span class="mono">47511 / 47512</span> (U16) nebo <span class="mono">42000 / 42001</span> (U32) · <span class="ok mono">Flash Save = N</span> (bezpečné pro cyklický zápis)</div>
            </div>
            <div style="display:flex;flex-wrap:wrap;align-items:center;gap:8px">
              <div id="emsCurrentBadge" class="mono" style="font-size:12px;background:var(--surface-sub);border:1px solid var(--border);padding:6px 12px;border-radius:8px">
                Aktuálně v měniči: –
              </div>
              <button type="button" class="btn btn-sec" id="emsAutoBtn" onclick="quickReturnAuto()">Vrátit na Auto (Self-use)</button>
            </div>
          </div>

          <div class="pad" style="display:flex;flex-direction:column;gap:16px">
            <div style="display:flex;flex-wrap:wrap;align-items:center;gap:6px">
              <span style="font-size:12px;font-weight:600;color:var(--text-lbl);margin-right:4px">Rychlá volba:</span>
              <button type="button" class="btn-inv" onclick="pickPreset(1, 0)">Auto (Self-use)</button>
              <button type="button" class="btn-inv" onclick="pickPreset(11, 3000)">Nabíjet baterii (Charge-BAT)</button>
              <button type="button" class="btn-inv" onclick="pickPreset(12, 2500)">Vybíjet baterii (Discharge-BAT)</button>
              <button type="button" class="btn-inv" onclick="pickPreset(8, 0)">Pozastavit baterii (Standby 0 W)</button>
              <button type="button" class="btn-inv" onclick="pickPreset(2, 0)">Nabíjet jen z FVE (Charge-PV 0 W)</button>
              <button type="button" class="btn-inv" onclick="pickPreset(6, 0)">Rezerva pro zálohu (Conserve)</button>
            </div>

            <div class="ems-grid">
              <div style="display:flex;flex-direction:column;gap:6px">
                <label for="emsModeSel" style="font-size:12px;font-weight:600;color:var(--text-sub)">Požadovaný EMS Mode (Tabulka 1-4)</label>
                <select id="emsModeSel" onchange="onModeChange()" style="width:100%"></select>
                <div id="emsModeDesc" class="muted" style="line-height:1.5"></div>
              </div>

              <div style="display:flex;flex-direction:column;gap:6px">
                <div class="row-bar">
                  <label for="emsPowerInp" id="emsPowerLbl" style="font-size:12px;font-weight:600;color:var(--text-sub)">Výkon EMS Power Set (W)</label>
                  <span id="emsPowerMaxHint" class="muted mono"></span>
                </div>
                <div style="position:relative;display:flex;align-items:center">
                  <input id="emsPowerInp" type="number" min="0" max="200000" step="100" value="0" style="width:100%;padding-right:32px"/>
                  <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">W</span>
                </div>
                <div id="emsPowerChips" style="display:flex;flex-wrap:wrap;gap:5px;margin-top:2px"></div>
              </div>

              <div style="display:flex;flex-direction:column;gap:10px">
                <div style="display:flex;flex-direction:column;gap:6px">
                  <label for="emsBankSel" style="font-size:12px;font-weight:600;color:var(--text-sub)">Cílové registry EMS</label>
                  <select id="emsBankSel" class="mono" style="width:100%;font-size:12px">
                    <option value="auto">Automaticky (47511 → 42000)</option>
                    <option value="47511">47511 + 47512 (U16 · ET/EH/Plus+/G2)</option>
                    <option value="42000">42000 + 42001 (U32 · ET15–100/ESA)</option>
                  </select>
                </div>
                <button type="button" class="btn" id="emsWriteBtn" onclick="requestWriteEms()" style="width:100%;padding:10px 14px">
                  Zapsat EMS režim a výkon
                </button>
              </div>
            </div>

            <div class="row-bar" style="padding-top:12px;border-top:1px solid var(--border-sub)">
              <label style="display:flex;align-items:center;gap:8px;font-size:12px;color:var(--text-sub);cursor:pointer">
                <input type="checkbox" id="emsKeepChk" checked/>
                <span><strong>Udržovat ruční EMS příkaz aktivní (každých 8 s pro 47511/42000)</strong> <span class="muted">— ruční zápis automaticky pozastaví časová okna.</span></span>
              </label>
              <div id="emsKaBadge" style="display:none"></div>
            </div>

            <div id="emsConfirmBox" class="warnbox" style="display:none">
              <div class="row-bar">
                <span id="emsConfirmText"></span>
                <div style="display:flex;gap:8px">
                  <button type="button" class="btn btn-sec" onclick="cancelConfirmEms()">Zrušit</button>
                  <button type="button" class="btn" style="background:#b45309;border-color:#b45309;color:#fff" onclick="executeWriteEms()">Potvrdit a zapsat</button>
                </div>
              </div>
            </div>

            <div id="emsFeedback" style="display:none"></div>
          </div>

          <!-- PODOKNO 1B: Časová okna automatického EMS řízení (Plánovač 24 h) -->
          <div class="pad" style="border-top:1px solid var(--border);background:var(--surface-sub);border-radius:0 0 12px 12px;display:flex;flex-direction:column;gap:14px">
            <div class="row-bar">
              <div>
                <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap">
                  <strong style="font-size:13px">Podokno časových oken EMS řízení (automatický rozvrh 24 h)</strong>
                  <span id="schedStatusBadge" class="mono muted" style="font-size:11px;padding:2px 8px;border-radius:6px;background:var(--surface);border:1px solid var(--border)">Plánovač vypnut</span>
                </div>
                <div class="muted" style="margin-top:2px">Lokální backend hlídá čas (včetně oken přes půlnoc např. <span class="mono">22:00–06:00</span>) a každých 8 s udržuje EMS režim v RAM bez opotřebení Flash.</div>
              </div>
              <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap">
                <span class="mono muted" id="schedClockBadge" style="font-size:12px">Čas serveru: –</span>
                <div class="seg">
                  <button type="button" id="schedEnOn" onclick="setSchedEnabledUi(true)">Plánovač zapnut</button>
                  <button type="button" id="schedEnOff" class="on" onclick="setSchedEnabledUi(false)">Vypnuto</button>
                </div>
              </div>
            </div>

            <!-- 24h vizuální časová osa -->
            <div style="background:var(--surface);border:1px solid var(--border);border-radius:8px;padding:10px 12px">
              <div class="row-bar" style="font-size:11px;margin-bottom:6px">
                <strong style="color:var(--text-sub)">Denní osa časových oken (00:00 – 24:00)</strong>
                <span class="muted">Tyrkysová: Nabíjení · Oranžová: Vybíjení · Šedá: Standby · Zelená: Self-use</span>
              </div>
              <div id="schedTimelineBar" style="position:relative;height:24px;border-radius:6px;background:var(--bar-bg);border:1px solid var(--border);overflow:hidden"></div>
              <div class="row-bar mono muted" style="font-size:10px;margin-top:4px">
                <span>00:00</span><span>06:00</span><span>12:00</span><span>18:00</span><span>24:00</span>
              </div>
            </div>

            <div class="row-bar">
              <div style="display:flex;flex-wrap:wrap;align-items:center;gap:6px">
                <span class="muted" style="font-weight:600">Šablony oken:</span>
                <button type="button" class="chip" style="font-family:var(--sans)" onclick="addSchedTemplate('nt')">+ Noční nabíjení NT (01:00–05:00)</button>
                <button type="button" class="chip" style="font-family:var(--sans)" onclick="addSchedTemplate('peak')">+ Večerní špička (17:00–20:00)</button>
                <button type="button" class="chip" style="font-family:var(--sans)" onclick="addSchedTemplate('standby')">+ Zákaz vybíjení přes noc (22:00–06:00)</button>
              </div>
              <button type="button" class="btn" onclick="addSchedSlot()">+ Přidat časové okno</button>
            </div>

            <div id="schedSlotsList" style="display:flex;flex-direction:column;gap:8px"></div>

            <div class="row-bar" style="padding-top:10px;border-top:1px solid var(--border)">
              <div style="display:flex;flex-wrap:wrap;align-items:flex-end;gap:10px">
                <div style="display:flex;flex-direction:column;gap:4px">
                  <label for="schedFbModeSel" style="font-size:12px;font-weight:600;color:var(--text-sub)">Výchozí EMS režim mimo časová okna</label>
                  <select id="schedFbModeSel" onchange="onSchedFbModeChange()"></select>
                </div>
                <div id="schedFbPowerWrap" style="display:none;flex-direction:column;gap:4px">
                  <label for="schedFbPowerInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Výchozí výkon (W)</label>
                  <input id="schedFbPowerInp" type="number" min="0" max="200000" step="100" value="0" oninput="markSchedDirty()" style="width:125px"/>
                </div>
              </div>
              <button type="button" class="btn" id="schedSaveBtn" onclick="saveScheduleToServer()">Uložit časová okna EMS</button>
            </div>

            <div id="schedFeedback" style="display:none"></div>
          </div>
        </div>

        <!-- 4.2 Nastavení baterie — SoC limity, hloubka vybití (DoD) a rychlé nabíjení -->
        <div class="subcard">
          <div class="pad row-bar" style="border-bottom:1px solid var(--border)">
            <div>
              <div style="font-weight:700;font-size:14px">2. Nastavení baterie — SoC limity, hloubka vybití (DoD) a rychlé nabíjení</div>
              <div class="muted" style="margin-top:2px">Spodní ochranné meze <span class="mono">45356 / 45358</span> (Min. SoC = 100 − DoD), nouzové dobíjení <span class="mono">47531 / 47532</span> a horní Stop SoC <span class="mono">47545 / 47546 / 47603</span></div>
            </div>
            <div id="socCurrentBadge" class="mono" style="font-size:12px;background:var(--surface-sub);border:1px solid var(--border);padding:6px 12px;border-radius:8px">
              Aktuální SoC: –
            </div>
          </div>

          <div class="pad" style="border-bottom:1px solid var(--border);background:var(--surface-sub)">
            <div class="row-bar" style="font-size:11px;margin-bottom:6px">
              <strong style="color:var(--text-sub)">Pracovní pásmo baterie (0 – 100 % SoC)</strong>
              <span class="muted" id="socZoneLegend">Červená: Nouzové dobíjení · Oranžová: Rezerva · Zelená: Využitelné cyklování</span>
            </div>
            <div id="socZoneBar" style="position:relative;height:18px;border-radius:6px;background:var(--bar-bg);border:1px solid var(--border);overflow:hidden"></div>
          </div>

          <div class="grid2" style="gap:0">
            <!-- 2A: Ochranné spodní SoC limity (Flash Save = Y · 1x při změně) -->
            <div class="pad" style="border-right:1px solid var(--border);display:flex;flex-direction:column;justify-content:space-between;gap:14px">
              <div style="display:flex;flex-direction:column;gap:12px">
                <div class="row-bar">
                  <div>
                    <div style="font-weight:700;font-size:12px;text-transform:uppercase">A) Spodní ochranné SoC limity &amp; DoD (Flash · 1× při změně)</div>
                    <div class="muted">Registry <span class="mono">45356, 45358, 47531, 47532</span></div>
                  </div>
                  <button type="button" class="btn btn-sec" onclick="resetSocLimitInputs()">Načíst ze střídače</button>
                </div>

                <div class="grid2" style="gap:12px">
                  <div style="display:flex;flex-direction:column;gap:5px">
                    <div class="row-bar"><label for="socMinOnInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Min. SoC On-Grid (45356)</label><span class="mono ok" id="dodOnHint" style="font-size:11px">= DoD 85 %</span></div>
                    <div style="position:relative;display:flex;align-items:center">
                      <input id="socMinOnInp" type="number" min="0" max="100" step="1" value="15" oninput="updateSocLimBtnState()" style="width:100%;padding-right:28px"/>
                      <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">%</span>
                    </div>
                    <div style="display:flex;flex-wrap:wrap;gap:4px">
                      <button type="button" class="chip" onclick="pickSocOnGrid(10)">10 %</button>
                      <button type="button" class="chip" onclick="pickSocOnGrid(15)">15 %</button>
                      <button type="button" class="chip" onclick="pickSocOnGrid(20)">20 %</button>
                      <button type="button" class="chip" onclick="pickSocOnGrid(30)">30 %</button>
                      <button type="button" class="chip" onclick="pickSocOnGrid(50)">50 %</button>
                    </div>
                  </div>

                  <div style="display:flex;flex-direction:column;gap:5px">
                    <div class="row-bar"><label for="socMinOffInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Min. SoC Off-Grid (45358)</label><span class="mono warn" id="dodOffHint" style="font-size:11px">= DoD 90 %</span></div>
                    <div style="position:relative;display:flex;align-items:center">
                      <input id="socMinOffInp" type="number" min="0" max="100" step="1" value="10" oninput="updateSocLimBtnState()" style="width:100%;padding-right:28px"/>
                      <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">%</span>
                    </div>
                    <div style="display:flex;flex-wrap:wrap;gap:4px">
                      <button type="button" class="chip" onclick="pickSocOffGrid(5)">5 %</button>
                      <button type="button" class="chip" onclick="pickSocOffGrid(10)">10 %</button>
                      <button type="button" class="chip" onclick="pickSocOffGrid(15)">15 %</button>
                      <button type="button" class="chip" onclick="pickSocOffGrid(20)">20 %</button>
                      <button type="button" class="chip" onclick="pickSocOffGrid(30)">30 %</button>
                    </div>
                  </div>
                </div>

                <div class="grid2" style="gap:12px">
                  <div style="display:flex;flex-direction:column;gap:5px">
                    <div class="row-bar"><label for="forceStartInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Nouzové dobíjení Start (47531)</label><span class="mono muted" style="font-size:11px">U16/10</span></div>
                    <div style="position:relative;display:flex;align-items:center">
                      <input id="forceStartInp" type="number" min="0" max="100" step="0.5" value="5.0" oninput="updateSocLimBtnState()" style="width:100%;padding-right:28px"/>
                      <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">%</span>
                    </div>
                  </div>
                  <div style="display:flex;flex-direction:column;gap:5px">
                    <div class="row-bar"><label for="forceStopInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Nouzové dobíjení Stop (47532)</label><span class="mono muted" style="font-size:11px">U16/10</span></div>
                    <div style="position:relative;display:flex;align-items:center">
                      <input id="forceStopInp" type="number" min="0" max="100" step="0.5" value="10.0" oninput="updateSocLimBtnState()" style="width:100%;padding-right:28px"/>
                      <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">%</span>
                    </div>
                  </div>
                </div>
              </div>

              <div style="display:flex;flex-direction:column;gap:8px">
                <button type="button" class="btn" id="socLimWriteBtn" onclick="writeSocLimitsOnce()" style="width:100%;padding:10px 14px">
                  Uložit změněné SoC limity baterie (1× zápis)
                </button>
                <div id="socLimFeedback" style="display:none"></div>
              </div>
            </div>

            <!-- 2B: Rychlé nabíjení ze sítě & horní Stop SoC (RAM 47545, 47546, 47603 · Flash Save = N) -->
            <div class="pad" style="display:flex;flex-direction:column;justify-content:space-between;gap:14px">
              <div style="display:flex;flex-direction:column;gap:12px">
                <div class="row-bar">
                  <div>
                    <div style="font-weight:700;font-size:12px;text-transform:uppercase">B) Rychlé nabíjení &amp; Horní Stop SoC (RAM)</div>
                    <div class="muted">Registry <span class="mono">47545, 47546, 47603</span> · <span class="ok mono">Flash Save = N</span></div>
                  </div>
                  <span id="fastChgBadge" class="mono muted" style="font-size:11px">47545: –</span>
                </div>

                <div style="display:flex;flex-direction:column;gap:5px">
                  <span style="font-size:12px;font-weight:600;color:var(--text-sub)">Rychlé nabíjení ze sítě (47545)</span>
                  <div class="seg" style="display:grid;grid-template-columns:1fr 1fr">
                    <button type="button" id="fcEnOn" onclick="setFastChgEnabled(true)">Zapnuto (1)</button>
                    <button type="button" id="fcEnOff" class="on" onclick="setFastChgEnabled(false)">Vypnuto (0)</button>
                  </div>
                </div>

                <div class="grid2" style="gap:12px">
                  <div style="display:flex;flex-direction:column;gap:5px">
                    <label for="fcStopSocInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Horní Stop SoC (47546)</label>
                    <div style="position:relative;display:flex;align-items:center">
                      <input id="fcStopSocInp" type="number" min="1" max="100" step="1" value="100" oninput="renderSocZoneBar()" style="width:100%;padding-right:28px"/>
                      <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">%</span>
                    </div>
                  </div>
                  <div style="display:flex;flex-direction:column;gap:5px">
                    <label for="fcPwrPctInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Výkon ze sítě (47603)</label>
                    <div style="position:relative;display:flex;align-items:center">
                      <input id="fcPwrPctInp" type="number" min="0" max="100" step="5" value="100" style="width:100%;padding-right:28px"/>
                      <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">%</span>
                    </div>
                  </div>
                </div>

                <div style="display:flex;flex-wrap:wrap;align-items:center;gap:4px">
                  <span class="muted" style="font-size:11px;margin-right:4px">Cílové SoC:</span>
                  <button type="button" class="chip" onclick="pickFastStopSoc(80)">80 %</button>
                  <button type="button" class="chip" onclick="pickFastStopSoc(85)">85 %</button>
                  <button type="button" class="chip" onclick="pickFastStopSoc(90)">90 %</button>
                  <button type="button" class="chip" onclick="pickFastStopSoc(95)">95 %</button>
                  <button type="button" class="chip" onclick="pickFastStopSoc(100)">100 %</button>
                </div>
              </div>

              <div style="display:flex;flex-direction:column;gap:8px">
                <button type="button" class="btn" id="fcWriteBtn" onclick="writeFastCharge()" style="width:100%;padding:10px 14px">
                  Zapsat Rychlé nabíjení a horní Stop SoC
                </button>
                <div id="fcFeedback" style="display:none"></div>
              </div>
            </div>
          </div>
        </div>

        <!-- 4.3 + 4.4 Limity proudu/napětí baterie (45352/45353/45355) & Power Limit vedle sebe -->
        <div class="grid2">
          <!-- 4.3 Limity proudu a napětí baterie (45352, 45353 & 45355 · Flash Save = Y · ZÁPIS POUZE 1× PŘI ZMĚNĚ) -->
          <div class="subcard" style="display:flex;flex-direction:column;justify-content:space-between">
            <div class="pad row-bar" style="border-bottom:1px solid var(--border)">
              <div>
                <div style="font-weight:700;font-size:14px">3. Limity proudu a napětí baterie (45352, 45353 &amp; 45355)</div>
                <div class="muted" style="margin-top:2px">U16 (<span class="mono">0.1 A / 0.1 V</span>) · <span class="warn">Zápis pouze 1× při změně (ochrana Flash paměti)</span></div>
              </div>
              <button type="button" class="btn btn-sec" onclick="resetBatLimitInputs()">Načíst ze střídače</button>
            </div>

            <div class="pad" style="display:flex;flex-direction:column;gap:14px">
              <div class="row-bar mono" style="background:var(--surface-sub);border:1px solid var(--border);padding:10px 12px;border-radius:8px;font-size:12px">
                <span class="muted" style="font-family:var(--sans)">Aktuálně v měniči:</span>
                <strong id="batLimCurrentBadge">Nab. (45353): – · Vyb. (45355): –</strong>
              </div>

              <div style="display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px">
                <div style="display:flex;flex-direction:column;gap:5px">
                  <div class="row-bar"><label for="batChgInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Nabíjecí (45353)</label><span class="muted mono" id="bmsChgHint" style="font-size:11px">BMS: –</span></div>
                  <div style="position:relative;display:flex;align-items:center">
                    <input id="batChgInp" type="number" min="0" max="300" step="0.5" value="25.0" oninput="updateBatLimBtnState()" style="width:100%;padding-right:24px"/>
                    <span class="mono muted" style="position:absolute;right:8px;pointer-events:none">A</span>
                  </div>
                </div>

                <div style="display:flex;flex-direction:column;gap:5px">
                  <div class="row-bar"><label for="batDisInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Vybíjecí (45355)</label><span class="muted mono" id="bmsDisHint" style="font-size:11px">BMS: –</span></div>
                  <div style="position:relative;display:flex;align-items:center">
                    <input id="batDisInp" type="number" min="0" max="300" step="0.5" value="25.0" oninput="updateBatLimBtnState()" style="width:100%;padding-right:24px"/>
                    <span class="mono muted" style="position:absolute;right:8px;pointer-events:none">A</span>
                  </div>
                </div>

                <div style="display:flex;flex-direction:column;gap:5px">
                  <div class="row-bar"><label for="batVoltInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Max U (45352)</label><span class="muted mono" style="font-size:11px">40–720V</span></div>
                  <div style="position:relative;display:flex;align-items:center">
                    <input id="batVoltInp" type="number" min="40" max="720" step="0.5" placeholder="dle BMS" oninput="updateBatLimBtnState()" style="width:100%;padding-right:24px"/>
                    <span class="mono muted" style="position:absolute;right:8px;pointer-events:none">V</span>
                  </div>
                </div>
              </div>

              <div style="display:flex;flex-wrap:wrap;align-items:center;gap:5px">
                <span class="muted" style="font-size:11px;margin-right:4px">Nastavit oba proudy na:</span>
                <button type="button" class="chip" onclick="setBothBatAmps(5)">5 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(10)">10 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(15)">15 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(20)">20 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(25)">25 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(30)">30 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(40)">40 A</button>
                <button type="button" class="chip" onclick="setBothBatAmps(50)">50 A</button>
              </div>

              <div class="muted" style="font-size:11px;line-height:1.5">
                Ochrana Flash (<span class="mono">Write cycle: once only</span>): při uložení se zapíše výhradně registr, jehož hodnota se změnila oproti stavu v měniči.
              </div>

              <button type="button" class="btn" id="batLimWriteBtn" onclick="writeBatLimitsOnce()" style="width:100%;padding:10px 14px">
                Uložit změněné proudové / napěťové limity (1× zápis)
              </button>

              <div id="batLimFeedback" style="display:none"></div>
            </div>
          </div>

          <!-- 4.4 Power Limit / Export Power Limit (47509+47510 nebo 42003+42004 · 1× PŘI ZMĚNĚ) -->
          <div class="subcard" style="display:flex;flex-direction:column;justify-content:space-between">
            <div class="pad row-bar" style="border-bottom:1px solid var(--border)">
              <div>
                <div style="font-weight:700;font-size:14px">4. Nastavení Power Limitu (omezení přetoku do sítě)</div>
                <div class="muted" style="margin-top:2px">Registry <span class="mono">47509 + 47510</span> (S16, W) nebo <span class="mono">42003 + 42004</span> (S32, W) · <span class="warn">Jednorázový zápis při změně</span></div>
              </div>
              <button type="button" class="btn btn-sec" onclick="resetPowerLimitInputs()">Načíst ze střídače</button>
            </div>

            <div class="pad" style="display:flex;flex-direction:column;gap:14px">
              <div class="row-bar mono" style="background:var(--surface-sub);border:1px solid var(--border);padding:10px 12px;border-radius:8px;font-size:12px">
                <span class="muted" style="font-family:var(--sans)">Aktuálně v měniči:</span>
                <strong id="plCurrentBadge">–</strong>
              </div>

              <div style="display:grid;grid-template-columns:5fr 4fr 3fr;gap:10px;align-items:end">
                <div style="display:flex;flex-direction:column;gap:5px">
                  <span style="font-size:12px;font-weight:600;color:var(--text-sub)">Stav Power Limitu</span>
                  <div class="seg" style="display:grid;grid-template-columns:1fr 1fr">
                    <button type="button" id="plEnOn" class="on" onclick="setPlEnabled(true)">Zapnuto (1)</button>
                    <button type="button" id="plEnOff" onclick="setPlEnabled(false)">Vypnuto (0)</button>
                  </div>
                </div>

                <div style="display:flex;flex-direction:column;gap:5px">
                  <label for="plWattsInp" style="font-size:12px;font-weight:600;color:var(--text-sub)">Max. přetok (W)</label>
                  <div style="position:relative;display:flex;align-items:center">
                    <input id="plWattsInp" type="number" min="-30000" max="500000" step="100" value="0" oninput="updatePlBtnState()" style="width:100%;padding-right:28px"/>
                    <span class="mono muted" style="position:absolute;right:10px;pointer-events:none">W</span>
                  </div>
                </div>

                <div style="display:flex;flex-direction:column;gap:5px">
                  <label for="plBankSel" style="font-size:12px;font-weight:600;color:var(--text-sub)">Sada registrů</label>
                  <select id="plBankSel" class="mono" style="width:100%;font-size:12px">
                    <option value="auto">Auto</option>
                    <option value="47509">47509/10</option>
                    <option value="42003">42003/04</option>
                  </select>
                </div>
              </div>

              <div style="display:flex;flex-wrap:wrap;align-items:center;gap:5px">
                <span class="muted" style="font-size:11px;margin-right:4px">Rychlá volba:</span>
                <button type="button" class="chip" onclick="pickPowerLimit(0)">0 W (Zero Export)</button>
                <button type="button" class="chip" onclick="pickPowerLimit(1000)">1 kW</button>
                <button type="button" class="chip" onclick="pickPowerLimit(2000)">2 kW</button>
                <button type="button" class="chip" onclick="pickPowerLimit(3500)">3.5 kW</button>
                <button type="button" class="chip" onclick="pickPowerLimit(5000)">5 kW</button>
                <button type="button" class="chip" onclick="pickPowerLimit(8000)">8 kW</button>
                <button type="button" class="chip" onclick="pickPowerLimit(10000)">10 kW</button>
              </div>

              <div class="muted" style="font-size:11px;line-height:1.5">
                Hodnota <span class="mono">0 W</span> při zapnutém Power Limitu aktivuje nulové přetoky do distribuční sítě. Zapisuje se jednorázově pouze při změně.
              </div>

              <button type="button" class="btn" id="plWriteBtn" onclick="writePowerLimitOnce()" style="width:100%;padding:10px 14px">
                Uložit změnu Power Limitu (1× zápis)
              </button>

              <div id="plFeedback" style="display:none"></div>
            </div>
          </div>
        </div>
      </div>

      <!-- ZÁLOŽKA 5: Surové Modbus registry (HEX) -->
      <div id="tabPane_registers" style="display:none"></div>
    </div>
  </div>
</div>

<script>
const EMS_CATALOG = [
  {code:0x0001, hex:'0x0001', name:'Auto (Self-use)', shortCs:'Vlastní spotřeba (automaticky)', desc:'Výchozí autonomní režim. Měnič sám řídí nabíjení z přebytků FVE a vybíjení pro pokrytí domu podle Smart Meteru.', formula:'PBattery = PInv − Pmeter − Ppv', param:'none', paramLbl:'Výkon se v tomto režimu nenastavuje (rSet = NA)', defW:0},
  {code:0x000B, hex:'0x000B', name:'Charge-BAT', shortCs:'Vynucené nabíjení baterie výkonem Xset', desc:'Nabíjí baterii pevným výkonem Xset [W]. Přednost má FVE; pokud FVE nestačí, zbytek dokoupí ze sítě.', formula:'PBattery = Xset (Charge)', param:'xset', paramLbl:'Cílový nabíjecí výkon baterie Xset (W)', defW:3000},
  {code:0x000C, hex:'0x000C', name:'Discharge-BAT', shortCs:'Vynucené vybíjení baterie výkonem Xset', desc:'Vybíjí baterii pevným výkonem Xset [W] s prioritou vybíjení (kryje dům a přebytek dodává do sítě).', formula:'PBattery = Xset (Discharge)', param:'xset', paramLbl:'Cílový vybíjecí výkon baterie Xset (W)', defW:2500},
  {code:0x0008, hex:'0x0008', name:'Battery Standby', shortCs:'Baterie v klidu / Pozastavena (0 W)', desc:'Zastaví nabíjení i vybíjení baterie (PBattery = 0 W). Výroba FVE jde přímo do domu a do sítě.', formula:'PBattery = 0 W', param:'none', paramLbl:'Výkon baterie je fixně 0 W (rSet = NA)', defW:0},
  {code:0x0002, hex:'0x0002', name:'Charge-PV', shortCs:'Nabíjení s prioritou FVE + limit ze sítě Xmax', desc:'Nabíjí baterii z FVE a povoluje dokup ze sítě nejvýše do Xmax [W]. Při Xmax = 0 W nabíjí výhradně ze solárů.', formula:'PBattery = Xmax + PV (Charge)', param:'xmax', paramLbl:'Max. dokup ze sítě Xmax (W) · 0 W = jen FVE', defW:0},
  {code:0x0003, hex:'0x0003', name:'Dischg+PV', shortCs:'Řízené vybíjení baterie do limitu Xmax + FVE', desc:'Povolí vybíjení baterie až do horního limitu Xmax [W], výkon FVE má přednost.', formula:'PBattery = Xmax (Discharge)', param:'xmax', paramLbl:'Maximální vybíjecí výkon baterie Xmax (W)', defW:3000},
  {code:0x0004, hex:'0x0004', name:'Import-AC', shortCs:'Řízený nákup ze sítě Xset do baterie', desc:'Nakupuje ze sítě výkon Xset [W] do baterie (plus výroba FVE).', formula:'PBattery = Xset + PV (Charge)', param:'xset', paramLbl:'Výkon nakupovaný ze sítě Xset (W)', defW:2000},
  {code:0x0005, hex:'0x0005', name:'Export-AC', shortCs:'Řízená dodávka (prodej) z měniče Xset', desc:'Udržuje dodávku do sítě na hodnotě Xset [W] (přednostně z FVE, zbytek dotuje baterie).', formula:'PBattery = Xset (Discharge)', param:'xset', paramLbl:'Požadovaný dodávaný výkon Xset (W)', defW:3000},
  {code:0x0009, hex:'0x0009', name:'Buy Power', shortCs:'Udržování stálého odběru na Smart Meteru', desc:'Reguluje baterii tak, aby odběr domu ze sítě na elektroměru držel hodnotu Xset [W] (Peak Shaving).', formula:'PBattery = PInv − (Pmeter + Xset) − Ppv', param:'xset', paramLbl:'Cílový odběr na elektroměru Xset (W)', defW:1000},
  {code:0x000A, hex:'0x000A', name:'Sell Power', shortCs:'Udržování stálé dodávky na Smart Meteru', desc:'Reguluje výkon tak, aby dodávka na elektroměru do sítě odpovídala hodnotě Xset [W].', formula:'PBattery = PInv − (Pmeter − Xset) − Ppv', param:'xset', paramLbl:'Cílová dodávka na elektroměru Xset (W)', defW:2000},
  {code:0x0006, hex:'0x0006', name:'Conserve', shortCs:'Rezerva pro záložní provoz (nabíjet jen FVE)', desc:'V On-Grid režimu baterie pouze nabíjí ze solárů a nevybíjí se do spotřeby domu (rezerva pro výpadek sítě).', formula:'PBattery = PV (Charge)', param:'none', paramLbl:'Výkon se v tomto režimu nenastavuje (rSet = NA)', defW:0},
  {code:0x0007, hex:'0x0007', name:'Off-Grid', shortCs:'Vynucený ostrovní provoz (odpojení od sítě)', desc:'Fyzicky odpojí střídač od distribuční sítě a přejde na ostrovní napájení Back-Up výstupu.', formula:'PBattery = Pbackup − Ppv', param:'none', paramLbl:'Dáno zátěží na Back-Up výstupu (rSet = NA)', defW:0, confirm:'Režim Off-Grid (0x0007) rozepne síťové relé a odpojí střídač od distribuční sítě. Opravdu zapsat?'},
  {code:0x00FF, hex:'0x00FF', name:'Stopped', shortCs:'Systém zastaven (přechod do Wait)', desc:'Zastaví výkonovou část měniče a přepne jej do pohotovostního stavu Wait.', formula:'Přechod do stavu Wait', param:'none', paramLbl:'Výkon se v tomto režimu nenastavuje (rSet = NA)', defW:0, confirm:'Režim Stopped (0x00FF) zastaví výrobu i baterii a přepne střídač do stavu Wait. Opravdu zapsat?'}
];

let inverters = [];
let selected = null;
let activeTab = 'overview';
let emsInitializedForKey = null;
let pollSec = 2;
let pollTimer = null;
let invertCt = false;
let historyPts = [];
let maxRecWatts = 10000;
let plEnabledState = false;
let fastChgEnabledState = false;
let schedEnabledState = false;
let schedSlotsState = [];
let schedDirty = false;
let snCopiedUntil = 0;

function copySn(sn){
  const clean = String(sn || '').trim();
  if(!clean) return;
  const markDone = () => {
    snCopiedUntil = Date.now() + 1800;
    if(window._lastTelemetry && selected) renderDashboard(window._lastTelemetry);
    setTimeout(() => {
      if(Date.now() >= snCopiedUntil && window._lastTelemetry && selected){
        renderDashboard(window._lastTelemetry);
      }
    }, 1850);
  };
  if(navigator.clipboard && typeof navigator.clipboard.writeText === 'function'){
    navigator.clipboard.writeText(clean).then(markDone).catch(() => fallbackCopyText(clean, markDone));
  } else {
    fallbackCopyText(clean, markDone);
  }
}

function fallbackCopyText(text, cb){
  try{
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.setAttribute('readonly', 'true');
    ta.style.position = 'fixed';
    ta.style.left = '-9999px';
    document.body.appendChild(ta);
    ta.select();
    const ok = document.execCommand('copy');
    document.body.removeChild(ta);
    if(ok && cb) cb();
  }catch(_e){}
}

async function resetPacketStats(){
  if(!selected) return;
  try{
    const r = await fetch('/api/reset-packet-stats', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ip: selected.ip, port: selected.port})
    });
    const d = await r.json();
    if(r.ok && d.packetStats && window._lastTelemetry){
      window._lastTelemetry.packetStats = d.packetStats;
      renderDashboard(window._lastTelemetry);
    }
  }catch(_e){}
}

function syncThemeBtn(){
  const isDark = document.documentElement.classList.contains('dark');
  const btn = document.getElementById('themeBtn');
  if(!btn) return;
  const icon = isDark
    ? '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="#fbbf24" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.93 4.93l1.41 1.41M17.66 17.66l1.41 1.41M2 12h2M20 12h2M6.34 17.66l-1.41 1.41M19.07 4.93l-1.41 1.41"/></svg>'
    : '<svg width="14" height="14" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 3a6 6 0 0 0 9 9 9 9 0 1 1-9-9Z"/></svg>';
  btn.innerHTML = icon + '<span>' + (isDark ? 'Světlý' : 'Tmavý') + '</span>';
}

function toggleTheme(){
  const nextDark = !document.documentElement.classList.contains('dark');
  document.documentElement.classList.toggle('dark', nextDark);
  try{ localStorage.setItem('goodwe_theme', nextDark ? 'dark' : 'light'); }catch(_e){}
  syncThemeBtn();
}
syncThemeBtn();

function initEmsForm(){
  const sel = document.getElementById('emsModeSel');
  sel.innerHTML = EMS_CATALOG.map(m => `<option value="${m.code}">${m.hex} (${m.code}) — ${m.name} · ${m.shortCs}</option>`).join('');
  const fbSel = document.getElementById('schedFbModeSel');
  if(fbSel){
    fbSel.innerHTML = EMS_CATALOG.filter(m => m.code !== 0x0007 && m.code !== 0x00FF).map(m => `<option value="${m.code}">${m.hex} — ${m.name} (${m.shortCs})</option>`).join('');
  }
  onModeChange();
}
initEmsForm();

fetch('/api/network-info').then(r=>r.json()).then(d=>{
  if(d.subnet) document.getElementById('subnetInp').value = d.subnet;
  if(d.localIp) document.getElementById('netBadge').textContent = 'Vaše LAN IP: ' + d.localIp + ' · Slave ID 247 · MODBUS V1.1.1';
}).catch(()=>{});

function switchDetailTab(tabId){
  activeTab = tabId;
  ['overview','meter_ac','pv_bms','settings','registers'].forEach(id => {
    const btn = document.getElementById('tabBtn_' + id);
    const pane = document.getElementById('tabPane_' + id);
    if(btn) btn.className = 'tab-btn' + (id === tabId ? ' active' : '');
    if(pane) pane.style.display = (id === tabId) ? (id === 'settings' ? 'flex' : 'block') : 'none';
  });
}

function fmtW(w){
  const a = Math.abs(w || 0);
  return a >= 10000 ? (a/1000).toFixed(2) + ' kW' : Math.round(a).toLocaleString('cs-CZ') + ' W';
}

function inverterIconSvg(online){
  const led = online ? '#10b981' : '#94a3b8';
  return `<svg width="20" height="20" viewBox="0 0 28 28" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">
    <rect x="4" y="3" width="20" height="22" rx="3"></rect>
    <line x1="8" y1="8" x2="20" y2="8"></line>
    <path d="M10.5 14.5l2.2-3v2.6h2.6l-2.2 3v-2.6z"></path>
    <circle cx="14" cy="21" r="1.3" fill="${led}" stroke="none"></circle>
  </svg>`;
}

function getModeMeta(code){
  return EMS_CATALOG.find(m => m.code === Number(code)) || EMS_CATALOG[0];
}

function onModeChange(){
  const code = Number(document.getElementById('emsModeSel').value);
  const m = getModeMeta(code);
  const inp = document.getElementById('emsPowerInp');
  const keepChk = document.getElementById('emsKeepChk');
  document.getElementById('emsConfirmBox').style.display = 'none';
  document.getElementById('emsModeDesc').innerHTML = `${m.desc} <span class="mono">(${m.formula})</span>`;
  document.getElementById('emsPowerLbl').textContent = m.param === 'none' ? 'Výkon EMS Power Set (W)' : m.paramLbl;

  if(m.param === 'none'){
    inp.value = '0';
    inp.disabled = true;
    document.getElementById('emsPowerMaxHint').textContent = '';
    document.getElementById('emsPowerChips').innerHTML = `<span class="muted">${m.paramLbl}</span>`;
  } else {
    inp.disabled = false;
    if(Number(inp.value) === 0 && m.defW > 0){
      inp.value = String(Math.min(m.defW, maxRecWatts));
    }
    document.getElementById('emsPowerMaxHint').textContent = `Doporučeno ≤ ${maxRecWatts.toLocaleString('cs-CZ')} W`;
    renderPowerChips();
  }

  if(code === 0x0001){
    keepChk.checked = false;
    keepChk.disabled = true;
  } else {
    keepChk.disabled = false;
    keepChk.checked = true;
  }
}

function renderPowerChips(){
  const code = Number(document.getElementById('emsModeSel').value);
  const m = getModeMeta(code);
  if(m.param === 'none') return;
  const presets = [0, 500, 1000, 2000, 3000, 5000, 8000, 10000].filter(w => w <= Math.max(10000, maxRecWatts));
  const cur = Number(document.getElementById('emsPowerInp').value);
  let html = presets.map(w => `<button type="button" class="chip ${cur===w?'on':''}" onclick="setPowerVal(${w})">${w>=1000?(w/1000)+' kW':w+' W'}</button>`).join('');
  if(window._lastTelemetry && window._lastTelemetry.ratedPower){
    const rp = window._lastTelemetry.ratedPower;
    html += `<button type="button" class="chip ${cur===rp?'on':''}" onclick="setPowerVal(${rp})">Max (${(rp/1000).toFixed(1)} kW)</button>`;
  }
  document.getElementById('emsPowerChips').innerHTML = html;
}

function setPowerVal(w){
  document.getElementById('emsPowerInp').value = String(w);
  renderPowerChips();
}

function pickPreset(code, w){
  document.getElementById('emsModeSel').value = String(code);
  document.getElementById('emsPowerInp').value = String(w);
  onModeChange();
  if(getModeMeta(code).param !== 'none'){
    document.getElementById('emsPowerInp').value = String(w);
    renderPowerChips();
  }
}

function setBoxFeedback(elId, kind, msg){
  const el = document.getElementById(elId);
  if(!el) return;
  if(!msg){ el.style.display='none'; el.textContent=''; return; }
  el.className = kind === 'ok' ? 'okbox' : 'err';
  el.style.display = 'block';
  el.textContent = msg;
}

function setEmsFeedback(kind, msg){ setBoxFeedback('emsFeedback', kind, msg); }

function cancelConfirmEms(){
  document.getElementById('emsConfirmBox').style.display = 'none';
}

function requestWriteEms(){
  if(!selected) return;
  const code = Number(document.getElementById('emsModeSel').value);
  const m = getModeMeta(code);
  if(m.confirm){
    document.getElementById('emsConfirmText').textContent = m.confirm;
    document.getElementById('emsConfirmBox').style.display = 'block';
    return;
  }
  executeWriteEms();
}

async function executeWriteEms(overrideCode, overridePower, overrideKeep){
  if(!selected) return;
  document.getElementById('emsConfirmBox').style.display = 'none';
  const code = overrideCode !== undefined ? overrideCode : Number(document.getElementById('emsModeSel').value);
  const m = getModeMeta(code);
  const pwr = overridePower !== undefined ? overridePower : (m.param === 'none' ? 0 : Math.max(0, Math.round(Number(document.getElementById('emsPowerInp').value) || 0)));
  const bank = document.getElementById('emsBankSel').value;
  const keep = overrideKeep !== undefined ? overrideKeep : (code !== 0x0001 && document.getElementById('emsKeepChk').checked);

  const btn = document.getElementById('emsWriteBtn');
  btn.disabled = true;
  btn.textContent = 'Zapisuji FC 0x10...';
  setEmsFeedback('', '');

  try{
    const r = await fetch('/api/ems-control', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({
        ip: selected.ip,
        port: selected.port,
        unitId: 247,
        action: 'set',
        modeCode: code,
        powerSet: pwr,
        registerBank: bank,
        keepAlive: keep
      })
    });
    const d = await r.json();
    if(!r.ok || !d.ok) throw new Error(d.error || d.message || 'Zápis EMS selhal');
    if(overrideCode !== undefined){
      pickPreset(overrideCode, pwr);
    }
    if(d.schedule){
      schedEnabledState = !!d.schedule.enabled;
    }
    setEmsFeedback('ok', d.message);
    await pollTick();
  }catch(e){
    setEmsFeedback('err', e.message);
  }finally{
    btn.disabled = false;
    btn.textContent = 'Zapsat EMS režim a výkon';
  }
}

function quickReturnAuto(){
  executeWriteEms(0x0001, 0, false);
}

async function stopKeepAlive(){
  if(!selected) return;
  try{
    const r = await fetch('/api/ems-control', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ip: selected.ip, port: selected.port, unitId: 247, action: 'stop_keepalive'})
    });
    const d = await r.json();
    if(!r.ok) throw new Error(d.error || 'Chyba při zastavení Keep-Alive');
    setEmsFeedback('ok', d.message);
    await pollTick();
  }catch(e){
    setEmsFeedback('err', e.message);
  }
}

/* --- Časová okna automatického EMS řízení (Plánovač 24 h) --- */
const WEEKDAYS_SHORT = [{d:1,s:'Po'},{d:2,s:'Út'},{d:3,s:'St'},{d:4,s:'Čt'},{d:5,s:'Pá'},{d:6,s:'So'},{d:0,s:'Ne'}];

function parseHhMm(str){
  const m = /^(\d{1,2}):(\d{2})$/.exec(String(str||'').trim());
  if(!m) return 0;
  return Math.min(23, Math.max(0, Number(m[1]))) * 60 + Math.min(59, Math.max(0, Number(m[2])));
}

function slotColor(code){
  if([0x0002,0x0004,0x000B].includes(code)) return '#06b6d4';
  if([0x0003,0x0005,0x000A,0x000C].includes(code)) return '#f59e0b';
  if([0x0006,0x0008].includes(code)) return '#64748b';
  return '#10b981';
}

function markSchedDirty(){
  schedDirty = true;
  const b = document.getElementById('schedSaveBtn');
  if(b) b.textContent = 'Uložit a aktivovat změny časových oken';
}

function setSchedEnabledUi(en){
  schedEnabledState = !!en;
  document.getElementById('schedEnOn').className = schedEnabledState ? 'on' : '';
  document.getElementById('schedEnOff').className = !schedEnabledState ? 'on' : '';
  markSchedDirty();
  renderSchedTimeline();
}

function onSchedFbModeChange(){
  const code = Number(document.getElementById('schedFbModeSel').value || 1);
  const m = getModeMeta(code);
  document.getElementById('schedFbPowerWrap').style.display = m.param === 'none' ? 'none' : 'flex';
  markSchedDirty();
}

function addSchedSlot(preset){
  const idx = schedSlotsState.length + 1;
  schedSlotsState.push({
    id: 'win-' + Date.now().toString(36) + '-' + idx,
    enabled: true,
    label: (preset && preset.label) || ('Okno ' + idx),
    startTime: (preset && preset.startTime) || '01:00',
    endTime: (preset && preset.endTime) || '05:00',
    days: [0,1,2,3,4,5,6],
    modeCode: (preset && preset.modeCode) || 0x000B,
    powerSet: (preset && preset.powerSet !== undefined) ? preset.powerSet : 3000,
    socLimitPct: (preset && preset.socLimitPct !== undefined) ? preset.socLimitPct : null
  });
  setSchedEnabledUi(true);
  renderSchedSlots();
}

function addSchedTemplate(kind){
  if(kind === 'nt') addSchedSlot({label:'Noční nabíjení NT', startTime:'01:00', endTime:'05:00', modeCode:0x000B, powerSet:3500, socLimitPct:85});
  else if(kind === 'peak') addSchedSlot({label:'Večerní špička vybíjení', startTime:'17:00', endTime:'20:00', modeCode:0x000C, powerSet:2500, socLimitPct:20});
  else addSchedSlot({label:'Zákaz vybíjení přes noc', startTime:'22:00', endTime:'06:00', modeCode:0x0008, powerSet:0, socLimitPct:null});
}

function updSchedField(idx, key, val){
  const s = schedSlotsState[idx];
  if(!s) return;
  s[key] = val;
  if(key === 'modeCode'){
    const m = getModeMeta(val);
    if(m.param === 'none') s.powerSet = 0;
    else if(s.powerSet === 0 && m.defW > 0) s.powerSet = Math.min(m.defW, maxRecWatts);
    renderSchedSlots();
  } else {
    renderSchedTimeline();
  }
  markSchedDirty();
}

function toggleSchedDay(idx, day){
  const s = schedSlotsState[idx];
  if(!s) return;
  const pos = s.days.indexOf(day);
  if(pos >= 0) s.days.splice(pos, 1);
  else { s.days.push(day); s.days.sort(); }
  markSchedDirty();
  renderSchedSlots();
}

function removeSchedSlot(idx){
  schedSlotsState.splice(idx, 1);
  markSchedDirty();
  renderSchedSlots();
}

function renderSchedTimeline(){
  const bar = document.getElementById('schedTimelineBar');
  if(!bar) return;
  const t = window._lastTelemetry;
  const srvTime = (t && t.ems && t.ems.schedule && t.ems.schedule.serverLocalTime) ? t.ems.schedule.serverLocalTime : null;
  const nowMin = srvTime ? parseHhMm(srvTime) : (new Date().getHours()*60 + new Date().getMinutes());
  const nowPct = (nowMin / 1440) * 100;
  let html = [6,12,18].map(h => `<div style="position:absolute;top:0;bottom:0;left:${(h/24)*100}%;border-left:1px dashed var(--border)"></div>`).join('');
  schedSlotsState.forEach(w => {
    if(!w.enabled) return;
    const s = parseHhMm(w.startTime), e = parseHhMm(w.endTime);
    const col = slotColor(w.modeCode);
    const op = schedEnabledState ? '0.9' : '0.4';
    const seg = (x, wd) => `<div title="${w.label}: ${w.startTime}–${w.endTime}" style="position:absolute;top:2px;bottom:2px;left:${x}%;width:${Math.max(0.8,wd)}%;background:${col};opacity:${op};border-radius:3px"></div>`;
    if(s === e) html += seg(0, 100);
    else if(s < e) html += seg((s/1440)*100, ((e-s)/1440)*100);
    else {
      html += seg((s/1440)*100, ((1440-s)/1440)*100);
      if(e > 0) html += seg(0, (e/1440)*100);
    }
  });
  html += `<div style="position:absolute;top:0;bottom:0;left:${nowPct}%;width:2px;background:#ef4444;z-index:5"></div>`;
  bar.innerHTML = html;
}

function renderSchedSlots(){
  const box = document.getElementById('schedSlotsList');
  if(!box) return;
  renderSchedTimeline();
  if(!schedSlotsState.length){
    box.innerHTML = `<div style="padding:14px;text-align:center;border:1px dashed var(--border);border-radius:8px;background:var(--surface)" class="muted">Zatím nejsou definována žádná časová okna. Klikněte na <strong>+ Přidat časové okno</strong> nebo použijte šablonu výše.</div>`;
    return;
  }
  const activeId = (window._lastTelemetry && window._lastTelemetry.ems && window._lastTelemetry.ems.schedule && window._lastTelemetry.ems.schedule.enabled) ? window._lastTelemetry.ems.schedule.activeWindowId : null;
  box.innerHTML = schedSlotsState.map((w, idx) => {
    const m = getModeMeta(w.modeCode);
    const isChg = [0x0002,0x0004,0x000B].includes(w.modeCode);
    const isDis = [0x0003,0x0005,0x000A,0x000C].includes(w.modeCode);
    const isRun = activeId === w.id;
    const safeLbl = String(w.label||'').replace(/"/g, '&quot;');
    const modeOpts = EMS_CATALOG.filter(o => o.code !== 0x0007).map(o => `<option value="${o.code}" ${o.code===w.modeCode?'selected':''}>${o.hex} · ${o.name}</option>`).join('');
    const dayBtns = WEEKDAYS_SHORT.map(d => `<button type="button" class="chip ${w.days.includes(d.d)?'on':''}" onclick="toggleSchedDay(${idx},${d.d})">${d.s}</button>`).join('');
    return `<div style="background:var(--surface);border:1px solid ${isRun?'var(--ok)':'var(--border)'};border-radius:8px;padding:10px 12px;display:flex;flex-wrap:wrap;align-items:flex-end;gap:10px">
      <div style="display:flex;align-items:center;gap:6px;min-width:155px;flex:1">
        <input type="checkbox" ${w.enabled?'checked':''} onchange="updSchedField(${idx},'enabled',this.checked)"/>
        <input type="text" value="${safeLbl}" oninput="updSchedField(${idx},'label',this.value)" style="width:100%" placeholder="Název okna"/>
      </div>
      <div style="display:flex;gap:6px">
        <div><div class="muted" style="font-size:10px">Od</div><input type="time" value="${w.startTime}" onchange="updSchedField(${idx},'startTime',this.value)"/></div>
        <div><div class="muted" style="font-size:10px">Do</div><input type="time" value="${w.endTime}" onchange="updSchedField(${idx},'endTime',this.value)"/></div>
      </div>
      <div><div class="muted" style="font-size:10px;margin-bottom:3px">Dny</div><div style="display:flex;gap:3px">${dayBtns}</div></div>
      <div style="min-width:165px"><div class="muted" style="font-size:10px">EMS Mode</div><select onchange="updSchedField(${idx},'modeCode',Number(this.value))" style="width:100%">${modeOpts}</select></div>
      <div style="width:95px"><div class="muted" style="font-size:10px">Výkon (W)</div><input type="number" min="0" max="200000" step="100" ${m.param==='none'?'disabled':''} value="${m.param==='none'?0:w.powerSet}" oninput="updSchedField(${idx},'powerSet',Math.max(0,Math.round(Number(this.value)||0)))" style="width:100%"/></div>
      <div style="width:82px"><div class="muted" style="font-size:10px">${isChg?'Stop ≥ %':(isDis?'Stop ≤ %':'SoC %')}</div><input type="number" min="0" max="100" step="1" ${(!isChg&&!isDis)?'disabled':''} placeholder="—" value="${w.socLimitPct!==null&&w.socLimitPct!==undefined?w.socLimitPct:''}" oninput="updSchedField(${idx},'socLimitPct',this.value.trim()===''?null:Math.max(0,Math.min(100,Math.round(Number(this.value)))))" style="width:100%"/></div>
      <button type="button" class="btn btn-sec" onclick="removeSchedSlot(${idx})" title="Smazat okno">✕</button>
    </div>`;
  }).join('');
}

async function saveScheduleToServer(){
  if(!selected) return;
  const btn = document.getElementById('schedSaveBtn');
  btn.disabled = true;
  btn.textContent = 'Ukládám rozvrh...';
  setBoxFeedback('schedFeedback', '', '');
  try{
    const fbMode = Number(document.getElementById('schedFbModeSel').value || 1);
    const fbMeta = getModeMeta(fbMode);
    const fbPwr = fbMeta.param === 'none' ? 0 : Math.max(0, Math.round(Number(document.getElementById('schedFbPowerInp').value) || 0));
    const r = await fetch('/api/ems-control', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({
        ip: selected.ip,
        port: selected.port,
        unitId: 247,
        action: 'set_schedule',
        scheduleEnabled: schedEnabledState,
        scheduleFallbackModeCode: fbMode,
        scheduleFallbackPowerSet: fbPwr,
        scheduleRegisterBank: document.getElementById('emsBankSel').value,
        scheduleWindows: schedSlotsState
      })
    });
    const d = await r.json();
    if(!r.ok || !d.ok) throw new Error(d.error || d.message || 'Uložení rozvrhu selhalo');
    schedDirty = false;
    if(d.schedule){
      schedEnabledState = !!d.schedule.enabled;
      schedSlotsState = d.schedule.windows || [];
    }
    setBoxFeedback('schedFeedback', 'ok', d.message);
    await pollTick();
  }catch(e){
    setBoxFeedback('schedFeedback', 'err', e.message);
  }finally{
    btn.disabled = false;
    btn.textContent = schedDirty ? 'Uložit a aktivovat změny časových oken' : 'Uložit časová okna EMS';
  }
}

/* --- SoC limity baterie & Rychlé nabíjení --- */
function pickSocOnGrid(pct){
  document.getElementById('socMinOnInp').value = String(pct);
  updateSocLimBtnState();
}
function pickSocOffGrid(pct){
  document.getElementById('socMinOffInp').value = String(pct);
  updateSocLimBtnState();
}
function pickFastStopSoc(pct){
  document.getElementById('fcStopSocInp').value = String(pct);
  renderSocZoneBar();
}
function setFastChgEnabled(en){
  fastChgEnabledState = !!en;
  document.getElementById('fcEnOn').className = fastChgEnabledState ? 'on' : '';
  document.getElementById('fcEnOff').className = !fastChgEnabledState ? 'on' : '';
  renderSocZoneBar();
}

function renderSocZoneBar(){
  const bar = document.getElementById('socZoneBar');
  if(!bar) return;
  const onMin = Math.max(0, Math.min(100, Math.round(Number(document.getElementById('socMinOnInp').value) || 0)));
  const offMin = Math.max(0, Math.min(100, Math.round(Number(document.getElementById('socMinOffInp').value) || 0)));
  const fStart = Math.max(0, Math.min(100, Number(document.getElementById('forceStartInp').value) || 0));
  const fStopTop = fastChgEnabledState ? Math.max(1, Math.min(100, Math.round(Number(document.getElementById('fcStopSocInp').value) || 100))) : 100;
  document.getElementById('dodOnHint').textContent = `= DoD ${100 - onMin} %`;
  document.getElementById('dodOffHint').textContent = `= DoD ${100 - offMin} %`;
  const liveSoc = (window._lastTelemetry && window._lastTelemetry.battery) ? window._lastTelemetry.battery.soc : null;
  let html = `<div style="position:absolute;top:0;bottom:0;left:0%;width:${fStart}%;background:#ef4444;opacity:.8"></div>`;
  if(onMin > fStart){
    html += `<div style="position:absolute;top:0;bottom:0;left:${fStart}%;width:${onMin - fStart}%;background:#f59e0b;opacity:.8"></div>`;
  }
  if(fStopTop > onMin){
    html += `<div style="position:absolute;top:0;bottom:0;left:${onMin}%;width:${fStopTop - onMin}%;background:#10b981;opacity:.85"></div>`;
  }
  html += `<div title="Off-Grid Min SoC: ${offMin} %" style="position:absolute;top:0;bottom:0;left:${offMin}%;width:2px;background:#78350f;z-index:2"></div>`;
  if(liveSoc !== null && liveSoc !== undefined){
    html += `<div title="Aktuální SoC: ${liveSoc} %" style="position:absolute;top:0;bottom:0;left:${Math.min(99.5,Math.max(0,liveSoc))}%;width:3px;background:var(--text);z-index:4"></div>`;
  }
  bar.innerHTML = html;
}

function resetSocLimitInputs(){
  const t = window._lastTelemetry;
  if(!t) return;
  if(t.battery.socUnderMinOnGridPct !== null && t.battery.socUnderMinOnGridPct !== undefined) document.getElementById('socMinOnInp').value = String(t.battery.socUnderMinOnGridPct);
  if(t.battery.socUnderMinOffGridPct !== null && t.battery.socUnderMinOffGridPct !== undefined) document.getElementById('socMinOffInp').value = String(t.battery.socUnderMinOffGridPct);
  if(t.battery.forceChargeStartSocPct !== null && t.battery.forceChargeStartSocPct !== undefined) document.getElementById('forceStartInp').value = Number(t.battery.forceChargeStartSocPct).toFixed(1);
  if(t.battery.forceChargeStopSocPct !== null && t.battery.forceChargeStopSocPct !== undefined) document.getElementById('forceStopInp').value = Number(t.battery.forceChargeStopSocPct).toFixed(1);
  setBoxFeedback('socLimFeedback', '', '');
  updateSocLimBtnState();
}

function getSocLimDiff(){
  const t = window._lastTelemetry;
  const pOn = Math.round(Number(document.getElementById('socMinOnInp').value));
  const pOff = Math.round(Number(document.getElementById('socMinOffInp').value));
  const pSt = parseFloat(document.getElementById('forceStartInp').value);
  const pSp = parseFloat(document.getElementById('forceStopInp').value);
  const valid = Number.isFinite(pOn) && pOn>=0 && pOn<=100 && Number.isFinite(pOff) && pOff>=0 && pOff<=100 && Number.isFinite(pSt) && pSt>=0 && pSt<=100 && Number.isFinite(pSp) && pSp>=pSt && pSp<=100;
  const curOn = t ? t.battery.socUnderMinOnGridPct : null;
  const curOff = t ? t.battery.socUnderMinOffGridPct : null;
  const curSt = (t && t.battery.forceChargeStartSocPct !== null && t.battery.forceChargeStartSocPct !== undefined) ? Math.round(t.battery.forceChargeStartSocPct * 10) : null;
  const curSp = (t && t.battery.forceChargeStopSocPct !== null && t.battery.forceChargeStopSocPct !== undefined) ? Math.round(t.battery.forceChargeStopSocPct * 10) : null;
  const onChg = valid && (curOn === null || curOn === undefined || pOn !== curOn);
  const offChg = valid && (curOff === null || curOff === undefined || pOff !== curOff);
  const stChg = valid && (curSt === null || Math.round(pSt * 10) !== curSt);
  const spChg = valid && (curSp === null || Math.round(pSp * 10) !== curSp);
  return {valid, pOn, pOff, pSt, pSp, onChg, offChg, stChg, spChg, anyChanged: onChg || offChg || stChg || spChg};
}

function updateSocLimBtnState(){
  renderSocZoneBar();
  const btn = document.getElementById('socLimWriteBtn');
  if(!btn) return;
  const d = getSocLimDiff();
  btn.disabled = !d.valid || !d.anyChanged;
  btn.textContent = d.anyChanged ? 'Uložit změněné SoC limity baterie (1× zápis)' : 'SoC limity odpovídají měniči (beze změny)';
}

async function writeSocLimitsOnce(){
  if(!selected) return;
  const d = getSocLimDiff();
  if(!d.valid || !d.anyChanged) return;
  const btn = document.getElementById('socLimWriteBtn');
  btn.disabled = true;
  btn.textContent = 'Zapisuji SoC limity...';
  setBoxFeedback('socLimFeedback', '', '');
  try{
    const payload = {ip: selected.ip, port: selected.port, unitId: 247, action: 'set_battery_limits'};
    if(d.onChg) payload.socUnderMinOnGridPct = d.pOn;
    if(d.offChg) payload.socUnderMinOffGridPct = d.pOff;
    if(d.stChg) payload.forceChargeStartSocPct = d.pSt;
    if(d.spChg) payload.forceChargeStopSocPct = d.pSp;
    const r = await fetch('/api/ems-control', {method:'POST', headers:{'Content-Type':'application/json'}, body: JSON.stringify(payload)});
    const res = await r.json();
    if(!r.ok || !res.ok) throw new Error(res.error || res.message || 'Zápis SoC limitů selhal');
    setBoxFeedback('socLimFeedback', 'ok', res.message);
    await pollTick();
  }catch(e){
    setBoxFeedback('socLimFeedback', 'err', e.message);
  }finally{
    updateSocLimBtnState();
  }
}

async function writeFastCharge(){
  if(!selected) return;
  const btn = document.getElementById('fcWriteBtn');
  btn.disabled = true;
  btn.textContent = 'Zapisuji 47545/47546...';
  setBoxFeedback('fcFeedback', '', '');
  try{
    const stopPct = Math.max(1, Math.min(100, Math.round(Number(document.getElementById('fcStopSocInp').value) || 100)));
    const pwrPct = Math.max(0, Math.min(100, Math.round(Number(document.getElementById('fcPwrPctInp').value) || 100)));
    const r = await fetch('/api/ems-control', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({
        ip: selected.ip, port: selected.port, unitId: 247,
        action: 'set_fast_charge',
        fastChargeEnabled: fastChgEnabledState,
        fastChargeStopSocPct: stopPct,
        fastChargePowerPct: pwrPct
      })
    });
    const res = await r.json();
    if(!r.ok || !res.ok) throw new Error(res.error || res.message || 'Zápis 47545/47546 selhal');
    setBoxFeedback('fcFeedback', 'ok', res.message);
    await pollTick();
  }catch(e){
    setBoxFeedback('fcFeedback', 'err', e.message);
  }finally{
    btn.disabled = false;
    btn.textContent = 'Zapsat Rychlé nabíjení a horní Stop SoC';
  }
}

/* --- Limity proudu a napětí baterie (45352, 45353 & 45355 · Flash Save = Y · pouze 1x při změně) --- */
function setBothBatAmps(a){
  document.getElementById('batChgInp').value = Number(a).toFixed(1);
  document.getElementById('batDisInp').value = Number(a).toFixed(1);
  updateBatLimBtnState();
}

function resetBatLimitInputs(){
  const t = window._lastTelemetry;
  if(!t) return;
  if(t.battery.inverterChargeCurrentMax !== null && t.battery.inverterChargeCurrentMax !== undefined){
    document.getElementById('batChgInp').value = Number(t.battery.inverterChargeCurrentMax).toFixed(1);
  }
  if(t.battery.inverterDischargeCurrentMax !== null && t.battery.inverterDischargeCurrentMax !== undefined){
    document.getElementById('batDisInp').value = Number(t.battery.inverterDischargeCurrentMax).toFixed(1);
  }
  document.getElementById('batVoltInp').value = (t.battery.inverterChargeVoltageMax !== null && t.battery.inverterChargeVoltageMax !== undefined) ? Number(t.battery.inverterChargeVoltageMax).toFixed(1) : '';
  setBoxFeedback('batLimFeedback', '', '');
  updateBatLimBtnState();
}

function getBatLimDiff(){
  const t = window._lastTelemetry;
  const chg = parseFloat(document.getElementById('batChgInp').value);
  const dis = parseFloat(document.getElementById('batDisInp').value);
  const vRawStr = document.getElementById('batVoltInp').value.trim();
  const hasV = vRawStr !== '';
  const volt = hasV ? parseFloat(vRawStr) : null;
  const vC = Number.isFinite(chg) && chg >= 0 && chg <= 300;
  const vD = Number.isFinite(dis) && dis >= 0 && dis <= 300;
  const vV = !hasV || (Number.isFinite(volt) && volt >= 40 && volt <= 720);
  const curC = (t && t.battery.inverterChargeCurrentMax !== null && t.battery.inverterChargeCurrentMax !== undefined) ? Math.round(t.battery.inverterChargeCurrentMax * 10) : null;
  const curD = (t && t.battery.inverterDischargeCurrentMax !== null && t.battery.inverterDischargeCurrentMax !== undefined) ? Math.round(t.battery.inverterDischargeCurrentMax * 10) : null;
  const curV = (t && t.battery.inverterChargeVoltageMax !== null && t.battery.inverterChargeVoltageMax !== undefined) ? Math.round(t.battery.inverterChargeVoltageMax * 10) : null;
  const chgChanged = vC && (curC === null || Math.round(chg * 10) !== curC);
  const disChanged = vD && (curD === null || Math.round(dis * 10) !== curD);
  const voltChanged = hasV && vV && (curV === null || Math.round(volt * 10) !== curV);
  return {valid: vC && vD && vV, chg, dis, volt, chgChanged, disChanged, voltChanged, anyChanged: chgChanged || disChanged || voltChanged};
}

function updateBatLimBtnState(){
  const btn = document.getElementById('batLimWriteBtn');
  if(!btn) return;
  const diff = getBatLimDiff();
  btn.disabled = !diff.valid || !diff.anyChanged;
  btn.textContent = diff.anyChanged ? 'Uložit změněné proudové / napěťové limity (1× zápis)' : 'Hodnoty odpovídají měniči (beze změny)';
}

async function writeBatLimitsOnce(){
  if(!selected) return;
  const diff = getBatLimDiff();
  if(!diff.valid || !diff.anyChanged) return;
  const btn = document.getElementById('batLimWriteBtn');
  btn.disabled = true;
  btn.textContent = 'Zapisuji změnu do měniče...';
  setBoxFeedback('batLimFeedback', '', '');
  try{
    const payload = {ip: selected.ip, port: selected.port, unitId: 247, action: 'set_battery_limits'};
    if(diff.chgChanged) payload.chargeCurrentMaxA = diff.chg;
    if(diff.disChanged) payload.dischargeCurrentMaxA = diff.dis;
    if(diff.voltChanged && diff.volt !== null) payload.chargeVoltageMaxV = diff.volt;
    const r = await fetch('/api/ems-control', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify(payload)
    });
    const d = await r.json();
    if(!r.ok || !d.ok) throw new Error(d.error || d.message || 'Zápis 45352/45353/45355 selhal');
    setBoxFeedback('batLimFeedback', 'ok', d.message);
    await pollTick();
  }catch(e){
    setBoxFeedback('batLimFeedback', 'err', e.message);
  }finally{
    updateBatLimBtnState();
  }
}

/* --- Power Limit / Export Power Limit (47509+47510 / 42003+42004 · 1x při změně) --- */
function setPlEnabled(en){
  plEnabledState = !!en;
  document.getElementById('plEnOn').className = plEnabledState ? 'on' : '';
  document.getElementById('plEnOff').className = !plEnabledState ? 'on' : '';
  document.getElementById('plWattsInp').disabled = !plEnabledState;
  updatePlBtnState();
}

function pickPowerLimit(w){
  setPlEnabled(true);
  document.getElementById('plWattsInp').value = String(w);
  updatePlBtnState();
}

function resetPowerLimitInputs(){
  const t = window._lastTelemetry;
  if(!t) return;
  setPlEnabled(!!t.ems.exportLimitEnabled);
  document.getElementById('plWattsInp').value = String(t.ems.exportLimitWatts ?? 0);
  setBoxFeedback('plFeedback', '', '');
  updatePlBtnState();
}

function getPlDiff(){
  const t = window._lastTelemetry;
  const w = Math.round(Number(document.getElementById('plWattsInp').value) || 0);
  const valid = Number.isFinite(w) && w >= -300000 && w <= 500000;
  const curEn = t ? !!t.ems.exportLimitEnabled : null;
  const curW = (t && t.ems.exportLimitWatts !== null && t.ems.exportLimitWatts !== undefined) ? t.ems.exportLimitWatts : null;
  const anyChanged = curEn === null || plEnabledState !== curEn || curW === null || w !== curW;
  return {valid, w, anyChanged};
}

function updatePlBtnState(){
  const btn = document.getElementById('plWriteBtn');
  if(!btn) return;
  const diff = getPlDiff();
  btn.disabled = !diff.valid || !diff.anyChanged;
  btn.textContent = diff.anyChanged ? 'Uložit změnu Power Limitu (1× zápis)' : 'Power Limit odpovídá měniči (beze změny)';
}

async function writePowerLimitOnce(){
  if(!selected) return;
  const diff = getPlDiff();
  if(!diff.valid || !diff.anyChanged) return;
  const btn = document.getElementById('plWriteBtn');
  btn.disabled = true;
  btn.textContent = 'Zapisuji Power Limit...';
  setBoxFeedback('plFeedback', '', '');
  try{
    const r = await fetch('/api/ems-control', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({
        ip: selected.ip,
        port: selected.port,
        unitId: 247,
        action: 'set_power_limit',
        exportLimitEnabled: plEnabledState,
        exportLimitWatts: diff.w,
        exportLimitBank: document.getElementById('plBankSel').value
      })
    });
    const d = await r.json();
    if(!r.ok || !d.ok) throw new Error(d.error || d.message || 'Zápis Power Limitu selhal');
    setBoxFeedback('plFeedback', 'ok', d.message);
    await pollTick();
  }catch(e){
    setBoxFeedback('plFeedback', 'err', e.message);
  }finally{
    updatePlBtnState();
  }
}

function showErr(msg){
  const el = document.getElementById('errBox');
  if(!msg){ el.style.display='none'; el.textContent=''; return; }
  el.style.display='block'; el.textContent = msg;
}

function renderFleetCards(){
  const emptyEl = document.getElementById('emptyState');
  const fleetSec = document.getElementById('fleetSection');
  const hintBox = document.getElementById('clickHintBox');
  const flowRoot = document.getElementById('flowRoot');
  const tabsCard = document.getElementById('detailTabsCard');

  if(!inverters.length){
    emptyEl.style.display = 'block';
    fleetSec.style.display = 'none';
    hintBox.style.display = 'none';
    flowRoot.style.display = 'none';
    tabsCard.style.display = 'none';
    return;
  }

  emptyEl.style.display = 'none';
  fleetSec.style.display = 'flex';
  document.getElementById('fleetTitle').textContent = `Dostupné měniče v síti (${inverters.length})`;

  let totPv = 0, totAc = 0, totBat = 0;
  const socList = [];
  inverters.forEach(inv => {
    const s = inv.summary;
    if(s && s.online){
      totPv += (s.pvPower || 0);
      totAc += (s.acPower || 0);
      totBat += (s.batteryPower || 0);
      if(s.soc !== null && s.soc !== undefined) socList.push(s.soc);
    }
  });
  const avgSoc = socList.length ? Math.round(socList.reduce((a,b)=>a+b,0)/socList.length) : null;
  document.getElementById('fleetTotals').innerHTML = inverters.length > 1
    ? `Celkem PV: <strong class="ok">${fmtW(totPv)}</strong> · Celkem AC: <strong style="color:var(--text)">${fmtW(totAc)}</strong> · Celkem BAT: <strong style="color:var(--text)">${fmtW(totBat)} ${totBat<-25?'(Nab.)':(totBat>25?'(Vyb.)':'')}</strong>${avgSoc!==null ? ` · Ø SoC: <strong style="color:var(--text)">${avgSoc} %</strong>` : ''}`
    : '';

  const grid = document.getElementById('fleetGrid');
  const cols = Math.min(Math.max(inverters.length, 1), 4);
  grid.className = 'fleet-grid cols-' + cols;

  grid.innerHTML = inverters.map((inv, idx) => {
    const isSel = selected && selected.ip === inv.ip && selected.port === inv.port;
    const s = inv.summary;
    const online = s ? s.online : true;
    const soc = (s && s.soc !== null && s.soc !== undefined) ? s.soc : null;
    const batDir = s ? s.batteryDirection : 'standby';
    const batW = s ? s.batteryAbsPower : 0;
    const acW = s ? s.acPower : 0;
    const pvW = s ? s.pvPower : 0;

    const batCls = batDir === 'charging' ? 'cyan' : (batDir === 'discharging' ? 'warn' : 'muted');
    const batShort = batDir === 'charging' ? 'Nab.' : (batDir === 'discharging' ? 'Vyb.' : (batDir === 'disconnected' ? 'Bez bat.' : 'Klid'));
    const barCol = (soc !== null && soc <= 15) ? '#ef4444' : (batDir === 'charging' ? '#06b6d4' : '#10b981');

    return `<button type="button" class="inv-card ${isSel?'selected':''}" onclick="toggleInverter(${idx})">
      <div class="row-bar" style="align-items:flex-start;flex-wrap:nowrap">
        <div style="display:flex;align-items:center;gap:10px;min-width:0">
          <div class="inv-icon">${inverterIconSvg(online)}</div>
          <div style="min-width:0">
            <div style="display:flex;align-items:center;gap:6px">
              <strong class="trunc" style="font-size:14px;color:var(--text)">${inv.externalModel || inv.model}</strong>
              <span class="mono muted" style="font-size:10px;flex-shrink:0">ID 247</span>
            </div>
            <div class="mono muted trunc" style="font-size:11px;margin-top:1px">${inv.sn}</div>
            <div class="mono muted trunc" style="font-size:11px;color:var(--muted-faint)">${inv.ip}:${inv.port}</div>
          </div>
        </div>
        <span style="font-size:11px;font-weight:600;flex-shrink:0;color:${isSel?'var(--sel-border)':'var(--muted)'}">${isSel ? 'Otevřeno' : 'Detail →'}</span>
      </div>

      <div>
        <div class="row-bar" style="font-size:11px;margin-bottom:4px">
          <span class="muted">SoC baterie</span>
          <strong class="mono" style="font-size:12px;color:var(--text)">${soc !== null ? soc + ' %' : '–'}</strong>
        </div>
        <div class="bar-bg">
          <div class="bar-fg" style="width:${soc !== null ? Math.max(3, soc) : 0}%;background:${barCol}"></div>
        </div>
      </div>

      <div class="inv-metrics">
        <div style="min-width:0">
          <div class="muted trunc" style="font-size:11px">PV výkon</div>
          <div class="mono ok trunc" style="font-size:12px;margin-top:2px">${s ? fmtW(pvW) : '…'}</div>
        </div>
        <div style="min-width:0">
          <div class="muted trunc" style="font-size:11px">AC strana</div>
          <div class="mono trunc" style="font-size:12px;font-weight:700;color:var(--text);margin-top:2px">${s ? fmtW(acW) : '…'}</div>
        </div>
        <div style="min-width:0">
          <div class="muted trunc" style="font-size:11px">BAT <span class="${batCls}">(${batShort})</span></div>
          <div class="mono ${batCls} trunc" style="font-size:12px;font-weight:700;margin-top:2px">${s ? fmtW(batW) : '…'}</div>
        </div>
      </div>
    </button>`;
  }).join('');

  if(!selected){
    hintBox.style.display = 'block';
    flowRoot.style.display = 'none';
    tabsCard.style.display = 'none';
  } else {
    hintBox.style.display = 'none';
  }
}

function toggleInverter(idx){
  const target = inverters[idx];
  if(selected && selected.ip === target.ip && selected.port === target.port){
    closeDetail();
    return;
  }
  selected = target;
  emsInitializedForKey = null;
  schedDirty = false;
  historyPts = [];
  window._lastTelemetry = null;
  setEmsFeedback('', '');
  setBoxFeedback('schedFeedback', '', '');
  setBoxFeedback('socLimFeedback', '', '');
  setBoxFeedback('fcFeedback', '', '');
  setBoxFeedback('batLimFeedback', '', '');
  setBoxFeedback('plFeedback', '', '');
  switchDetailTab('overview');
  renderFleetCards();
  document.getElementById('flowRoot').style.display = 'block';
  document.getElementById('detailTabsCard').style.display = 'none';
  document.getElementById('flowRoot').innerHTML = `<div class="card pad" style="text-align:center;padding:36px;color:var(--muted);font-size:13px">Načítám kompletní detailní parametry měniče <strong style="color:var(--text)">${target.model}</strong> (${target.ip}:${target.port}, Slave ID 247)...</div>`;
  restartPolling();
}

function closeDetail(){
  selected = null;
  window._lastTelemetry = null;
  historyPts = [];
  renderFleetCards();
}

function setPoll(sec){
  pollSec = sec;
  [0,1,2,5].forEach(s => {
    const b = document.getElementById('pBtn'+s);
    if(b) b.className = (s === sec) ? 'on' : '';
  });
  restartPolling();
}

function toggleCt(){
  invertCt = !invertCt;
  if(window._lastTelemetry && selected) renderDashboard(window._lastTelemetry);
}

function restartPolling(){
  if(pollTimer) clearInterval(pollTimer);
  if(!inverters.length) return;
  pollTick();
  if(pollSec > 0) pollTimer = setInterval(pollTick, pollSec * 1000);
}

async function pollTick(){
  if(!inverters.length) return;
  const tasks = [];
  if(selected){
    tasks.push(loadTelemetry());
  }
  const others = selected
    ? inverters.filter(x => !(x.ip === selected.ip && x.port === selected.port))
    : inverters;
  if(others.length > 0){
    tasks.push(loadFleetSummaries(others));
  }
  await Promise.all(tasks);
}

async function loadFleetSummaries(targets){
  try{
    const r = await fetch('/api/fleet-summary', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({devices: targets.map(d => ({ip: d.ip, port: d.port})), timeoutMs: 1300})
    });
    if(!r.ok) return;
    const d = await r.json();
    const map = d.summaries || {};
    inverters = inverters.map(inv => {
      const k = `${inv.ip}:${inv.port}:247`;
      return map[k] ? {...inv, summary: map[k]} : inv;
    });
    renderFleetCards();
  }catch(_e){}
}

async function scanSubnet(){
  const btn = document.getElementById('scanBtn');
  const msg = document.getElementById('scanMsg');
  const subnet = document.getElementById('subnetInp').value.trim();
  btn.disabled = true; showErr('');
  msg.textContent = 'Skenuji 254 adres v podsíti ' + subnet + ' (port 502, pouze Slave ID 247)...';
  try{
    const r = await fetch('/api/scan', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({subnet, port: 502, unitIds:[247], timeoutMs: 900})
    });
    const d = await r.json();
    if(!r.ok) throw new Error(d.error || 'Chyba skenování');
    inverters = d.devices || [];
    selected = null;
    window._lastTelemetry = null;
    historyPts = [];
    msg.textContent = `Prohledáno ${d.scannedHosts} adres · Nalezeno měničů (ID 247): ${inverters.length}`;
    renderFleetCards();
    if(inverters.length > 0){
      restartPolling();
    } else {
      showErr('V podsíti ' + subnet + ' neodpověděl na portu 502 (Slave ID 247) žádný střídač. Pokud znáte IP měniče, zadejte ji přímo do pole níže.');
    }
  }catch(e){
    showErr(e.message);
  }
  btn.disabled = false;
}

async function probeManual(){
  const ip = document.getElementById('ipInp').value.trim();
  const port = parseInt(document.getElementById('portInp').value || '502', 10);
  if(!ip){ showErr('Zadejte IP adresu měniče.'); return; }
  const btn = document.getElementById('probeBtn');
  btn.disabled = true; showErr('');
  document.getElementById('scanMsg').textContent = `Ověřuji ${ip}:${port} (Slave ID 247)...`;
  try{
    const r = await fetch('/api/probe', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ip, port, unitIds:[247]})
    });
    const d = await r.json();
    if(!r.ok) throw new Error(d.error || 'Měnič neodpověděl');
    const dev = d.devices[0];
    inverters = [dev, ...inverters.filter(x => !(x.ip===dev.ip && x.port===dev.port))];
    document.getElementById('scanMsg').textContent = `Přidán měnič ${dev.model} (${dev.sn}) — klikněte na jeho kartu pro detail.`;
    renderFleetCards();
    restartPolling();
  }catch(e){
    showErr(e.message);
  }
  btn.disabled = false;
}

async function loadTelemetry(){
  if(!selected) return;
  const targetRef = selected;
  try{
    const r = await fetch('/api/telemetry', {
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body: JSON.stringify({ip: targetRef.ip, port: targetRef.port, unitId: 247})
    });
    const t = await r.json();
    if(!r.ok){
      if(t && t.packetStats && window._lastTelemetry){
        window._lastTelemetry.packetStats = t.packetStats;
        renderDashboard(window._lastTelemetry);
      }
      throw new Error(t.error || 'Chyba čtení telemetrie');
    }
    if(!selected || selected.ip !== targetRef.ip || selected.port !== targetRef.port) return;

    window._lastTelemetry = t;
    showErr('');

    const resolvedModel = t.externalModel || t.model;
    const synced = {
      online: true,
      soc: t.battery.soc,
      batteryPower: t.battery.power,
      batteryAbsPower: t.battery.absPower,
      batteryDirection: t.battery.direction,
      batteryModeLabel: t.battery.modeLabel,
      acPower: t.totalInverterPower,
      pvPower: t.ppvTotal,
      workModeLabel: t.workModeLabel,
      updatedAt: t.timestamp
    };
    inverters = inverters.map(inv => (inv.ip===t.ip && inv.port===t.port) ? {...inv, model: resolvedModel || inv.model, externalModel: t.externalModel, summary: synced} : inv);
    selected = {...selected, model: resolvedModel || selected.model, externalModel: t.externalModel};
    renderFleetCards();

    const tm = new Date(t.timestamp).toLocaleTimeString('cs-CZ');
    historyPts.push({t: tm, pv: t.ppvTotal, load: t.totalLoadPower, bat: t.battery.absPower});
    if(historyPts.length > 30) historyPts.shift();
    renderDashboard(t);
  }catch(e){
    showErr('Chyba čtení měniče: ' + e.message);
  }
}

function updateEmsStatusFromTelemetry(t){
  document.getElementById('flowRoot').style.display = 'block';
  document.getElementById('detailTabsCard').style.display = 'block';

  const lims = [t.ratedPower, t.battery.maxChargePowerLimit, t.battery.maxDischargePowerLimit].filter(x => typeof x === 'number' && x > 0);
  maxRecWatts = lims.length ? Math.max(...lims) : 10000;

  const invKey = `${t.ip}:${t.port}:247`;
  if(emsInitializedForKey !== invKey){
    emsInitializedForKey = invKey;
    const known = EMS_CATALOG.some(m => m.code === t.ems.modeCode);
    document.getElementById('emsModeSel').value = String(known ? t.ems.modeCode : 0x0001);
    document.getElementById('emsPowerInp').value = String(t.ems.powerSet || 0);
    onModeChange();
    if(getModeMeta(t.ems.modeCode).param !== 'none' && t.ems.powerSet > 0){
      document.getElementById('emsPowerInp').value = String(t.ems.powerSet);
      renderPowerChips();
    }

    const sch = t.ems.schedule;
    schedEnabledState = !!(sch && sch.enabled);
    schedSlotsState = (sch && Array.isArray(sch.windows)) ? JSON.parse(JSON.stringify(sch.windows)) : [];
    schedDirty = false;
    document.getElementById('schedEnOn').className = schedEnabledState ? 'on' : '';
    document.getElementById('schedEnOff').className = !schedEnabledState ? 'on' : '';
    document.getElementById('schedFbModeSel').value = String((sch && sch.fallbackModeCode) || 0x0001);
    document.getElementById('schedFbPowerInp').value = String((sch && sch.fallbackPowerSet) || 0);
    onSchedFbModeChange();
    schedDirty = false;
    document.getElementById('schedSaveBtn').textContent = 'Uložit časová okna EMS';
    renderSchedSlots();

    document.getElementById('socMinOnInp').value = (t.battery.socUnderMinOnGridPct !== null && t.battery.socUnderMinOnGridPct !== undefined) ? String(t.battery.socUnderMinOnGridPct) : '15';
    document.getElementById('socMinOffInp').value = (t.battery.socUnderMinOffGridPct !== null && t.battery.socUnderMinOffGridPct !== undefined) ? String(t.battery.socUnderMinOffGridPct) : '10';
    document.getElementById('forceStartInp').value = (t.battery.forceChargeStartSocPct !== null && t.battery.forceChargeStartSocPct !== undefined) ? Number(t.battery.forceChargeStartSocPct).toFixed(1) : '5.0';
    document.getElementById('forceStopInp').value = (t.battery.forceChargeStopSocPct !== null && t.battery.forceChargeStopSocPct !== undefined) ? Number(t.battery.forceChargeStopSocPct).toFixed(1) : '10.0';

    setFastChgEnabled(!!t.battery.fastChargeEnabled);
    document.getElementById('fcStopSocInp').value = String(t.battery.fastChargeStopSocPct ?? 100);
    document.getElementById('fcPwrPctInp').value = String(t.battery.fastChargePowerPct ?? 100);

    document.getElementById('batChgInp').value = (t.battery.inverterChargeCurrentMax !== null && t.battery.inverterChargeCurrentMax !== undefined) ? Number(t.battery.inverterChargeCurrentMax).toFixed(1) : '25.0';
    document.getElementById('batDisInp').value = (t.battery.inverterDischargeCurrentMax !== null && t.battery.inverterDischargeCurrentMax !== undefined) ? Number(t.battery.inverterDischargeCurrentMax).toFixed(1) : '25.0';
    document.getElementById('batVoltInp').value = (t.battery.inverterChargeVoltageMax !== null && t.battery.inverterChargeVoltageMax !== undefined) ? Number(t.battery.inverterChargeVoltageMax).toFixed(1) : '';

    setPlEnabled(!!t.ems.exportLimitEnabled);
    document.getElementById('plWattsInp').value = String(t.ems.exportLimitWatts ?? 0);
  } else if(!schedDirty && t.ems.schedule){
    schedEnabledState = !!t.ems.schedule.enabled;
    document.getElementById('schedEnOn').className = schedEnabledState ? 'on' : '';
    document.getElementById('schedEnOff').className = !schedEnabledState ? 'on' : '';
    renderSchedTimeline();
  }

  document.getElementById('emsCurrentBadge').innerHTML =
    `Aktuálně v měniči: <strong>${t.ems.modeName} (${t.ems.modeHex})</strong> · <strong>${t.ems.powerSet} W</strong>`;

  const sch = t.ems.schedule;
  if(sch){
    document.getElementById('schedClockBadge').textContent = `Čas serveru: ${sch.serverLocalTime || '–'}${sch.writeCount > 0 ? ' · #' + sch.writeCount : ''}`;
    const sb = document.getElementById('schedStatusBadge');
    if(sch.enabled){
      sb.style.background = 'var(--ok-bg)';
      sb.style.borderColor = 'var(--ok-border)';
      sb.style.color = 'var(--ok-fg)';
      sb.textContent = sch.activeWindowLabel
        ? `Aktivní okno: ${sch.activeWindowLabel}${sch.socGuardTriggered ? ' (dosažen SoC → výchozí)' : ''}`
        : `Mimo okna → ${sch.effectiveModeName || 'Auto'}`;
    } else {
      sb.style.background = 'var(--surface)';
      sb.style.borderColor = 'var(--border)';
      sb.style.color = 'var(--muted)';
      sb.textContent = 'Plánovač vypnut';
    }
  }

  const sOnTxt = (t.battery.socUnderMinOnGridPct !== null && t.battery.socUnderMinOnGridPct !== undefined)
    ? `${t.battery.socUnderMinOnGridPct} % (DoD ${100 - t.battery.socUnderMinOnGridPct} %)` : '–';
  const sOffTxt = (t.battery.socUnderMinOffGridPct !== null && t.battery.socUnderMinOffGridPct !== undefined)
    ? `${t.battery.socUnderMinOffGridPct} %` : '–';
  document.getElementById('socCurrentBadge').innerHTML =
    `Aktuální SoC: <strong>${t.battery.soc !== null && t.battery.soc !== undefined ? t.battery.soc + ' %' : '–'}</strong> · On-Grid Min: <strong>${sOnTxt}</strong> · Off-Grid Min: <strong>${sOffTxt}</strong>`;
  document.getElementById('fastChgBadge').textContent = t.battery.fastChargeEnabled === null || t.battery.fastChargeEnabled === undefined
    ? '47545: –'
    : (t.battery.fastChargeEnabled ? `Aktivní → ${t.battery.fastChargeStopSocPct ?? 100} %` : `Vypnuto (cíl ${t.battery.fastChargeStopSocPct ?? 100} %)`);
  updateSocLimBtnState();

  const cLim = (t.battery.inverterChargeCurrentMax !== null && t.battery.inverterChargeCurrentMax !== undefined) ? Number(t.battery.inverterChargeCurrentMax).toFixed(1) + ' A' : '–';
  const dLim = (t.battery.inverterDischargeCurrentMax !== null && t.battery.inverterDischargeCurrentMax !== undefined) ? Number(t.battery.inverterDischargeCurrentMax).toFixed(1) + ' A' : '–';
  const vLim = (t.battery.inverterChargeVoltageMax !== null && t.battery.inverterChargeVoltageMax !== undefined) ? ' · Umax ' + Number(t.battery.inverterChargeVoltageMax).toFixed(1) + ' V' : '';
  document.getElementById('batLimCurrentBadge').textContent = `Nab. ${cLim} · Vyb. ${dLim}${vLim}`;
  document.getElementById('bmsChgHint').textContent = `BMS: ${t.battery.bmsMaxChargeCurrent ?? '–'} A`;
  document.getElementById('bmsDisHint').textContent = `BMS: ${t.battery.bmsMaxDischargeCurrent ?? '–'} A`;
  updateBatLimBtnState();

  document.getElementById('plCurrentBadge').textContent = t.ems.exportLimitEnabled
    ? `Aktivní · max. přetok ${t.ems.exportLimitWatts ?? 0} W`
    : 'Vypnuto (bez omezení přetoku)';
  updatePlBtnState();

  const kaEl = document.getElementById('emsKaBadge');
  const ka = t.ems.keepAlive;
  if(ka && ka.active){
    kaEl.style.display = 'block';
    const hex = '0x' + Number(ka.modeCode).toString(16).toUpperCase().padStart(4, '0');
    kaEl.innerHTML = `<span class="mono" style="font-size:12px;background:var(--ok-bg);border:1px solid var(--ok-border);color:var(--ok-fg);padding:5px 10px;border-radius:8px;display:inline-flex;align-items:center;gap:8px">Keep-Alive aktivní: ${hex} · ${ka.powerSet} W (#${ka.writeCount}) <button type="button" onclick="stopKeepAlive()" style="background:none;border:0;color:var(--ok-fg);text-decoration:underline;font-weight:700;cursor:pointer;font-size:12px">Zastavit</button></span>`;
  } else {
    kaEl.style.display = 'none';
    kaEl.innerHTML = '';
  }
}

function renderDashboard(t){
  updateEmsStatusFromTelemetry(t);

  const effMeter = invertCt ? -t.meterTotalActivePower : t.meterTotalActivePower;
  const pvOn = t.ppvTotal > 25;
  const batDir = t.battery.direction;
  const batOn = (batDir==='charging' || batDir==='discharging') && t.battery.absPower > 25;
  const expOn = t.meterConnected && effMeter > 25;
  const impOn = t.meterConnected && effMeter < -25;
  const loadOn = t.totalLoadPower > 20;

  const impW = impOn ? Math.abs(effMeter) : 0;
  const selfPct = t.totalLoadPower > 0 ? Math.max(0, Math.min(100, Math.round(((t.totalLoadPower - impW)/t.totalLoadPower)*100))) : 100;

  const avgInvV = (t.inverterPhases.reduce((a,b)=>a+b.voltage,0)/3).toFixed(1);
  const sumInvI = t.inverterPhases.reduce((a,b)=>a+b.current,0).toFixed(1);
  const avgMetV = (t.meterPhases.reduce((a,b)=>a+b.voltage,0)/3).toFixed(1);
  const sumMetI = t.meterPhases.reduce((a,b)=>a+b.current,0).toFixed(1);

  const soc = t.battery.soc;
  const socBar = soc !== null ? `<div class="bar-bg"><div class="bar-fg" style="width:${Math.max(2,soc)}%;background:${soc<=15?'#ef4444':(batDir==='charging'?'#06b6d4':'#10b981')}"></div></div>` : '';

  let chartHtml = '<div class="muted" style="padding:24px;text-align:center">Sbírám vzorky pro graf v reálném čase...</div>';
  if(historyPts.length >= 2){
    const W=880, H=140, P=12;
    const mx = Math.max(1000, ...historyPts.map(p=>Math.max(p.pv, p.load, p.bat)));
    const pts = fn => historyPts.map((p,i)=>`${((i/(historyPts.length-1))*W).toFixed(1)},${(H-P-(fn(p)/mx)*(H-P*2)).toFixed(1)}`).join(' ');
    chartHtml = `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:145px;background:var(--surface-sub);border:1px solid var(--border);border-radius:8px" preserveAspectRatio="none">
      <line x1="0" y1="${H/2}" x2="${W}" y2="${H/2}" stroke="var(--svg-track)" stroke-dasharray="4 4"/>
      <polyline fill="none" stroke="#10b981" stroke-width="2.2" points="${pts(p=>p.pv)}"/>
      <polyline fill="none" stroke="#3b82f6" stroke-width="2" points="${pts(p=>p.load)}"/>
      <polyline fill="none" stroke="#f59e0b" stroke-width="1.8" stroke-dasharray="5 3" points="${pts(p=>p.bat)}"/>
    </svg>`;
  }

  const tempRow = (lbl, val) => {
    const vTxt = val !== null && val !== undefined ? val.toFixed(1) + ' °C' : '–';
    const w = val !== null && val !== undefined ? Math.max(4, Math.min(100, Math.round((val/85)*100))) : 0;
    const col = val >= 65 ? '#ef4444' : (val >= 50 ? '#f59e0b' : 'var(--temp-norm)');
    return `<div style="margin-top:8px"><div class="row-bar" style="font-size:12px"><span class="muted">${lbl}</span><strong class="mono">${vTxt}</strong></div><div class="bar-bg" style="height:4px;margin-top:4px"><div class="bar-fg" style="width:${w}%;background:${col}"></div></div></div>`;
  };

  const cLimTxt = (t.battery.inverterChargeCurrentMax !== null && t.battery.inverterChargeCurrentMax !== undefined) ? Number(t.battery.inverterChargeCurrentMax).toFixed(1) + ' A' : '–';
  const dLimTxt = (t.battery.inverterDischargeCurrentMax !== null && t.battery.inverterDischargeCurrentMax !== undefined) ? Number(t.battery.inverterDischargeCurrentMax).toFixed(1) + ' A' : '–';

  const isSnCopied = Date.now() < snCopiedUntil;
  const safeSnAttr = String(t.sn || '').replace(/[^A-Za-z0-9_-]/g, '');

  // 1) Horní detail měniče + Schéma toku energie
  document.getElementById('flowRoot').innerHTML = `
    <div class="card">
      <div class="pad row-bar" style="border-bottom:1px solid var(--border)">
        <div>
          <div style="display:flex;align-items:baseline;gap:10px;flex-wrap:wrap">
            <span style="font-size:20px;font-weight:700">Detail měniče: ${t.externalModel || t.model}</span>
            <button type="button" class="sn-copy-btn" onclick="copySn('${safeSnAttr}')" title="Kliknutím zkopírujete sériové číslo ${safeSnAttr}">
              <span>SN ${t.sn}</span>
              ${isSnCopied ? '<span class="sn-copy-ok">✓ zkopírováno</span>' : '<span class="sn-copy-hint">kopírovat</span>'}
            </button>
            ${t.ratedPower ? `<span class="muted mono">· ${(t.ratedPower/1000).toFixed(1)} kW</span>` : ''}
          </div>
          <div class="muted mono" style="margin-top:4px">
            <span class="ok" style="font-family:var(--sans)">${t.workModeLabel} (${t.workModeHex})</span> · ${t.ip}:${t.port} · Slave ID 247 · Čteno ${new Date(t.timestamp).toLocaleTimeString('cs-CZ')}
          </div>
        </div>
        <div style="display:flex;align-items:center;gap:8px;flex-wrap:wrap">
          <button class="btn btn-sec" onclick="toggleCt()">CT Meteru: ${invertCt ? 'Invertováno' : 'Standard GoodWe'}</button>
          <button class="btn btn-sec" onclick="loadTelemetry()">Číst nyní</button>
          <button class="btn btn-sec" onclick="closeDetail()">Skrýt detail ×</button>
        </div>
      </div>

      <div class="pad">
        <div class="row-bar" style="margin-bottom:14px">
          <div style="font-weight:600;font-size:15px">Schéma okamžitého toku energie (PV · BAT · Střídač · Síť · Dům)</div>
          <div class="muted mono">Soběstačnost: <strong style="color:var(--text)">${selfPct} %</strong> · EMS: <strong style="color:var(--text)">${t.ems.modeName} (${t.ems.powerSet} W)</strong></div>
        </div>

        <div class="topology">
          <svg viewBox="0 0 1000 320" class="svg-lines" style="position:absolute;inset:0;width:100%;height:100%;pointer-events:none;z-index:1" preserveAspectRatio="none">
            <path d="M 330 78 C 395 78, 395 148, 435 148" fill="none" stroke="var(--svg-track)" stroke-width="2.5"/>
            ${pvOn ? '<path d="M 330 78 C 395 78, 395 148, 435 148" fill="none" stroke="#10b981" stroke-width="3" class="ff"/>' : ''}
            <path d="M 330 242 C 395 242, 395 175, 435 175" fill="none" stroke="var(--svg-track)" stroke-width="2.5"/>
            ${batOn && batDir==='discharging' ? '<path d="M 330 242 C 395 242, 395 175, 435 175" fill="none" stroke="#f59e0b" stroke-width="3" class="ff"/>' : ''}
            ${batOn && batDir==='charging' ? '<path d="M 330 242 C 395 242, 395 175, 435 175" fill="none" stroke="#06b6d4" stroke-width="3" class="fr"/>' : ''}
            <path d="M 565 148 C 605 148, 605 78, 670 78" fill="none" stroke="var(--svg-track)" stroke-width="2.5"/>
            ${expOn ? '<path d="M 565 148 C 605 148, 605 78, 670 78" fill="none" stroke="#10b981" stroke-width="3" class="ff"/>' : ''}
            ${impOn ? '<path d="M 565 148 C 605 148, 605 78, 670 78" fill="none" stroke="#ef4444" stroke-width="3" class="fr"/>' : ''}
            <path d="M 565 175 C 605 175, 605 242, 670 242" fill="none" stroke="var(--svg-track)" stroke-width="2.5"/>
            ${loadOn ? '<path d="M 565 175 C 605 175, 605 242, 670 242" fill="none" stroke="#3b82f6" stroke-width="3" class="ff"/>' : ''}
          </svg>

          <div style="display:flex;flex-direction:column;gap:16px">
            <div class="node">
              <div class="row-bar"><strong style="font-size:12px">Fotovoltaika (PV)</strong><span class="muted mono">Dnes ${t.eDay.toFixed(1)} kWh</span></div>
              <div class="row-bar"><span class="big">${fmtW(t.ppvTotal)}</span><span class="ok" style="font-size:12px">${pvOn?'Výroba → DC':'Klid'}</span></div>
              <div style="border-top:1px solid var(--border);padding-top:8px;font-size:12px" class="mono">
                ${t.pvStrings.map(s=>`<div class="row-bar" style="margin-top:3px"><span>PV${s.id}</span><span>${s.voltage.toFixed(1)} V · ${s.current.toFixed(1)} A · <strong>${s.power} W</strong></span></div>`).join('')}
              </div>
            </div>

            <div class="node">
              <div class="row-bar"><strong style="font-size:12px">Baterie &amp; BMS</strong><strong class="mono" style="font-size:12px">${soc!==null ? 'SoC '+soc+' %' : 'Bez BMS'}</strong></div>
              ${socBar}
              <div class="row-bar"><span class="big">${fmtW(t.battery.absPower)}</span><span class="${batDir==='charging'?'cyan':(batDir==='discharging'?'warn':'muted')}" style="font-size:12px">${t.battery.modeLabel}</span></div>
              <div class="row-bar muted mono" style="border-top:1px solid var(--border);padding-top:8px">
                <span>${t.battery.voltage.toFixed(1)} V · ${Math.abs(t.battery.current).toFixed(1)} A</span>
                <span>${t.temperatures.bms!==null ? t.temperatures.bms.toFixed(1)+' °C' : ''}${t.battery.soh!==null ? ' · SoH '+t.battery.soh+' %' : ''}</span>
              </div>
            </div>
          </div>

          <div style="display:flex;align-items:center">
            <div class="core">
              <div class="row-bar"><strong class="trunc" style="font-size:13px">${t.externalModel || t.model}</strong><span class="mono" style="font-size:11px;color:#34d399;flex-shrink:0">${t.workModeHex}</span></div>
              <div style="margin:14px 0">
                <div style="font-size:11px;color:#94a3b8">Celkový AC výkon střídače</div>
                <div class="big" style="color:#fff;margin-top:2px">${fmtW(t.totalInverterPower)}</div>
              </div>
              <div style="border-top:1px solid #1e293b;padding-top:10px;font-size:12px;color:#cbd5e1" class="mono">
                <div class="row-bar"><span>3f AC průměr</span><span>${avgInvV} V · ${sumInvI} A</span></div>
                <div class="row-bar" style="margin-top:4px"><span>Frekvence</span><span>${(t.inverterPhases[0]?.frequency||50).toFixed(2)} Hz</span></div>
                <div class="row-bar" style="margin-top:4px"><span>Chladič / Modul</span><span>${t.temperatures.radiator??'–'} / ${t.temperatures.module??'–'} °C</span></div>
              </div>
            </div>
          </div>

          <div style="display:flex;flex-direction:column;gap:16px">
            <div class="node">
              <div class="row-bar"><strong style="font-size:12px">Distribuční síť (Smart Meter)</strong><span class="muted mono">${t.meterConnected?'Aktivní':'Nepřipojen'}</span></div>
              <div class="row-bar"><span class="big">${t.meterConnected ? fmtW(effMeter) : '–'}</span><span class="${expOn?'ok':(impOn?'bad':'muted')}" style="font-size:12px">${!t.meterConnected?'Bez měření':(expOn?'Dodávka do sítě':(impOn?'Odběr ze sítě':'Vyrovnáno'))}</span></div>
              <div class="row-bar muted mono" style="border-top:1px solid var(--border);padding-top:8px">
                <span>${avgMetV} V · ${sumMetI} A</span>
                <span>R:${t.meterPhases[0].activePower} S:${t.meterPhases[1].activePower} T:${t.meterPhases[2].activePower} W</span>
              </div>
            </div>

            <div class="node">
              <div class="row-bar"><strong style="font-size:12px">Spotřeba domu (AC + Back-Up)</strong><span class="muted mono">35171 + 35169</span></div>
              <div class="row-bar"><span class="big">${fmtW(t.totalLoadPower)}</span><span style="font-size:12px;color:var(--blue);font-weight:600">Vlastní krytí ${selfPct} %</span></div>
              <div class="row-bar muted mono" style="border-top:1px solid var(--border);padding-top:8px">
                <span>On-Grid: <strong style="color:var(--text)">${t.onGridLoadPower} W</strong></span>
                <span>Back-Up: <strong style="color:var(--text)">${t.backupLoadPower} W</strong></span>
              </div>
            </div>
          </div>
        </div>
      </div>
    </div>
  `;

  // 2) ZÁLOŽKA 1 (VÝCHOZÍ): Aktuální EMS mode, Asymetrie, Teploty & Energetická bilance + Graf
  const schedLine = (t.ems.schedule && t.ems.schedule.enabled)
    ? `<br/>Časová okna: <strong class="ok">${t.ems.schedule.activeWindowLabel || 'Mimo okna (výchozí)'}</strong>`
    : '';
  const minSocLine = `<br/>Min. SoC On/Off-Grid: <strong style="color:var(--text)">${t.battery.socUnderMinOnGridPct ?? '–'} % / ${t.battery.socUnderMinOffGridPct ?? '–'} %</strong>`;

  document.getElementById('tabPane_overview').innerHTML = `
    <div class="grid4" style="margin-bottom:20px">
      <div style="display:flex;flex-direction:column;justify-content:space-between;gap:10px">
        <div>
          <div class="row-bar"><strong style="font-size:12px">Aktuální EMS Mode</strong><span class="muted mono">Reg ${t.ems.sourceRegister} · ${t.ems.modeHex}</span></div>
          <div style="font-size:18px;font-weight:700;margin:6px 0 4px">${t.ems.modeName}</div>
          <div class="muted">${t.ems.modeLabelCs}</div>
        </div>
        <div class="mono muted" style="padding-top:8px;border-top:1px solid var(--border-sub)">
          EMS Power Set: <strong style="color:var(--text)">${t.ems.powerSet} W</strong><br/>
          ${t.ems.modeFormula}
          ${t.ems.fallbackModeLabel ? `<br/>Fallback 47505: ${t.ems.fallbackModeLabel}` : ''}
          ${schedLine}
          <div style="margin-top:6px"><button type="button" onclick="switchDetailTab('settings')" style="background:none;border:0;padding:0;color:var(--sel-border);font-weight:700;font-size:12px;cursor:pointer;font-family:var(--sans)">Změnit EMS a časová okna v Nastavení →</button></div>
        </div>
      </div>
      <div style="display:flex;flex-direction:column;justify-content:space-between;gap:10px">
        <div>
          <div class="row-bar"><strong style="font-size:12px">Asymetrie &amp; Limity</strong><span class="muted mono">45264 · 47509 · 45356</span></div>
          <div style="font-size:18px;font-weight:700;margin:6px 0 4px">${t.ems.unbalancedOutputEnabled===null?'Neuvedeno':(t.ems.unbalancedOutputEnabled?'Asymetrický 3f výstup':'Symetrický 3f výstup')}</div>
          <div class="muted">${t.ems.unbalancedOutputEnabled ? 'Střídač dorovnává zátěž jednotlivých fází R/S/T.' : 'Střídač dělí výkon rovnoměrně po třetinách do R/S/T.'}</div>
        </div>
        <div class="mono muted" style="padding-top:8px;border-top:1px solid var(--border-sub)">
          Power Limit: <strong style="color:var(--text)">${t.ems.exportLimitEnabled ? 'Aktivní ('+(t.ems.exportLimitWatts??0)+' W)' : 'Vypnuto'}</strong>
          ${minSocLine}<br/>
          Proud bat. (45353/55): <strong style="color:var(--text)">${cLimTxt} / ${dLimTxt}</strong>
        </div>
      </div>
      <div>
        <strong style="font-size:12px">Teplotní čidla (°C)</strong>
        ${tempRow('Modul IGBT (35175)', t.temperatures.module)}
        ${tempRow('Chladič (35176)', t.temperatures.radiator)}
        ${tempRow('Vnitřní vzduch (35174)', t.temperatures.air)}
        ${tempRow('Baterie BMS (37003)', t.temperatures.bms)}
      </div>
      <div>
        <strong style="font-size:12px">Energetická bilance</strong>
        <div class="mono" style="font-size:12px;margin-top:8px">
          <div class="row-bar" style="padding:5px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Dnes FVE (E-Day)</span><strong>${t.eDay.toFixed(1)} kWh</strong></div>
          <div class="row-bar" style="padding:5px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Celkem FVE (E-Total)</span><strong>${t.eTotal.toFixed(1)} kWh</strong></div>
          <div class="row-bar" style="padding:5px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Dodáno do sítě (Sell)</span><strong class="ok">${t.meterEnergySellKwh??'–'} kWh</strong></div>
          <div class="row-bar" style="padding:5px 0"><span class="muted" style="font-family:var(--sans)">Odebráno ze sítě (Buy)</span><strong>${t.meterEnergyBuyKwh??'–'} kWh</strong></div>
        </div>
      </div>
    </div>

    <div class="subcard pad">
      <div class="row-bar" style="margin-bottom:10px">
        <strong style="font-size:14px">Průběh výkonů v čase</strong>
        <div class="muted" style="display:flex;gap:14px">
          <span class="ok">— Výroba FVE</span>
          <span style="color:var(--blue);font-weight:600">— Spotřeba domu</span>
          <span class="warn">-- Baterie</span>
        </div>
      </div>
      ${chartHtml}
    </div>
  `;

  // 3) ZÁLOŽKA 2: Smart Meter & AC výstup po fázích R/S/T
  document.getElementById('tabPane_meter_ac').innerHTML = `
    <div class="grid2">
      <div class="subcard pad">
        <div class="row-bar" style="margin-bottom:10px">
          <strong style="font-size:15px">Smart Meter po fázích R / S / T (36019–36057)</strong>
          <span class="muted mono">+ dodávka · − odběr</span>
        </div>
        <div style="overflow-x:auto">
          <table>
            <thead><tr><th>Fáze</th><th class="r">Napětí</th><th class="r">Proud</th><th class="r">Činný výkon</th><th>Směr</th><th class="r">Var / VA</th><th class="r">cos φ</th></tr></thead>
            <tbody>
              ${t.meterPhases.map(mp=>{
                const p = invertCt ? -mp.activePower : mp.activePower;
                const d = p > 15 ? '<span class="ok">Dodávka</span>' : (p < -15 ? '<span class="bad">Odběr</span>' : '<span class="muted">0 W</span>');
                return `<tr><td style="font-family:var(--sans);font-weight:600">${mp.phaseLabel}</td><td class="r">${mp.voltage.toFixed(1)} V</td><td class="r">${mp.current.toFixed(1)} A</td><td class="r"><strong>${p>0?'+'+p:p} W</strong></td><td style="font-family:var(--sans)">${d}</td><td class="r">${mp.reactivePower} / ${mp.apparentPower}</td><td class="r">${mp.powerFactor.toFixed(2)}</td></tr>`;
              }).join('')}
            </tbody>
            <tfoot>
              <tr><td style="font-family:var(--sans)">Celkem 3f (36025)</td><td class="r">${avgMetV} V ø</td><td class="r">${sumMetI} A</td><td class="r">${effMeter>0?'+'+effMeter:effMeter} W</td><td style="font-family:var(--sans)">${effMeter>20?'Dodávka':(effMeter<-20?'Odběr':'Vyrovnáno')}</td><td class="r">${t.meterTotalReactivePower} / ${t.meterTotalApparentPower}</td><td class="r">–</td></tr>
            </tfoot>
          </table>
        </div>
      </div>

      <div class="subcard pad">
        <div class="row-bar" style="margin-bottom:10px">
          <strong style="font-size:15px">AC Výstup střídače po fázích R / S / T (35121–35143)</strong>
          <span class="muted mono">Jalový ${t.acReactivePower} Var · ${t.acApparentPower} VA</span>
        </div>
        <div style="overflow-x:auto">
          <table>
            <thead><tr><th>Fáze střídače</th><th class="r">Napětí</th><th class="r">Proud</th><th class="r">Frekvence</th><th class="r">Činný výkon</th></tr></thead>
            <tbody>
              ${t.inverterPhases.map(ip=>`<tr><td style="font-family:var(--sans);font-weight:600">${ip.phaseLabel}</td><td class="r">${ip.voltage.toFixed(1)} V</td><td class="r">${ip.current.toFixed(1)} A</td><td class="r">${ip.frequency.toFixed(2)} Hz</td><td class="r"><strong>${ip.activePower} W</strong></td></tr>`).join('')}
            </tbody>
            <tfoot>
              <tr><td style="font-family:var(--sans)">Souhrn AC (35137)</td><td class="r">${avgInvV} V ø</td><td class="r">${sumInvI} A</td><td class="r">${(t.inverterPhases[0]?.frequency||50).toFixed(2)} Hz</td><td class="r">${t.totalInverterPower} W</td></tr>
            </tfoot>
          </table>
        </div>
      </div>
    </div>
  `;

  // 4) ZÁLOŽKA 3: FVE Stringy & Baterie BMS
  document.getElementById('tabPane_pv_bms').innerHTML = `
    <div class="grid-pv">
      <div class="subcard pad">
        <div class="row-bar" style="margin-bottom:10px">
          <strong style="font-size:15px">Fotovoltaické DC vstupy a MPPT sledovače</strong>
          <span class="muted mono">Celkem PV: ${t.ppvTotal} W</span>
        </div>
        <div style="overflow-x:auto">
          <table>
            <thead><tr><th>Vstup</th><th class="r">DC Napětí</th><th class="r">Proud stringu</th><th class="r">Proud MPPT</th><th class="r">Výkon MPPT</th><th class="r">Podíl</th></tr></thead>
            <tbody>
              ${t.pvStrings.map(pv => {
                const sh = t.ppvTotal > 0 ? Math.round((pv.power / t.ppvTotal) * 100) : 0;
                return `<tr><td style="font-family:var(--sans);font-weight:600">${pv.label}</td><td class="r">${pv.voltage.toFixed(1)} V</td><td class="r">${pv.current.toFixed(1)} A</td><td class="r">${pv.mpptCurrent !== null && pv.mpptCurrent !== undefined ? pv.mpptCurrent.toFixed(1) + ' A' : '–'}</td><td class="r"><strong>${pv.power} W</strong></td><td class="r">${sh} %</td></tr>`;
              }).join('')}
            </tbody>
          </table>
        </div>
      </div>

      <div class="subcard pad">
        <div class="row-bar" style="margin-bottom:10px">
          <strong style="font-size:15px">Detail Baterie, BMS1 &amp; Limitů střídače</strong>
          <span class="muted mono">Režim 35184: ${t.battery.modeCode}</span>
        </div>
        <div class="mono" style="font-size:12px">
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Stav nabití SoC / Kondice SoH</span><strong>${t.battery.soc ?? '–'} % / ${t.battery.soh ?? '–'} %</strong></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Jmenovitá kapacita (37076)</span><strong>${t.battery.ratedCapacityKwh !== null && t.battery.ratedCapacityKwh !== undefined ? t.battery.ratedCapacityKwh + ' kWh' : 'Neuvedeno'}</strong></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">DC Napětí / Proud baterie</span><strong>${t.battery.voltage.toFixed(1)} V · ${t.battery.current.toFixed(1)} A</strong></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Proudové limity BMS (37004/05)</span><span>${t.battery.bmsMaxChargeCurrent ?? '–'} A / ${t.battery.bmsMaxDischargeCurrent ?? '–'} A</span></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Limity proudu v měniči (45353/55)</span><strong>${cLimTxt} / ${dLimTxt}</strong></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Min. SoC On-Grid / Off-Grid (45356/58)</span><strong>${t.battery.socUnderMinOnGridPct ?? '–'} % / ${t.battery.socUnderMinOffGridPct ?? '–'} %</strong></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Nouzové dobíjení Start / Stop (47531/32)</span><span>${t.battery.forceChargeStartSocPct ?? '–'} % → ${t.battery.forceChargeStopSocPct ?? '–'} %</span></div>
          <div class="row-bar" style="padding:8px 0;border-bottom:1px solid var(--border-sub)"><span class="muted" style="font-family:var(--sans)">Rychlé nabíjení &amp; Stop SoC (47545/46)</span><span>${t.battery.fastChargeEnabled===null||t.battery.fastChargeEnabled===undefined ? '–' : (t.battery.fastChargeEnabled ? 'Zapnuto → ' + (t.battery.fastChargeStopSocPct??100) + ' %' : 'Vypnuto (cíl ' + (t.battery.fastChargeStopSocPct??100) + ' %)')}</span></div>
          <div class="row-bar" style="padding:8px 0"><span class="muted" style="font-family:var(--sans)">Max výkon nab. / vyb. (33001/04)</span><span>${t.battery.maxChargePowerLimit ?? '–'} W / ${t.battery.maxDischargePowerLimit ?? '–'} W</span></div>
        </div>
      </div>
    </div>
  `;

  // 5) ZÁLOŽKA 5: Statistika Modbus TCP paketů + Surové vyčtené Modbus TCP registry (HEX)
  const ps = t.packetStats;
  let pktHtml = '';
  if(ps){
    const totAtt = Math.max(1, (ps.sentPackets || 0) + (ps.connErrorPackets || 0));
    const okW = ((ps.okPackets || 0) / totAtt) * 100;
    const excW = ((ps.exceptionPackets || 0) / totAtt) * 100;
    const failW = ((ps.failedTotal || 0) / totAtt) * 100;
    const delivCls = ps.deliveryRatePct >= 98 ? 'ok' : (ps.deliveryRatePct >= 90 ? 'warn' : 'bad');
    const rttTxt = ps.lastRttMs !== null && ps.lastRttMs !== undefined
      ? `${ps.lastRttMs.toFixed(1)} ms` + (ps.avgRttMs !== null ? ` (ø ${ps.avgRttMs.toFixed(1)} ms · max ${ps.maxRttMs !== null ? ps.maxRttMs.toFixed(1) : '–'} ms)` : '')
      : '–';
    const errRows = (ps.recentErrors || []).slice(0, 6).map(ev => {
      const tmEv = new Date(ev.timestamp).toLocaleTimeString('cs-CZ');
      const clsEv = ev.kind === 'exception' ? 'warn' : 'bad';
      const regEv = ev.register > 0 ? ` · reg ${ev.register} (${ev.count}×)` : '';
      return `<div class="row-bar mono" style="padding:4px 0;border-bottom:1px solid var(--border-sub);font-size:11px"><span class="muted">${tmEv} · FC ${ev.fc}${regEv}</span><span class="${clsEv}">${ev.detail}</span></div>`;
    }).join('');

    pktHtml = `
      <div class="subcard pad" style="background:var(--surface-sub);margin-bottom:20px;display:flex;flex-direction:column;gap:14px">
        <div class="row-bar">
          <div>
            <strong style="font-size:14px">Statistika komunikace a doručení Modbus TCP paketů (${t.ip}:${t.port})</strong>
            <div class="muted" style="margin-top:2px">Poměr správných rámců vůči vypadlým (timeout), neúplným / poškozeným a chybám TCP spojení · od <span class="mono">${new Date(ps.since).toLocaleTimeString('cs-CZ')}</span></div>
          </div>
          <div style="display:flex;align-items:center;gap:10px;flex-wrap:wrap">
            <span class="mono muted" style="font-size:12px">Odezva: <strong style="color:var(--text)">${rttTxt}</strong></span>
            <button type="button" class="btn btn-sec" onclick="resetPacketStats()">Vynulovat statistiku</button>
          </div>
        </div>

        <div>
          <div class="row-bar mono" style="font-size:12px;margin-bottom:6px">
            <span class="muted">Odesláno dotazů: <strong style="color:var(--text)">${ps.sentPackets}</strong> · Spolehlivost spojení: <strong class="${delivCls}">${ps.deliveryRatePct.toFixed(1)} %</strong></span>
            <span class="muted">Správné: ${ps.okPackets} · Výpadky/chyby sítě: ${ps.failedTotal} · Nepodporované reg. (0x83): ${ps.exceptionPackets}</span>
          </div>
          <svg viewBox="0 0 100 6" preserveAspectRatio="none" style="width:100%;height:8px;border-radius:99px;overflow:hidden;background:var(--bar-bg);display:block">
            ${okW > 0 ? `<rect x="0" y="0" width="${okW}" height="6" fill="#10b981"/>` : ''}
            ${excW > 0 ? `<rect x="${okW}" y="0" width="${excW}" height="6" fill="#f59e0b"/>` : ''}
            ${failW > 0 ? `<rect x="${okW + excW}" y="0" width="${failW}" height="6" fill="#ef4444"/>` : ''}
          </svg>
        </div>

        <div class="pkt-grid">
          <div class="pkt-kpi">
            <div class="muted" style="font-size:11px">Správné pakety (OK)</div>
            <div class="mono ok" style="font-size:18px;font-weight:700;margin:3px 0">${ps.okPackets.toLocaleString('cs-CZ')}</div>
            <div class="muted" style="font-size:11px">Platná MBAP + data (${ps.cleanReadRatePct.toFixed(1)} %)</div>
          </div>
          <div class="pkt-kpi">
            <div class="muted" style="font-size:11px">Neodpovědělo (Timeout)</div>
            <div class="mono ${ps.timeoutPackets>0?'bad':''}" style="font-size:18px;font-weight:700;margin:3px 0">${ps.timeoutPackets.toLocaleString('cs-CZ')}</div>
            <div class="muted" style="font-size:11px">Ztracený dotaz nebo odpověď</div>
          </div>
          <div class="pkt-kpi">
            <div class="muted" style="font-size:11px">Nedorazilo v pořádku</div>
            <div class="mono ${ps.corruptPackets>0?'bad':''}" style="font-size:18px;font-weight:700;margin:3px 0">${ps.corruptPackets.toLocaleString('cs-CZ')}</div>
            <div class="muted" style="font-size:11px">Neúplný rámec / vadná hlavička</div>
          </div>
          <div class="pkt-kpi">
            <div class="muted" style="font-size:11px">Výpadky TCP spojení</div>
            <div class="mono ${ps.connErrorPackets>0?'bad':''}" style="font-size:18px;font-weight:700;margin:3px 0">${ps.connErrorPackets.toLocaleString('cs-CZ')}</div>
            <div class="muted" style="font-size:11px">Odmítnutí nebo reset portu 502</div>
          </div>
          <div class="pkt-kpi">
            <div class="muted" style="font-size:11px">Modbus výjimky (0x83/90)</div>
            <div class="mono ${ps.exceptionPackets>0?'warn':''}" style="font-size:18px;font-weight:700;margin:3px 0">${ps.exceptionPackets.toLocaleString('cs-CZ')}</div>
            <div class="muted" style="font-size:11px">Doručeno, registr nepodporován</div>
          </div>
        </div>

        ${errRows ? `<div style="border-top:1px solid var(--border);padding-top:8px"><div style="font-size:12px;font-weight:600;margin-bottom:4px">Poslední zaznamenané události na lince (${ps.recentErrors.length}):</div>${errRows}</div>` : ''}
      </div>
    `;
  }

  document.getElementById('tabPane_registers').innerHTML = `
    <div>
      ${pktHtml}
      <strong style="font-size:15px;display:block;margin-bottom:10px">Vyčtené surové Modbus TCP registry (FC 0x03 · Slave ID 247)</strong>
      <div style="overflow-x:auto">
        <table>
          <thead><tr><th>Registr</th><th>HEX</th><th>Skupina</th><th>Název</th><th>Surová HEX slova</th><th class="r">Hodnota</th></tr></thead>
          <tbody>
            ${t.rawRegisters.map(r=>`<tr><td><strong>${r.address}</strong></td><td>${r.hexAddress}</td><td>${r.category}</td><td style="font-family:var(--sans)">${r.name}</td><td>${r.rawHex}</td><td class="r"><strong>${r.decodedValue}</strong></td></tr>`).join('')}
          </tbody>
        </table>
      </div>
    </div>
  `;
}
</script>
</body>
</html>"""


class BridgeHandler(BaseHTTPRequestHandler):
    def log_message(self, fmt: str, *args) -> None:
        pass

    def _send_cors(self) -> None:
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Access-Control-Allow-Private-Network", "true")

    def _send_json(self, status: int, payload: dict) -> None:
        raw = json.dumps(payload).encode("utf-8")
        self.send_response(status)
        self._send_cors()
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def do_OPTIONS(self) -> None:
        self.send_response(204)
        self._send_cors()
        self.end_headers()

    def do_GET(self) -> None:
        if self.path == "/api/network-info":
            local_ip, subnet = get_local_subnet()
            self._send_json(200, {"localIp": local_ip, "subnet": subnet, "unitId": FIXED_UNIT_ID, "bridgeActive": True})
            return
        html_b = STANDALONE_DASHBOARD_HTML.encode("utf-8")
        self.send_response(200)
        self._send_cors()
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(html_b)))
        self.end_headers()
        self.wfile.write(html_b)

    def do_POST(self) -> None:
        length = int(self.headers.get("Content-Length", "0"))
        body = json.loads(self.rfile.read(length).decode("utf-8") or "{}") if length > 0 else {}
        try:
            if self.path == "/api/scan":
                subnet_str = body.get("subnet") or get_local_subnet()[1]
                port = int(body.get("port", 502))
                timeout = float(body.get("timeoutMs", 900)) / 1000.0
                net = ipaddress.IPv4Network(subnet_str, strict=False)
                hosts = [str(ip) for ip in net.hosts()][:254]
                devices = []
                with ThreadPoolExecutor(max_workers=64) as ex:
                    futs = [ex.submit(probe_host, ip, port, [FIXED_UNIT_ID], timeout) for ip in hosts]
                    for f in as_completed(futs):
                        devices.extend(f.result())
                devices.sort(key=lambda d: (ipaddress.IPv4Address(d["ip"]), d["port"]))
                self._send_json(200, {"scannedHosts": len(hosts), "devices": devices})
                return

            if self.path == "/api/probe":
                ip = str(body.get("ip", "")).strip()
                port = int(body.get("port", 502))
                devices = probe_host(ip, port, [FIXED_UNIT_ID], timeout=1.5)
                if not devices:
                    self._send_json(
                        404,
                        {
                            "error": f"Na adrese {ip}:{port} neodpověděl žádný měnič GoodWe na Slave ID 247. "
                            "Ověřte, že je v SolarGo povolen Modbus TCP a port 502 není blokován firewallem."
                        },
                    )
                else:
                    self._send_json(200, {"devices": devices})
                return

            if self.path == "/api/fleet-summary":
                req_devs = body.get("devices") or []
                timeout = float(body.get("timeoutMs", 1300)) / 1000.0
                summaries = {}
                if isinstance(req_devs, list) and req_devs:
                    with ThreadPoolExecutor(max_workers=min(16, len(req_devs))) as ex:
                        fut_map = {}
                        for item in req_devs[:64]:
                            ip = str(item.get("ip", "")).strip()
                            port = int(item.get("port", 502))
                            if ip:
                                fut_map[ex.submit(read_inverter_summary, ip, port, timeout)] = target_key(ip, port)
                        for fut in as_completed(fut_map):
                            summaries[fut_map[fut]] = fut.result()
                self._send_json(200, {"summaries": summaries})
                return

            if self.path == "/api/telemetry":
                ip = str(body.get("ip", "")).strip()
                port = int(body.get("port", 502))
                try:
                    data = read_telemetry(ip, port, FIXED_UNIT_ID, timeout=1.8)
                    self._send_json(200, data)
                except Exception as exc:
                    self._send_json(
                        502,
                        {
                            "ok": False,
                            "error": str(exc),
                            "packetStats": get_packet_stats_snapshot(ip, port) if ip else None,
                        },
                    )
                return

            if self.path == "/api/reset-packet-stats":
                ip = str(body.get("ip", "")).strip()
                port = int(body.get("port", 502))
                if not ip:
                    self._send_json(400, {"ok": False, "error": "Chybí IP adresa měniče."})
                    return
                self._send_json(200, {"ok": True, "packetStats": reset_packet_stats(ip, port)})
                return

            if self.path == "/api/ems-control":
                ip = str(body.get("ip", "")).strip()
                port = int(body.get("port", 502))
                action = str(body.get("action", "set"))
                key = target_key(ip, port)

                if not ip:
                    self._send_json(400, {"ok": False, "error": "Chybí IP adresa měniče."})
                    return

                if action == "stop_keepalive":
                    with _KEEPALIVE_GUARD:
                        _KEEPALIVE_JOBS.pop(key, None)
                    self._send_json(
                        200,
                        {
                            "ok": True,
                            "message": "Periodická obnova EMS příkazu (Keep-Alive) byla zastavena.",
                            "keepAlive": None,
                        },
                    )
                    return

                if action == "set_battery_limits":
                    volt_v = float(body["chargeVoltageMaxV"]) if body.get("chargeVoltageMaxV") is not None else None
                    chg_a = float(body["chargeCurrentMaxA"]) if body.get("chargeCurrentMaxA") is not None else None
                    dis_a = float(body["dischargeCurrentMaxA"]) if body.get("dischargeCurrentMaxA") is not None else None
                    soc_on = int(round(float(body["socUnderMinOnGridPct"]))) if body.get("socUnderMinOnGridPct") is not None else None
                    soc_off = int(round(float(body["socUnderMinOffGridPct"]))) if body.get("socUnderMinOffGridPct") is not None else None
                    f_start = float(body["forceChargeStartSocPct"]) if body.get("forceChargeStartSocPct") is not None else None
                    f_stop = float(body["forceChargeStopSocPct"]) if body.get("forceChargeStopSocPct") is not None else None
                    if all(x is None for x in (volt_v, chg_a, dis_a, soc_on, soc_off, f_start, f_stop)):
                        self._send_json(400, {"ok": False, "error": "Zadejte alespoň jeden platný limit baterie ke změně."})
                        return
                    bat_res = write_battery_limits_once(
                        ip, port,
                        charge_max_a=chg_a,
                        discharge_max_a=dis_a,
                        charge_volt_max_v=volt_v,
                        soc_min_ongrid_pct=soc_on,
                        soc_min_offgrid_pct=soc_off,
                        force_start_soc_pct=f_start,
                        force_stop_soc_pct=f_stop,
                        timeout=2.0,
                    )
                    self._send_json(
                        200,
                        {
                            "ok": True,
                            "message": bat_res["message"],
                            "writtenRegisters": bat_res["writtenRegisters"],
                            "skippedRegisters": bat_res["skippedRegisters"],
                        },
                    )
                    return

                if action == "set_fast_charge":
                    fc_en = bool(body.get("fastChargeEnabled", False))
                    fc_stop = int(round(float(body.get("fastChargeStopSocPct", 100))))
                    fc_pwr = int(round(float(body["fastChargePowerPct"]))) if body.get("fastChargePowerPct") is not None else None
                    fc_res = write_fast_charge_settings(ip, port, fc_en, fc_stop, power_pct=fc_pwr, timeout=2.0)
                    self._send_json(
                        200,
                        {
                            "ok": True,
                            "message": fc_res["message"],
                            "writtenRegisters": fc_res["writtenRegisters"],
                        },
                    )
                    return

                if action == "set_schedule":
                    s_enabled = bool(body.get("scheduleEnabled", False))
                    fb_mode = int(body.get("scheduleFallbackModeCode", 0x0001))
                    if fb_mode not in EMS_MODES:
                        fb_mode = 0x0001
                    fb_pwr = max(0, min(500000, int(round(float(body.get("scheduleFallbackPowerSet", 0) or 0)))))
                    s_bank = str(body.get("scheduleRegisterBank", "auto"))
                    if s_bank not in ("auto", "47511", "42000"):
                        s_bank = "auto"
                    wins_in = body.get("scheduleWindows") if isinstance(body.get("scheduleWindows"), list) else []
                    wins_clean = [sanitize_schedule_slot(w, i) for i, w in enumerate(wins_in[:24]) if isinstance(w, dict)]

                    with _SCHEDULES_GUARD:
                        prev_e = _EMS_SCHEDULES.get(key)
                        was_en = bool(prev_e and prev_e.get("enabled"))
                        _EMS_SCHEDULES[key] = {
                            "ip": ip,
                            "port": port,
                            "unitId": FIXED_UNIT_ID,
                            "enabled": s_enabled,
                            "registerBank": s_bank,
                            "fallbackModeCode": fb_mode,
                            "fallbackPowerSet": fb_pwr,
                            "windows": wins_clean,
                            "activeWindowId": None,
                            "activeWindowLabel": None,
                            "effectiveModeCode": None,
                            "effectiveModeName": None,
                            "effectivePowerSet": None,
                            "socGuardTriggered": False,
                            "writeCount": prev_e["writeCount"] if prev_e else 0,
                            "lastAppliedAt": prev_e["lastAppliedAt"] if prev_e else None,
                            "lastError": None,
                        }
                    save_schedules_to_disk()

                    if s_enabled:
                        with _KEEPALIVE_GUARD:
                            _KEEPALIVE_JOBS.pop(key, None)
                        evaluate_and_apply_schedule_key(key, force_write=True)
                    elif was_en:
                        try:
                            write_ems_registers_raw(ip, port, FIXED_UNIT_ID, fb_mode, fb_pwr, bank_pref=s_bank, timeout=2.0)
                        except Exception:
                            pass

                    st = get_schedule_status_snapshot(ip, port)
                    msg = (
                        f"Plánovač časových oken je aktivní — právě běží okno „{st['activeWindowLabel']}“ → {st['effectiveModeName']} ({st['effectivePowerSet']} W)."
                        if (s_enabled and st["activeWindowLabel"])
                        else (
                            f"Plánovač časových oken uložen a zapnut ({len([w for w in wins_clean if w['enabled']])} oken) — aktuálně mimo okna, platí výchozí režim {st['effectiveModeName'] or EMS_MODES[fb_mode][0]}."
                            if s_enabled
                            else "Plánovač časových oken uložen (automatické přepínání je vypnuto)."
                        )
                    )
                    self._send_json(200, {"ok": True, "message": msg, "schedule": st, "keepAlive": None})
                    return

                if action == "set_power_limit":
                    en = bool(body.get("exportLimitEnabled", False))
                    lim_w = int(round(float(body.get("exportLimitWatts", 0))))
                    lim_bank = str(body.get("exportLimitBank", "auto"))
                    if lim_bank not in ("auto", "47509", "42003"):
                        lim_bank = "auto"
                    pl_res = write_power_limit_once(ip, port, en, lim_w, bank_pref=lim_bank, timeout=2.0)
                    self._send_json(
                        200,
                        {
                            "ok": True,
                            "message": pl_res["message"],
                            "writtenBank": pl_res["writtenBank"],
                            "writtenRegisters": pl_res["writtenRegisters"],
                            "skippedRegisters": pl_res["skippedRegisters"],
                        },
                    )
                    return

                mode_code = int(body.get("modeCode", 0x0001))
                power_set = max(0, min(500000, int(body.get("powerSet", 0))))
                bank_pref = str(body.get("registerBank", "auto"))
                if bank_pref not in ("auto", "47511", "42000"):
                    bank_pref = "auto"
                keep_alive = bool(body.get("keepAlive", False))

                if mode_code not in EMS_MODES:
                    self._send_json(400, {"ok": False, "error": f"Nepodporovaný kód EMS režimu: {mode_code}"})
                    return

                sched_paused = False
                with _SCHEDULES_GUARD:
                    if key in _EMS_SCHEDULES and _EMS_SCHEDULES[key].get("enabled"):
                        _EMS_SCHEDULES[key]["enabled"] = False
                        _EMS_SCHEDULES[key]["activeWindowId"] = None
                        _EMS_SCHEDULES[key]["activeWindowLabel"] = None
                        sched_paused = True
                if sched_paused:
                    save_schedules_to_disk()

                res = write_ems_registers_raw(ip, port, FIXED_UNIT_ID, mode_code, power_set, bank_pref=bank_pref, timeout=2.0)
                ems_name = EMS_MODES[mode_code][0]
                mode_hex = f"0x{mode_code:04X}"

                with _KEEPALIVE_GUARD:
                    if keep_alive and mode_code != 0x0001:
                        _KEEPALIVE_JOBS[key] = {
                            "active": True,
                            "ip": ip,
                            "port": port,
                            "unitId": FIXED_UNIT_ID,
                            "modeCode": mode_code,
                            "powerSet": res["writtenPower"],
                            "registerBank": res["writtenBank"],
                            "intervalSec": int(KEEPALIVE_INTERVAL_SEC),
                            "writeCount": 1,
                            "lastRefreshAt": datetime.now(timezone.utc).isoformat(),
                            "lastError": None,
                        }
                    else:
                        _KEEPALIVE_JOBS.pop(key, None)
                    ka_state = dict(_KEEPALIVE_JOBS[key]) if key in _KEEPALIVE_JOBS else None

                ka_txt = " · Keep-Alive aktivní (každých 8 s)" if ka_state else ""
                p_txt = " · plánovač časových oken byl pozastaven" if sched_paused else ""
                self._send_json(
                    200,
                    {
                        "ok": True,
                        "message": f"Zapsáno přes FC 0x10 (ID 247) do registrů {res['modeReg']}/{res['powerReg']}: {ems_name} ({mode_hex}), výkon {res['writtenPower']} W{ka_txt}{p_txt}.",
                        "writtenBank": res["writtenBank"],
                        "modeRegister": res["modeReg"],
                        "powerRegister": res["powerReg"],
                        "modeCode": mode_code,
                        "modeHex": mode_hex,
                        "modeName": ems_name,
                        "powerSet": res["writtenPower"],
                        "keepAlive": ka_state,
                        "schedule": get_schedule_status_snapshot(ip, port),
                    },
                )
                return

            self._send_json(404, {"error": "Neznámý endpoint"})
        except Exception as exc:
            self._send_json(500, {"ok": False, "error": str(exc)})


def open_browser_safely(url: str) -> None:
    try:
        if sys.platform.startswith("win") and hasattr(os, "startfile"):
            os.startfile(url)  # type: ignore[attr-defined]
            return
    except Exception:
        pass
    try:
        webbrowser.open(url, new=2)
    except Exception:
        pass


if __name__ == "__main__":
    load_schedules_from_disk()
    ka_thread = threading.Thread(target=keepalive_worker_loop, daemon=True)
    ka_thread.start()

    url = f"http://127.0.0.1:{HTTP_PORT}"
    server = ThreadingHTTPServer(("127.0.0.1", HTTP_PORT), BridgeHandler)
    print("=" * 72)
    print(f"GoodWe Lokální Dashboard (Slave ID 247) běží na: {url}")
    print("Otevírám prohlížeč... Pokud se neotevře sám, zkopírujte adresu výše.")
    print("Pro ukončení skriptu stiskněte Ctrl+C.")
    print("=" * 72)

    t_open = threading.Timer(0.4, open_browser_safely, args=(url,))
    t_open.daemon = True
    t_open.start()

    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nUkončuji GoodWe Lokální Dashboard...")
        server.server_close()
