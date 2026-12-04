#include <Arduino.h>
#include <WiFi.h>
#include <HTTPClient.h>
#include <WiFiClientSecure.h>

// ================= WIFI A SUPABASE =================
static const char *WIFI_SSID = "Technical support only";
static const char *WIFI_PASSWORD = "goodwe2010";

static const char *SUPABASE_URL = "https://ltjfmyiorrmrdwzrdfmc.supabase.co";
static const char *SUPABASE_ANON_KEY = "sb_publishable_zvMlarUPNX4u9SrBeSE97g_Pu_oUk4Y";
static const char *DEVICE_ID = "esp32-pylontech-hv-01";

static const uint32_t SEND_INTERVAL_MS = 10000; // Každých 10 sekund

// ================= RS485 / MODBUS =================
static const int PIN_RX = 16;
static const int PIN_TX = 17;
static const int PIN_DE_RE = -1; // -1 pro auto-direction převodník

static const uint8_t SLAVE_ID = 1;
static const uint32_t BAUD_RATE = 9600;

// Pro nejmenší payload a nejrychlejší čtení při 10s intervalu:
// - READ_CELL_TEMPS = false zkrátí dotazy a zmenší JSON
// - CELL_OBJECTS = false pošle napětí článků jako čisté pole [3369, 3368, ...] (nejúspornější)
// - CELL_OBJECTS = true pošle [{"mv":3369,"t":24.5}, ...] (pokud chceš teplotu u každého článku)
static const bool READ_CELL_TEMPS = false;
static const bool CELL_OBJECTS = false;

static const uint16_t MAX_MODS = 75;
static const uint16_t MAX_CELLS = 450;

HardwareSerial Rs485(2);
WiFiClientSecure tlsClient;
HTTPClient httpClient;
bool httpInitialized = false;

struct StorageSnapshot {
  bool valid = false;
  float totalVoltageV = 0;
  float currentA = 0;
  float powerKw = 0;
  float packTempC = 0;
  uint16_t socPct = 0;
  uint16_t sohPct = 0;
  uint16_t soePct = 0;
  uint16_t cycles = 0;
  uint32_t remainCapacityWh = 0;
  uint32_t histChargeKwh = 0;
  uint32_t histDischargeKwh = 0;
  float maxChargeVoltageV = 0;
  float maxChargeCurrentA = 0;
  float minDischargeVoltageV = 0;
  float maxDischargeCurrentA = 0;
  float cellMinVoltageV = 0;
  float cellMaxVoltageV = 0;
  uint16_t cellMinVCh = 0;
  uint16_t cellMaxVCh = 0;
  float cellMinTempC = 0;
  float cellMaxTempC = 0;
  uint16_t cellMinTCh = 0;
  uint16_t cellMaxTCh = 0;
  uint16_t parallelPilesCount = 0;
  uint32_t errCode1 = 0;
  uint32_t errCode2 = 0;
};

struct PileBuffer {
  bool valid = false;
  float voltageV = 0;
  float currentA = 0;
  float tempC = 0;
  uint16_t socPct = 0;
  uint16_t sohPct = 0;
  uint16_t cycles = 0;
  uint16_t modulesCount = 0;
  uint16_t cellsCount = 0;
  bool hasModV = false;
  bool hasModT = false;
  bool hasCellV = false;
  bool hasCellT = false;
  uint16_t modV[MAX_MODS];
  uint16_t modT[MAX_MODS];
  uint16_t cellV[MAX_CELLS];
  uint16_t cellT[MAX_CELLS];
};

static StorageSnapshot gSnap;
static PileBuffer gPile;

static inline uint16_t modbusCrc16(const uint8_t *buf, size_t len) {
  uint16_t crc = 0xFFFF;
  for (size_t i = 0; i < len; i++) {
    crc ^= buf[i];
    for (uint8_t b = 0; b < 8; b++) {
      crc = (crc & 0x0001) ? ((crc >> 1) ^ 0xA001) : (crc >> 1);
    }
  }
  return crc;
}

static inline void setTxMode(bool txEnable) {
  if (PIN_DE_RE >= 0) {
    digitalWrite(PIN_DE_RE, txEnable ? HIGH : LOW);
    delayMicroseconds(150);
  }
}

bool readRegsChunk(uint16_t startAddr, uint16_t qty, uint16_t *outDest) {
  if (qty == 0 || qty > 60) return false;

  uint8_t req[8];
  req[0] = SLAVE_ID;
  req[1] = 0x03;
  req[2] = (startAddr >> 8) & 0xFF;
  req[3] = startAddr & 0xFF;
  req[4] = (qty >> 8) & 0xFF;
  req[5] = qty & 0xFF;
  uint16_t crc = modbusCrc16(req, 6);
  req[6] = crc & 0xFF;
  req[7] = (crc >> 8) & 0xFF;

  // Rychlé vyčištění případných starých bajtů v bufferu
  uint32_t flushUntil = millis() + 15;
  while (millis() < flushUntil) {
    while (Rs485.available()) {
      Rs485.read();
      flushUntil = millis() + 8;
    }
    if (!Rs485.available()) break;
  }

  setTxMode(true);
  Rs485.write(req, sizeof(req));
  Rs485.flush();
  setTxMode(false);

  const size_t expectedLen = 3 + (size_t)qty * 2 + 2;
  uint8_t rx[140];
  size_t rxLen = 0;
  uint32_t t0 = millis();

  while (millis() - t0 < 800) {
    while (Rs485.available()) {
      uint8_t b = (uint8_t)Rs485.read();
      if (rxLen < sizeof(rx)) rx[rxLen++] = b;
    }
    if (rxLen >= 5 && (rx[1] & 0x80)) break;
    if (rxLen >= expectedLen) break;
    delay(1);
  }

  if (rxLen < 5) return false;

  uint16_t rxCrc = (uint16_t)rx[rxLen - 2] | ((uint16_t)rx[rxLen - 1] << 8);
  if (rxCrc != modbusCrc16(rx, rxLen - 2)) return false;
  if (rx[1] & 0x80) return false;
  if (rx[2] != qty * 2 || rxLen < 3 + rx[2] + 2) return false;

  for (uint16_t i = 0; i < qty; i++) {
    outDest[i] = ((uint16_t)rx[3 + i * 2] << 8) | rx[4 + i * 2];
  }
  return true;
}

bool readRangeToArray(uint16_t startAddr, uint16_t totalQty, uint16_t *dest, uint16_t chunkSize = 50) {
  if (chunkSize > 60) chunkSize = 60;
  uint16_t offset = 0;
  while (offset < totalQty) {
    uint16_t step = totalQty - offset;
    if (step > chunkSize) step = chunkSize;

    bool ok = false;
    for (uint8_t attempt = 0; attempt < 2; attempt++) {
      if (readRegsChunk(startAddr + offset, step, dest + offset)) {
        ok = true;
        break;
      }
      delay(40);
    }
    if (!ok) return false;
    offset += step;
  }
  return true;
}

static inline int32_t regsToI32(uint16_t hi, uint16_t lo) {
  return (int32_t)(((uint32_t)hi << 16) | lo);
}

static inline uint32_t regsToU32(uint16_t hi, uint16_t lo) {
  return ((uint32_t)hi << 16) | lo;
}

bool fetchStorage() {
  uint16_t sys[60];
  if (!readRangeToArray(0x1100, 60, sys, 30)) {
    return false;
  }

  gSnap.valid = true;
  gSnap.totalVoltageV = sys[0x03] * 0.1f;
  gSnap.currentA = regsToI32(sys[0x04], sys[0x05]) * 0.01f;
  gSnap.powerKw = (gSnap.totalVoltageV * gSnap.currentA) / 1000.0f;
  gSnap.packTempC = (int16_t)sys[0x06] * 0.1f;
  gSnap.socPct = sys[0x07];
  gSnap.cycles = sys[0x08];
  gSnap.maxChargeVoltageV = sys[0x09] * 0.1f;
  gSnap.maxChargeCurrentA = regsToI32(sys[0x0A], sys[0x0B]) * 0.01f;
  gSnap.minDischargeVoltageV = sys[0x0C] * 0.1f;
  gSnap.maxDischargeCurrentA = regsToI32(sys[0x0D], sys[0x0E]) * 0.01f;

  gSnap.cellMaxVoltageV = sys[0x10] * 0.001f;
  gSnap.cellMinVoltageV = sys[0x11] * 0.001f;
  gSnap.cellMaxVCh = sys[0x12];
  gSnap.cellMinVCh = sys[0x13];
  gSnap.cellMaxTempC = (int16_t)sys[0x14] * 0.1f;
  gSnap.cellMinTempC = (int16_t)sys[0x15] * 0.1f;
  gSnap.cellMaxTCh = sys[0x16];
  gSnap.cellMinTCh = sys[0x17];

  gSnap.sohPct = sys[0x20];
  gSnap.remainCapacityWh = regsToU32(sys[0x21], sys[0x22]);
  gSnap.histChargeKwh = regsToU32(sys[0x2B], sys[0x2C]);
  gSnap.histDischargeKwh = regsToU32(sys[0x2D], sys[0x2E]);
  gSnap.parallelPilesCount = sys[0x31];
  gSnap.errCode1 = regsToU32(sys[0x32], sys[0x33]);
  gSnap.errCode2 = regsToU32(sys[0x34], sys[0x35]);
  gSnap.soePct = sys[0x3B];
  return true;
}

bool fetchPileIntoBuffer(uint16_t pileIdx, PileBuffer &dst) {
  dst.valid = false;
  const uint16_t base = 0x1400 + pileIdx * 0x0700;

  uint16_t hdr[60];
  if (!readRangeToArray(base + 0x0000, 60, hdr, 30)) {
    return false;
  }

  dst.valid = true;
  dst.voltageV = hdr[0x03] * 0.1f;
  dst.currentA = regsToI32(hdr[0x04], hdr[0x05]) * 0.01f;
  dst.tempC = (int16_t)hdr[0x06] * 0.1f;
  dst.socPct = hdr[0x07];
  dst.cycles = hdr[0x08];
  dst.sohPct = hdr[0x20];
  dst.modulesCount = (hdr[0x36] <= MAX_MODS) ? hdr[0x36] : MAX_MODS;
  dst.cellsCount = (hdr[0x37] <= MAX_CELLS) ? hdr[0x37] : MAX_CELLS;

  dst.hasModV = (dst.modulesCount > 0) && readRangeToArray(base + 0x0060, dst.modulesCount, dst.modV, 50);
  dst.hasModT = (dst.modulesCount > 0) && readRangeToArray(base + 0x00B0, dst.modulesCount, dst.modT, 50);
  dst.hasCellV = (dst.cellsCount > 0) && readRangeToArray(base + 0x0100, dst.cellsCount, dst.cellV, 60);
  dst.hasCellT = READ_CELL_TEMPS && dst.hasCellV &&
                 readRangeToArray(base + 0x0400, dst.cellsCount, dst.cellT, 60);

  return true;
}

uint16_t detectPileCount(uint16_t fallbackSys) {
  uint16_t cfg[1];
  if (readRegsChunk(0x100C, 1, cfg) && cfg[0] >= 1 && cfg[0] <= 32) {
    return cfg[0];
  }
  if (fallbackSys >= 1 && fallbackSys <= 32) {
    return fallbackSys;
  }
  return 1;
}

bool ensureWifi() {
  if (WiFi.status() == WL_CONNECTED) return true;

  WiFi.mode(WIFI_STA);
  WiFi.setSleep(false); // Snižuje latenci a výpadky spojení při 10s odesílání
  WiFi.begin(WIFI_SSID, WIFI_PASSWORD);

  uint32_t t0 = millis();
  while (WiFi.status() != WL_CONNECTED && millis() - t0 < 8000) {
    delay(200);
  }
  return WiFi.status() == WL_CONNECTED;
}

void appendPileJson(String &out, const PileBuffer &p) {
  out += "{\"v\":";
  out += String(p.voltageV, 1);
  out += ",\"i\":";
  out += String(p.currentA, 2);
  out += ",\"t\":";
  out += String(p.tempC, 1);
  out += ",\"soc\":";
  out += p.socPct;
  out += ",\"soh\":";
  out += p.sohPct;
  out += ",\"cyc\":";
  out += p.cycles;
  out += ",\"mods\":[";

  uint16_t mCount = p.modulesCount;
  uint16_t cCount = p.cellsCount;
  uint16_t baseCellsPerMod = (mCount > 0) ? (cCount / mCount) : 0;
  uint16_t remCells = (mCount > 0) ? (cCount % mCount) : 0;
  uint16_t cursor = 0;

  for (uint16_t m = 0; m < mCount; m++) {
    if (m > 0) out += ',';
    out += "{\"v\":";
    if (p.hasModV) out += String(p.modV[m] * 0.01f, 2);
    else out += "null";

    out += ",\"t\":";
    if (p.hasModT) out += String((int16_t)p.modT[m] * 0.1f, 1);
    else out += "null";

    out += ",\"cells\":[";
    uint16_t take = baseCellsPerMod + ((m == mCount - 1) ? remCells : 0);
    for (uint16_t k = 0; k < take && cursor < cCount; k++, cursor++) {
      if (k > 0) out += ',';
      if (CELL_OBJECTS) {
        out += "{\"mv\":";
        out += p.hasCellV ? String(p.cellV[cursor]) : String("null");
        if (p.hasCellT) {
          out += ",\"t\":";
          out += String((int16_t)p.cellT[cursor] * 0.1f, 1);
        }
        out += '}';
      } else {
        out += p.hasCellV ? String(p.cellV[cursor]) : String("null");
      }
    }
    out += "]}";
  }

  out += "]}";
}

bool postPayloadToSupabase(const String &payload) {
  if (!ensureWifi()) {
    Serial.println("WiFi nepripojeno.");
    return false;
  }

  if (!httpInitialized) {
    tlsClient.setInsecure();
    String url = String(SUPABASE_URL) + "/rest/v1/pylontech_hv_telemetry";
    httpClient.setReuse(true);
    httpClient.setTimeout(5000);
    httpClient.begin(tlsClient, url);
    httpClient.addHeader("Content-Type", "application/json");
    httpClient.addHeader("apikey", SUPABASE_ANON_KEY);
    httpClient.addHeader("Authorization", String("Bearer ") + SUPABASE_ANON_KEY);
    httpClient.addHeader("Prefer", "return=minimal");
    httpInitialized = true;
  }

  int code = httpClient.POST(payload);
  if (code < 0) {
    // Při spadlém keep-alive spojení zkusíme čerstvé připojení
    httpClient.end();
    httpInitialized = false;
    tlsClient.setInsecure();
    String url = String(SUPABASE_URL) + "/rest/v1/pylontech_hv_telemetry";
    httpClient.setReuse(true);
    httpClient.setTimeout(5000);
    httpClient.begin(tlsClient, url);
    httpClient.addHeader("Content-Type", "application/json");
    httpClient.addHeader("apikey", SUPABASE_ANON_KEY);
    httpClient.addHeader("Authorization", String("Bearer ") + SUPABASE_ANON_KEY);
    httpClient.addHeader("Prefer", "return=minimal");
    httpInitialized = true;
    code = httpClient.POST(payload);
  }

  String resp = httpClient.getString();
  Serial.printf("HTTP %d | Bytes %u | Heap %u\n",
                code, (unsigned)payload.length(), (unsigned)ESP.getFreeHeap());
  if (code >= 200 && code < 300) {
    return true;
  }
  Serial.printf("Supabase err: %s\n", resp.c_str());
  return false;
}

void setup() {
  Serial.begin(115200);
  delay(300);

  if (PIN_DE_RE >= 0) {
    pinMode(PIN_DE_RE, OUTPUT);
    setTxMode(false);
  }
  Rs485.begin(BAUD_RATE, SERIAL_8N1, PIN_RX, PIN_TX);
  ensureWifi();
}

void loop() {
  uint32_t tStart = millis();

  if (!fetchStorage()) {
    Serial.println("Chyba cteni uloziste.");
    delay(1000);
    return;
  }

  uint16_t pileCount = detectPileCount(gSnap.parallelPilesCount);

  String payload;
  payload.reserve(16384);
  payload += "{\"device_id\":\"";
  payload += DEVICE_ID;
  payload += "\",\"total_voltage_v\":";
  payload += String(gSnap.totalVoltageV, 1);
  payload += ",\"current_a\":";
  payload += String(gSnap.currentA, 2);
  payload += ",\"power_kw\":";
  payload += String(gSnap.powerKw, 3);
  payload += ",\"pack_temp_c\":";
  payload += String(gSnap.packTempC, 1);
  payload += ",\"soc_pct\":";
  payload += gSnap.socPct;
  payload += ",\"soh_pct\":";
  payload += gSnap.sohPct;
  payload += ",\"soe_pct\":";
  payload += gSnap.soePct;
  payload += ",\"cycles\":";
  payload += gSnap.cycles;
  payload += ",\"remain_capacity_wh\":";
  payload += String(gSnap.remainCapacityWh);
  payload += ",\"hist_charge_kwh\":";
  payload += String(gSnap.histChargeKwh);
  payload += ",\"hist_discharge_kwh\":";
  payload += String(gSnap.histDischargeKwh);
  payload += ",\"max_charge_voltage_v\":";
  payload += String(gSnap.maxChargeVoltageV, 1);
  payload += ",\"max_charge_current_a\":";
  payload += String(gSnap.maxChargeCurrentA, 2);
  payload += ",\"min_discharge_voltage_v\":";
  payload += String(gSnap.minDischargeVoltageV, 1);
  payload += ",\"max_discharge_current_a\":";
  payload += String(gSnap.maxDischargeCurrentA, 2);
  payload += ",\"cell_min_voltage_v\":";
  payload += String(gSnap.cellMinVoltageV, 3);
  payload += ",\"cell_max_voltage_v\":";
  payload += String(gSnap.cellMaxVoltageV, 3);
  payload += ",\"cell_min_v_ch\":";
  payload += gSnap.cellMinVCh;
  payload += ",\"cell_max_v_ch\":";
  payload += gSnap.cellMaxVCh;
  payload += ",\"cell_min_temp_c\":";
  payload += String(gSnap.cellMinTempC, 1);
  payload += ",\"cell_max_temp_c\":";
  payload += String(gSnap.cellMaxTempC, 1);
  payload += ",\"cell_min_t_ch\":";
  payload += gSnap.cellMinTCh;
  payload += ",\"cell_max_t_ch\":";
  payload += gSnap.cellMaxTCh;
  payload += ",\"parallel_piles_count\":";
  payload += pileCount;
  payload += ",\"err_code_1\":";
  payload += String(gSnap.errCode1);
  payload += ",\"err_code_2\":";
  payload += String(gSnap.errCode2);
  payload += ",\"piles\":[";

  bool firstPile = true;
  for (uint16_t p = 0; p < pileCount; p++) {
    if (fetchPileIntoBuffer(p, gPile) && gPile.valid) {
      if (!firstPile) payload += ',';
      firstPile = false;
      appendPileJson(payload, gPile);
    }
  }
  payload += "]}";

  Serial.printf("U=%.1fV I=%.2fA SOC=%u%% | Vez=%u mod/%u cl\n",
                gSnap.totalVoltageV, gSnap.currentA, gSnap.socPct,
                gPile.modulesCount, gPile.cellsCount);

  postPayloadToSupabase(payload);

  uint32_t elapsed = millis() - tStart;
  if (elapsed < SEND_INTERVAL_MS) {
    delay(SEND_INTERVAL_MS - elapsed);
  }
}