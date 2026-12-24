import base64
import collections
import configparser
import getpass
import ipaddress
import hashlib
import shutil
import hmac
import json
import math
import multiprocessing
import os
import queue
import re
import secrets
import signal
import socket
import sys
import threading
import time
from fractions import Fraction

try:
    from mpmath import mp, mpf, floor as mfloor
except ImportError:
    mp = None
try:
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    from cryptography.exceptions import InvalidSignature, InvalidTag
except ImportError:
    AESGCM = None
try:
    from cryptography.hazmat.primitives.asymmetric import mlkem
except ImportError:
    mlkem = None
try:
    from cryptography.hazmat.primitives.asymmetric import mldsa
except ImportError:
    mldsa = None


def _liboqs_found():
    base = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
    if "OQS_INSTALL_PATH" not in os.environ and os.path.isdir(os.path.join(base, "oqs")):
        os.environ["OQS_INSTALL_PATH"] = os.path.join(base, "oqs")
    root = os.environ.get("OQS_INSTALL_PATH") or os.path.join(os.path.expanduser("~"), "_oqs")
    for sub in ("bin", "lib", "lib64"):
        for name in ("oqs.dll", "liboqs.dll", "liboqs.so", "liboqs.dylib"):
            if os.path.isfile(os.path.join(root, sub, name)):
                return True
    return False


def oqs_missing(*names):
    if oqs is None:
        return "liboqs"
    try:
        have = set(oqs.get_enabled_kem_mechanisms())
    except Exception:
        return "liboqs"
    return ", ".join(n for n in names if n not in have) or None

oqs = None
if _liboqs_found():
    try:
        import contextlib as _cl, io as _io
        with _cl.redirect_stdout(_io.StringIO()), _cl.redirect_stderr(_io.StringIO()):
            import oqs
    except Exception:
        oqs = None

VERSION = "4.5.3"
WIRE = b"4.5.3"
TITLE = "Close network"
PASSWORD_H = "12ca17b49af2289436f303e0166030a21e525d266e209267433801a8fd4071a0"

LAM_LO, LAM_HI = 2.0, 4.0
GAMMA_BITS = 58
POLY = 0xB400
POLY2 = 0xD008
ROWS, COLS = 7, 6
ANGLES = 89
WARM, KEEP = 200, 400
DIGITS = 256
ID_SIGNS = 37
HEIGHT = "1.5"
PLANE = "0.61"
SAFE = "8.9"
PORT = 9191
CIPHER = "aes256gcm"
KEM = "mlkem1024+hqc5"
KEM_PK = KEM_CT = 1568
HQC = "HQC-5"
HQC_PK, HQC_CT = 7237, 14421
MCE = "Classic-McEliece-6688128f"
TURN = 65535
EPOCH = 2 * TURN
CARRIER = "wire"
FLOOR = 46
RING_WIRE = 8192
UDP_DATAGRAM = 1452
GUARD = "tarpit"
USERS_MODE = "nonblocking"
GUARD_HELD = 64
GUARD_AGAIN = 3600
GUARD_MARK = 3
PHONON = 256
STRIDE = 8
FAR = 64
WEB = "Marianas_web"
PLATE = "Clos"
CLAIMS = 6
SECTORS = 16
SMALL = 5
SPEED_UP = 1024
SPEED_DOWN = 64 * PHONON
SPEED_ROUNDS = 8
ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
NOQ = ALPH.replace("Q", "")

TABLES = {
    "key.clos": (5000, 100, 3),
    "KGT.clos": (7000, 500, 3),
    "LT_SSY":   (3000, 350, 2),
    "LT2_SSY":  (3000, 300, 3),
}

FAST = "/fast" in sys.argv[1:] or bool(os.environ.get("CLOSSYS_FAST"))
MP_LOCK = threading.Lock()
CHAINS = {}
TRAINS = {}
RINGS = []


def here():
    if getattr(sys, "frozen", False):
        return os.path.dirname(os.path.abspath(sys.executable))
    return os.path.dirname(os.path.abspath(__file__))


def flow():
    global LAM_LO, LAM_HI, GAMMA_BITS, HEIGHT, PLANE, SAFE, PORT, CIPHER, KEM, PLATE, CARRIER, GUARD, \
        USERS_MODE, USERS_MOST
    ini = configparser.ConfigParser()
    for folder in (here(), os.getcwd()):
        if ini.read(os.path.join(folder, "flow.ini"), encoding="ascii"):
            break
    num = re.compile(r"^[0-9]+(\.[0-9]+)?$")

    def get(section, name, default):
        v = ini.get(section, name, fallback=str(default)).strip()
        if not num.match(v):
            raise Sea("TAG_MISSING flow.ini")
        return v
    LAM_LO, LAM_HI = float(get("field", "lo", LAM_LO)), float(get("field", "hi", LAM_HI))
    GAMMA_BITS = int(float(get("field", "depth", GAMMA_BITS)))
    HEIGHT, PLANE, SAFE = get("sea", "height", HEIGHT), get("sea", "layer", PLANE), get("sea", "safe", SAFE)
    PORT = int(float(get("gate", "port", PORT)))
    if not 1 <= PORT <= 65535:
        raise Sea("TAG_MISSING flow.ini")
    PLATE = ini.get("gate", "plate", fallback=PLATE).strip()
    if not re.match(r"^[A-Za-z0-9]{1,8}$", PLATE):
        raise Sea("TAG_MISSING flow.ini")
    CIPHER = ini.get("lock", "cipher", fallback=CIPHER).strip().lower()
    KEM = ini.get("lock", "kem", fallback=KEM).strip().lower().replace(" ", "")
    if CIPHER != "aes256gcm" or KEM not in ("mlkem1024+hqc5", "mlkem1024"):
        raise Sea("TAG_MISSING flow.ini")
    CARRIER = ini.get("wire", "carrier", fallback=CARRIER).strip().lower()
    GUARD = ini.get("guard", "mode", fallback=GUARD).strip().lower()
    if CARRIER not in ("wire", "udp") or GUARD not in ("tarpit", "drop"):
        raise Sea("TAG_MISSING flow.ini")
    USERS_MODE = ini.get("users", "mode", fallback=USERS_MODE).strip().lower()
    if USERS_MODE not in USERS:
        raise Sea("TAG_MISSING flow.ini")
    USERS_MOST = USERS[USERS_MODE]
    if mlkem is None:
        raise Sea("TAG_MISSING ml-kem")
    if "hqc5" in KEM and oqs_missing(HQC):
        raise Sea("TAG_MISSING " + oqs_missing(HQC))
    if not (0 < LAM_LO < LAM_HI <= 4 and 0 < float(PLANE) < 1 and float(HEIGHT) > 0 and 0 < float(SAFE) <= ANGLES):
        raise Sea("TAG_MISSING flow.ini")


def hashed(text):
    return hashlib.sha256(text.strip().lower().encode("utf-8")).hexdigest()


class Short(Exception):
    pass


class Cut:
    def __init__(self, data):
        self.data, self.at = bytes(data), 0

    def take(self, n):
        if n < 0 or self.at + n > len(self.data):
            raise Short()
        got = self.data[self.at:self.at + n]
        self.at += n
        return got

    def byte(self):
        return self.take(1)[0]

    def text(self, n):
        return self.take(n).decode("ascii")

    def rest(self):
        got, self.at = self.data[self.at:], len(self.data)
        return got

    def left(self):
        return len(self.data) - self.at


class Held:
    def __init__(self, most, age=None):
        self.most, self.age = most, age
        self.d = collections.OrderedDict()
        self.lock = threading.RLock()

    def _live(self, k):
        hit = self.d.get(k)
        if hit is None:
            return None
        if self.age is not None and time.time() - hit[0] > self.age:
            del self.d[k]
            return None
        return hit

    def __setitem__(self, k, v):
        with self.lock:
            self.d.pop(k, None)
            self.d[k] = (time.time(), v)
            while len(self.d) > self.most:
                self.d.popitem(last=False)

    def __getitem__(self, k):
        with self.lock:
            hit = self._live(k)
            if hit is None:
                raise KeyError(k)
            return hit[1]

    def __contains__(self, k):
        with self.lock:
            return self._live(k) is not None

    def __delitem__(self, k):
        with self.lock:
            del self.d[k]

    def __len__(self):
        with self.lock:
            self.prune()
            return len(self.d)

    def get(self, k, default=None):
        with self.lock:
            hit = self._live(k)
            return default if hit is None else hit[1]

    def pop(self, k, default=None):
        with self.lock:
            hit = self._live(k)
            if hit is None:
                return default
            del self.d[k]
            return hit[1]

    def prune(self):
        with self.lock:
            if self.age is not None:
                now = time.time()
                for k in [k for k, (t, _) in self.d.items() if now - t > self.age]:
                    del self.d[k]

    def items(self):
        with self.lock:
            self.prune()
            return [(k, v) for k, (_, v) in self.d.items()]

    def values(self):
        return [v for _, v in self.items()]

    def keys(self):
        return [k for k, _ in self.items()]

    def clear(self):
        with self.lock:
            self.d.clear()


class Budget:
    def __init__(self, per_second, burst):
        self.rate, self.burst, self.tokens, self.t = per_second, burst, float(burst), time.time()

    def take(self, n=1):
        now = time.time()
        self.tokens = min(self.burst, self.tokens + (now - self.t) * self.rate)
        self.t = now
        if self.tokens >= n:
            self.tokens -= n
            return True
        return False

_CONTROL = re.compile("[\x00-\x08\x0b-\x1f\x7f-\x9f\u061c\u200e\u200f\u202a-\u202e\u2066-\u2069]")


def clean(text):
    return _CONTROL.sub("", str(text).replace("\t", " ").replace("\n", " "))


def exact(blob, n):
    if not isinstance(blob, (bytes, bytearray)) or len(blob) != n:
        raise Short()
    return bytes(blob)

CHAINS = Held(4096)
TRAINS = Held(256)


def out(text=""):
    sys.stdout.write(text + "\n")
    sys.stdout.flush()


def wait(n):
    if not FAST and n > 1:
        time.sleep(n - 1)


def pause():
    if os.name == "nt":
        os.system("pause")
    else:
        try:
            input("Press any key to continue . . . ")
        except EOFError:
            out()


def ask(prompt):
    try:
        return input(prompt)
    except EOFError:
        out()
        return ""


def set_title(text):
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.kernel32.SetConsoleTitleW(text)
        except Exception:
            pass


class Sea(Exception):
    pass


class Table:
    def __init__(self, name, where=None):
        rows, cols, width = TABLES[name]
        data = None
        for folder in ([where] if where else (here(), os.getcwd())):
            for cand in (name, name + ".txt"):
                try:
                    with open(os.path.join(folder, cand), "rb") as fh:
                        data = fh.read()
                    break
                except OSError:
                    continue
            if data is not None:
                break
        if data is None:
            raise Sea("TAG_MISSING " + name)
        if data.startswith(b"\xef\xbb\xbf"):
            data = data[3:]
        data = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
        if width == 3:
            pat = rb"(?:(?:[1-9][0-9] ){%d}\n){%d}" % (cols, rows)
        else:
            pat = rb"(?:(?:[1-9][0-9]){%d}\n){%d}" % (cols, rows)
        if re.fullmatch(pat, data) is None:
            data = self.repair(data, rows, cols, width)
            if data is None:
                raise Sea("TAG_MISSING " + name)
        self.name, self.rows, self.cols, self.width = name, rows, cols, width
        self.line = cols * width + 1
        self.data = data

    @staticmethod
    def repair(data, rows, cols, width):
        lines = [ln for ln in data.split(b"\n") if ln.strip()]
        if len(lines) != rows:
            return None
        fixed = []
        for ln in lines:
            if width == 3:
                toks = ln.split()
            else:
                ln = b"".join(ln.split())
                toks = [ln[i:i + 2] for i in range(0, len(ln), 2)]
            if len(toks) != cols or any(len(t) != 2 or not t.isdigit() or t[:1] == b"0" for t in toks):
                return None
            fixed.append((b" ".join(toks) + b" ") if width == 3 else b"".join(toks))
        return b"\n".join(fixed) + b"\n"

    def at(self, row, col):
        i = (row % self.rows) * self.line + (col % self.cols) * self.width
        return (self.data[i] - 48) * 10 + (self.data[i + 1] - 48)

    def row_bytes(self, row):
        row %= self.rows
        cache = self.__dict__.setdefault("_rowb", {})
        got = cache.get(row)
        if got is None:
            got = cache[row] = bytes(self.at(row, c) for c in range(self.cols))
        return got

    def column_sum(self, col):
        i = col * self.width
        tens = self.data[i::self.line]
        ones = self.data[i + 1::self.line]
        return (sum(tens) - 48 * self.rows) * 10 + (sum(ones) - 48 * self.rows)


class Keys:
    def __init__(self, where=None):
        self.key = Table("key.clos", where)
        self.kgt = Table("KGT.clos", where)
        self.lt = Table("LT_SSY", where)
        self.lt2 = Table("LT2_SSY", where)
        self._carried = {}

    def reading(self, n=37):
        fold = [0] * n
        for c in range(GATE_COLS):
            fold[c % n] += self.key.column_sum(c)
        return "".join(ALPH[v % 62] for v in fold)

    def carried(self, which):
        if which not in self._carried:
            table = {"key.clos": self.key, "LT2_SSY": self.lt2}[which]
            self._carried[which] = unpack(table, which)
        return self._carried[which]

    def gate(self, field):
        h = hashlib.sha256(b"clossys gate")
        for i in range(ANGLES):
            for j in range(ANGLES):
                if field.kind[i][j] == ISLAND:
                    h.update(bytes(self.key.at(i * ANGLES + j, c) for c in range(GATE_COLS)))
        return h.digest()

GATE_COLS = 8
NONCE_COLS = 6
CARRY = {"key.clos": GATE_COLS, "LT2_SSY": NONCE_COLS}
PACK = b"CLOS451"
ROTATE = 89


def _turns(which, row, n):
    return hashlib.shake_256(b"clossys carry " + which.encode() + row.to_bytes(4, "big")).digest(2 * n)


def pack(fields):
    body = b"".join(t.encode("ascii") + len(v).to_bytes(4, "big") + v for t, v in sorted(fields.items()))
    blob = PACK + len(body).to_bytes(4, "big") + body + hashlib.sha256(body).digest()[:8]
    blob += b"\0" * (-len(blob) % 4)
    digits = []
    for i in range(0, len(blob), 4):
        n = int.from_bytes(blob[i:i + 4], "big")
        five = []
        for _ in range(5):
            n, r = divmod(n, ROTATE)
            five.append(r)
        digits.extend(reversed(five))
    return digits


def carry_cells(which, cols, rows):
    first = CARRY[which]
    for r in range(rows):
        for c in range(first, cols):
            yield r, c


def unpack(table, which):
    first, cols = CARRY[which], table.cols
    width = cols - first
    rows_ = {}

    def digit(k):
        r, c = divmod(k, width)
        if r >= table.rows:
            raise IndexError
        turn = rows_.get(r)
        if turn is None:
            turn = rows_[r] = _turns(which, r, width)
        t = int.from_bytes(turn[2 * (c):2 * (c) + 2], "big") % ROTATE
        return (table.at(r, first + c) - 10 - t) % ROTATE

    def word(k):
        n = 0
        for j in range(5):
            n = n * ROTATE + digit(5 * k + j)
        return n
    try:
        head = b"".join(word(k).to_bytes(4, "big") if word(k) < 1 << 32 else b"\0" * 4 for k in range(3))
        if head[:7] != PACK:
            return {}
        size = int.from_bytes(head[7:11], "big")
        if size > width * table.rows:
            return {}
        n = 11 + size + 8
        blob = b"".join(word(k).to_bytes(4, "big") for k in range((n + 3) // 4))
    except (IndexError, OverflowError):
        return {}
    body, check = blob[11:11 + size], blob[11 + size:11 + size + 8]
    if hashlib.sha256(body).digest()[:8] != check:
        return {}
    got, i = {}, 0
    while i + 5 <= len(body):
        tag, ln = body[i:i + 1].decode("ascii", "replace"), int.from_bytes(body[i + 1:i + 5], "big")
        got[tag] = body[i + 5:i + 5 + ln]
        i += 5 + ln
    return got


def table_text(which, cells):
    rows, cols, width = TABLES[which]
    lines = []
    for r in range(rows):
        row = cells[r * cols:(r + 1) * cols]
        lines.append(("".join("%d " % v for v in row) if width == 3 else "".join("%d" % v for v in row)) + "\r\n")
    return "".join(lines).encode("ascii")


def random_cells(n):
    return [10 + secrets.randbelow(ROTATE) for _ in range(n)]


def fill(which, cells, fields):
    rows, cols, _ = TABLES[which]
    digits = pack(fields)
    first = CARRY[which]
    if len(digits) > rows * (cols - first):
        raise Sea("TAG_MISSING room in " + which)
    width = cols - first
    rows_ = {}
    for k, d in enumerate(digits):
        r, c = divmod(k, width)
        turn = rows_.get(r) or rows_.setdefault(r, _turns(which, r, width))
        t = int.from_bytes(turn[2 * c:2 * c + 2], "big") % ROTATE
        cells[r * cols + first + c] = 10 + (d + t) % ROTATE
    return cells


class Dealt:
    def __init__(self, master, which, deal_key, idn):
        self.master, self.which, self.rows, self.cols = master, which, master.rows, master.cols
        self.seed = hmac.new(deal_key, b"clossys deal " + which.encode() + idn.encode("ascii"),
                             hashlib.sha256).digest()
        self._rows = {}

    def turn(self, row):
        got = self._rows.get(row)
        if got is None:
            if len(self._rows) > 4096:
                self._rows.clear()
            raw = hashlib.shake_256(self.seed + row.to_bytes(4, "big")).digest(2 * self.cols)
            got = self._rows[row] = [int.from_bytes(raw[2 * c:2 * c + 2], "big") % ROTATE for c in range(self.cols)]
        return got

    def at(self, row, col):
        row, col = row % self.rows, col % self.cols
        return 10 + (self.master.at(row, col) - 10 + self.turn(row)[col]) % ROTATE


class UserKeys:
    def __init__(self, master, deal_key, idn):
        self.key, self.lt = master.key, master.lt
        self.kgt = Dealt(master.kgt, "KGT.clos", deal_key, idn)
        self.lt2 = Dealt(master.lt2, "LT2_SSY", deal_key, idn)


def make_tables(folder, name, passphrase=None):
    if not NAME_OK.match(name):
        raise Sea("WAVEVEC_NULL name")
    if os.path.exists(folder) and os.listdir(folder):
        raise Sea("TAG_MISSING an empty folder " + folder)
    os.makedirs(folder, exist_ok=True)
    pk, sk = mce_pair()
    static = secrets.token_bytes(64)
    for which in ("key.clos", "KGT.clos", "LT_SSY", "LT2_SSY"):
        rows, cols, _ = TABLES[which]
        cells = random_cells(rows * cols)
        if which == "key.clos":
            own = {"N": name.encode("ascii"), "M": sk, "S": static, "Q": secrets.token_bytes(32)}
            fill(which, cells, lock_block(own, passphrase) if passphrase else own)
        with open(os.path.join(folder, which), "wb") as fh:
            fh.write(table_text(which, cells))
    return pk


def mce_pair():
    if oqs_missing(MCE):
        raise Sea("TAG_MISSING " + str(oqs_missing(MCE)))
    return mce_new()


def issue(master, deal_key, gate, name, ticket, host_pk, host_name, folder, licence=b""):
    os.makedirs(folder, exist_ok=True)
    idn = id_of(gate, name)
    pk, sk = mce_pair()
    dealt = UserKeys(master, deal_key, idn)
    for which in ("key.clos", "KGT.clos", "LT_SSY", "LT2_SSY"):
        rows, cols, _ = TABLES[which]
        if which == "LT_SSY":
            cells = [master.lt.at(r, c) for r in range(rows) for c in range(cols)]
        elif which == "KGT.clos":
            cells = [dealt.kgt.at(r, c) for r in range(rows) for c in range(cols)]
        elif which == "key.clos":
            cells = random_cells(rows * cols)
            for r in range(rows):
                for c in range(GATE_COLS):
                    cells[r * cols + c] = master.key.at(r, c)
            fill(which, cells, {"N": name.encode("ascii"), "M": sk})
        else:
            cells = random_cells(rows * cols)
            for r in range(rows):
                for c in range(NONCE_COLS):
                    cells[r * cols + c] = dealt.lt2.at(r, c)
            said = {"T": ticket, "K": host_pk, "G": host_name.encode("ascii")}
            if licence:
                said["I"] = licence
            fill(which, cells, said)
        with open(os.path.join(folder, which), "wb") as fh:
            fh.write(table_text(which, cells))
    return pk


def lfsr_step(s):
    return (s >> 1) ^ (POLY if s & 1 else 0)


def _apply(m, s):
    r, i = 0, 0
    while s:
        if s & 1:
            r ^= m[i]
        s >>= 1
        i += 1
    return r

_POWERS = {}
COUNT = collections.Counter()


def _powers(poly):
    if poly not in _POWERS:
        m = [((1 << i) >> 1) ^ (poly if (1 << i) & 1 else 0) for i in range(16)]
        got = []
        for _ in range(16):
            got.append(m)
            m = [_apply(m, m[i]) for i in range(16)]
        _POWERS[poly] = got
    return _POWERS[poly]


def lfsr_jump(s, n, poly=None):
    COUNT["lfsr"] += 1
    pw = _powers(poly or POLY)
    n, i = n % TURN, 0
    while n:
        if n & 1:
            s = _apply(pw[i], s)
        n >>= 1
        i += 1
    return s

SEA, MAINLAND, SHALLOW, ISLAND = 0, 1, 2, 3


class Field:
    def __init__(self):
        n = ANGLES
        lam = [LAM_LO + (i + 0.5) / n * (LAM_HI - LAM_LO) for i in range(n)]
        frexp = math.frexp
        depth = [[0] * n for _ in range(n)]
        for i, a in enumerate(lam):
            row = depth[i]
            for j, b in enumerate(lam):
                x = 0.5
                for _ in range(WARM):
                    x = a * x * (1.0 - x)
                    x = b * x * (1.0 - x)
                m, e = 1.0, 0
                for _ in range(KEEP):
                    d = abs(a * (1.0 - 2.0 * x))
                    x = a * x * (1.0 - x)
                    d2 = abs(b * (1.0 - 2.0 * x))
                    x = b * x * (1.0 - x)
                    m *= d
                    m *= d2
                    if m == 0.0:
                        m, e = 1.0, e - 2200
                    else:
                        m, k = frexp(m)
                        e += k
                row[j] = max(-256, min(256, -e))
        main = [[False] * n for _ in range(n)]
        stack = [(0, 0)]
        while stack:
            i, j = stack.pop()
            if i < 0 or j < 0 or i >= n or j >= n or main[i][j] or not depth[i][j] > 0:
                continue
            main[i][j] = True
            stack += [(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)]
        kind = [[SEA] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if main[i][j]:
                    kind[i][j] = MAINLAND
                elif depth[i][j] > GAMMA_BITS:
                    kind[i][j] = ISLAND
                elif depth[i][j] > 0:
                    kind[i][j] = SHALLOW
        self.depth, self.kind = depth, kind
        self.fp = hashlib.sha256(repr(depth).encode("ascii")).digest()

    def wave(self, u, v):
        n = ANGLES
        fold = [0] * n
        for i in range(n):
            row = self.depth[i]
            ui = u * i
            for j in range(n):
                fold[(ui + v * j) % n] += row[j]
        with mp.workdps(40):
            re_, im_ = mpf(0), mpf(0)
            for k in range(n):
                ang = 2 * mp.pi * k / n
                re_ += fold[k] * mp.cos(ang)
                im_ -= fold[k] * mp.sin(ang)
            amp = 2 * mp.sqrt(re_ * re_ + im_ * im_) / (n * n)
            ph = mp.atan2(im_, re_)
            cut6 = lambda t: mpf(int(mfloor(t * 10 ** 6))) / 10 ** 6
            return cut6(amp), cut6(ph)


def digits_of(text):
    t = text.strip().lstrip("-")
    if not t.isdigit():
        raise Sea("WAVEVEC_NULL")
    return t


def twelve(idn, k):
    n = 0
    for ch in idn[12 * k:12 * k + 12]:
        n = n * 62 + ALPH.index(ch)
    return n


def parse_link(text):
    t = text.strip()
    for word in ("ipv9:", "console:"):
        if t.lower().startswith(word):
            t = t[len(word):].strip()
    parts = [p for p in t.lstrip("-").replace("--", "/").rstrip("/").split("/")]
    if len(parts) not in (3, 5) or not all(p.isdigit() for p in parts):
        raise Sea("WAVEVEC_NULL")
    return parts[0], parts[1], parts[2], "/".join(parts[3:])


def load_hosts():
    hosts = []
    for folder in (here(), os.getcwd()):
        try:
            with open(os.path.join(folder, "hosts.clos"), "r", encoding="ascii") as fh:
                for raw in fh:
                    f = raw.split()
                    if len(f) == 3 and f[2].upper().startswith("KEY:"):
                        try:
                            a, x, b, _ = parse_link(f[1])
                            hosts.append((f[0], a, x, b, f[2][4:]))
                        except Sea:
                            pass
                        continue
                    if len(f) == 3:
                        f = [f[0], f[1] + "/" + f[2].split("/", 1)[-1]]
                    if len(f) == 2:
                        try:
                            hosts.append((f[0],) + parse_link(f[1]))
                        except Sea:
                            pass
            break
        except OSError:
            continue
    return hosts


def save_hosts(hosts):
    with open(os.path.join(here(), "hosts.clos"), "w", encoding="ascii", newline="\r\n") as fh:
        for name, a, x, b, tail in hosts:
            fh.write("%s -%s/%s/%s%s\n" % (name, a, x, b, " KEY:" + tail if tail else ""))


class Walk:
    def __init__(self, keys, field, entry, idn):
        self.keys, self.field, self.entry, self.idn = keys, field, entry, idn
        s = int(entry) % 65535 + 1
        self.states = []
        for _ in range(ROWS):
            s = lfsr_jump(s, 8)
            self.states.append(s)
        span = keys.lt.cols // COLS
        self.wins = [(s >> 4) % span for s in self.states]
        self.matrix = [[keys.lt.at(s, COLS * w + j) for j in range(COLS)]
                       for s, w in zip(self.states, self.wins)]
        self.x = self.b = self.code = None

    def trains(self):
        if getattr(self, "_trains", None):
            return self._trains
        tag = (tuple(map(tuple, self.matrix)), self.field.fp)
        kept = TRAINS.get(tag)
        if kept is not None:
            self._trains = kept
            return kept
        seen, tr = set(), []
        for row in self.matrix:
            for p in range(COLS // 2):
                u, v = row[2 * p] - 10, row[2 * p + 1] - 10
                u, v = (u - ANGLES if u > ANGLES // 2 else u), (v - ANGLES if v > ANGLES // 2 else v)
                if (u, v) == (0, 0) or (u, v) in seen or (-u, -v) in seen:
                    continue
                seen.add((u, v))
                amp, ph = self.field.wave(u, v)
                if amp > 0:
                    tr.append((amp, u, v, ph))
        if not tr:
            raise Sea("JUNGLE_LOST")
        self._trains = TRAINS[tag] = tr
        return tr

    def plates(self, rows, gate):
        gw = next((r[3] for r in rows or [] if r[0] == ADMIN), None)
        if gw is None or gw == self.idn:
            return []
        try:
            with MP_LOCK:
                found, gate_isl = way(self.trains(), self.idn, gw, gate)
        except Sea:
            return []
        state, lines, lp = [self.states[-1]], [], len(PLATE)

        def deal():
            state[0] = lfsr_jump(state[0], 8)
            return state[0]

        def plated(d, area, r):
            first = not any(t.startswith(PLATE) for t in lines)
            return PLATE + d[lp:lp + (4 if first else 5 if area >= SMALL else 3 + (r & 1))]
        path = [f for f in found if f[4]]
        tail = [f for f in found if not f[4]]
        seq = path + [(True,) + gate_isl[:2]]
        entry = next((k for k, f in enumerate(path) if not f[0] and seq[k + 1][0]), None)
        free = lambda k: k < len(path) and not path[k][0] and k != entry
        k = 0
        while k < len(path):
            claimed, d, p, area = path[k][:4]
            r = deal()
            if claimed:
                lines.append(plated(d, area, r))
            elif k == entry:
                nd, np_ = seq[k + 1][1], seq[k + 1][2]
                lines.append(d[:3] + str(gap(p, np_)) + nd[:2] + sector(gate, *np_)[1][-3:])
            elif area < SMALL and free(k + 1):
                text = d[:2 if area < SMALL // 2 else 3] + str(gap(p, path[k + 1][2]))
                k += 1
                if path[k][3] < SMALL and free(k + 1):
                    text += path[k][1][:2] + str(gap(path[k][2], path[k + 1][2]))
                    k += 1
                lines.append(text + path[k][1][:min(3, 9 - len(text))])
            else:
                lines.append(d[:6 + (r & 3)])
            k += 1
        k = 0
        while k < len(tail):
            claimed, d, p, area = tail[k][:4]
            r = deal()
            if area < SMALL // 2 and k + 1 < len(tail):
                lines.append(PLATE + d[lp:lp + 2] + str(gap(p, tail[k + 1][2])) + tail[k + 1][1][lp:lp + 2])
                k += 1
            else:
                lines.append(plated(d, area, r))
            k += 1
        lines.append(PLATE + gate_isl[2])
        return lines

    def _tag(self):
        return (self.entry, self.idn, self.keys.lt.data[:64], tuple(map(tuple, self.matrix)),
                self.field.fp, HEIGHT, PLANE, SAFE)

    def known(self):
        return self._tag() in CHAINS

    def taken(self, got):
        if got[0] != "ok":
            raise Sea(got[1])
        self._trains = TRAINS[(tuple(map(tuple, self.matrix)), self.field.fp)] = [
            (mp.make_mpf(a), u, v, mp.make_mpf(ph)) for a, u, v, ph in got[1]]
        CHAINS[self._tag()] = got[2]
        self.x, self.b, self.seat_ab, self.height = got[2]
        return self

    def solve(self):
        tag = self._tag()
        with MP_LOCK:
            if tag not in CHAINS:
                CHAINS[tag] = chain(self.trains(), self.idn)
            self.x, self.b, self.seat_ab, self.height = CHAINS[tag]
        return self

    def run(self, x, b):
        try:
            self.solve()
            self.code = None if (x, b) == (self.x, self.b) else "PFD_DIVERGE"
        except Sea as code:
            self.code = str(code)
        self.match = self.code is None
        return self.match

    def seat(self):
        if self.x is None:
            return "172.16.0.0"
        return "172.16.%d.%d" % self.seat_ab

    @staticmethod
    def probe(x, b):
        return hashlib.sha256((x + "/" + b).encode("ascii")).digest()[:16]

    def hop_tokens(self):
        lt = self.keys.lt
        return ["".join(ALPH[(lt.at(s + lt.rows // 2, COLS * w + i) - 10) % 62] for i in range(6 + (s & 3)))
                for s, w in zip(self.states, self.wins)]

    def clos_tokens(self):
        lt2 = _Shifted(self.keys.lt, self.keys.lt.rows // 3)
        toks = []
        for k in range(ROWS - 1):
            a, b = self.matrix[k][0], self.matrix[k][1]
            c, d = self.matrix[k + 1][0], self.matrix[k + 1][1]
            row, col = (a - 10) * ANGLES + (b - 10), (c - 10) * ANGLES + (d - 10)
            toks.append("Clos" + "".join(ALPH[(lt2.at(row, col + i) - 10) % 62]
                                         for i in range(3 + self.states[k] % 3)))
        return toks


class _Shifted:
    def __init__(self, table, by):
        self.table, self.by = table, by

    def at(self, row, col):
        return self.table.at(row + self.by, col)


def chain(trains, idn, digits=None):
    D = digits or DIGITS
    total = sum(t[0] for t in trains)
    step = mpf(1) / 4

    def setup():
        c = 2 * mp.pi / ANGLES
        return c, mpf(HEIGHT) / (2 * total)

    def prob(x, y, c):
        return (sum(a * mp.cos(c * (u * x + v * y) + ph) for a, u, v, ph in trains) + total) / (2 * total)

    def nearest(ox, oy, skip2, c):
        plane, seen = mpf(PLANE), {}

        def g(i, j):
            if (i, j) not in seen:
                seen[(i, j)] = prob(ox + i * step, oy + j * step, c)
            return seen[(i, j)]
        reach = 24
        while reach <= 4 * ANGLES:
            best = None
            for i in range(-reach, reach + 1):
                for j in range(-reach, reach + 1):
                    d2 = i * i + j * j
                    if d2 < skip2 or d2 > reach * reach or (best is not None and (d2, i, j) >= best):
                        continue
                    p = g(i, j)
                    if p > plane and all(p > g(i + a, j + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b):
                        best = (d2, i, j)
            if best is not None:
                return ox + best[1] * step, oy + best[2] * step
            reach += 12
        raise Sea("JUNGLE_LOST")

    def zoom(x, y, c):
        w, stop = step, mpf(10) ** -8
        while w > stop:
            best, bi, bj = None, 0, 0
            for i in range(-2, 3):
                for j in range(-2, 3):
                    p = prob(x + i * w / 2, y + j * w / 2, c)
                    if best is None or p > best:
                        best, bi, bj = p, i, j
            x, y = x + bi * w / 2, y + bj * w / 2
            if abs(bi) < 2 and abs(bj) < 2:
                w /= 2
        return x, y

    def derivs(x, y, c, scale):
        gx = gy = hxx = hxy = hyy = mpf(0)
        for a, u, v, ph in trains:
            t = c * (u * x + v * y) + ph
            s, co = mp.sin(t), mp.cos(t)
            kx, ky = c * u, c * v
            gx -= a * kx * s; gy -= a * ky * s
            hxx -= a * kx * kx * co; hxy -= a * kx * ky * co; hyy -= a * ky * ky * co
        return [scale * t for t in (gx, gy, hxx, hxy, hyy)]

    def centre(x, y):
        mp.dps = D + 60
        c, scale = setup()
        x, y = mpf(x), mpf(y)
        for _ in range(40):
            gx, gy, hxx, hxy, hyy = derivs(x, y, c, scale)
            det = hxx * hyy - hxy * hxy
            dx, dy = (gx * hyy - gy * hxy) / det, (gy * hxx - gx * hxy) / det
            x, y = x - dx, y - dy
            if max(abs(dx), abs(dy)) < mpf(10) ** -(D + 40):
                break
        else:
            raise Sea("JUNGLE_LOST")
        gx, gy, hxx, hxy, hyy = derivs(x, y, c, scale)
        mean, dev = (hxx + hyy) / 2, mp.sqrt(((hxx - hyy) / 2) ** 2 + hxy ** 2)
        if not mean + dev < 0:
            raise Sea("JUNGLE_LOST")
        return x, y, mean - dev, hxx, hxy, c
    keep = mp.dps
    try:
        mp.dps = 30
        c, _ = setup()
        x0 = ANGLES * mpf(twelve(idn, 0)) / 62 ** 12
        y0 = mpf(SAFE) * mpf(twelve(idn, 1)) / 62 ** 12
        px, py = nearest(x0, y0, 0, c)
        px, py = zoom(px, py, c)
        cx, cy, sharp, hxx, hxy, c = centre(px, py)
        height = prob(cx, cy, c)
        if not height < 1:
            raise Sea("BUTTERFLY_EFFECT")
        ten = mpf(10) ** D
        cut = lambda t: mfloor(t * ten) / ten
        r = cut(1 / abs(sharp))
        ang = mp.degrees(mp.atan2(sharp - hxx, hxy)) % 180
        ang = cut(ang if ang != 0 else mpf(180))
        x = mp.pi * r ** 3 / ang
        e = int(mfloor(mp.log10(x)))
        xs = str(int(mfloor(x * mpf(10) ** (D - 1 - e))))
        mp.dps = 30
        c2, _ = setup()
        ox, oy = mfloor(cx * 4) / 4, mfloor(cy * 4) / 4
        qx, qy = nearest(ox, oy, 9, c2)
        qx, qy = zoom(qx, qy, c2)
        nx, ny = centre(qx, qy)[:2]
        if abs(nx - cx) + abs(ny - cy) < mpf("0.01"):
            raise Sea("NO_BALANCE")
        bang = mp.degrees(mp.atan2(ny - cy, nx - cx)) % 360
        bs = str(int(mfloor(bang / 360 * ten))).zfill(D)
        seat = (int(mfloor(cx)) % ANGLES + 10, int(mfloor(cy)) % ANGLES + 10)
        return xs, bs, seat, float(height)
    finally:
        mp.dps = keep


def lane_start():
    signal.signal(signal.SIGINT, signal.SIG_IGN)


def lane_solve(depth, fp, matrix, idn, sea):
    global HEIGHT, PLANE, SAFE
    HEIGHT, PLANE, SAFE = sea
    field = Field.__new__(Field)
    field.depth, field.fp = depth, fp
    walk = Walk.__new__(Walk)
    walk.field, walk.matrix = field, matrix
    try:
        waves = walk.trains()
        return "ok", [(a._mpf_, u, v, ph._mpf_) for a, u, v, ph in waves], chain(waves, idn)
    except Sea as code:
        return "sea", str(code)


class Lanes:
    def __init__(self):
        self.count = max(1, min(4, (os.cpu_count() or 2) - 1))
        self.pool, self.lock = None, threading.Lock()

    def open(self):
        with self.lock:
            if self.pool is None:
                from concurrent.futures import ProcessPoolExecutor
                self.pool = ProcessPoolExecutor(self.count, multiprocessing.get_context("spawn"), lane_start)
            return self.pool

    def warm(self):
        for _ in range(self.count):
            self.open().submit(int)

    def submit(self, walk):
        return self.open().submit(lane_solve, walk.field.depth, walk.field.fp, walk.matrix, walk.idn,
                                  (HEIGHT, PLANE, SAFE))

    def close(self):
        with self.lock:
            pool, self.pool = self.pool, None
        if pool is not None:
            pool.shutdown(wait=False, cancel_futures=True)

LANES = Lanes()


def island_id(gate, i, j, height):
    n4 = 4 * ANGLES
    n = int.from_bytes(hmac.new(gate, b"clossys island" + i.to_bytes(2, "big") + j.to_bytes(2, "big"),
                                hashlib.sha512).digest(), "big")
    lead = []
    for p in (i, j):
        lo, hi = -(-p * 3844 // n4), (p + 1) * 3844 // n4 - 1
        n, r = divmod(n, hi - lo + 1)
        lead.append(ALPH[(lo + r) // 62] + ALPH[(lo + r) % 62])
    hq = min(62 ** 4 - 1, int(mfloor(height * 62 ** 4)))
    lead.append("".join(ALPH[hq // 62 ** k % 62] for k in (3, 2, 1, 0)))
    need = [12, 12, 12]
    for ch in "".join(lead):
        need[0 if ch.islower() else 1 if ch.isupper() else 2] -= 1
    rest = []
    for pool, k in zip((ALPH[36:], ALPH[10:36], ALPH[:10]), need):
        for _ in range(k):
            n, r = divmod(n, len(pool))
            rest.append(pool[r])
    for q in range(len(rest) - 1, 0, -1):
        n, r = divmod(n, q + 1)
        rest[q], rest[r] = rest[r], rest[q]
    deal = iter(rest)
    return "".join(ld + "".join(next(deal) for _ in range(12 - len(ld))) for ld in lead)


def island_place(d):
    n4 = 4 * ANGLES
    return n4 * twelve(d, 0) // 62 ** 12, n4 * twelve(d, 1) // 62 ** 12


def sector(gate, i, j):
    n4 = 4 * ANGLES
    h = hmac.new(gate, b"clossys sectors", hashlib.sha256).digest()
    out_ = []
    for v, shift in ((i, int.from_bytes(h[:4], "big") % n4), (j, int.from_bytes(h[4:8], "big") % n4)):
        best = None
        for k in range(SECTORS):
            q = (k * n4 // SECTORS + shift) % n4
            d = min((v - q) % n4, (q - v) % n4)
            if best is None or d < best[0]:
                best = (d, q)
        out_.append(best[1])
    return tuple(out_), "%02X%02X" % (out_[0] // 2, out_[1] // 2)


def gap(p, q):
    n4, half = 4 * ANGLES, 2 * ANGLES
    dx, dy = (q[0] - p[0] + half) % n4 - half, (q[1] - p[1] + half) % n4 - half
    return max(1, min(9, math.isqrt(dx * dx + dy * dy) // 2))


def way(trains, idn, gate_idn, gate):
    n4, half = 4 * ANGLES, 2 * ANGLES
    keep = mp.dps
    try:
        mp.dps = 30
        c, total, plane, seen = 2 * mp.pi / ANGLES, sum(t[0] for t in trains), mpf(PLANE), {}

        def g(i, j):
            i, j = i % n4, j % n4
            if (i, j) not in seen:
                x, y = mpf(i) / 4, mpf(j) / 4
                seen[(i, j)] = (sum(a * mp.cos(c * (u * x + v * y) + ph) for a, u, v, ph in trains) + total) / (2 * total)
            return seen[(i, j)]

        def crest(i, j):
            p = g(i, j)
            return p > plane and all(p > g(i + a, j + b) for a in (-1, 0, 1) for b in (-1, 0, 1) if a or b)

        def rings():
            if not RINGS:
                RINGS.extend(sorted((a * a + b * b, a, b) for a in range(-half, half) for b in range(-half, half)))
            return RINGS

        def nearest(i, j, most=1):
            got = []
            for _, a, b in rings():
                if crest(i + a, j + b):
                    got.append(((i + a) % n4, (j + b) % n4))
                    if len(got) == most:
                        return got
            if not got:
                raise Sea("JUNGLE_LOST")
            return got

        def start(d):
            safe = Fraction(SAFE)
            return nearest(n4 * twelve(d, 0) // 62 ** 12,
                           4 * safe.numerator * twelve(d, 1) // (safe.denominator * 62 ** 12))[0]

        def delta(p, t):
            return (t[0] - p[0] + half) % n4 - half, (t[1] - p[1] + half) % n4 - half

        def hops(p, t):
            path, been = [p], {p}
            while p != t:
                if len(path) > FAR:
                    raise Sea("JUNGLE_LOST")
                dx, dy = delta(p, t)
                reach = math.isqrt(dx * dx + dy * dy)
                s = STRIDE
                while True:
                    q = t if s >= reach else nearest(p[0] + dx * s // reach, p[1] + dy * s // reach)[0]
                    if q == t or q not in been:
                        break
                    s += STRIDE
                p = q
                been.add(p)
                path.append(p)
            return path

        def size(p):
            return int(mfloor((g(*p) - plane) * 100))

        def number(p):
            pt, reach = sector(gate, *p)[0], n4 // SECTORS // 2 + 2
            isl = sorted((a * a + b * b, a, b) for a in range(-reach, reach + 1) for b in range(-reach, reach + 1)
                         if crest(pt[0] + a, pt[1] + b) and sector(gate, pt[0] + a, pt[1] + b)[0] == pt)
            dx, dy = delta(pt, p)
            return isl.index((dx * dx + dy * dy, dx, dy)) + 1
        me, gw = start(idn), start(gate_idn)
        claimed = nearest(gw[0], gw[1], CLAIMS + 1)[1:]
        path = [p for p in hops(me, gw)[1:] if p != gw]
        last = [p for p in reversed(claimed) if p not in path and p != me]
        isl = lambda p: island_id(gate, p[0], p[1], g(*p))
        return ([(p in claimed, isl(p), p, size(p), p in path) for p in path + last],
                (isl(gw), gw, sector(gate, *gw)[1], number(gw)))
    finally:
        mp.dps = keep

T_HELLO, T_COOKIE, T_HELLO2, T_READY, T_DATA, T_DENIED = 1, 2, 3, 4, 5, 6
OP_PING, OP_LIST, OP_PREP, OP_BYE, OP_GATE, OP_SPEED = 1, 2, 3, 4, 5, 6
OP_FWD = 7
HELD, CONFIRMED, NO_SEAT, NEEDS_R, REFUSED, UNREACHABLE, NO_HOSTNAME = range(7)
NOT_FWD = "HOST_NOT_FORWARDED"
AUREUS_AB = " ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789.,-_:/@"
SITE_OK = re.compile(r"^[A-Za-z0-9._-]{1,64}$")
ADMIN, USER = 0, 1
NAME_OK = re.compile(r"^[A-Za-z0-9_-]{1,16}$")


def lock(key):
    return AESGCM(key)


def seal(key, nonce, aad, pt):
    return lock(key).encrypt(nonce, pt, aad)


def unseal(key, nonce, aad, ct):
    try:
        return lock(key).decrypt(nonce, ct, aad)
    except InvalidTag:
        return None


def kdf(key, label, n=32):
    got, t, i = b"", b"", 1
    while len(got) < n:
        t = hmac.new(key, t + label + bytes([i]), hashlib.sha256).digest()
        got, i = got + t, i + 1
    return got[:n]


def kem_mix(secrets_, transcript):
    return hmac.new(hashlib.sha256(b"clossys transcript" + transcript).digest(),
                    b"".join(len(x).to_bytes(2, "big") + x for x in secrets_), hashlib.sha256).digest()

FRAME_OVERHEAD = 14 + 8 + 16 + 16 + 13


def load_top():
    if CARRIER == "udp":
        return UDP_DATAGRAM - FRAME_OVERHEAD
    return RING_WIRE - 1

OP_MAP = 8
MAC1 = 16
USERS = {"nonblocking": 254,
         "traditional": 508}
USERS_MOST = USERS[USERS_MODE]
SAID = 4 + 2 + 1 + 2
DATA_LEAST = 14 + 8 + 16 + 16


def hello2_size(hqc, name_len):
    return (33 + KEM_CT + KEM_PK + (HQC_PK if hqc else 0) + 8 + (12 + 16 + 8 + name_len) + 16 + 16 + MAC1)


def fits(data):
    if not data:
        return False
    t, n = data[0], len(data)
    if t in (T_HELLO, T_COOKIE, T_DENIED):
        return n == 33
    if t == T_HELLO2:
        return hello2_size(False, 1) <= n <= hello2_size(True, 16)
    if t == T_READY:
        return 33 + KEM_CT + 16 + SAID + ID_SIGNS + 1 + 16 <= n <= 33 + KEM_CT + HQC_CT + 16 + SAID + ID_SIGNS + 16 + 16
    if t == T_DATA:
        return DATA_LEAST <= n <= load_top() + FRAME_OVERHEAD
    return False


def mac1_key(pk):
    return hashlib.sha256(b"clossys door" + pk).digest()


def door_key(pk):
    return kdf(mac1_key(pk), b"clossys wire " + WIRE)


def gate_key(gate):
    return kdf(gate, b"clossys gate " + WIRE)


def with_mac1(key, msg):
    return msg + hmac.new(key, msg, hashlib.sha256).digest()[:MAC1]


def mac1_ok(key, msg):
    return len(msg) > MAC1 and hmac.compare_digest(msg[-MAC1:], hmac.new(key, msg[:-MAC1], hashlib.sha256).digest()[:MAC1])

GUARD_NAME = re.compile(r"^[A-Za-z0-9_-]{1,32}$")


class Guard:
    def __init__(self, folder=None, log_name="guard.log", marks_name="guard.marks"):
        folder = folder or here()
        self.path = os.path.join(folder, log_name)
        self.marks_path = os.path.join(folder, marks_name)
        self.names, self.held, self.knocks = {}, set(), {}
        self.lock = threading.RLock()
        self._stamp = "unread"
        self.load()

    def log(self, text):
        try:
            with open(self.path, "a", encoding="utf-8") as fh:
                fh.write("%s  %s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), clean(text)))
        except OSError:
            pass

    def load(self):
        try:
            with open(self.marks_path, "rb") as fh:
                stamp = fh.read(1 << 20)
        except OSError:
            stamp = None
        if stamp == self._stamp:
            return False
        got = {}
        for line in (stamp or b"").decode("ascii", "ignore").splitlines():
            f = line.split()
            if len(f) == 3 and GUARD_NAME.match(f[0]) and f[1].isdigit() and f[2].isdigit():
                got[f[0].lower()] = {"name": f[0], "marked": float(f[1]) or None,
                                     "strikes": min(int(f[2]), 10 ** 6), "hs": 0.0}
        with self.lock:
            for k, rec in got.items():
                if k in self.names:
                    rec["hs"] = self.names[k]["hs"]
            self.names = got
            self.held &= set(k for k, r in got.items() if r["marked"])
            self._stamp = stamp
        return True

    def save(self):
        with self.lock:
            rows = ["%s %d %d" % (r["name"], int(r["marked"] or 0), r["strikes"])
                    for _, r in sorted(self.names.items()) if r["strikes"] or r["marked"]]
            tmp = self.marks_path + ".tmp"
            try:
                with open(tmp, "w", encoding="ascii", newline="\r\n") as fh:
                    fh.write("".join(r + "\n" for r in rows))
                os.replace(tmp, self.marks_path)
                with open(self.marks_path, "rb") as fh:
                    self._stamp = fh.read(1 << 20)
            except OSError:
                pass

    def _rec(self, name):
        return self.names.setdefault(name.lower(), {"name": name, "strikes": 0, "marked": None, "hs": 0.0})

    def strike(self, name, why, weight=1):
        if not name or not GUARD_NAME.match(name):
            return False
        with self.lock:
            rec = self._rec(name)
            rec["strikes"] += weight
            self.log("strike %s: %s (%d)" % (name, why, rec["strikes"]))
            marks = rec["marked"] is None and rec["strikes"] >= GUARD_MARK
            if marks:
                rec["marked"] = time.time()
                self.log("MARKED %s: stuck on S" % name)
            self.save()
            return marks

    def mark(self, name, why="by hand"):
        if not GUARD_NAME.match(name or ""):
            return False
        with self.lock:
            rec = self._rec(name)
            rec["strikes"] = max(rec["strikes"], GUARD_MARK)
            rec["marked"] = rec["marked"] or time.time()
            self.log("MARKED %s: %s" % (name, why))
            self.save()
        return True

    def unmark(self, name):
        with self.lock:
            rec = self.names.pop((name or "").lower(), None)
            self.held.discard((name or "").lower())
            if rec is None:
                return False
            self.log("unmarked %s (its strikes cleared)" % rec["name"])
            self.save()
        return True

    def clear(self, name):
        with self.lock:
            rec = self.names.get((name or "").lower())
            if rec is None or rec["marked"]:
                return False
            del self.names[name.lower()]
            self.log("strikes of %s cleared" % rec["name"])
            self.save()
        return True

    def marked(self, name):
        rec = self.names.get((name or "").lower())
        return bool(rec and rec["marked"])

    def knock(self, name):
        key, minute = name.lower(), int(time.time()) // 60
        with self.lock:
            c = self.knocks.get(key)
            if c is not None and c[1] == minute:
                c[0] += 1
                return
            if c is not None and c[0]:
                self.log("dropped %d more knocks of %s" % (c[0], name))
            if len(self.knocks) > 4096:
                self.knocks.clear()
            self.knocks[key] = [0, minute, name]
            self.log("dropped a knock of %s" % name)

    def flush(self):
        minute = int(time.time()) // 60
        with self.lock:
            for key, c in list(self.knocks.items()):
                if c[1] != minute:
                    if c[0]:
                        self.log("dropped %d more knocks of %s" % (c[0], c[2]))
                    del self.knocks[key]

    def handshake(self, name):
        if not self.marked(name):
            return True
        with self.lock:
            rec, key = self.names[name.lower()], name.lower()
            now = time.time()
            if GUARD == "drop" or now - rec["hs"] < GUARD_AGAIN or (key not in self.held and len(self.held) >= GUARD_HELD):
                self.knock(name)
                return False
            rec["hs"] = now
            self.held.add(key)
            self.log("held %s (%d held)" % (name, len(self.held)))
            return True


def id_of(gate, name):
    n = int.from_bytes(hmac.new(gate, b"clossys id" + name.lower().encode(), hashlib.sha256).digest(), "big")
    signs = []
    for pool in (ALPH[36:], ALPH[10:36].replace("Q", ""), ALPH[:10]):
        for _ in range(12):
            n, r = divmod(n, len(pool))
            signs.append(pool[r])
    for i in range(len(signs) - 1, 0, -1):
        n, r = divmod(n, i + 1)
        signs[i], signs[r] = signs[r], signs[i]
    return "".join(signs) + NOQ[sum(ALPH.index(ch) for ch in signs) % 61]


class Ratchet:
    def __init__(self, base, label):
        self.e, self.ck = 0, kdf(base, label + b" chain")
        self.held = {0: kdf(self.ck, b"key")}

    def peek(self, e):
        k = self.held.get(e)
        if k is not None:
            return k, None
        if e != self.e + 1:
            return None, None
        ck = kdf(self.ck, b"clossys turn")
        k = kdf(ck, b"key")
        return k, (e, ck, k)

    def commit(self, step):
        if step and step[0] == self.e + 1:
            e, ck, k = step
            self.held = {self.e: self.held[self.e], e: k}
            self.e, self.ck = e, ck

    def key(self, e):
        while e > self.e + 1:
            self.commit(self.peek(self.e + 1)[1])
        k, step = self.peek(e)
        self.commit(step)
        return k


class Session:
    skinned = 0

    def __init__(self, keys, gate, nc, nh, sid, mine, fresh=b"", idn="", hop=b""):
        hprk = hmac.new(gate, b"clossys hop" + nc + nh + hop, hashlib.sha256).digest()
        hop_key = kdf(hprk, b"clossys k1")
        self.hop_seed = int.from_bytes(kdf(hprk, b"lfsr2 seed", 2), "big") or 1
        prk = hmac.new(gate, b"clossys session" + nc + nh + fresh, hashlib.sha256).digest()
        self.seed = int.from_bytes(kdf(prk, b"lfsr seed" + idn.encode("ascii"), 2), "big") or 1
        self.row = lfsr_jump(self.seed, 8) % keys.kgt.rows
        line = bytes(keys.kgt.at(self.row, c) for c in range(keys.kgt.cols))
        key = kdf(prk, b"clossys key" + line)
        self.skin_seed = int.from_bytes(kdf(prk, b"lfsr skin", 2), "big") or 1
        self.check = kdf(key, b"clossys ready", 16)
        self.door = kdf(prk, b"clossys door" + idn.encode("ascii"))
        self.guide_seed = int.from_bytes(key[2:4], "big")
        self.fp = (hashlib.sha256(key).digest()[:8], hashlib.sha256(hop_key).digest()[:8])
        self.tx, self.rx = Ratchet(key, b"clossys k2"), Ratchet(key, b"clossys k2")
        self.htx, self.hrx = Ratchet(hop_key, b"clossys k1"), Ratchet(hop_key, b"clossys k1")
        self.keys, self.sid, self.mine = keys, sid, mine
        self.ctr, self.top, self.window = 0, -1, 0
        self.sea = None
        self.failed = self.door_bad = False
        self._pack = threading.Lock()
        self._open = threading.Lock()

    def _hop_nonce(self, d, ctr):
        st2 = lfsr_jump(self.hop_seed ^ (0x5555 if d else 0) or 1, 8 * (ctr + 1), POLY2)
        return bytes([d]) + ctr.to_bytes(8, "big") + bytes(self.keys.lt2.at(st2, 3 + j) for j in range(3))

    def turn(self, ctr=None):
        ctr = self.ctr if ctr is None else ctr
        return "Z" if ctr % EPOCH < TURN else "S"

    def deal(self, total, top=None):
        top = top or load_top()
        s, cuts, left = lfsr_jump(self.seed ^ 0x2A2A or 1, 8), [], total
        while left > 0:
            s = lfsr_jump(s, 8)
            z = (s * 0x9E37 + (s >> 3)) % RING_WIRE
            n = FLOOR + z % (top - FLOOR + 1)
            cuts.append(min(n, left))
            left -= cuts[-1]
        return cuts

    def _state(self, d, ctr):
        return lfsr_jump(self.skin_seed ^ (0x5555 if d else 0) or 1, 8 * (ctr + 1))

    def _skin(self, st, body):
        Session.skinned += 1
        n = len(body)
        if not n:
            return b""
        row = self.keys.lt.row_bytes(st)
        ks = (row * (n // len(row) + 1))[:n]
        return (int.from_bytes(body, "big") ^ int.from_bytes(ks, "big")).to_bytes(n, "big")

    def guide(self, rid, total):
        kept = getattr(self, "_guide", None)
        if kept and kept[0] == (rid, total, tuple(self.sea)):
            return kept[1]
        m = len(self.sea)
        n = (m + 1) // 2
        s = lfsr_jump((self.guide_seed ^ int.from_bytes(rid, "big")) or 1, 8)
        ks, burst = [], 0
        while len(ks) < total:
            deal = list(range(m))
            for i in range(m - 1, 0, -1):
                s = lfsr_jump(s, 8)
                r = s % (i + 1)
                deal[i], deal[r] = deal[r], deal[i]
            ks += [(burst, self.sea[k]) for k in deal[:n]]
            burst += 1
        self._guide = ((rid, total, tuple(self.sea)), ks[:total])
        return ks[:total]

    def phonons(self, op, rid, ans):
        cuts = [ans[i:i + PHONON] for i in range(0, len(ans), PHONON)]
        if not self.sea or len(cuts) > 255:
            return None
        ks = self.guide(rid, len(cuts))
        return [self.pack(bytes([op | 0xC0]) + rid + bytes([len(cuts), b, u + 128, v + 128]) + cut)
                for (b, (u, v)), cut in sorted(zip(ks, cuts))]

    def gather(self, rid, total, got):
        if not self.sea:
            return None
        ks = self.guide(rid, total)
        return b"".join(got[k] for k in ks) if all(k in got for k in ks) else None

    def pack(self, pt):
        with self._pack:
            ctr = self.ctr
            if ctr >= 2 ** 64 - 1:
                raise Sea("LFSR_RESEED")
            self.ctr += 1
            k2, k1 = self.tx.key(ctr // EPOCH), self.htx.key(ctr // EPOCH)
        head = bytes([T_DATA]) + self.sid + bytes([self.mine]) + ctr.to_bytes(8, "big")
        st = self._state(self.mine, ctr)
        nonce = head[5:14] + bytes(self.keys.lt2.at(st, j) for j in range(3))
        inner = seal(k2, nonce, head, pt)
        outer = seal(k1, self._hop_nonce(self.mine, ctr), head, inner)
        body = self._skin(st, outer)
        return head + hmac.new(self.door, head + body, hashlib.sha256).digest()[:8] + body

    def open(self, wire):
        self.failed = self.door_bad = False
        if len(wire) < DATA_LEAST or wire[0] != T_DATA or wire[5] == self.mine:
            return None
        head, tag, body = wire[:14], wire[14:22], wire[22:]
        if not hmac.compare_digest(tag, hmac.new(self.door, head + body, hashlib.sha256).digest()[:8]):
            self.door_bad = True
            return None
        ctr = int.from_bytes(wire[6:14], "big")
        with self._open:
            if ctr <= self.top - 64 or (ctr <= self.top and self.window >> (self.top - ctr) & 1):
                return None
            k2, s2 = self.rx.peek(ctr // EPOCH)
            k1, s1 = self.hrx.peek(ctr // EPOCH)
            if k2 is None or k1 is None:
                return None
            st = self._state(wire[5], ctr)
            nonce = wire[5:14] + bytes(self.keys.lt2.at(st, j) for j in range(3))
            inner = unseal(k1, self._hop_nonce(wire[5], ctr), head, self._skin(st, body))
            pt = None if inner is None else unseal(k2, nonce, head, inner)
            if pt is None:
                self.failed = True
                return None
            self.rx.commit(s2)
            self.hrx.commit(s1)
            if ctr > self.top:
                self.window = ((self.window << (ctr - self.top)) | 1) & (2 ** 64 - 1)
                self.top = ctr
            else:
                self.window |= 1 << (self.top - ctr)
            return pt


def tick8(s):
    for _ in range(8):
        s = (s >> 1) ^ (POLY if s & 1 else 0)
    return s


def aureus_places(num, den, kgt):
    d = str(num) + str(den) + "0" * 80
    s = 1
    for n in range(20):
        s ^= int(d[4 * n:4 * n + 4])
        if s == 0:
            s = 1
        s = tick8(s)
    row = s % kgt.rows
    p = list(range(256))
    for n in range(255):
        i = 255 - n
        j = ((kgt.at(row, n) - 10) * 89 + (kgt.at(row, n + 245) - 10)) % (i + 1)
        p[i], p[j] = p[j], p[i]
    return p, s


def aureus_serie(text, num, den, kgt):
    p, s = aureus_places(num, den, kgt)
    cells = []
    for ch in text:
        s = tick8(s)
        cell = (p[AUREUS_AB.index(ch)] + (s & 255)) & 255
        cells.append("0%X0%X" % (cell >> 4, cell & 15))
    return ":".join(cells)


def read_back(serie, num, den, kgt):
    p, s = aureus_places(num, den, kgt)
    q = [0] * 256
    for i, v in enumerate(p):
        q[v] = i
    text = ""
    for tk in serie.split(":"):
        if not re.match(r"^[0-9A-Fa-f]{4}$", tk):
            return None
        s = tick8(s)
        code = q[((int(tk[:2], 16) * 16 + int(tk[2:], 16)) - (s & 255)) & 255]
        text += AUREUS_AB[code] if code < len(AUREUS_AB) else "?"
    return text


def twin_r(num, den):
    d = str(num) + str(den) + "0" * 80
    g0, g1 = int(d[0:4]), int(d[4:8])

    def step(s, c):
        s ^= c
        return tick8(s or 1)
    s0 = step(1, g0)
    for a in range(1000, 10000):
        b = step(1, a) ^ s0 ^ g1
        if a != g0 and b <= 9999 and step(1, a) ^ b:
            return int("%d%04d%s" % (a, b, str(num)[8:])), den
    return None


def split_r(text):
    m = re.match(r"^([0-9]{1,60})/([0-9]{1,60})$", (text or "").strip().replace(" ", ""))
    return (int(m.group(1)), int(m.group(2))) if m else None


def labelled(path, label):
    try:
        with open(path, "rb") as fh:
            text = fh.read().decode("utf-8", "ignore")
    except OSError:
        return None
    for line in text.splitlines():
        head, _, rest = line.partition(":")
        if head.strip().lstrip("\ufeff") == label and rest.strip():
            return rest.strip()
    return None


def find_file(folders, *parts):
    for folder in folders:
        path = os.path.join(folder, *parts)
        if os.path.isfile(path):
            return path
    return None

_SECTOR_FILES = {}


def sector_rows(folder):
    try:
        names = sorted(n for n in os.listdir(folder) if re.match(r"^DXo[0-9A-F]{4}\.clos$", n))
        stamp = tuple((n, os.stat(os.path.join(folder, n)).st_mtime_ns) for n in names)
    except OSError:
        return []
    kept = _SECTOR_FILES.get(folder)
    if kept and kept[0] == stamp:
        return kept[1]
    rows = []
    for name in names:
        try:
            with open(os.path.join(folder, name), "r", encoding="ascii", errors="ignore") as fh:
                for line in fh:
                    f = line.split()
                    if len(f) == 3 and f[0].isdigit() and re.match(r"^172\.16\.\d{1,3}\.\d{1,3}$", f[1]) and SITE_OK.match(f[2]):
                        rows.append((name[:-5], f[0], f[1], f[2]))
        except OSError:
            continue
    if len(_SECTOR_FILES) > 64:
        _SECTOR_FILES.clear()
    _SECTOR_FILES[folder] = (stamp, rows)
    return rows


def seat_of(folders, site):
    for folder in folders:
        for sec, num, seat, name in sector_rows(folder):
            if name.lower() == site.lower():
                return sec, num, seat
    return None

FIELD_ORDER = 128


def place(idn):
    n = 0
    for ch in idn:
        n = n * 62 + ALPH.index(ch)
    return n * (1 << 256) // 62 ** len(idn)

place_of = place


def d2xy(order, d):
    x = y = 0
    s, t = 1, d
    while s < (1 << order):
        rx = 1 & (t >> 1)
        ry = 1 & (t ^ rx)
        if ry == 0:
            if rx == 1:
                x, y = s - 1 - x, s - 1 - y
            x, y = y, x
        x += s * rx
        y += s * ry
        t >>= 2
        s <<= 1
    return x, y


def hyper_sector(idn):
    return place(idn) >> 248


def seat_wish(idn):
    p = place(idn)
    s, n = p >> 248, 1 + ((p >> 240) & 0xFF) % 254
    if (s, n) == (0, 1):
        n = 2
    return s, n


def prefix32(addr):
    try:
        ip = ipaddress.ip_address(str(addr).split("%")[0])
    except ValueError:
        return 0
    if ip.version == 6 and ip.ipv4_mapped is not None:
        ip = ip.ipv4_mapped
    if ip.is_loopback or ip.is_unspecified:
        return 0
    if ip.version == 4:
        a, b = ip.packed[0], ip.packed[1]
        return (0x2002 << 16) | (a << 8) | b
    return int.from_bytes(ip.packed[:4], "big")


def spot(idn, pre=None):
    p = place(idn)
    if pre is None:
        return p
    return (pre << 224) | (p & ((1 << 224) - 1))


def map_cell(sp, level=0):
    x, y = d2xy(FIELD_ORDER, sp)
    shift = FIELD_ORDER - 4 * (level + 1)
    return (x >> shift) & 15, (y >> shift) & 15


def top_cell(sp, level=0):
    return (sp >> (248 - 8 * level)) & 0xFF

MAP_ME, MAP_GATE, MAP_ON, MAP_OFF = 1, 2, 3, 4
MAP_SIGN = {MAP_ME: "@", MAP_GATE: "C", MAP_ON: "o", MAP_OFF: "."}


def map_lines(rows, level_cell=None):
    grid = [[0] * 16 for _ in range(16)]
    for kind, x, y in rows:
        cur = grid[y][x]
        if cur == 0 or kind < cur:
            grid[y][x] = kind
    lines = ["\u2554" + "\u2550" * 33 + "\u2557"]
    for y in range(15, -1, -1):
        lines.append("\u2551 " + " ".join(MAP_SIGN.get(grid[y][x], " ") for x in range(16)) + " \u2551")
    lines.append("\u255a" + "\u2550" * 33 + "\u255d")
    return lines

ASK_SECRET = {"ask": None}


def ask_secret(prompt):
    fn = ASK_SECRET["ask"]
    if fn is not None:
        return fn(prompt)
    try:
        return getpass.getpass(prompt)
    except (EOFError, KeyboardInterrupt):
        out()
        return ""


def stretch(word, salt, n):
    return hashlib.scrypt(word.encode("utf-8"), salt=salt, n=n, r=8, p=1, maxmem=n * 1024 + (1 << 24), dklen=32)


def tlv(fields):
    return b"".join(t.encode("ascii") + len(v).to_bytes(4, "big") + v for t, v in sorted(fields.items()))


def untlv(body):
    got, i = {}, 0
    while i + 5 <= len(body):
        tag, ln = body[i:i + 1].decode("ascii", "replace"), int.from_bytes(body[i + 1:i + 5], "big")
        if i + 5 + ln > len(body):
            raise Short()
        got[tag] = body[i + 5:i + 5 + ln]
        i += 5 + ln
    return got


def access_salt(keys, gate):
    return hashlib.sha256(b"clossys access" + keys.lt.data + gate).digest()


def access_proof(word, keys, gate):
    return stretch(word.strip(), access_salt(keys, gate), 2 ** 15)


def access_verifier(word, keys, gate):
    return hashlib.sha256(access_proof(word, keys, gate)).digest()


def lock_block(own, passphrase):
    salt, nonce = secrets.token_bytes(16), secrets.token_bytes(12)
    key = stretch(passphrase, salt, 2 ** 17)
    inner = tlv({t: v for t, v in own.items() if t != "N"})
    return {"N": own["N"], "L": salt + nonce + seal(key, nonce, b"clossys lock" + own["N"], inner)}


def open_block(carried, passphrase):
    blob = carried.get("L", b"")
    if len(blob) < 16 + 12 + 16:
        return None
    key = stretch(passphrase, blob[:16], 2 ** 17)
    inner = unseal(key, blob[16:28], b"clossys lock" + carried.get("N", b""), blob[28:])
    if inner is None:
        return None
    try:
        got = untlv(inner)
    except Short:
        return None
    got["N"] = carried.get("N", b"")
    return got


def is_locked(keys):
    return "L" in keys.carried("key.clos")


def master_keys(keys, passphrase=None):
    own = keys.carried("key.clos")
    if "L" not in own:
        return own if "S" in own and "Q" in own else {}
    word = passphrase if passphrase is not None else ask_secret("Enter passphrase: ")
    got = open_block(own, word)
    if got is None:
        raise Sea("GATE_SEALED key.clos")
    return got


def rewrite_master(folder, keys, fields, backup=True):
    path = os.path.join(folder, "key.clos")
    rows, cols, _ = TABLES["key.clos"]
    cells = random_cells(rows * cols)
    for r in range(rows):
        for c in range(GATE_COLS):
            cells[r * cols + c] = keys.key.at(r, c)
    fill("key.clos", cells, fields)
    if backup and os.path.isfile(path):
        shutil.copy2(path, path + ".bak")
    tmp = path + ".tmp"
    with open(tmp, "wb") as fh:
        fh.write(table_text("key.clos", cells))
    os.replace(tmp, path)
    keys._carried.pop("key.clos", None)
    keys.key = Table("key.clos", folder)

ISNP_PUB = "issuer_nemesis.pub"
ISNP_PK, ISNP_SIG = 2592, 4627
ISNP_LICENCE, ISNP_FILE = b"clossys licence", b"clossys file"
FILE_MOST = 2 ** 30


def issuer_key(passphrase, name):
    if mldsa is None:
        raise Sea("TAG_MISSING ml-dsa")
    return mldsa.MLDSA87PrivateKey.from_seed_bytes(stretch(passphrase, b"clossys issuer" + name, 2 ** 17))


def licence_of(keys, static, plate=None):
    gate_cells = bytes(keys.key.at(r, c) for r in range(keys.key.rows) for c in range(GATE_COLS))
    parts = ((PLATE if plate is None else plate).encode("ascii"), gate_cells, bytes(keys.lt.data), static)
    return b"CLOSSYS ISNP 1" + b"".join(len(p).to_bytes(4, "big") + p for p in parts)


def isnp_ok(pk, sig, msg, context):
    if mldsa is None:
        raise Sea("TAG_MISSING ml-dsa")
    if len(pk) != ISNP_PK or len(sig or b"") != ISNP_SIG:
        return False
    try:
        mldsa.MLDSA87PublicKey.from_public_bytes(pk).verify(sig, msg, context=context)
        return True
    except (InvalidSignature, ValueError):
        return False


def pub_text(pk):
    b = base64.b64encode(pk).decode("ascii")
    return "\r\n".join(["-----BEGIN ISNP ML-DSA-87-----"] + [b[i:i + 64] for i in range(0, len(b), 64)]
                       + ["-----END ISNP ML-DSA-87-----", ""]).encode("ascii")


def read_pub(path):
    try:
        with open(path, "rb") as fh:
            lines = fh.read(65536).decode("ascii", "replace").split()
    except OSError:
        return None
    try:
        pk = base64.b64decode("".join(lines[lines.index("ML-DSA-87-----") + 1:lines.index("-----END")]), validate=True)
    except ValueError:
        pk = b""
    if len(pk) != ISNP_PK:
        raise Sea("TAG_MISSING " + ISNP_PUB)
    return pk


def pinned():
    if getattr(sys, "frozen", False):
        return read_pub(os.path.join(getattr(sys, "_MEIPASS", ""), ISNP_PUB)), "exe"
    return read_pub(os.path.join(here(), ISNP_PUB)), "file"


def isnp_line(keys, licence, static, pin=None):
    pk, where = pinned() if pin is None else pin
    if pk is None:
        return "ISNP: no issuer key" if pin is not None else no_key_words(keys, licence, static)
    if not static or not isnp_ok(pk, licence, licence_of(keys, static), ISNP_LICENCE):
        raise Sea("GATE_SEALED ISNP")
    return "ISNP: %s signed%s" % (PLATE.upper(), "" if where == "exe" else "  (%s beside the program)" % ISNP_PUB)


def beside():
    if not getattr(sys, "frozen", False):
        return None
    try:
        return loose_pub() if pinned()[0] is None else None
    except Sea:
        return b""


def no_key_words(keys=None, licence=None, static=None):
    pk = beside()
    if pk is None:
        return "ISNP: no issuer key"
    if pk == b"":
        return "ISNP: the %s beside the program is broken" % ISNP_PUB
    own = keys.carried("key.clos") if keys is not None else {}
    if "L" in own or ("S" in own and "Q" in own):
        good = static and isnp_ok(pk, licence, licence_of(keys, static), ISNP_LICENCE)
        return "ISNP: %s %s  (%s beside the program, not built into this exe yet)" % (
            PLATE.upper(), "signed" if good else "NOT signed by this key, run issuer", ISNP_PUB)
    return "ISNP: %s lies beside the program, but is not built into this exe: not taken" % ISNP_PUB


def sealed_words(code):
    return '[GATE_SEALED] "ISNP"' if str(code) == "GATE_SEALED ISNP" else "[ " + str(code) + " ]"


def write_new(path, data):
    with open(path + ".tmp", "wb") as fh:
        fh.write(data)
    os.replace(path + ".tmp", path)


def loose_pub():
    return read_pub(os.path.join(here(), ISNP_PUB))


def issuer_main():
    flow()
    keys = Keys()
    own, word = owner(keys)
    was = loose_pub()
    if word is None:
        word = ask_secret("Enter passphrase: ") if was else new_passphrase()
    if not word:
        return
    key = issuer_key(word, own["N"])
    pk = key.public_key().public_bytes_raw()
    if was not in (None, pk):
        raise Sea("GATE_SEALED %s (it holds another issuer's key: move it away to start a new one)" % ISNP_PUB)
    static = mlkem.MLKEM1024PrivateKey.from_seed_bytes(own["S"]).public_key().public_bytes_raw()
    own = dict(own)
    own["I"] = key.sign(licence_of(keys, static), context=ISNP_LICENCE)
    locked = is_locked(keys)
    rewrite_master(here(), keys, lock_block(own, word) if locked else own, backup=not locked)
    write_new(os.path.join(here(), ISNP_PUB), pub_text(pk))
    again = Keys()
    if not isnp_ok(pk, master_keys(again, word).get("I"), licence_of(again, static), ISNP_LICENCE):
        raise Sea("FATAL key.clos (the licence did not read back)")
    out("ISNP: %s signed" % PLATE.upper())
    out("%s written: it goes into the exe (nemesis.spec takes it), and to the public." % ISNP_PUB)
    held, where = pinned()
    if where == "exe" and held not in (None, pk):
        out("This exe holds another issuer's key and will refuse these tables: build it again with this one.")
    out("Folders issued before this carry no licence: issue them again.")
    out("DONE!")


def file_whole(path):
    path = path.strip().strip('"')
    try:
        if os.path.getsize(path) > FILE_MOST:
            raise Sea("BUTTERFLY_EFFECT " + os.path.basename(path))
        with open(path, "rb") as fh:
            return path, fh.read()
    except OSError:
        raise Sea("JUNGLE_LOST " + path)


def sign_main(path):
    path, data = file_whole(path)
    name = Table("key.clos")
    name = unpack(name, "key.clos").get("N")
    if not name:
        raise Sea("TAG_MISSING key.clos (not a master)")
    known = pinned()[0] or loose_pub()
    if known is None:
        raise Sea("TAG_MISSING %s (--issuer makes it)" % ISNP_PUB)
    word = ask_secret("Enter passphrase: ")
    if not word:
        return
    key = issuer_key(word, name)
    if key.public_key().public_bytes_raw() != known:
        raise Sea("GATE_SEALED " + ISNP_PUB)
    sig = key.sign(data, context=ISNP_FILE)
    write_new(path + ".serie", ("ISNP  : %s\r\nserie : %s\r\n" % (
        ISNP_PUB, ":".join("0%X0%X" % (b >> 4, b & 15) for b in sig))).encode("ascii"))
    out("%s.serie" % path)
    out("DONE!")


def verify_file(path, pk):
    path, data = file_whole(path)
    serie = labelled(path + ".serie", "serie")
    if serie is None:
        raise Sea("TAG_MISSING %s.serie" % path)
    cells = serie.replace(" ", "").split(":")
    if len(cells) != ISNP_SIG or not all(re.match(r"^0[0-9A-Fa-f]0[0-9A-Fa-f]$", c) for c in cells):
        return False
    return isnp_ok(pk, bytes(int(c[1] + c[3], 16) for c in cells), data, ISNP_FILE)


def verify_main(path):
    pk, where = pinned()
    if pk is None:
        out(no_key_words())
        return False
    good = verify_file(path, pk)
    out("ISNP: %s signed" % PLATE.upper() if good else '[GATE_SEALED] "ISNP"')
    if where == "file":
        out("(checked with the %s beside the program)" % ISNP_PUB)
    return good


class Host(threading.Thread):
    def __init__(self, keys, field, gate, name="V3RDAD", bind="127.0.0.1", port=0, ticket_key=None, log=None, sk=None,
                 guard=None, access=None, folder=None, licence=None):
        threading.Thread.__init__(self, daemon=True)
        self.keys, self.field, self.gate, self.name = keys, field, gate, name
        fam = socket.AF_INET6 if ":" in bind else socket.AF_INET
        self.sock = socket.socket(fam, socket.SOCK_DGRAM)
        if fam == socket.AF_INET6:
            try:
                self.sock.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0 if bind == "::" else 1)
            except (OSError, AttributeError):
                pass
        self.sock.bind((bind, port))
        self.addr = self.sock.getsockname()[:2]
        self.listen_text = ("[%s]:%d" if ":" in self.addr[0] else "%s:%d") % self.addr + (
            "  IPv4+IPv6" if bind == "::" else "  IPv6 only" if fam == socket.AF_INET6 else "  IPv4 only")
        self.ticket_key = ticket_key or secrets.token_bytes(32)
        self.deal_key = kdf(self.ticket_key, b"clossys deal")
        self.cookie_key = secrets.token_bytes(32)
        self.sessions, self.users, self.order = {}, {}, []
        self._say = log or (lambda text: None)
        self.activity = collections.deque(maxlen=400)
        self.console = False
        self.kem = KEM
        self.sk = sk or mlkem.MLKEM1024PrivateKey.generate()
        self.pk = self.sk.public_key().public_bytes_raw()
        self.door = door_key(self.pk)
        self.home = folder or here()
        self.folders = [here()] + ([os.getcwd()] if os.path.abspath(os.getcwd()) != here() else [])
        self.pending, self.tag = Held(4096, 30), 0
        self.guard = guard or Guard()
        self.access = access
        self.licence = licence or b""
        self.mode, self.most = USERS_MODE, USERS_MOST
        room = max(256, 2 * self.most)
        self.fresh = Held(room, 20)
        self.stamps = Held(4096)
        self.readies = Held(room, 20)
        self.seated = {}
        self.holders = {}
        self.stats = collections.Counter()
        self._revoked = (None, set())
        self.reseal = None
        self.alive = True

    def fingerprint(self):
        return hashlib.sha256(self.gate + self.pk).hexdigest()[:16]

    def online(self):
        now = time.time()
        return [(u["name"], u["seat"], int(now - u.get("seen", now))) for u in (self.users[k] for k in self.order)
                if u.get("on") and u.get("sid") in self.sessions]

    def revoked_names(self):
        try:
            return sorted(os.listdir(os.path.join(self.home, "revoked")))[:4096]
        except OSError:
            return []

    def expiry(self, name):
        folder = find_named(os.path.join(self.home, "issued"), name)
        try:
            stamp = os.stat(os.path.join(folder, "LT2_SSY")).st_mtime_ns
        except (OSError, TypeError):
            return None
        cache = self.__dict__.setdefault("_expiry", {})
        hit = cache.get(name.lower())
        if hit and hit[0] == stamp:
            return hit[1]
        try:
            got = self.ticket_days(unpack(Table("LT2_SSY", folder), "LT2_SSY").get("T", b""))
        except Sea:
            got = None
        cache[name.lower()] = (stamp, got)
        return got

    def new_invite(self, name, days, address=None):
        return issue_invite(self, name, days, address)

    def set_access(self, word):
        if self.reseal is None:
            return False
        a = access_verifier(word, self.keys, self.gate)
        self.reseal(a)
        self.access = a
        return True

    def log(self, text):
        self.activity.append((time.time(), text))
        if not self.console:
            self._say(text)

    def invite(self, name, days=30):
        if not NAME_OK.match(name):
            raise ValueError("a name is 1 to 16 letters, digits, _ or -")
        nonce = secrets.token_bytes(12)
        body = int(time.time() + days * 86400).to_bytes(8, "big") + name.encode("ascii")
        return nonce + seal(self.ticket_key, nonce, b"clossys ticket", body)

    def ticket_days(self, ticket):
        body = unseal(self.ticket_key, ticket[:12], b"clossys ticket", ticket[12:]) if 28 < len(ticket) < 200 else None
        return int.from_bytes(body[:8], "big") if body else None

    def user_keys(self, name):
        return UserKeys(self.keys, self.deal_key, id_of(self.gate, name))

    def pass_for(self, name, days=30):
        return self.user_keys(name), self.gate, self.addr, self.invite(name, days), self.pk

    def issue(self, name, days, folder):
        if not NAME_OK.match(name):
            raise ValueError("a name is 1 to 16 letters, digits, _ or -")
        return issue(self.keys, self.deal_key, self.gate, name, self.invite(name, days), self.pk, self.name, folder,
                     self.licence)

    def _cookie(self, peer, nc, minute):
        msg = repr(peer[:2]).encode() + nc + minute.to_bytes(8, "big")
        return hmac.new(self.cookie_key, msg, hashlib.sha256).digest()[:16]

    def run(self):
        self.sock.settimeout(0.5)
        last = 0.0
        while self.alive:
            if time.time() - last >= 1.0:
                last = time.time()
                try:
                    self.tick()
                except Exception:
                    pass
            try:
                data, peer = self.sock.recvfrom(65535)
            except socket.timeout:
                continue
            except OSError:
                if not self.alive:
                    break
                continue
            try:
                reply = self.handle(data, peer)
            except Exception:
                self.stats["noise"] += 1
                reply = None
            for wire in (reply if isinstance(reply, list) else [reply] if reply else []):
                try:
                    self.sock.sendto(wire, peer)
                except OSError:
                    pass

    def close(self):
        self.alive = False
        try:
            self.sock.close()
        except OSError:
            pass

    def tick(self):
        self.guard.load()
        self.guard.flush()
        for rec in list(self.users.values()):
            if rec.get("on") and self.revoked(rec["name"]):
                self.kick(rec["name"], "revoked")

    def revoked(self, name):
        try:
            return name.lower() in set(n.lower() for n in os.listdir(os.path.join(self.home, "revoked")))
        except OSError:
            return False

    def kick(self, name, why="kicked"):
        rec = self.users.get((name or "").lower())
        if rec is None or rec.get("sid") not in self.sessions:
            return False
        del self.sessions[rec["sid"]]
        rec.update(on=False, open=False)
        rec.pop("prefix", None)
        rec.pop("sites", None)
        self.log("%s %s  172.16.%d.%d" % (why, rec["name"], rec["seat"][0], rec["seat"][1]))
        return True

    def handle(self, data, peer):
        if not fits(data):
            self.stats["noise"] += 1
            return None
        t, minute = data[0], int(time.time()) // 60
        if t in (T_HELLO, T_HELLO2) and not mac1_ok(self.door, data):
            self.stats["door_bad"] += 1
            return None
        if t == T_HELLO:
            self.stats["hello"] += 1
            return bytes([T_COOKIE]) + data[1:17] + self._cookie(peer, data[1:17], minute)
        if t == T_HELLO2:
            return self.bind(data, peer, minute)
        if t == T_DATA:
            return self.frame(data, peer)
        self.stats["noise"] += 1
        return None

    def seat_for(self, idn, name):
        s, n = seat_wish(idn)
        for k in range(254):
            cand = (s, 1 + (n - 1 + k) % 254)
            if cand != (0, 1) and cand not in self.seated:
                self.seated[cand] = name
                return cand
        raise Sea("JUNGLE_LOST seat")

    def deny(self, kr, nc, why):
        self.stats[why] += 1
        return bytes([T_DENIED]) + nc + hmac.new(kr, b"clossys denied" + nc, hashlib.sha256).digest()[:16]

    def bind(self, data, peer, minute):
        nc, cookie, head = data[1:17], data[17:33], data[:33]
        if not any(hmac.compare_digest(cookie, self._cookie(peer, nc, m)) for m in (minute, minute - 1)):
            self.stats["cookie_bad"] += 1
            return None
        again = self.readies.get(hashlib.sha256(data).digest())
        if again is not None:
            return again
        outer = unseal(gate_key(self.gate), nc[:12], head, data[33:-MAC1])
        if outer is None or len(outer) <= KEM_CT:
            self.stats["noise"] += 1
            return None
        ct0, inner = outer[:KEM_CT], outer[KEM_CT:]
        try:
            ss0 = self.sk.decapsulate(exact(ct0, KEM_CT))
        except Exception:
            return None
        self.stats["dec"] += 1
        kt, kr = kdf(ss0, b"clossys ticket"), kdf(ss0, b"clossys ready")
        offer = unseal(kt, nc[12:16] + bytes(8), head + ct0, inner)
        hqc = "hqc5" in self.kem
        need = KEM_PK + (HQC_PK if hqc else 0) + 8
        if offer is None or len(offer) <= need:
            self.stats["ticket_bad"] += 1
            return None
        pk1, hpk = offer[:KEM_PK], offer[KEM_PK:need - 8]
        stamp, ticket = int.from_bytes(offer[need - 8:need], "big"), offer[need:]
        body = unseal(self.ticket_key, ticket[:12], b"clossys ticket", ticket[12:]) if 28 < len(ticket) < 200 else None
        if body is None or int.from_bytes(body[:8], "big") < time.time():
            return self.deny(kr, nc, "ticket_bad")
        name = body[8:].decode("ascii", "ignore")
        if not NAME_OK.match(name):
            return None
        if self.revoked(name):
            self.log("revoked %s knocked" % name)
            return self.deny(kr, nc, "revoked")
        if not self.guard.handshake(name):
            self.stats["marked"] += 1
            return None
        if name.lower() not in self.users and len(self.order) >= self.most:
            self.log("full: %s refused (%d users)" % (name, self.most))
            return self.deny(kr, nc, "full")
        if stamp <= self.stamps.get(name.lower(), 0):
            self.stats["replay"] += 1
            return None
        self.stamps[name.lower()] = stamp
        try:
            ss1, ct1 = mlkem.MLKEM1024PublicKey.from_public_bytes(exact(pk1, KEM_PK)).encapsulate()
            ss2, ct2 = b"", b""
            if hqc:
                with oqs.KeyEncapsulation(HQC) as k:
                    ct2, ss2 = k.encap_secret(exact(hpk, HQC_PK))
        except Exception:
            return None
        self.stats["enc"] += 1
        capsule = ct1 + ct2
        rec = self.users.get(name.lower())
        if rec is None:
            idn = id_of(self.gate, name)
            rec = {"name": name, "rank": USER, "num": len(self.order) + 2, "idn": idn, "seat": self.seat_for(idn, name)}
            self.users[name.lower()] = rec
            self.order.append(name.lower())
        nh = secrets.token_bytes(16)
        sid = secrets.token_bytes(4)
        while sid in self.sessions or sid in self.fresh:
            sid = secrets.token_bytes(4)
        fresh = kem_mix([ss0, ss1, ss2], data + capsule)
        hop = kem_mix([ss1], b"k1" + data + capsule)
        sess = Session(UserKeys(self.keys, self.deal_key, rec["idn"]), self.gate, nc, nh, sid, 1, fresh,
                       rec["idn"], hop)
        self.fresh[sid] = (sess, rec, peer)
        head4 = bytes([T_READY]) + nc + nh
        said = sid + rec["num"].to_bytes(2, "big") + bytes([rec["rank"], *rec["seat"]]) + rec["idn"].encode() \
            + name.encode("ascii")
        ready = head4 + seal(kr, nh[:12], head4, capsule + sess.check + said)
        self.readies[hashlib.sha256(data).digest()] = ready
        return ready

    def promote(self, sid, sess, rec, peer):
        old = rec.get("sid")
        if old in self.sessions:
            del self.sessions[old]
        self.sessions[sid] = (sess, rec)
        rec.update(sid=sid, on=True, seen=time.time(), open=False, prefix=prefix32(peer[0]), prep_closed=0,
                   walks=Held(16), budget={"prep": Budget(0.5, 4), "up": Budget(6.4, 64), "down": Budget(0.8, 8),
                                           "list": Budget(2, 8), "fwd": Budget(8, 16), "map": Budget(1, 4)})
        rec.pop("sites", None)
        rec.pop("sea", None)
        self.stats["bound"] += 1
        self.log("login  172.16.%d.%d  %s" % (rec["seat"][0], rec["seat"][1], rec["name"]))

    def frame(self, data, peer):
        sid = data[1:5]
        hit, new = self.sessions.get(sid), None
        if hit is None:
            new = self.fresh.get(sid)
            if new is None:
                self.stats["noise"] += 1
                return None
            hit = new[:2]
        sess, rec = hit
        pt = sess.open(data)
        if pt is None:
            self.stats["door_bad" if sess.door_bad else "tag_bad"] += 1
            return None
        if new is not None:
            self.fresh.pop(sid)
            self.promote(sid, sess, rec, new[2])
        if len(pt) < 3:
            return None
        if self.guard.marked(rec["name"]):
            return None
        rec["seen"], rec["peer"] = time.time(), peer
        if pt[0] == OP_FWD:
            if not rec["budget"]["fwd"].take():
                return None
            return self.forward(sess, rec, pt[1:3], pt[3:], peer)
        if pt[0] == OP_FWD | 0x80:
            return self.back(rec, pt[1:3], pt[3:])
        ans = self.serve(rec, pt[0], pt[1:3], pt[3:])
        if ans is not None and len(ans) > PHONON:
            sess.sea = rec.get("sea")
            return sess.phonons(pt[0], pt[1:3], ans)
        return sess.pack(bytes([pt[0] | 0x80]) + pt[1:3] + ans) if ans is not None else None

    def confirm(self, rec, site, r):
        if find_file(self.folders, "key_" + site):
            return HELD
        if not r and site.lower() in rec.get("sites", ()):
            return CONFIRMED
        hostname = find_file(self.folders, site, "hostname") or ""
        serie = labelled(hostname, "serie")
        if not r:
            return NEEDS_R
        line = labelled(hostname, "R")
        if serie is None or line is None:
            return NO_HOSTNAME
        nd = split_r(r)
        if (nd is None or read_back(serie.replace(" ", ""), nd[0], nd[1], self.keys.kgt) != site
                or not hmac.compare_digest(r_line(site, nd[0], nd[1]), line.replace(" ", "").lower())):
            self.guard.strike(rec["name"], "a wrong R for " + site)
            return REFUSED
        rec.setdefault("sites", set()).add(site.lower())
        return CONFIRMED

    def holder(self, seat):
        hit = self.sessions.get(self.holders.get(seat))
        if hit is None:
            return None
        sess, rec = hit
        if rec.get("on") and rec.get("open") and "peer" in rec and time.time() - rec.get("seen", 0) < 600 \
                and any(w.x is not None and w.seat() == seat for w in rec["walks"].values()):
            return sess, rec
        return None

    def forward(self, sess, rec, rid, body, peer):
        if not rec.get("open"):
            return None
        try:
            cut = Cut(body)
            n = cut.byte()
            site = cut.text(n)
            m = cut.byte() if cut.left() else 0
            r, load = cut.text(m), cut.rest()
        except (Short, UnicodeDecodeError):
            return None

        def answer(status, extra=b""):
            return sess.pack(bytes([OP_FWD | 0x80]) + rid + bytes([status]) + extra)
        if not SITE_OK.match(site):
            return answer(NO_SEAT)
        place_ = seat_of(self.folders, site)
        if place_ is None:
            return answer(NO_SEAT)
        seat = place_[2]
        seatb = bytes(int(v) & 255 for v in seat.split(".")[2:])
        verdict = self.confirm(rec, site, r)
        if verdict not in (HELD, CONFIRMED):
            return answer(verdict, seatb)
        there = self.holder(seat)
        if there is None:
            return answer(UNREACHABLE, seatb)
        if not load:
            return answer(verdict, seatb)
        self.tag = (self.tag + 1) % 65536
        tag = self.tag.to_bytes(2, "big")
        self.pending[tag] = (sess, peer, rid, bytes([verdict]) + seatb, there[1]["sid"])
        self.log("forward 172.16.%d.%d -> %s" % (rec["seat"][0], rec["seat"][1], seat))
        self.sock.sendto(there[0].pack(bytes([OP_FWD]) + tag + bytes([n]) + site.encode("ascii") + load),
                         there[1]["peer"])
        return None

    def back(self, rec, tag, body):
        hit = self.pending.pop(bytes(tag), None)
        if hit is None or hit[4] != rec.get("sid"):
            return None
        sess, peer, rid, head = hit[:4]
        self.sock.sendto(sess.pack(bytes([OP_FWD | 0x80]) + rid + head + body), peer)
        return None

    def rows(self, rec):
        now = time.time()
        rows = [(ADMIN, True, 1, 0, 1, id_of(self.gate, self.name), self.name)]
        if rec.get("open"):
            for k in self.order:
                u = self.users[k]
                rows.append((u["rank"], bool(u.get("on")) and now - u.get("seen", 0) < 600, u["num"], u["seat"][0],
                             u["seat"][1], u["idn"], u["name"]))
        return rows

    def issued_names(self):
        try:
            return [n for n in sorted(os.listdir(os.path.join(self.home, "issued")))[:4096] if NAME_OK.match(n)]
        except OSError:
            return []

    def map_rows(self, rec, path=()):
        level = len(path)
        marks = [(MAP_GATE, spot(id_of(self.gate, self.name), 0))]
        online = set()
        for k in self.order:
            u = self.users[k]
            if u.get("on") and "prefix" in u:
                online.add(k)
                marks.append((MAP_ME if u is rec else MAP_ON, spot(u["idn"], u["prefix"])))
        for nm in self.issued_names():
            if nm.lower() not in online:
                marks.append((MAP_OFF, spot(id_of(self.gate, nm))))
        got = []
        for kind, sp in marks:
            if any(top_cell(sp, k) != path[k] for k in range(level)):
                continue
            x, y = map_cell(sp, level)
            got.append(bytes([kind, x, y]))
        return b"".join(got[:1024])

    def solved(self, rec, a, walk):
        lane = rec.get("lane")
        mine = lane is not None and lane[0] == a
        if self.mode != "nonblocking" or walk.known():
            if mine:
                rec.pop("lane")
            walk.solve()
            return True
        try:
            if not mine:
                rec["lane"] = (a, walk, LANES.submit(walk))
                return False
            if not lane[2].done():
                return False
            rec.pop("lane")
            walk.taken(lane[2].result())
        except Sea:
            raise
        except Exception as e:
            rec.pop("lane", None)
            LANES.close()
            self.log("a lane broke (%s): solved in the loop" % type(e).__name__)
            walk.solve()
        return True

    def serve(self, rec, op, rid, body):
        budget = rec["budget"]
        if op == OP_GATE and len(body) == 32:
            if self.access is None or not hmac.compare_digest(hashlib.sha256(body).digest(), self.access):
                if self.access is not None and bytes(rid) not in rec.setdefault("gate_rids", Held(64)):
                    rec["gate_rids"][bytes(rid)] = True
                    self.guard.strike(rec["name"], "a wrong access password")
                return None
            rec["open"] = True
            return b"\x01"
        if op == OP_PING and len(body) == 32:
            if not rec.get("open"):
                return None
            a = str(int.from_bytes(body[1:16], "big"))
            walk = rec["walks"].get(a)
            if walk is None or walk.x is None or Walk.probe(walk.x, walk.b) != body[16:]:
                return None
            return body
        if op == OP_SPEED and body:
            if not rec.get("open"):
                return None
            if body[0] == 1 and budget["up"].take():
                return b"\x01" + (len(body) - 1).to_bytes(2, "big")
            if body[0] == 0 and len(body) == 3 and budget["down"].take():
                return secrets.token_bytes(min(int.from_bytes(body[1:3], "big"), SPEED_DOWN))
            return None
        if op == OP_PREP:
            try:
                a = str(int(digits_of(body.decode("ascii"))))
            except (Sea, UnicodeDecodeError, ValueError):
                return b"\x00"
            walk = rec["walks"].get(a)
            if walk is None:
                lane = rec.get("lane")
                if lane is not None and lane[0] == a:
                    walk = lane[1]
                else:
                    busy = lane is not None and not lane[2].done()
                    if not rec.get("open"):
                        if rec["prep_closed"] >= 1:
                            return b"\x00"
                        if busy:
                            return b"\x02"
                        rec["prep_closed"] += 1
                    elif busy or not budget["prep"].take():
                        return b"\x02"
                    walk = Walk(self.keys, self.field, a, rec["idn"])
                try:
                    if not self.solved(rec, a, walk):
                        return b"\x02"
                except Sea:
                    return b"\x00"
                rec["walks"][a] = walk
            rec["sea"] = [(u, v) for _, u, v, _ in walk.trains()]
            if walk.x is not None:
                self.holders[walk.seat()] = rec["sid"]
            return b"\x01"
        if op == OP_LIST:
            if not budget["list"].take():
                return None
            return pack_rows(self.rows(rec))
        if op == OP_MAP:
            if not rec.get("open") or len(body) > 30 or not budget["map"].take():
                return None
            return self.map_rows(rec, list(body))
        if op == OP_BYE:
            rec["on"] = False
            rec.pop("sites", None)
            rec.pop("prefix", None)
            self.log("logout 172.16.%d.%d  %s" % (rec["seat"][0], rec["seat"][1], rec["name"]))
            return b""
        return None


def issue_invite(host, name, days, address=None):
    to = split_addr(address.strip()) if address and address.strip() else None
    folder = os.path.join(host.home, "issued", name)
    pk = host.issue(name, days, folder)
    entry = "%036d" % (sum(ALPH.index(ch) * 62 ** k for k, ch in enumerate(id_of(host.gate, name))) % 10 ** 36)
    x, b = chain_of(entry, name)
    serie = aureus_serie(name, secrets.randbelow(10 ** 39), 1 + secrets.randbelow(10 ** 38), host.keys.kgt)
    for where in (host.home, folder):
        write_host(where, name, serie, "-%s/%s/%s" % (entry, x, b), pk)
    if to:
        write_gateway(folder, to[0], to[1] or host.addr[1])
    return folder

GATEWAY = "gateway.clos"


def addr_text(host, port):
    return ("[%s]:%d" if ":" in host else "%s:%d") % (host, port)


def write_gateway(folder, host, port):
    write_new(os.path.join(folder, GATEWAY), (addr_text(host, port) + "\r\n").encode("ascii"))


def read_gateway(folder=None):
    try:
        with open(os.path.join(folder or here(), GATEWAY), "rb") as fh:
            line = fh.read(400).decode("utf-8-sig", "replace").strip()
    except OSError:
        return None
    if not line:
        return None
    try:
        host, port = split_addr(line)
    except Sea:
        raise Sea("WAVEVEC_NULL " + GATEWAY)
    return host, port or PORT


def is_guest(keys):
    own = keys.carried("key.clos")
    return "N" in own and "L" not in own and not ("S" in own and "Q" in own)


def where_to(keys, connect):
    if connect is not None:
        return connect[0], connect[1] or PORT
    if not is_guest(keys):
        return None
    kept = read_gateway()
    while kept is None:
        line = ask("Gateway address (HOST:PORT): ").strip()
        if not line:
            raise Sea("TAG_MISSING " + GATEWAY)
        try:
            host, port = split_addr(line)
            kept = host, port or PORT
        except Sea as code:
            out("[ " + str(code) + " ]")
    return kept


def keep_gateway(keys, connect):
    try:
        if is_guest(keys) and read_gateway() != connect:
            write_gateway(here(), *connect)
    except (OSError, Sea, UnicodeError):
        try:
            write_gateway(here(), *connect)
        except (OSError, UnicodeError):
            out("[ TAG_MISSING ] %s could not be written: the address is asked for again next time" % GATEWAY)


def r_line(site, num, den):
    return hashlib.sha256(("%s/%d/%d\r\n" % (site, num, den)).encode("ascii")).hexdigest()


class Rows(list):
    seats = None


def pack_rows(rows):
    return b"".join(bytes([r, int(on)]) + n.to_bytes(2, "big") + bytes([s_, n_]) + idn.encode() + bytes([len(nm)])
                    + nm.encode("ascii") for r, on, n, s_, n_, idn, nm in rows)


def user_rows(raw):
    rows, cut = Rows(), Cut(raw or b"")
    rows.seats = {}
    try:
        while cut.left():
            r, on, hi, lo, s_, n_ = cut.take(6)
            num = hi << 8 | lo
            idn = cut.text(ID_SIGNS)
            name = cut.text(cut.byte())
            if not NAME_OK.match(name):
                raise Short()
            rows.append((r, bool(on), num, idn, name))
            rows.seats[name.lower()] = (s_, n_)
    except (Short, UnicodeDecodeError):
        return None
    return rows


def hello2_of(gate, host_pk, nc, cookie, ticket, pk1, hpk, stamp=None):
    head = bytes([T_HELLO2]) + nc + cookie
    ss0, ct0 = mlkem.MLKEM1024PublicKey.from_public_bytes(host_pk).encapsulate()
    stamp = time.time_ns() if stamp is None else stamp
    inner = seal(kdf(ss0, b"clossys ticket"), nc[12:16] + bytes(8), head + ct0, pk1 + hpk + stamp.to_bytes(8, "big") + ticket)
    return with_mac1(door_key(host_pk), head + seal(gate_key(gate), nc[:12], head, ct0 + inner)), ss0


class Client:
    def __init__(self, keys, gate, addr, ticket, host_pk):
        self.keys, self.gate = keys, gate
        try:
            info = socket.getaddrinfo(addr[0], addr[1], 0, socket.SOCK_DGRAM)[0]
        except (OSError, TypeError, ValueError):
            raise Sea("JUNGLE_LOST " + str(addr[0]))
        fam, self.addr = info[0], info[4][:2]
        self.sock = socket.socket(fam, socket.SOCK_DGRAM)
        self.rid = 0
        self.asked, self.word, self._seat, self._stand = 0, b"", None, None
        try:
            mlkem.MLKEM1024PublicKey.from_public_bytes(exact(host_pk, KEM_PK))
        except Exception:
            raise Sea("TAG_MISSING LT2_SSY kem")
        door = door_key(host_pk)
        nc = secrets.token_bytes(16)
        got = self._ask(with_mac1(door, bytes([T_HELLO]) + nc),
                        lambda d: d if len(d) == 33 and d[0] == T_COOKIE and d[1:17] == nc else None)
        if got is None:
            raise Sea("GATE_SEALED")
        mine = mlkem.MLKEM1024PrivateKey.generate()
        hqc = oqs.KeyEncapsulation(HQC) if "hqc5" in KEM else None
        try:
            hpk = hqc.generate_keypair() if hqc else b""
            hello2, ss0 = hello2_of(gate, host_pk, nc, got[17:33], ticket, mine.public_key().public_bytes_raw(), hpk)
            kr = kdf(ss0, b"clossys ready")
            n = KEM_CT + (HQC_CT if hqc else 0)

            def answer(d):
                if d[0] == T_DENIED and len(d) == 33 and d[1:17] == nc and hmac.compare_digest(
                        d[17:33], hmac.new(kr, b"clossys denied" + nc, hashlib.sha256).digest()[:16]):
                    return ("denied",)
                if d[0] != T_READY or d[1:17] != nc:
                    return None
                body = unseal(kr, d[17:29], d[:33], d[33:])
                if body is None or len(body) < n + 16 + SAID + ID_SIGNS + 1:
                    return None
                capsule, check, said = body[:n], body[n:n + 16], body[n + 16:]
                try:
                    ss1 = mine.decapsulate(capsule[:KEM_CT])
                    ss2 = hqc.decap_secret(capsule[KEM_CT:]) if hqc else b""
                except Exception:
                    return None
                idn = said[SAID:SAID + ID_SIGNS].decode("ascii", "replace")
                sess = Session(keys, gate, nc, d[17:33], said[:4], 0, kem_mix([ss0, ss1, ss2], hello2 + capsule), idn,
                               kem_mix([ss1], b"k1" + hello2 + capsule))
                if not hmac.compare_digest(sess.check, check):
                    return ("sealed",)
                return ("ready", sess, said)
            got = self._ask(hello2, answer)
        finally:
            if hqc:
                hqc.free()
        if got is None or got[0] != "ready":
            raise Sea("GATE_SEALED")
        self.sess, said = got[1], got[2]
        self.num, self.rank, self.seat = int.from_bytes(said[4:6], "big"), said[6], (said[7], said[8])
        self.idn, self.name = said[SAID:SAID + ID_SIGNS].decode(), said[SAID + ID_SIGNS:].decode()
        self.ttl = self.sock.getsockopt(socket.IPPROTO_IPV6 if fam == socket.AF_INET6 else socket.IPPROTO_IP,
                                        socket.IPV6_UNICAST_HOPS if fam == socket.AF_INET6 else socket.IP_TTL)

    def _ask(self, wire, accept, tries=3, timeout=1.0):
        for _ in range(tries):
            try:
                self.sock.sendto(wire, self.addr)
            except OSError:
                continue
            end = time.time() + timeout
            while time.time() < end:
                self.sock.settimeout(max(0.01, end - time.time()))
                try:
                    data, src = self.sock.recvfrom(65535)
                except socket.timeout:
                    break
                except OSError:
                    continue
                if tuple(src[:2]) != tuple(self.addr) or not fits(data):
                    continue
                got = accept(data)
                if got is not None:
                    return got
        return None

    def request(self, op, body=b"", timeout=1.0, tries=1):
        self.rid = (self.rid + 1) % 65536
        rid = self.rid.to_bytes(2, "big")
        self.heard = 0
        for _ in range(tries):
            got = {}
            try:
                self.sock.sendto(self.sess.pack(bytes([op]) + rid + body), self.addr)
            except OSError:
                continue
            end = time.time() + timeout
            while time.time() < end:
                self.sock.settimeout(max(0.01, end - time.time()))
                try:
                    data, src = self.sock.recvfrom(65535)
                except socket.timeout:
                    break
                except OSError:
                    continue
                if tuple(src[:2]) != tuple(self.addr) or not fits(data):
                    continue
                pt = self.sess.open(data)
                if pt and pt[0] == OP_FWD:
                    self.answer(pt)
                    continue
                if pt and pt[0] == op | 0x80 and pt[1:3] == rid:
                    return pt[3:]
                if pt and pt[0] == op | 0xC0 and pt[1:3] == rid and len(pt) > 7 and len(got) < 255:
                    got[(pt[4], (pt[5] - 128, pt[6] - 128))] = pt[7:]
                    whole = self.sess.gather(rid, pt[3], got)
                    if whole is not None:
                        self.heard = pt[3]
                        return whole
        return None

    def prep(self, walk):
        ok, end, nap = None, time.time() + 120.0, 0.1
        while time.time() < end:
            ok = self.request(OP_PREP, walk.entry.encode("ascii"), timeout=min(10.0, max(0.1, end - time.time())))
            if ok not in (None, b"\x02"):
                break
            time.sleep(nap)
            nap = min(1.0, nap * 1.5)
        if ok == b"\x01":
            self.sess.sea = [(u, v) for _, u, v, _ in walk.trains()]
        return ok

    def gateway(self, word):
        a = access_proof(word, self.keys, self.gate)
        if self.request(OP_GATE, a, timeout=0.2 if FAST else 1.0, tries=3) != b"\x01":
            return False
        self.word = a
        return True

    def answer(self, pt):
        if pt[0] != OP_FWD or len(pt) < 4 or len(pt) < 4 + pt[3]:
            return False
        self.asked += 1
        self.sock.sendto(self.sess.pack(bytes([OP_FWD | 0x80]) + pt[1:3] + pt[4 + pt[3]:]), self.addr)
        return True

    def sit(self):
        if self._seat is None:
            self._stand = threading.Event()
            self._seat = threading.Thread(target=self._hold, daemon=True)
            self._seat.start()

    def stand(self):
        if self._seat is not None:
            self._stand.set()
            self._seat.join(3)
            self._seat = None

    def _hold(self):
        last = time.time()
        while not self._stand.is_set():
            data = None
            try:
                self.sock.settimeout(0.2)
                data, src = self.sock.recvfrom(65535)
                if tuple(src[:2]) != tuple(self.addr) or not fits(data):
                    data = None
            except socket.timeout:
                pass
            except OSError:
                self._stand.wait(0.2)
            try:
                pt = self.sess.open(data) if data else None
                if pt:
                    self.answer(pt)
                if self.word and time.time() - last > 60:
                    last = time.time()
                    self.sock.sendto(self.sess.pack(bytes([OP_GATE, 0, 0]) + self.word), self.addr)
            except Exception:
                pass

    def speed(self, rounds=None):
        rounds = rounds or (2 if FAST else SPEED_ROUNDS)
        wait_ = 0.2 if FAST else 1.0
        load, sent, got = secrets.token_bytes(SPEED_UP), 0, 0
        t0 = time.perf_counter()
        for _ in range(8 * rounds):
            ans = self.request(OP_SPEED, b"\x01" + load, timeout=wait_)
            if ans is not None and ans[:1] == b"\x01" and int.from_bytes(ans[1:3], "big") == SPEED_UP:
                sent += SPEED_UP
        t1 = time.perf_counter()
        for _ in range(rounds):
            ans = self.request(OP_SPEED, b"\x00" + SPEED_DOWN.to_bytes(2, "big"), timeout=wait_)
            if ans is not None and len(ans) == SPEED_DOWN:
                got += SPEED_DOWN
        t2 = time.perf_counter()
        return (8 * sent / (t1 - t0) if sent else None, 8 * got / (t2 - t1) if got else None)

    def users(self):
        raw = self.request(OP_LIST, tries=2)
        return None if raw is None else user_rows(raw)

    def map(self, path=()):
        raw = self.request(OP_MAP, bytes(path), tries=2)
        if raw is None or len(raw) % 3:
            return None
        return [(raw[i], raw[i + 1] & 15, raw[i + 2] & 15) for i in range(0, len(raw), 3) if raw[i] in MAP_SIGN]

    def bye(self):
        self.request(OP_BYE, timeout=0.3)


def read_invite(keys=None):
    if keys is not None:
        got = keys.carried("LT2_SSY")
        if "T" in got and "K" in got:
            try:
                mlkem.MLKEM1024PublicKey.from_public_bytes(got["K"])
            except Exception:
                raise Sea("TAG_MISSING LT2_SSY kem")
            return got["T"], got["K"]
        for folder in (here(), os.getcwd()):
            if os.path.isfile(os.path.join(folder, "IPv9.key")):
                raise Sea("TAG_MISSING LT2_SSY invite (IPv9.key is the old form: ask the host for your four tables)")
        raise Sea("TAG_MISSING LT2_SSY invite")
    for folder in (here(), os.getcwd()):
        try:
            with open(os.path.join(folder, "IPv9.key"), "r", encoding="ascii") as fh:
                lines = [ln.strip() for ln in fh if ln.strip()]
        except OSError:
            continue
        try:
            pk = base64.b64decode(next(ln for ln in lines if ln.startswith("kem")).partition(":")[2].strip())
            ticket = base64.b64decode(next(ln for ln in lines[1:] if ":" not in ln))
            mlkem.MLKEM1024PublicKey.from_public_bytes(pk)
            return ticket, pk
        except (ValueError, StopIteration, TypeError):
            raise Sea("TAG_MISSING IPv9.key kem")
    raise Sea("TAG_MISSING IPv9.key")


def show_matrix(walk, slow=True):
    for k, row in enumerate(walk.matrix):
        out(" ".join("%02d" % v for v in row))
        if slow:
            wait((2, 3, 2, 1, 2, 3, 2)[k])
    out("/all")
    wait(1)


def show_walk(walk, lines=(), slow=True):
    for text in lines:
        out(text)
        wait(2 if slow else 1)
    wait(3 if slow else 1)
    if walk.match:
        out(PLATE + " - !MATCH!")
    else:
        out("[ " + walk.code + " ]")
        out(PLATE + " - !NO MATCH!")
    wait(3 if slow else 1)


def table_lines(rows):
    def line(a, b, d, e, c):
        return "%s  |  %s  |  %s  |  %s  |  %s  |" % (a.ljust(5), b.ljust(10), d.ljust(6), e.ljust(16), c.ljust(37))
    lines = [line("Rank", "Connected?", "Tree", "ALIAS", "iPv9")]
    for rank, on, num, idn, name in rows:
        lines.append(line("ADMIN" if rank == ADMIN else "USER", "Yes" if on else "No", "#0_%d" % num, name, idn))
    return lines


def ping(client, walk, a, x, b):
    seat = walk.seat()
    client.prep(walk)
    body = int(a).to_bytes(15, "big") + Walk.probe(x, b)
    out()
    out("Pinging %s with 32 bytes of data:" % seat)
    times = []
    for seq in range(4):
        t0 = time.perf_counter()
        if client.request(OP_PING, bytes([seq]) + body, timeout=0.2 if FAST else 1.0) is not None:
            ms = (time.perf_counter() - t0) * 1000.0
            times.append(ms)
            out("Reply from %s: bytes=32 time%s TTL=%d"
                % (seat, "<1ms" if ms < 1.0 else "=%dms" % round(ms), client.ttl))
            if seq < 3:
                wait(2)
        else:
            out("Request timed out.")
    got = len(times)
    out()
    out("Ping statistics for %s:" % seat)
    out("    Packets: Sent = 4, Received = %d, Lost = %d (%d%% loss)," % (got, 4 - got, (4 - got) * 25))
    if got:
        out("Approximate round trip times in milli-seconds:")
        out("    Minimum = %dms, Maximum = %dms, Average = %dms"
            % (int(min(times)), int(max(times)), int(sum(times) / got)))
    out()
    return got


def rate(bps):
    if bps is None:
        return "0 bps"
    for unit, size in (("Gbps", 10 ** 9), ("Mbps", 10 ** 6), ("Kbps", 10 ** 3)):
        if bps >= size:
            return "%.1f %s" % (bps / size, unit)
    return "%d bps" % bps


def show_speed(client):
    up, down = client.speed()
    out("Upload speed: " + rate(up))
    out("Download speed: " + rate(down))


def knock(client, site, r="", load=b"", timeout=None):
    s, k = site.encode("ascii"), r.encode("ascii")
    ans = client.request(OP_FWD, bytes([len(s)]) + s + bytes([len(k)]) + k + load,
                         timeout=timeout or (0.3 if FAST else 1.0))
    if not ans:
        return None
    seat = "172.16.%d.%d" % (ans[1], ans[2]) if len(ans) >= 3 else None
    return ans[0], seat, ans[3:]


def not_forwarded(status, site):
    why = {NEEDS_R: ("TAG_MISSING", "--KEY"), REFUSED: ("GATE_SEALED", "--KEY"),
           NO_HOSTNAME: ("TAG_MISSING", "hostname"), NO_SEAT: ("JUNGLE_LOST", site)}.get(status, ("FATAL", site))
    return '[%s] [%s] "%s"' % (NOT_FWD, why[0], why[1])


def ping_site(client, site, r=""):
    if not SITE_OK.match(site):
        raise Sea("WAVEVEC_NULL")
    got = knock(client, site, r)
    if got is None:
        out("Request timed out.")
        return 0
    status, seat, _ = got
    if status == UNREACHABLE:
        out("Reply from 172.16.0.1: Destination host unreachable.")
        return 0
    if status not in (HELD, CONFIRMED):
        out(not_forwarded(status, site))
        return 0
    out("Forwarded 172.16.0.1 -> %s" % seat)
    out()
    out("Pinging %s with 32 bytes of data:" % seat)
    times = []
    for seq in range(4):
        load = bytes([seq]) + os.urandom(31)
        t0 = time.perf_counter()
        back = knock(client, site, "", load)
        if back is not None and back[0] in (HELD, CONFIRMED) and back[2] == load:
            ms = (time.perf_counter() - t0) * 1000.0
            times.append(ms)
            out("Reply from %s: bytes=32 time%s TTL=%d"
                % (seat, "<1ms" if ms < 1.0 else "=%dms" % round(ms), client.ttl))
            if seq < 3:
                wait(2)
        else:
            out("Request timed out.")
    got = len(times)
    out()
    out("Ping statistics for %s:" % seat)
    out("    Packets: Sent = 4, Received = %d, Lost = %d (%d%% loss)," % (got, 4 - got, (4 - got) * 25))
    if got:
        out("Approximate round trip times in milli-seconds:")
        out("    Minimum = %dms, Maximum = %dms, Average = %dms"
            % (int(min(times)), int(max(times)), int(sum(times) / got)))
    out()
    return got


def connect_site(hosts, client, arg):
    site, _, r = arg.strip().partition("--")
    site, r = site.strip(), r.strip().replace(" ", "")
    if not SITE_OK.match(site) or (r and not split_r(r)):
        raise Sea("WAVEVEC_NULL")
    if not r:
        line = next((h for h in hosts if h[0].lower() == site.lower()), None)
        r = line[4] if line and split_r(line[4]) else ""
    return ping_site(client, site, r)

ISSUER = "Closys_1"

TREE_W = 44
PLAIN = str.maketrans("\u2554\u2557\u255a\u255d\u2550\u2551\u2588\u2591\u251c\u2514\u2500\u2502\u2560\u2563",
                      "++++=|#.++-|++")
MESH = {"node": None}


def show(text=""):
    try:
        out(text)
    except UnicodeEncodeError:
        out(text.translate(PLAIN))


def tree_frames():
    w = TREE_W
    out("*" * (w + 6))
    out("*" + " " * (w + 4) + "*")
    out("*" + ISSUER.center(w + 4) + "*")
    out("*" + " " * (w + 4) + "*")
    out("*" * (w + 6))
    out()


def tree_lines(rows, node=None):
    kids = []
    for rank, on, num, idn, name in rows or []:
        kids.append(("#0_%d" % num).ljust(7) + name.ljust(17) + ("ADMIN" if rank == ADMIN else "USER").ljust(7)
                    + ("on" if on else "off"))
    if node is not None:
        kids.append("Net    " + node.name)
    lines = ["172.16.0.1  " + PLATE]
    for k, text in enumerate(kids):
        last = k == len(kids) - 1
        lines.append(("\u2514\u2500\u2500 " if last else "\u251c\u2500\u2500 ") + text)
    if node is not None:
        peers = sorted(node.peers.values(), key=lambda q: q.name)
        for k, q in enumerate(peers):
            lines.append("    " + ("\u2514\u2500\u2500 " if k == len(peers) - 1 else "\u251c\u2500\u2500 ")
                         + q.name.ljust(17) + peer_state(q))
    if not kids:
        lines.append("\u2514\u2500\u2500 (nobody answered: Request timed out.)")
    return lines


def webs(folders):
    found, seen = [], set()
    for folder in folders:
        try:
            names = sorted(os.listdir(folder))
        except OSError:
            continue
        for name in names:
            if not re.match(r"^DXo[0-9A-F]{4}\.clos$", name):
                continue
            try:
                with open(os.path.join(folder, name), "r", encoding="ascii", errors="ignore") as fh:
                    rows = fh.read().splitlines()
            except OSError:
                continue
            for line in rows:
                f = line.split()
                if (len(f) == 3 and f[0].isdigit() and re.match(r"^172\.16\.\d{1,3}\.\d{1,3}$", f[1])
                        and SITE_OK.match(f[2]) and f[2].lower() not in seen):
                    seen.add(f[2].lower())
                    found.append(("%s-%s" % (name[:-5], f[0]), f[2], bool(find_file(folders, "key_" + f[2]))))
    return found


def web_lines(found):
    if not found:
        return ["  (no sector files: Console: bugmaze writes them)"]
    return ["  %s  %s  %s" % (sec.ljust(10), site.ljust(40), "held" if held else "--KEY") for sec, site, held in found]


def the_tree(hosts, client):
    folders = [here()] + ([os.getcwd()] if os.path.abspath(os.getcwd()) != here() else [])
    while True:
        tree_frames()
        out(">>> the-tree")
        out()
        for line in tree_lines(client.users(), MESH["node"]):
            show(line)
        out()
        out("Listado de webs .clos")
        found = webs(folders)
        for line in web_lines(found):
            out(line)
        out()
        if not tree_prompt(hosts, client, found):
            return


def tree_prompt(hosts, client, found):
    while True:
        line = seated_ask(client, ">>> ").strip()
        if not line or line.lower() in ("back", "exit", "quit", "console"):
            return False
        if line.lower() in ("list", "the-tree"):
            return True
        try:
            if line.lower().startswith("connect:"):
                connect_site(hosts, client, line[8:])
                continue
            site, _, r = line.partition("--")
            site = site.strip()
            hit = next((w for w in found if w[1].lower() in (site.lower(), site.lower() + ".clos")), None)
            if hit is None:
                raise Sea("JUNGLE_LOST " + site)
            if hit[2] and not r:
                ping_site(client, hit[1])
            else:
                connect_site(hosts, client, hit[1] + ("--" + r if r else ""))
        except Sea as code:
            out("[ " + str(code) + " ]")

COMMANDS = [
    "ping -A/X/B",
    "speed",
    "whoami",
    "whoami:help",
    "ListUsers",
    "ListNodes",
    "List",
    "Map [NN ...]",
    "ping <site>.clos",
    "Connect:<site>.clos",
    "mint A NAME",
    "bugmaze",
    "nemesis mint A NAME",
    "Method X/B/C",
    "NetMake NAME A",
    "NetStart NAME",
    "NetPing NAME",
    "NetSay NAME TEXT",
    "NetChat NAME",
    "NetSend NAME PATH",
    "NetAccept / NetRefuse ID",
    "NetFiles | NetPeers",
    "NetPeer NAME@HOST:PORT",
    "NetStop",
    "ListCommands",
    "ListTodo",
    "exit",
]
HEAD_W = 56
MOVED = "Nemesis closed shell has changed address, ask through method C for details"


def list_commands():
    out("*" * HEAD_W)
    out("*" + " " * (HEAD_W - 2) + "*")
    out("*" + ISSUER.center(HEAD_W - 2) + "*")
    out("*" + " " * (HEAD_W - 2) + "*")
    out("*" * HEAD_W)
    for c in COMMANDS:
        out("  " + c)

MESH_HELP = ("NetMake NAME A [NUM/DEN] | NetStart NAME [PORT] [NAME@HOST:PORT ...] | NetStop | NetPing NAME | "
             "NetSay NAME TEXT | NetChat NAME | NetSend NAME PATH | NetAccept ID | NetRefuse ID | NetFiles | NetPeers | "
             "NetPeer NAME@HOST:PORT     (NetStop = netstop = net stop = Net Stop)")
NET_WORDS = ("make", "start", "stop", "ping", "say", "chat", "send", "accept", "refuse", "files", "peers", "peer", "help")


def net_words(text):
    f = text.split()
    if not f:
        return None
    w = f[0].lower()
    if w == "net":
        return " ".join(["net"] + [f[1].lower()] + f[2:]) if len(f) > 1 and f[1].lower() in NET_WORDS \
            else ("net" if len(f) == 1 else None)
    if w.startswith("net") and w[3:] in NET_WORDS:
        return "net " + w[3:] + (" " + " ".join(f[1:]) if len(f) > 1 else "")
    return None


def seated_ask(client, prompt):
    if client is None:
        return ask(prompt)
    client.sit()
    try:
        return ask(prompt)
    finally:
        client.stand()


def mesh_console(text, client=None):
    f = text.split()
    sub = f[1].lower() if len(f) > 1 else ""
    node = MESH["node"]
    if sub == "make" and len(f) in (4, 5):
        given = split_r(f[4]) if len(f) == 5 else None
        if not f[3].isdigit() or (len(f) == 5 and not given):
            raise Sea("WAVEVEC_NULL")
        try:
            rr = make(HERE, f[2], f[3], given)
        except Refused as e:
            raise Sea(str(e))
        out("written: %s.mce (keep it), hosts\\%s and hosts\\%s.pk (give both to the peers)" % (f[2], f[2], f[2]))
        if not given:
            out("R (a stand-in, Aureus did not make it): %d/%d" % rr)
        return
    if sub == "start" and len(f) >= 3:
        if node is not None:
            raise Sea("GATE_SEALED Net " + node.name)
        port, peers = MESH_PORT, f[3:]
        if peers and peers[0].isdigit():
            port, peers = int(peers[0]), peers[1:]
        try:
            MESH["node"] = mesh_start(f[2], port, "0.0.0.0", peers, prompt="Console: ")
        except (Refused, OSError) as e:
            raise Sea(str(e).replace("[", "").replace("]", ""))
        return
    if node is None:
        if sub in ("", "help"):
            out(MESH_HELP)
            return
        raise Sea("JUNGLE_LOST Net")
    if sub == "stop" and len(f) == 2:
        node.close()
        MESH["node"] = None
        out("Net %s stopped" % node.name)
        return
    if sub in ("", "help"):
        out(MESH_HELP)
        return
    rest = text.split(None, 1)[1]
    chat, _ = mesh_command(node, rest)
    while chat:
        node.prompt = chat + ">"
        chat, _ = mesh_command(node, seated_ask(client, node.prompt), chat)
    node.prompt = "Console: "


def mesh_stop():
    if MESH["node"] is not None:
        MESH["node"].close()
        MESH["node"] = None


def take_seats(keys, field, hosts, client):
    n = 0
    for name, a, x, b, _ in hosts:
        walk = Walk(keys, field, a, client.idn)
        if walk.run(x, b) and client.prep(walk) == b"\x01":
            n += 1
    return n


def refresh(keys, hosts):
    out("Loading")
    keys.__init__()
    wait(2)
    out("Loading.")
    fresh = load_hosts()
    wait(2)
    out("Loading..")
    if fresh:
        hosts[:] = fresh
    wait(2)
    out("Loading...")
    wait(2)
    if os.name == "nt":
        sys.stdout.write("PRESS ANY KEY TO REFRESH")
        sys.stdout.flush()
        os.system("pause >nul")
        out()
    else:
        ask("PRESS ANY KEY TO REFRESH")


def full_length(hosts, arg):
    t = arg.strip().lstrip("-").rstrip("/")
    if "/" in t:
        return parse_link(t)[:3]
    if not t.isdigit():
        raise Sea("WAVEVEC_NULL")
    for _, a, x, b, _ in hosts:
        if len(t) == len(a) + len(x) + len(b):
            return t[:len(a)], t[len(a):len(a) + len(x)], t[len(a) + len(x):]
    raise Sea("WAVEVEC_NULL")


def bugmaze(keys, field, hosts, client, folder):
    files = {}
    for name, a, x, b, _ in hosts:
        walk = Walk(keys, field, a, client.idn)
        if not walk.run(x, b):
            continue
        with MP_LOCK:
            isl = way(walk.trains(), client.idn, client.idn, client.gate)[1]
        files.setdefault(isl[2], []).append("%d %s %s" % (isl[3], walk.seat(), name))
    if not files:
        raise Sea("JUNGLE_LOST")
    for old in os.listdir(folder):
        if re.match(r"^DXo[0-9A-F]{4}\.clos$", old):
            os.remove(os.path.join(folder, old))
    for sec, rows in files.items():
        with open(os.path.join(folder, "DXo%s.clos" % sec), "w", encoding="ascii", newline="\r\n") as fh:
            fh.write("\n".join(rows) + "\n")
    return files


def mint_link(text):
    parts = text.strip().lstrip("-").replace("--", "/").rstrip("/").split("/")
    if not all(p.isdigit() for p in parts):
        raise Sea("WAVEVEC_NULL")
    if len(parts) == 1:
        return parts[0], ""
    if len(parts) == 3 and len(parts[1]) != DIGITS:
        return parts[0], "/".join(parts[1:])
    if len(parts) in (3, 5):
        return parts[0], "/".join(parts[3:])
    raise Sea("WAVEVEC_NULL")


def mint(keys, field, hosts, client, link, name, save=True):
    name = name.lstrip(".")
    if not re.match(r"^[A-Za-z0-9._-]{1,64}$", name):
        raise Sea("WAVEVEC_NULL")
    a, tail = mint_link(link)
    walk = Walk(keys, field, a, client.idn).solve()
    for i, h in enumerate(hosts):
        if h[0].lower() == name.lower():
            hosts[i] = (h[0], a, walk.x, walk.b, tail or h[4])
            break
    else:
        hosts.append((name, a, walk.x, walk.b, tail))
    if save:
        save_hosts(hosts)
    return walk

INNER = {"ping": 1, "mint": 2, "map": 32, "method": 1, "nemesis": 3, "netping": 1, "netsay": 2, "netchat": 1, "netsend": 2,
         "netaccept": 1, "netrefuse": 1, "netpeer": 1, "netmake": 3, "netstart": 2}


def inner_words(text):
    t = text.strip()
    if t.lower().startswith("console:"):
        t = t[8:].strip()
    w, colon, rest = t.partition(":")
    w = w.strip().lower()
    if (w.split() or [""])[0] in START_WORDS or w == "argument":
        raise Sea("TAG_MISSING start")
    if not colon or w not in INNER:
        return t
    if w == "netstart" and not re.match(r"^[^:]*:[0-9]+(:|$)", rest):
        return w + " " + " ".join(rest.split(":", 1))
    return w + " " + " ".join(rest.split(":", 2 if w == "netstart" else INNER[w] - 1))


def command(keys, field, hosts, client, text, only=None):
    if who_asked(text) is not None:
        who_am_i(who_asked(text) == "help")
        return True
    text = inner_words(text)
    f = text.split()
    if not f:
        return True
    cmd = f[0].lower()
    if cmd == "nemesis" and len(f) > 1 and f[1].lower() == "mint":
        f, cmd = f[1:], "mint"
    if cmd == "nemesis" and len(f) == 3 and f[1].lower() == "method":
        f, cmd = f[1:], "method"
    net = net_words(text)
    if net is not None and not only:
        mesh_console(net, client)
        return True
    if cmd in ("exit", "quit"):
        return False
    if cmd.startswith("connect:") and not only:
        connect_site(hosts, client, text.strip()[8:])
        return True
    if only and cmd not in only:
        raise Sea("WAVEVEC_NULL")
    if cmd == "connect" and len(f) == 2:
        connect_site(hosts, client, f[1])
        return True
    if cmd == "ping" and len(f) == 2 and re.search(r"[A-Za-z]", f[1]) and "/" not in f[1]:
        ping_site(client, f[1].lstrip("-"))
        return True
    if cmd == "ping" and len(f) == 2:
        a, x, b = full_length(hosts, f[1])
        walk = Walk(keys, field, a, client.idn)
        walk.run(x, b)
        if ping(client, walk, a, x, b) == 0:
            refresh(keys, hosts)
            ping(client, walk, a, x, b)
        return True
    if cmd == "mint" and len(f) == 3:
        walk = mint(keys, field, hosts, client, f[1], f[2])
        if not only:
            client.prep(walk)
            out("DONE!")
        return True
    if cmd == "speed" and len(f) == 1:
        show_speed(client)
        return True
    if cmd == "bugmaze" and len(f) == 1:
        bugmaze(keys, field, hosts, client, here())
        take_seats(keys, field, hosts, client)
        out("DONE!")
        return True
    if cmd == "method" and len(f) == 2 and f[1].upper() in ("X", "B", "C"):
        out(MOVED)
        return True
    if cmd in ("listtodo", "todo") and len(f) == 1:
        list_todo()
        return True
    if cmd in ("listcommands", "commands", "help") and len(f) == 1:
        list_commands()
        return True
    if cmd in ("list", "the-tree") and len(f) == 1:
        the_tree(hosts, client)
        return True
    if cmd == "map" and len(f) <= 31:
        if not all(re.match(r"^[0-9A-Fa-f]{2}$", t) for t in f[1:]):
            raise Sea("WAVEVEC_NULL")
        path = [int(t, 16) for t in f[1:]]
        rows = client.map(path)
        if rows is None:
            out("Request timed out.")
            return True
        if path:
            out("Map " + " ".join("%02X" % v for v in path))
        for line in map_lines(rows):
            show(line)
        out("172.16.%d.%d" % client.seat)
        return True
    if cmd in ("listnodes", "listusers", "users") and len(f) == 1:
        rows = client.users()
        if rows is None:
            out("Request timed out.")
        else:
            out()
            out("172.16.0.1")
            for line in table_lines(rows):
                out(line)
        return True
    raise Sea("WAVEVEC_NULL")


def load(need_hosts=True):
    if mp is None:
        raise Sea("TAG_MISSING mpmath")
    if AESGCM is None:
        raise Sea("TAG_MISSING cryptography")
    flow()
    keys = Keys()
    field = Field()
    hosts = load_hosts()
    if need_hosts and not hosts:
        raise Sea("JUNGLE_LOST hosts.clos")
    return keys, field, hosts, keys.gate(field)

HOLD = {"key": True}


def main(connect=None):
    HOLD["key"] = False
    set_title(TITLE)
    out("PRIVATE NETWORK--Closed shell system\\Marianas_web")
    if hashed(ask("Enter Password:")) != PASSWORD_H:
        return
    out("Access Granted...")
    wait(2)
    out("WeLCoMe!")
    wait(1)
    out("loading IPV9....")
    try:
        keys, field, hosts, gate = load(need_hosts=False)
        connect = where_to(keys, connect)
        if connect is None:
            own = local_own(keys)
            static = mlkem.MLKEM1024PrivateKey.from_seed_bytes(own["S"]) if "S" in own else None
            host = Host(keys, field, gate, access=own.get("A"), sk=static)
            host.start()
            client = Client(*host.pass_for("localhost"))
            licence = own.get("I"), host.pk
        else:
            invite = read_invite(keys)
            client = Client(keys, gate, connect, *invite)
            licence = keys.carried("LT2_SSY").get("I"), invite[1]
        first_frame(client)
        isnp = isnp_line(keys, *licence)
        if connect is not None:
            keep_gateway(keys, connect)
        if hosts:
            name, a, x, b, _ = hosts[0]
            walk = Walk(keys, field, a, client.idn)
            walk.run(x, b)
            client.prep(walk)
            lines = walk.plates(client.users(), gate)
        else:
            walk = Walk(keys, field, "%036d" % (sum(ALPH.index(ch) * 62 ** k for k, ch in enumerate(client.idn)) % 10 ** 36),
                        client.idn)
    except Sea as code:
        wait(5)
        out(sealed_words(code))
        if connect is not None and str(code).split()[0] in ("GATE_SEALED", "JUNGLE_LOST") and "ISNP" not in str(code):
            out("no gateway of this key at %s. If it moved: start:address:HOST:PORT" % addr_text(connect[0], connect[1] or PORT))
        out("......Program exits!")
        pause()
        return
    wait(5)
    out(client.idn + "--IPV9")
    wait(3)
    out()
    out("############level 5#################")
    out("Warning! THIS IS A PRIVATE NETWORK.#  \"Knowledge is free\" - V3RDAD")
    out("####################################")
    wait(3)
    pause()
    out("loading.")
    wait(3)
    out("loading..")
    wait(4)
    out("loading...")
    wait(3)
    show_matrix(walk)
    while not hosts:
        try:
            if not command(keys, field, hosts, client, ask("Console: "), only=("mint",)):
                client.bye()
                out("......Program exits!")
                pause()
                return
        except Sea as code:
            out("[ " + str(code) + " ]")
        if hosts:
            name, a, x, b, _ = hosts[0]
            walk = Walk(keys, field, a, client.idn)
            walk.run(x, b)
            client.prep(walk)
            lines = walk.plates(client.users(), gate)
    out(isnp)
    show_walk(walk, lines)
    wait(4)
    out("DONE!")
    pause()
    out("Enter to ping %s network...." % PLATE)
    if not client.gateway(ask("Enter closed shell system access password:")):
        out("Testing....")
        wait(10)
        out("Wrong password")
        wait(5)
        out("......Program exits!")
        pause()
        return
    show_speed(client)
    try:
        take_seats(keys, field, hosts, client)
    except Sea:
        pass
    while True:
        client.sit()
        line = ask("Console: ")
        client.stand()
        try:
            if not command(keys, field, hosts, client, line):
                break
        except Sea as code:
            out("[ " + str(code) + " ]")
    mesh_stop()
    client.bye()
    out("......Program exits!")
    pause()


def first_frame(client):
    return client.users()


def local_own(keys):
    own = keys.carried("key.clos")
    return master_keys(keys) if "L" in own else own


def find_named(folder, name):
    try:
        for n in os.listdir(folder):
            if n.lower() == name.lower():
                return os.path.join(folder, n)
    except OSError:
        pass
    return None


def revoke_name(home, name):
    if not NAME_OK.match(name or ""):
        raise Sea("WAVEVEC_NULL name")
    rv = os.path.join(home, "revoked")
    os.makedirs(rv, exist_ok=True)
    if find_named(rv, name):
        return False
    src, dst = find_named(os.path.join(home, "issued"), name), os.path.join(rv, name)
    if src:
        shutil.move(src, dst)
    else:
        os.makedirs(dst)
    with open(os.path.join(dst, "revoked"), "w", encoding="ascii", newline="\r\n") as fh:
        fh.write(time.strftime("%Y-%m-%d %H:%M:%S") + ("  from issued\n" if src else "\n"))
    return True


def restore_name(home, name):
    src = find_named(os.path.join(home, "revoked"), name or "")
    if not src:
        return False
    try:
        with open(os.path.join(src, "revoked"), encoding="ascii", errors="ignore") as fh:
            was_issued = "from issued" in fh.read()
        os.remove(os.path.join(src, "revoked"))
    except OSError:
        was_issued = False
    if os.path.isdir(src) and (was_issued or os.listdir(src)):
        os.makedirs(os.path.join(home, "issued"), exist_ok=True)
        shutil.move(src, os.path.join(home, "issued", os.path.basename(src)))
    elif os.path.isdir(src):
        os.rmdir(src)
    else:
        os.remove(src)
    return True


def new_passphrase():
    one = ask_secret("Enter passphrase: ")
    two = ask_secret("Enter passphrase again: ")
    if one != two:
        out("[ WAVEVEC_NULL ] the two passphrases differ")
        return ""
    if len(one) < 12:
        out("[ WAVEVEC_NULL ] a passphrase is 12 signs at least")
        return ""
    return one


def owner(keys):
    own = keys.carried("key.clos")
    if "L" in own:
        word = ask_secret("Enter passphrase: ")
        return master_keys(keys, word), word
    if "S" not in own or "Q" not in own:
        raise Sea("TAG_MISSING key.clos (not a master: --tables NAME makes one)")
    out("key.clos is not locked (--lock)")
    return own, None


def lock_main():
    keys = Keys()
    own = keys.carried("key.clos")
    if "L" in own:
        out("key.clos is locked already")
        return
    if "S" not in own or "Q" not in own:
        raise Sea("TAG_MISSING key.clos (not a master)")
    word = new_passphrase()
    if not word:
        return
    rewrite_master(here(), keys, lock_block(own, word))
    if master_keys(Keys(), word).get("Q") != own["Q"]:
        raise Sea("FATAL key.clos (the lock did not read back: key.clos.bak is the old one)")
    out("key.clos locked. key.clos.bak is the unlocked copy: move it off this machine, or delete it.")
    out("DONE!")


def access_main():
    keys, field, _, gate = load(need_hosts=False)
    own, word = owner(keys)
    one = ask_secret("Enter the new access password: ")
    if not one.strip() or one != ask_secret("Enter it again: "):
        out("[ WAVEVEC_NULL ] the two differ, or it is empty")
        return
    own = dict(own)
    own["A"] = access_verifier(one, keys, gate)
    rewrite_master(here(), keys, lock_block(own, word) if word is not None else own, backup=word is None)
    out("the access password is set (tag A of key.clos). Users type it at \"Enter closed shell system access password:\".")
    out("DONE!")


def guard_main(args):
    word = args[0].lower() if args else "list"
    name = args[1] if len(args) > 1 else ""
    if word != "list":
        owner(Keys())
    g = Guard(here())
    if word == "list":
        for _, r in sorted(g.names.items()):
            out("  %-16s %s  strikes %d" % (r["name"], "MARKED" if r["marked"] else "      ", r["strikes"]))
        try:
            gone = sorted(os.listdir(os.path.join(here(), "revoked")))
        except OSError:
            gone = []
        for n in gone:
            out("  %-16s revoked" % n)
        if not g.names and not gone:
            out("  nobody is marked, struck or revoked")
        return
    done = {"mark": lambda: g.mark(name), "unmark": lambda: g.unmark(name), "clear": lambda: g.clear(name),
            "revoke": lambda: revoke_name(here(), name), "restore": lambda: restore_name(here(), name)}.get(word)
    if done is None or not NAME_OK.match(name):
        raise Sea("WAVEVEC_NULL --guard list | mark NAME | unmark NAME | clear NAME | revoke NAME | restore NAME")
    out("%s %s: %s" % (word, name, "done" if done() else "nothing to do"))


def host_main(port, name, bind, invite, days, plain=False, address=None):
    set_title(TITLE)
    out("loading IPV9....")
    try:
        keys, field, _, gate = load(need_hosts=False)
        own, word = keys.carried("key.clos"), None
        if "L" in own or ("Q" in own and "S" in own):
            if "L" in own:
                word = ask_secret("Enter passphrase: ")
            else:
                out("key.clos is not locked (--lock)")
            own = dict(master_keys(keys, word))
            tk, sk = own["Q"], mlkem.MLKEM1024PrivateKey.from_seed_bytes(own["S"])
            if "N" in own and name == "V3RDAD":
                name = own["N"].decode("ascii", "replace")
            access = own.get("A")
        else:
            raise Sea("TAG_MISSING key.clos (not a master: --tables NAME makes one)")
    except Sea as code:
        out("[ " + str(code) + " ]")
        out("......Program exits!")
        return
    if access is None:
        out("[ TAG_MISSING access ] (--access sets the gateway's access password: until then the gateway opens to nobody)")
    host = Host(keys, field, gate, name, bind, port or PORT, tk, log=out, sk=sk, access=access, folder=here(),
                licence=own.get("I"))
    try:
        out(isnp_line(keys, own.get("I"), host.pk))
    except Sea as code:
        out(sealed_words(code) + "  (--issuer signs the licence: until then programs with an issuer key refuse it)")
    out("users: %s, %d at most%s" % (host.mode, host.most, ", %d lane%s" % (LANES.count, "s"[:LANES.count > 1])
                                     if host.mode == "nonblocking" else ", one queue"))

    def reseal(a):
        own["A"] = a
        rewrite_master(here(), keys, lock_block(own, word) if word is not None else own, backup=word is None)
    host.reseal = reseal
    out(id_of(gate, name) + "--IPV9")
    if invite:
        out("issuing " + invite + "....")
        try:
            issue_invite(host, invite, days, address)
        except (Sea, ValueError) as code:
            out("[ " + str(code) + " ]")
            return
        out("issued\\%s: key.clos KGT.clos LT_SSY LT2_SSY, hosts\\%s, hosts\\%s.pk" % (invite, invite, invite))
        try:
            kept = read_gateway(os.path.join(host.home, "issued", invite))
        except Sea:
            kept = None
        out("%s: %s" % (GATEWAY, addr_text(*kept) if kept else "no address (invite:user:%s:address:HOST:PORT), the user "
                        "is asked for it once" % invite))
        out("DONE!")
    out("172.16.0.1 port %d" % host.addr[1])
    host.start()
    if host.mode == "nonblocking":
        LANES.warm()
    if not plain and sys.stdin.isatty() and sys.stdout.isatty():
        nemesis_guard(host)
        host.close()
        LANES.close()
        HOLD["key"] = False
        out("......Program exits!")
        return
    try:
        while True:
            time.sleep(1)
    except KeyboardInterrupt:
        LANES.close()
        out("......Program exits!")

SEL_ON, SEL_OFF = "\x1b[47m\x1b[30m", "\x1b[0m"
MENU_W = 66
WIN_KEYS = {"H": "up", "P": "down", "K": "left", "M": "right", "S": "delete", "G": "home", "O": "end"}
POSIX_KEYS = {"A": "up", "B": "down", "D": "left", "C": "right"}


def map_char(c):
    if c in ("\r", "\n"):
        return "enter"
    if c == "\x1b":
        return "esc"
    if c in ("\x7f", "\x08"):
        return "backspace"
    if c == "\x03":
        raise KeyboardInterrupt
    return c if c.isprintable() else "other"


def decode_posix(seq):
    if not seq:
        return "esc"
    if len(seq) >= 2 and seq[0] in "[O":
        return POSIX_KEYS.get(seq[1], "other")
    return "other"


class TtyRaw:
    saved = None

    def __enter__(self):
        if os.name != "nt" and sys.stdin.isatty():
            import termios
            import tty
            fd = sys.stdin.fileno()
            TtyRaw.saved = (fd, termios.tcgetattr(fd))
            tty.setcbreak(fd)
        return self

    def __exit__(self, *a):
        if TtyRaw.saved:
            import termios
            fd, old = TtyRaw.saved
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
            TtyRaw.saved = None


def read_key():
    if os.name == "nt":
        import msvcrt
        c = msvcrt.getwch()
        if c in ("\x00", "\xe0"):
            return WIN_KEYS.get(msvcrt.getwch(), "other")
        return map_char(c)
    import select
    import termios
    import tty
    fd = sys.stdin.fileno()
    held = TtyRaw.saved is not None
    old = None if held else termios.tcgetattr(fd)
    try:
        if not held:
            tty.setcbreak(fd)
        c = os.read(fd, 1).decode("utf-8", "replace")
        if c == "\x1b":
            seq = ""
            while select.select([fd], [], [], 0.05)[0] and len(seq) < 2:
                seq += os.read(fd, 1).decode("utf-8", "replace")
            return decode_posix(seq)
        return map_char(c)
    finally:
        if not held:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)


def enable_vt():
    if os.name != "nt":
        return True
    try:
        import ctypes
        k = ctypes.windll.kernel32
        h = k.GetStdHandle(-11)
        mode = ctypes.c_uint32()
        if not k.GetConsoleMode(h, ctypes.byref(mode)):
            return False
        return bool(k.SetConsoleMode(h, mode.value | 0x0004))
    except Exception:
        return False


def confirm_exit(out_=None, keys=None):
    out_ = out_ or sys.stdout
    keys = keys or read_key
    out_.write("\nExit? (y/n) ")
    out_.flush()
    while True:
        try:
            k = keys()
        except KeyboardInterrupt:
            k = "y"
        if k in ("y", "Y"):
            out_.write("y\n")
            out_.flush()
            return True
        if k in ("n", "N", "esc", "enter"):
            out_.write("n\n")
            out_.flush()
            return False


class Screen:
    def __init__(self, out_, ansi=True):
        self.out, self.ansi = out_, ansi

    def draw(self, lines):
        w = self.out.write
        if self.ansi:
            w("\x1b[2J\x1b[H")
        for text, style in lines:
            if style == "sel":
                w(SEL_ON + text.ljust(MENU_W) + SEL_OFF + "\n" if self.ansi else "> " + text + "\n")
            else:
                w(("" if self.ansi else "  ") + text + "\n")
        self.out.flush()

    def reset(self):
        if self.ansi:
            self.out.write("\x1b[2J\x1b[H")
            self.out.flush()


def row(label, value):
    return "   %s : %s" % ((label + " " + ". " * 40)[:32].rstrip().ljust(32), value)


class NemesisGuard:
    def __init__(self, host, keys=read_key, out_=None, ansi=True):
        self.host, self.keys, self.ansi = host, keys, ansi
        self.out = out_ or sys.stdout
        self.screen = Screen(self.out, ansi)
        self.msg = ""
        self.items = ["logs", "users", "guard", "tickets", "settings", "sites", "exit"]
        self.labels = {"logs": "   Logs & activity", "users": "   Connected users", "guard": "   Guard",
                       "tickets": "   Tickets / invites", "settings": "   Host settings", "sites": "   Sites",
                       "exit": "   Exitar"}
        self.pos = 0

    def say(self, text):
        self.msg = text

    def prompt(self, title, default="", secret=False):
        buf = default
        while True:
            shown = "*" * len(buf) if secret else buf
            self.screen.draw([(title, ""), ("   > " + shown + "_", "sel"), ("", "")])
            k = self.keys()
            if k == "enter":
                self.screen.reset()
                return buf
            if k == "esc":
                self.screen.reset()
                return None
            if k == "backspace":
                buf = buf[:-1]
            elif len(k) == 1:
                buf += k

    def confirm(self, title):
        while True:
            self.screen.draw([(title, ""), ("   y / n", "")])
            k = self.keys()
            if k in ("y", "Y"):
                self.screen.reset()
                return True
            if k in ("n", "N", "esc", "enter"):
                self.screen.reset()
                return False

    def run(self):
        while True:
            lines = [("NEMESIS GUARD   gate %s" % self.host.fingerprint(), ""),
                     ("listening %s" % self.host.listen_text, ""), ("", "")]
            for i, k in enumerate(self.items):
                lines.append((self.labels[k], "sel" if i == self.pos else ""))
            lines += [("", ""), (self.msg, "")]
            self.screen.draw(lines)
            try:
                k = self.keys()
            except KeyboardInterrupt:
                k = "esc"
            key = self.items[self.pos]
            if k == "up":
                self.pos = (self.pos - 1) % len(self.items)
            elif k == "down":
                self.pos = (self.pos + 1) % len(self.items)
            elif k == "esc" or (k == "enter" and key == "exit"):
                self.screen.reset()
                if confirm_exit(self.out, self.keys):
                    return True
            elif k == "enter":
                self.msg = ""
                getattr(self, "page_" + key)()

    def _list(self, title, rows, act, extra=None):
        pos = 0
        while True:
            items = rows()
            lines = [(title, ""), ("", "")]
            if not items:
                lines.append(("  (nothing here)", ""))
            pos = min(pos, max(0, len(items) - 1))
            for i, (text, _) in enumerate(items):
                lines.append((text, "sel" if i == pos else ""))
            lines += [("", ""), (self.msg, "")]
            self.screen.draw(lines)
            k = self.keys()
            if k == "esc":
                self.msg = ""
                self.screen.reset()
                return
            if items and k == "up":
                pos = (pos - 1) % len(items)
            elif items and k == "down":
                pos = (pos + 1) % len(items)
            elif items and k == "enter":
                act(items[pos][1])
            elif extra:
                extra(k)

    def page_logs(self):
        h = self.host
        while True:
            st = h.stats
            lines = [("Logs & activity   Esc back", ""), ("", ""),
                     ("  hello %d  bound %d  refused %d  cookie_bad %d  door_bad %d  ticket_bad %d" % (
                         st["hello"], st["bound"], st["full"] + st["revoked"], st["cookie_bad"], st["door_bad"],
                         st["ticket_bad"]), ""),
                     ("  revoked %d  marked knocks %d  full %d  replay %d  noise %d" % (
                         st["revoked"], st["marked"], st["full"], st["replay"], st["noise"]), ""), ("", ""),
                     ("  recent:" if h.activity else "  recent: nothing yet", "")]
            for ts, text in list(h.activity)[-12:]:
                lines.append(("    %s  %s" % (time.strftime("%H:%M:%S", time.localtime(ts)), clean(text)), ""))
            try:
                with open(h.guard.path, encoding="utf-8", errors="replace") as fh:
                    tail = fh.read().splitlines()[-8:]
            except OSError:
                tail = []
            lines += [("", ""), ("  guard.log:" if tail else "  guard.log: empty", "")]
            lines += [("    " + clean(t), "") for t in tail]
            self.screen.draw(lines)
            if self.keys() == "esc":
                self.screen.reset()
                return

    def page_users(self):
        def rows():
            return [("  %-16s 172.16.%d.%-4d idle %3ds" % (nm, seat[0], seat[1], idle), nm)
                    for nm, seat, idle in self.host.online()]

        def act(nm):
            if self.confirm("Kick %s now? (the session ends; it can bind again with a valid ticket)" % nm):
                self.host.kick(nm, "kicked")
                self.say("kicked %s" % nm)
            else:
                self.say("")
        self._list("Connected users   Up/Down select   Enter kick   Esc back", rows, act)

    def page_guard(self):
        g = self.host.guard

        def rows():
            g.load()
            ms = [("  %-16s MARKED   strikes %d" % (r["name"], r["strikes"]), r["name"])
                  for _, r in sorted(g.names.items()) if r["marked"]]
            ss = [("  %-16s          strikes %d" % (r["name"], r["strikes"]), r["name"])
                  for _, r in sorted(g.names.items()) if not r["marked"] and r["strikes"]]
            return ms + ss

        def act(nm):
            if g.marked(nm):
                if self.confirm("Unmark %s? (its strikes go too: a name targeted by mistake)" % nm):
                    g.unmark(nm)
                    self.say("unmarked %s" % nm)
            elif self.confirm("Clear the strikes of %s?" % nm):
                g.clear(nm)
                self.say("cleared %s" % nm)

        def extra(k):
            if k == "m":
                nm = self.prompt("Mark a name by hand (it is stuck on S, never told)")
                if nm and g.mark(nm.strip()):
                    self.say("marked %s" % nm.strip())
                elif nm is not None:
                    self.say("not a name")
        self._list("Guard   Enter unmark / clear   m mark by hand   Esc back", rows, act, extra)

    def page_tickets(self):
        h = self.host

        def rows():
            on = set(nm.lower() for nm, _, _ in h.online())
            got = []
            for nm in h.issued_names():
                exp = h.expiry(nm)
                got.append(("  %-16s %-8s expires %s" % (nm, "online" if nm.lower() in on else "issued",
                                                        time.strftime("%Y-%m-%d", time.localtime(exp)) if exp else "?"),
                            ("issued", nm)))
            got += [("  %-16s revoked" % nm, ("revoked", nm)) for nm in h.revoked_names()]
            return got

        def act(item):
            state, nm = item
            if state == "issued" and self.confirm("Revoke %s? (its folder moves to revoked\\ and its session ends)" % nm):
                revoke_name(h.home, nm)
                h.kick(nm, "revoked")
                self.say("revoked %s" % nm)
            elif state == "revoked" and self.confirm("Restore %s? (its folder goes back to issued\\)" % nm):
                restore_name(h.home, nm)
                self.say("restored %s" % nm)

        def extra(k):
            if k != "n":
                return
            nm = self.prompt("Invite name (1 to 16 letters, digits, _ or -)")
            if nm is None:
                return
            days = self.prompt("Days valid (a whole number)")
            if days is None:
                return
            if not NAME_OK.match(nm.strip()) or not days.strip().isdigit() or int(days) <= 0:
                self.say("a name of 1 to 16 signs, and days a whole number above zero")
                return
            to = self.prompt("Address this user connects to, HOST:PORT (empty = the user is asked once)")
            if to is None:
                return
            try:
                h.new_invite(nm.strip(), int(days), to.strip() or None)
                self.say("issued\\%s written, good for %d day(s)" % (nm.strip(), int(days)))
            except (Sea, ValueError, OSError) as e:
                self.say(clean(str(e)))
        self._list("Tickets / invites   Enter revoke / restore   n new invite   Esc back", rows, act, extra)

    def page_settings(self):
        h = self.host
        while True:
            lines = [("Host settings   Enter change the access password   Esc back", ""), ("", ""),
                     (row("Access password", "set" if getattr(h, "access", None) else "(not set: nobody opens)"), "sel"),
                     (row("Port (flow.ini)", str(h.addr[1])), ""), (row("Plate (flow.ini)", PLATE), ""),
                     (row("Users (flow.ini)", "%s, %d at most" % (USERS_MODE, USERS_MOST)), ""),
                     ("", ""), (self.msg, "")]
            self.screen.draw(lines)
            k = self.keys()
            if k == "esc":
                self.msg = ""
                self.screen.reset()
                return
            if k == "enter":
                one = self.prompt("New access password", secret=True)
                if one is None:
                    continue
                two = self.prompt("The same again", secret=True)
                if two is None:
                    continue
                if not one.strip() or one != two:
                    self.say("the two differ, or it is empty: nothing changed")
                elif h.set_access(one):
                    self.say("access password set: tag A written into key.clos")
                else:
                    self.say("not written")

    def page_sites(self):
        found = webs(self.host.folders)
        lines = [("Sites   Esc back", ""), ("", "")] + [(t, "") for t in web_lines(found)]
        while True:
            self.screen.draw(lines)
            if self.keys() == "esc":
                self.screen.reset()
                return


def nemesis_guard(host):
    enable_vt()
    host.console = True
    try:
        with TtyRaw():
            NemesisGuard(host).run()
    finally:
        host.console = False


class FakeGuardHost:
    def __init__(self, folder):
        self.home, self.folders, self.addr, self.listen_text = folder, [folder], ("::", 9191), "[::]:9191  IPv4+IPv6"
        self.guard = Guard(folder)
        self.stats, self.activity = collections.Counter(), collections.deque(maxlen=50)
        self.on = {"alice": ((3, 7), 2), "bob": ((9, 1), 5)}
        self.access, self.invites = None, []
        os.makedirs(os.path.join(folder, "issued", "alice"))
        os.makedirs(os.path.join(folder, "issued", "carol"))

    def fingerprint(self):
        return "00" * 8

    def online(self):
        return [(nm, seat, idle) for nm, (seat, idle) in sorted(self.on.items())]

    def kick(self, name, why="kicked"):
        return self.on.pop(name.lower(), None) is not None

    def issued_names(self):
        return sorted(os.listdir(os.path.join(self.home, "issued")))

    def revoked_names(self):
        try:
            return sorted(os.listdir(os.path.join(self.home, "revoked")))
        except OSError:
            return []

    def expiry(self, name):
        return 1800000000

    def new_invite(self, name, days, address=None):
        os.makedirs(os.path.join(self.home, "issued", name))
        self.invites.append((name, days, address))

    def set_access(self, word):
        self.access = word
        return True


def selftest():
    global FAST
    FAST = True
    ok = []

    def check(name, good):
        ok.append(bool(good))
        out("%s %d" % ("ok  " if good else "FAIL", len(ok)))
    t0 = time.time()
    keys, field, hosts, gate = load(need_hosts=False)
    check("", True)
    word = secrets.token_hex(8)
    old_h = "df8b7894bae1139d0fe59bf286c5d795edb4aa9c7aa3569d9115de883c391351"
    import ast as _ast
    lits = [n.value for n in _ast.walk(_ast.parse(open(os.path.abspath(__file__), encoding="utf-8").read()))
            if isinstance(n, _ast.Constant) and isinstance(n.value, str) and len(n.value) < 80]
    check("", "ACCESS_H" not in globals() and not any(hashed(t) == old_h for t in lits)
          and len(PASSWORD_H) == 64)
    check("",
          all(lfsr_jump(s, n) == __import__("functools").reduce(lambda v, _: lfsr_step(v), range(n), s)
              for s, n in ((1, 8), (0xACE1, 100), (0x1234, 4097))))
    import tempfile
    gtmp = tempfile.mkdtemp(prefix="clossys_guard_")
    host = Host(keys, field, gate, guard=Guard(gtmp), access=access_verifier(word, keys, gate), folder=gtmp)
    host.start()
    c = Client(*host.pass_for("alice"))
    check("", c.name == "alice" and len(c.idn) == 37
          and [sum(ch.islower() for ch in c.idn[:36]), sum(ch.isupper() for ch in c.idn[:36]),
               sum(ch.isdigit() for ch in c.idn[:36])] == [12, 12, 12]
          and c.idn[36] == NOQ[sum(ALPH.index(ch) for ch in c.idn[:36]) % 61])
    c2 = Client(*host.pass_for("bob"))
    rows = c.users()
    check("",
          rows is not None and [r[4] for r in rows] == ["V3RDAD"])
    import io, contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        said = command(None, None, [], None, "ListCommands")
    got = buf.getvalue().splitlines()
    words = [c.split()[0].lower().split(":")[0] for c in COMMANDS]
    check("",
          said and len(got) == 5 + len(COMMANDS) and all(len(g) == HEAD_W for g in got[:5])
          and ISSUER in got[2] and got[5:] == ["  " + c for c in COMMANDS]
          and all(w in ("ping", "speed", "whoami", "listusers", "listnodes", "list", "connect", "mint", "bugmaze", "nemesis",
                        "method", "listcommands", "listtodo", "exit", "map") or net_words(w) for w in words)
          and command(None, None, [], None, "Method C") and "".join(got).count("Method X/B/C") == 1)
    for line in table_lines(rows or []):
        out("     " + line)
    try:
        Client(host.user_keys("eve"), hashlib.sha256(b"other tables").digest(), host.addr, host.invite("eve"), host.pk)
        check("", False)
    except Sea:
        check("", True)
    try:
        Client(host.user_keys("forged"), gate, host.addr, secrets.token_bytes(60), host.pk)
        check("", False)
    except Sea:
        check("", True)
    try:
        Client(*host.pass_for("old", days=-1))
        check("", False)
    except Sea:
        check("", True)
    a = "498756173486365860250184102925729502"
    t0 = time.time()
    walk = Walk(keys, field, a, c.idn).solve()
    check("",
          len(walk.x) == DIGITS and len(walk.b) == DIGITS)
    CHAINS.clear()
    again = Walk(keys, field, a, c.idn).solve()
    check("", (again.x, again.b) == (walk.x, walk.b))
    other = Walk(keys, field, a, c2.idn).solve()
    check("", (other.x, other.b) != (walk.x, walk.b))
    check("",
          walk.run(walk.x, walk.b) and not walk.run(walk.x[:-1] + str((int(walk.x[-1]) + 1) % 10), walk.b))
    walk.run(walk.x, walk.b)
    check("", ping(c, walk, a, walk.x, walk.b) == 0)
    check("",
          not c.gateway("127.0.0.1") and c.request(OP_GATE, bytes.fromhex(old_h), timeout=0.3) is None
          and c.gateway(word) and c2.gateway(word))
    rows = c.users()
    check("",
          rows is not None and [r[4] for r in rows] == ["V3RDAD", "alice", "bob"] and rows.seats["v3rdad"] == (0, 1)
          and rows.seats["alice"] == c.seat and c.seat[0] == hyper_sector(c.idn) and c2.seat[0] == hyper_sector(c2.idn)
          and 1 <= c.seat[1] <= 254)
    check("", ping(c, walk, a, walk.x, walk.b) == 4)
    check("", ping(c, walk, a, walk.x, str((int(walk.b[0]) + 1) % 10) + walk.b[1:]) == 0)
    check("", ping(c2, other, a, walk.x, walk.b) == 0)
    wire = c.sess.pack(bytes([OP_LIST, 0, 9]))
    first = host.handle(wire, ("127.0.0.1", 1))
    check("", first is not None and host.handle(wire, ("127.0.0.1", 1)) is None)
    bad = bytearray(c.sess.pack(bytes([OP_LIST, 0, 10])))
    bad[-1] ^= 1
    check("", host.handle(bytes(bad), ("127.0.0.1", 1)) is None)
    c.bye()
    rows = c2.users()
    check("", rows is not None and rows[1][1] is False)
    crowd = [Client(*host.pass_for("user%02d" % i)) for i in range(70)]
    rows = c2.users()
    m = len(c2.sess.sea)
    check("",
          rows is not None and len(rows) == 73 and c2.heard > (m + 1) // 2 and m >= 2 * ((m + 1) // 2) - 1)
    up, down = c2.speed()
    check("", bool(up) and bool(down) and crowd[0].speed(rounds=1) == (None, None)
          and rate(None) == "0 bps" and rate(1500) == "1.5 Kbps" and rate(2.5e6) == "2.5 Mbps")
    check("", rows is not None and not any("Q" in r[3] for r in rows))
    rows = c2.users()
    frames = host.handle(c2.sess.pack(bytes([OP_LIST, 0, 11])), ("127.0.0.1", 1))
    got = {}
    for wire in reversed(frames):
        pt = c2.sess.open(wire)
        got[(pt[4], (pt[5] - 128, pt[6] - 128))] = pt[7:]
    ks = c2.sess.guide(bytes([0, 11]), len(frames))
    check("",
          user_rows(c2.sess.gather(bytes([0, 11]), len(frames), got)) == rows and len(set(ks)) == len(frames)
          and c2.sess.gather(bytes([0, 11]), len(frames), dict(list(got.items())[1:])) is None)
    t0 = time.time()
    lines = other.plates(rows, gate)
    with MP_LOCK:
        isl, gwi = way(other.trains(), c2.idn, rows[0][3], gate)
    kinds = lambda d: [sum(ch.islower() for ch in d), sum(ch.isupper() for ch in d), sum(ch.isdigit() for ch in d)]
    plated = [t for t in lines if t.startswith(PLATE)]
    check("",
          sum(f[0] for f in isl) == CLAIMS and lines == other.plates(rows, gate) and 0 < len(lines) <= len(isl) + 1
          and all(len(t) <= len(PLATE) + 5 for t in plated) and all(2 <= len(t) <= 9 for t in lines if t not in plated)
          and lines[-1] == PLATE + gwi[2])
    for t in lines:
        out("     " + t)
    n4 = 4 * ANGLES
    pts = set(sector(gate, i, j)[0] for i in range(0, n4, 3) for j in range(0, n4, 3))
    check("",
          len(pts) == SECTORS * SECTORS and len(set(sector(gate, *q)[1] for q in pts)) == len(pts)
          and all(sector(gate, *q)[0] == q for q in pts) and re.match(r"^[0-9A-F]{4}$", gwi[2]) is not None
          and gwi[3] >= 1 and sector(gate, *gwi[1])[1] == gwi[2]
          and all(sector(gate, *f[2]) == sector(gate, f[2][0] + n4, f[2][1] - n4) for f in isl))
    check("",
          all(len(f[1]) == 36 and kinds(f[1]) == [12, 12, 12] for f in isl) and len(set(f[1] for f in isl)) == len(isl)
          and all(island_place(f[1]) == f[2] for f in isl)
          and island_place(island_id(gate, 355, 0, mpf("0.7"))) == (355, 0)
          and all(island_place(island_id(gate, i, (i * 7) % 356, mpf("0.9"))) == (i, (i * 7) % 356) for i in range(356)))
    book = []
    w1 = mint(keys, field, book, c2, "-" + a, "bob.clos", save=False)
    mint(keys, field, book, c2, "-%s/1/2--77/99" % a, "BOB.clos", save=False)
    mint(keys, field, book, c2, "-%s/%s/%s" % (a, "1" * DIGITS, "2" * DIGITS), "two.clos", save=False)
    bad = 0
    for link in ("-12/34", "-12/x/5", "-1/2/3/4"):
        try:
            mint_link(link)
        except Sea:
            bad += 1
    check("",
          book == [("bob.clos", a, other.x, other.b, "77/99"), ("two.clos", a, other.x, other.b, "")]
          and (w1.x, w1.b) == (other.x, other.b) and mint_link(a + "--5/7") == (a, "5/7") and bad == 3)
    import tempfile
    with tempfile.TemporaryDirectory() as tmp:
        open(os.path.join(tmp, "DXoFFFF.clos"), "w").close()
        made = bugmaze(keys, field, [("bob.clos", a, other.x, other.b, ""), ("lost.clos", a, walk.x, walk.b, "")], c2, tmp)
        names = sorted(os.listdir(tmp))
        text = open(os.path.join(tmp, names[0]), "rb").read().decode("ascii") if names else ""
        check("",
              len(made) == 1 and names == ["DXo%s.clos" % k for k in made]
              and re.match(r"^[1-9][0-9]* " + re.escape(other.seat()) + r" bob\.clos\r\n$", text) is not None)
    site = "21auqylce13rowruo8sxhmd5a3fir2kux1.clos"
    r_good = "259750112656677630984581687907418962751/70778624223984272796915913478299552285"
    was_folders = host.folders
    with tempfile.TemporaryDirectory() as tmp:
        host.folders = [tmp]
        bugmaze(keys, field, [(site, a, other.x, other.b, "")], c2, tmp)
        place = seat_of([tmp], site)
        os.makedirs(os.path.join(tmp, site))
        with open(os.path.join(tmp, site, "hostname"), "w", encoding="ascii", newline="\r\n") as fh:
            fh.write("serie : %s\nxttp  :\nNET   :\nR     : %s\n" % (aureus_serie(site, *split_r(r_good), keys.kgt),
                                                                 r_line(site, *split_r(r_good))))
        serie = labelled(os.path.join(tmp, site, "hostname"), "serie")
        check("", place is not None and place[2] == other.seat()
              and take_seats(keys, field, [(site, a, other.x, other.b, "")], c2) == 1
              and read_back(serie, *split_r(r_good), keys.kgt) == site
              and read_back(serie, split_r(r_good)[0] + 2, split_r(r_good)[1], keys.kgt) != site)
        v = Client(*host.pass_for("carol"))
        bob_rows = c2.users()
        c2.sit()
        cargo = os.urandom(32)
        check("", knock(v, site, r_good, cargo) is None and c2.asked == 0)
        v.gateway(word)
        got = knock(v, site, "", cargo)
        line = not_forwarded(got[0], site) if got else ""
        check("",
              got is not None and got[0] == NEEDS_R and c2.asked == 0
              and line == '[HOST_NOT_FORWARDED] [TAG_MISSING] "--KEY"')
        wrong = "%d/%d" % (split_r(r_good)[0] + 2, split_r(r_good)[1])
        got = knock(v, site, wrong, cargo)
        check("",
              got is not None and got[0] == REFUSED and c2.asked == 0 and knock(v, site, "", cargo)[0] == NEEDS_R)
        twin = twin_r(*split_r(r_good))
        got = knock(v, site, "%d/%d" % twin, cargo)
        with open(os.path.join(tmp, site, "hostname"), "rb") as fh:
            lines_ = fh.read().decode("ascii").split("\r\n")
        check("",
              twin != split_r(r_good) and read_back(serie, *twin, keys.kgt) == site and got is not None
              and got[0] == REFUSED and c2.asked == 0 and [ln.split(":")[0].strip() for ln in lines_[:4]]
              == ["serie", "xttp", "NET", "R"] and lines_[3].split(":")[1].strip() == r_line(site, *split_r(r_good))
              and str(split_r(r_good)[0]) not in "".join(lines_))
        g_ = host.guard.names.get("carol")
        if g_:
            host.guard.unmark("carol")
        out("     Console: Connect:" + site + "--<R>")
        n = connect_site([], v, site + "--" + r_good)
        check("",
              n == 4 and c2.asked == 4)
        got = knock(v, site, "", cargo)
        crowd[0].gateway(word)
        check("",
              got is not None and got[0] == CONFIRMED and got[1] == place[2] and got[2] == cargo
              and knock(crowd[0], site, "", cargo)[0] == NEEDS_R)
        asked = c2.asked
        n = connect_site([(site, a, "1", "2", r_good)], crowd[0], site)
        check("", n == 4 and c2.asked == asked + 4)
        w0 = webs([tmp])
        with open(os.path.join(tmp, "key_" + site), "w", encoding="ascii") as fh:
            fh.write("site : %s\nR : %s\n" % (site, r_good))
        w1 = webs([tmp])
        shown = "\n".join(web_lines(w1) + tree_lines(bob_rows))
        out("     Listado de webs .clos")
        for ln in web_lines(w1):
            out("     " + ln)
        check("",
              len(w0) == 1 and not w0[0][2] and len(w1) == 1 and w1[0][2] and w1[0][1] == site
              and re.match(r"^DXo[0-9A-F]{4}-[0-9]+$", w1[0][0]) is not None and place[2] not in shown
              and c2.idn not in shown and "#0_" in shown and shown.count("172.16.0.1  " + PLATE) == 1)
        crowd[1].gateway(word)
        got = knock(crowd[1], site, "", cargo)
        check("",
              got is not None and got[0] == HELD and got[2] == cargo)
        got = knock(v, "nowhere.clos", r_good, cargo)
        check("",
              got is not None and got[0] == NO_SEAT)
        c2.stand()
        asked = c2.asked
        out("     Console: ping " + site)
        try:
            command(keys, field, [], c2, "ping " + site)
        except Sea:
            pass
        check("", c2.asked == asked + 4)
        c2.bye()
        got = knock(v, site, "", cargo)
        check("", got is not None and got[0] == UNREACHABLE)
        v.bye()
    host.folders = was_folders
    for u in crowd:
        u.bye()
    global KEM
    was = KEM
    out("     flow.ini lock: cipher = %s, kem = %s" % (CIPHER, KEM))
    for kem in (("mlkem1024+hqc5", "mlkem1024") if oqs is not None else ("mlkem1024",)):
        KEM = kem
        h = Host(keys, field, gate, access=access_verifier(word, keys, gate), folder=gtmp)
        h.start()
        d = Client(*h.pass_for("dora"))
        good = (d.gateway(word) and [r[4] for r in d.users() or []] == ["V3RDAD", "dora"]
                and h.sessions[d.sess.sid][0].check == d.sess.check)
        KEM = "mlkem1024" if kem != "mlkem1024" else "mlkem1024+hqc5"
        try:
            if oqs is None:
                raise Sea("GATE_SEALED")
            Client(*h.pass_for("eve"))
            other_kem = False
        except Sea:
            other_kem = True
        KEM = kem
        try:
            Client(h.user_keys("mal"), gate, h.addr, h.invite("mal"), Host(keys, field, gate).pk)
            other_gw = False
        except Sea as e:
            other_gw = str(e) == "GATE_SEALED"
        check("", good and other_kem and other_gw)
    KEM = was
    if oqs is None:
        out("     liboqs is not here: HQC-5 was left out")
    s1 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 0, b"kem one", c.idn)
    s2 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 0, b"kem two", c.idn)
    s3 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 0, b"kem one", c2.idn)
    rows_ = set(Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 0, bytes([i]), c.idn).row for i in range(64))
    check("",
          s1.fp[0] != s2.fp[0] and s1.seed != s2.seed and s3.seed != s1.seed and len(rows_) > 48)
    hs = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 1, b"kem one", c.idn)
    nonces, lock_ = [], threading.Lock()

    def burst():
        for _ in range(2000):
            w = s1.pack(b"x")
            with lock_:
                nonces.append(w[5:14])
    ts = [threading.Thread(target=burst) for _ in range(4)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    s1.ctr = EPOCH - 1
    last, first = s1.pack(b"end of epoch 0"), s1.pack(b"epoch 1")
    check("",
          len(set(nonces)) == 8000 and hs.open(last) == b"end of epoch 0" and hs.open(first) == b"epoch 1"
          and s1.tx.e == 1 and sorted(s1.tx.held) == [0, 1] and s1.tx.held[0] != s1.tx.held[1] and hs.rx.e == 1)
    a1 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 0, b"end", c.idn, b"hop one")
    b1 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 1, b"end", c.idn, b"hop one")
    b2 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 1, b"end", c.idn, b"hop two")
    b3 = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"abcd", 1, b"other end", c.idn, b"hop one")
    w = a1.pack(b"two layers")
    k2t = [bytes(keys.lt2.at(a1._state(0, k), j) for j in range(3)) for k in range(200)]
    k1t = [a1._hop_nonce(0, k)[9:] for k in range(200)]
    check("",
          b1.open(w) == b"two layers" and b2.open(w) is None and b2.failed and b3.open(w) is None
          and a1.fp[1] != a1.fp[0] and a1.fp[1] != b2.fp[1] and a1.fp[0] == b2.fp[0]
          and sum(x != y for x, y in zip(k1t, k2t)) > 190 and len(w) == 14 + 8 + len(b"two layers") + 32)
    check("", EPOCH == 2 * TURN and a1.turn(0) == "Z" and a1.turn(TURN - 1) == "Z" and a1.turn(TURN) == "S"
          and a1.turn(EPOCH) == "Z" and (TURN - 1) // EPOCH == TURN // EPOCH and (EPOCH - 1) // EPOCH != EPOCH // EPOCH)
    global CARRIER
    was_c = CARRIER
    cw = a1.deal(100000)
    CARRIER = "udp"
    cu = a1.deal(100000)
    CARRIER = was_c
    check("",
          sum(cw) == sum(cu) == 100000 and all(FLOOR <= x <= RING_WIRE - 1 for x in cw[:-1])
          and all(FLOOR <= x <= UDP_DATAGRAM - FRAME_OVERHEAD for x in cu[:-1]) and len(set(cw)) > 5
          and max(cw) > UDP_DATAGRAM and b1.deal(100000) == cw)
    global GUARD, GUARD_HELD
    with tempfile.TemporaryDirectory() as tmp:
        g = Guard(tmp)
        gh = Host(keys, field, gate, guard=g, access=access_verifier(word, keys, gate), folder=tmp)
        gh.start()
        gh.folders = [tmp]
        bugmaze(keys, field, [(site, a, other.x, other.b, "")], c2, tmp)
        os.makedirs(os.path.join(tmp, site))
        with open(os.path.join(tmp, site, "hostname"), "w", encoding="ascii", newline="\r\n") as fh:
            fh.write("serie : %s\nxttp  :\nNET   :\nR     : %s\n" % (aureus_serie(site, *split_r(r_good), keys.kgt),
                                                                 r_line(site, *split_r(r_good))))
        vandal = Client(*gh.pass_for("vandal"))
        vandal.gateway(word)
        before = vandal.users()
        said = [knock(vandal, site, wrong) for _ in range(GUARD_MARK)]
        after = vandal.users()
        v2 = Client(*gh.pass_for("vandal"))
        held = v2.users()
        try:
            Client(*gh.pass_for("vandal"))
            again = "bound"
        except Sea as e:
            again = str(e)
        honest = Client(*gh.pass_for("honest"))
        logtext = open(os.path.join(tmp, "guard.log"), encoding="utf-8").read()
        check("", before is not None and all(s_ is not None for s_ in said)
              and after is None and held is None and again == "GATE_SEALED" and honest.users() is not None
              and "MARKED vandal" in logtext and "dropped a knock of vandal" in logtext)
        GUARD_HELD, GUARD = 1, "tarpit"
        g2 = Guard(tmp, "guard2.log", "guard2.marks")
        for nm in ("one", "two"):
            g2.strike(nm, "test", GUARD_MARK)
        first, second = g2.handshake("one"), g2.handshake("two")
        GUARD = "drop"
        g3 = Guard(tmp, "guard3.log", "guard3.marks")
        g3.strike("three", "test", GUARD_MARK)
        dropped = g3.handshake("three")
        GUARD, GUARD_HELD = "tarpit", 64
        check("",
              first and not second and not dropped and g3.handshake("someone"))
    import tempfile
    cells = random_cells(TABLES["LT2_SSY"][0] * TABLES["LT2_SSY"][1])
    fill("LT2_SSY", cells, {"T": b"ticket", "K": bytes(range(256)) * 7})
    with tempfile.TemporaryDirectory() as tmp:
        with open(os.path.join(tmp, "LT2_SSY"), "wb") as fh:
            fh.write(table_text("LT2_SSY", cells))
        back = unpack(Table("LT2_SSY", tmp), "LT2_SSY")
        plain = unpack(keys.lt2, "LT2_SSY") if not keys.carried("LT2_SSY") else {}
    check("",
          back == {"T": b"ticket", "K": bytes(range(256)) * 7} and min(cells) >= 10 and max(cells) <= 98
          and plain == {})
    with tempfile.TemporaryDirectory() as tmp:
        t0 = time.time()
        host.issue("fay", 30, tmp)
        took = time.time() - t0
        mine = Keys(tmp)
        shape = all(os.path.getsize(os.path.join(tmp, w)) == TABLES[w][0] * (TABLES[w][1] * TABLES[w][2] + 2) for w in TABLES)
        ticket, pk = read_invite(mine)
        fay = Client(mine, gate, host.addr, ticket, pk)
        own = mine.carried("key.clos")
        same_gate = all(mine.key.at(r, cc) == keys.key.at(r, cc) for r in range(0, 5000, 97) for cc in range(GATE_COLS))
        same_sea = mine.lt.data == keys.lt.data
        other_kgt = sum(mine.kgt.at(0, cc) != keys.kgt.at(0, cc) for cc in range(500)) > 400
        dealt = all(mine.kgt.at(r, cc) == host.user_keys("fay").kgt.at(r, cc) for r in (0, 1, 6999) for cc in (0, 7, 499))
    check("",
          shape and fay.name == "fay" and own.get("N") == b"fay" and len(own.get("M", b"")) > 10000
          and same_gate and same_sea and other_kgt and dealt and pk == host.pk)
    try:
        Client(host.user_keys("bob"), gate, host.addr, host.invite("gus"), host.pk)
        check("", False)
    except Sea:
        check("", True)
    with tempfile.TemporaryDirectory() as tmp:
        for w in TABLES:
            shutil.copy(os.path.join(here(), w) if os.path.isfile(os.path.join(here(), w)) else w,
                        os.path.join(tmp, w))
        bare = Keys(tmp)
        bare._carried["LT2_SSY"] = {}
        try:
            read_invite(bare)
            why = ""
        except Sea as code:
            why = str(code)
    check("", why.startswith("TAG_MISSING LT2_SSY invite"))
    keep_here = globals()["here"]
    with tempfile.TemporaryDirectory() as tmp:
        globals()["here"] = lambda: tmp
        try:
            save_hosts([("site.clos", "1" * 36, "2" * DIGITS, "3" * DIGITS, "77/99"), ("open.clos", "4", "5", "6", "")])
            text = open(os.path.join(tmp, "hosts.clos"), encoding="ascii").read()
            with open(os.path.join(tmp, "hosts.clos"), "a", encoding="ascii") as fh:
                fh.write("old.clos -1/2/3/5/7\n")
            got = load_hosts()
        finally:
            globals()["here"] = keep_here
    check("",
          " KEY:77/99" in text and "/77/99" not in text and got[0][4] == "77/99" and got[1][4] == ""
          and got[2] == ("old.clos", "1", "2", "3", "5/7") and len(got[0][1]) == 36)

    def raw_hello(h, door=None):
        sk_ = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sk_.settimeout(1.0)
        nc_ = secrets.token_bytes(16)
        sk_.sendto(with_mac1(door or h.door, bytes([T_HELLO]) + nc_), h.addr)
        try:
            got_ = sk_.recvfrom(65535)[0]
        except socket.timeout:
            got_ = b""
        return sk_, nc_, got_[17:33] if len(got_) == 33 else None

    def ask_raw(sk_, h, msg, wait_=0.6):
        sk_.settimeout(wait_)
        sk_.sendto(msg, h.addr)
        try:
            return sk_.recvfrom(65535)[0]
        except socket.timeout:
            return None
    before = COUNT["lfsr"]
    long_ = bytes([T_DATA]) + c.sess.sid + b"\x00" * (load_top() + FRAME_OVERHEAD)
    check("",
          host.handle(long_, ("127.0.0.1", 1)) is None and COUNT["lfsr"] == before
          and not fits(b"") and not fits(bytes([T_HELLO]) + b"\0" * 16) and fits(c.sess.pack(b"abc")))
    sx = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"skin", 0, b"x", c.idn)
    slow_skin = lambda st, body: bytes(ch ^ keys.lt.at(st, i) for i, ch in enumerate(body))
    home = []
    for poly in (POLY, POLY2):
        s_, n_ = 0xACE1, 0
        while True:
            s_, n_ = (s_ >> 1) ^ (poly if s_ & 1 else 0), n_ + 1
            if s_ == 0xACE1:
                break
        home.append(n_)
    check("",
          all(sx._skin(77, bb) == slow_skin(77, bb) for bb in (os.urandom(k) for k in (1, 349, 350, 351, 8223)))
          and home == [65535, 65535] and all(lfsr_jump(5, n_, p) == lfsr_jump(5, n_ % 65535, p)
                                             for n_ in (65535, 70000, 2 ** 40 + 3) for p in (POLY, POLY2)))
    full_ = host.rows({"open": True})
    raw_ = pack_rows(full_)
    bounds, k_ = set(), 0
    for r_ in full_:
        k_ += 6 + ID_SIGNS + 1 + len(r_[6])
        bounds.add(k_)
    raised = 0
    try:
        cut_rows = [user_rows(raw_[:k]) for k in range(len(raw_))]
        rec_ = host.users["alice"]
        fbody = bytes([6]) + b"a.clos" + bytes([3]) + b"1/2" + b"load"
        for k in range(len(fbody)):
            host.forward(c.sess, dict(rec_, open=True), b"\0\1", fbody[:k], ("127.0.0.1", 1))
        for k in range(0, 200, 7):
            host.handle(bytes([T_DATA]) + os.urandom(k), ("127.0.0.1", 1))
    except Exception:
        raised += 1
    check("", raised == 0 and all((r is None) == (k not in bounds and k != 0)
                                                for k, r in enumerate(cut_rows)))
    p1, p2 = place_of(c.idn), place_of(c.idn)
    cells = set()
    for k in range(64):
        pp = int.from_bytes(os.urandom(32), "big")
        x_, y_ = d2xy(FIELD_ORDER, pp)
        cells.add((x_ >> 124, y_ >> 124) == d2xy(4, pp >> 248))
    seats_ = set()
    hroom = Host(keys, field, gate, folder=gtmp)
    first_, second_ = hroom.seat_for(c.idn, "alice"), hroom.seat_for(c.idn, "alice-twin")
    hroom.close()
    check("", p1 == p2 and cells == {True} and c.seat == seat_wish(c.idn) and first_ == c.seat
          and second_ == (c.seat[0], c.seat[1] % 254 + 1) and hyper_sector(c.idn) == p1 >> 248)
    fresh_ = Client(*host.pass_for("mapper"))
    before_open = fresh_.map()
    fresh_.gateway(word)
    rows_m = fresh_.map()
    me_cell = map_cell(spot(fresh_.idn, 0))
    gw_cell = map_cell(spot(id_of(gate, host.name), 0))
    grid = map_lines(rows_m or [])
    zoom = fresh_.map([top_cell(spot(fresh_.idn, 0))])
    deep_ = fresh_.map([top_cell(spot(fresh_.idn, 0), k) for k in range(5)])
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        command(keys, field, [], fresh_, "Map")
    shown = buf.getvalue()
    check("",
          before_open is None and rows_m is not None and (MAP_ME,) + me_cell in rows_m
          and (MAP_GATE,) + gw_cell in rows_m and len(grid) == 18
          and "@" in shown and ("C" in shown or me_cell == gw_cell) and "127.0.0.1" not in shown and "172.16.%d.%d" % fresh_.seat in shown
          and zoom is not None and (MAP_ME,) + map_cell(spot(fresh_.idn, 0), 1) in zoom
          and deep_ is not None and (MAP_ME,) + map_cell(spot(fresh_.idn, 0), 5) in deep_)
    fresh_.bye()
    a6 = prefix32("2001:db8:1:2::7")
    check("",
          spot(c.idn, a6) == spot(c.idn, prefix32("2001:db8:1:2::7")) and a6 == 0x20010DB8
          and spot(c.idn, a6) >> 224 == a6 and prefix32("192.168.1.5") == 0x2002C0A8 and prefix32("::1") == 0
          and prefix32("127.0.0.1") == 0 and prefix32("::ffff:10.1.2.3") == 0x2002_0A01
          and spot(c.idn, a6) != spot(c.idn, prefix32("2a00:1::1")) and seat_wish(c.idn) == c.seat)
    st0 = dict(host.stats)
    for args_ in ((host.user_keys("forged"), gate, host.addr, secrets.token_bytes(60), host.pk),
                  tuple(host.pass_for("late", days=-1)),
                  (host.user_keys("x"), hashlib.sha256(b"other").digest(), host.addr, host.invite("x"), host.pk)):
        try:
            Client(*args_)
        except Sea:
            pass
    check("",
          host.stats["enc"] == st0.get("enc", 0) and host.stats["dec"] - st0.get("dec", 0) <= 2)
    bad_door = host.stats["door_bad"]
    sk_, nc_, cookie_ = raw_hello(host, door=mac1_key(b"\0" * KEM_PK))
    good_sk, _, good_cookie = raw_hello(host)
    wire = bytearray(c.sess.pack(bytes([OP_LIST, 0, 99])))
    wire[16] ^= 1
    skins, strikes = Session.skinned, host.guard.names.get("alice", {}).get("strikes", 0)
    check("",
          cookie_ is None and good_cookie is not None and host.stats["door_bad"] > bad_door
          and host.handle(bytes(wire), ("127.0.0.1", 1)) is None and Session.skinned == skins
          and host.guard.names.get("alice", {}).get("strikes", 0) == strikes)
    sk_.close()
    good_sk.close()
    sk_, nc_, cookie_ = raw_hello(host)
    mine_ = mlkem.MLKEM1024PrivateKey.generate().public_key().public_bytes_raw()
    hq_ = oqs.KeyEncapsulation(HQC) if "hqc5" in host.kem else None
    hpk_ = hq_.generate_keypair() if hq_ else b""
    t_ = host.invite("alice")
    stamp_ = time.time_ns()
    h2, _ = hello2_of(gate, host.pk, nc_, cookie_, t_, mine_, hpk_, stamp_)
    enc0 = host.stats["enc"]
    r1 = ask_raw(sk_, host, h2)
    enc1 = host.stats["enc"]
    r2 = ask_raw(sk_, host, h2)
    h2old, _ = hello2_of(gate, host.pk, nc_, cookie_, t_, mine_, hpk_, stamp_ - 10 ** 9)
    r3 = ask_raw(sk_, host, h2old, 0.4)
    enc3 = host.stats["enc"]
    if hq_:
        hq_.free()
    sk_.close()
    try:
        Client(host.user_keys("bob"), gate, host.addr, host.invite("alice"), host.pk)
        stolen = "bound"
    except Sea as e:
        stolen = str(e)
    still = c.users()
    check("",
          r1 is not None and r1 == r2 and enc1 == enc0 + 1 and r3 is None and enc3 == enc1
          and stolen == "GATE_SEALED" and still is not None
          and host.sessions[c.sess.sid][1]["name"] == "alice")

    class Proxy(threading.Thread):
        def __init__(self, target):
            threading.Thread.__init__(self, daemon=True)
            self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.sock.bind(("127.0.0.1", 0))
            self.sock.settimeout(0.2)
            self.addr, self.target, self.client, self.alive, self.forged = self.sock.getsockname(), target, None, True, 0

        def run(self):
            while self.alive:
                try:
                    data, src = self.sock.recvfrom(65535)
                except (socket.timeout, OSError):
                    continue
                if src[:2] == tuple(self.target):
                    self.sock.sendto(data, self.client)
                    continue
                self.client = src
                if data[0] in (T_HELLO, T_HELLO2):
                    nc__ = data[1:17]
                    if data[0] == T_HELLO2:
                        self.sock.sendto(bytes([T_DENIED]) + nc__ + os.urandom(16), src)
                        self.sock.sendto(bytes([T_READY]) + nc__ + os.urandom(16 + KEM_CT + HQC_CT + 120), src)
                        self.forged += 2
                self.sock.sendto(data, self.target)
    px = Proxy(host.addr)
    px.start()
    try:
        pc = Client(host.user_keys("pia"), gate, px.addr, host.invite("pia"), host.pk)
        through = pc.users() is not None and pc.gateway(word)
    except Sea as e:
        through = str(e)
    px.alive = False
    check("", through is True and px.forged == 2)
    pr = Client(*host.pass_for("prepper"))
    w1 = Walk(keys, field, a, pr.idn)
    w2 = Walk(keys, field, "123456789", pr.idn)
    t0 = time.time()
    first_prep = pr.prep(w1)
    t1 = time.time()
    second_prep = pr.request(OP_PREP, w2.entry.encode("ascii"), timeout=5.0)
    t2 = time.time()
    pr.gateway(word)
    rec_ = host.users["prepper"]
    rec_["budget"]["prep"] = Budget(0.01, 1)
    third = b"\x02"
    for _ in range(600):
        third = pr.request(OP_PREP, b"777", timeout=60.0)
        if third != b"\x02":
            break
        time.sleep(0.1)
    fourth = pr.request(OP_PREP, b"778", timeout=5.0)
    check("", first_prep == b"\x01" and second_prep == b"\x00" and t2 - t1 < 1.0
          and third in (b"\x01", b"\x00") and fourth == b"\x02" and rec_["walks"].most == 16 and CHAINS.most == 4096
          and TRAINS.most == 256)
    pr.bye()
    global USERS_MODE, USERS_MOST
    keep_kem, keep_mode = KEM, (USERS_MODE, USERS_MOST)
    KEM = "mlkem1024"
    for mode_, most_ in (("nonblocking", 254), ("traditional", 508)):
        USERS_MODE, USERS_MOST = mode_, USERS[mode_]
        t254 = tempfile.mkdtemp(prefix="clossys_254_")
        h254 = Host(keys, field, gate, access=access_verifier(word, keys, gate), folder=t254, guard=Guard(t254))
        h254.start()
        t0 = time.time()
        many = []
        for i in range(USERS_MOST):
            u = Client(*h254.pass_for("n%03d" % i))
            many.append(u)
            if i > 7:
                u.sock.close()
        took = time.time() - t0
        try:
            Client(*h254.pass_for("one-too-many"))
            over = "bound"
        except Sea as e:
            over = str(e)
        again_ = Client(*h254.pass_for("n007"))
        u0 = many[0]
        u0.gateway(word)
        u0.prep(Walk(keys, field, a, u0.idn))
        rows254 = u0.users()
        nums = [r[2] for r in rows254 or []]
        check("",
              len(many) == most_ and over == "GATE_SEALED" and h254.stats["full"] == 1 and again_.name == "n007"
              and any(t_.startswith("full: one-too-many") for _, t_ in h254.activity) and rows254 is not None
              and nums == list(range(1, most_ + 2)) and many[-1].num == most_ + 1
              and len(set(rows254.seats.values())) == most_ + 1
              and all(rows254.seats[u.name][0] == hyper_sector(u.idn) for u in many[:40])
              and h254.fresh.most >= 2 * most_ >= 2 * len(many))
        for u in many[:8] + [again_]:
            u.sock.close()
        h254.close()
        shutil.rmtree(t254, ignore_errors=True)
    KEM = keep_kem

    def beside(mode__):
        global USERS_MODE, USERS_MOST
        USERS_MODE, USERS_MOST = mode__, USERS[mode__]
        tl = tempfile.mkdtemp(prefix="clossys_lane_")
        hl_ = Host(keys, field, gate, access=access_verifier(word, keys, gate), folder=tl, guard=Guard(tl))
        hl_.start()
        one, two = Client(*hl_.pass_for("alice")), Client(*hl_.pass_for("bob"))
        one.gateway(word)
        two.gateway(word)
        two.prep(Walk(keys, field, a, two.idn).solve())
        w_ = Walk(keys, field, a, two.idn).solve()
        body_ = b"\0" + int(a).to_bytes(15, "big") + Walk.probe(w_.x, w_.b)
        new_ = Walk(keys, field, str(secrets.randbelow(10 ** 30)), one.idn)
        done_ = {}

        def solve_():
            t_ = time.perf_counter()
            done_["said"] = one.prep(new_)
            done_["s"] = time.perf_counter() - t_
        th = threading.Thread(target=solve_)
        th.start()
        time.sleep(0.03)
        pings = []
        while th.is_alive():
            t_ = time.perf_counter()
            if two.request(OP_PING, body_, timeout=60.0) is not None:
                pings.append((time.perf_counter() - t_) * 1000.0)
            time.sleep(0.01)
        rec__ = hl_.users["alice"]["walks"].get(new_.entry)
        hl_.close()
        shutil.rmtree(tl, ignore_errors=True)
        return max(pings or [9e9]), len(pings), done_["s"], done_["said"], new_, rec__
    LANES.warm()
    LANES.open().submit(int).result()
    tries_ = []
    for _ in range(3):
        tries_.append(beside("nonblocking"))
        if tries_[-1][0] < 100.0:
            break
    lone = beside("traditional")
    USERS_MODE, USERS_MOST = keep_mode
    ms_, n_p, s_s, said_, new_, far_ = tries_[-1]
    lane_waves = far_.trains() if far_ is not None else None
    CHAINS.clear()
    TRAINS.clear()
    new_ = Walk(keys, field, new_.entry, new_.idn).solve()
    check("",
          ms_ < 100.0 and n_p > 3 and said_ == b"\x01" and lone[3] == b"\x01" and far_ is not None
          and lane_waves == new_.trains() and (far_.x, far_.b, far_.seat_ab) == (new_.x, new_.b, new_.seat_ab))
    tree_ = _ast.parse(open(os.path.abspath(__file__), encoding="utf-8").read()).body[-1]
    sent = [str(v)[:40] for v in (field.depth, field.fp, new_.matrix, new_.idn)]
    check("",
          isinstance(tree_, _ast.If) and _ast.unparse(tree_.body[0]) == "multiprocessing.freeze_support()"
          and len(sent) == 4 and list(lane_solve.__code__.co_varnames[:lane_solve.__code__.co_argcount])
          == ["depth", "fp", "matrix", "idn", "sea"])
    tf_ = tempfile.mkdtemp(prefix="clossys_first_")
    hf_ = Host(keys, field, gate, folder=tf_, guard=Guard(tf_))
    kept20 = hf_.fresh.age
    hf_.fresh = Held(8, 0.5)
    hf_.start()
    late_, prompt_ = Client(*hf_.pass_for("late")), Client(*hf_.pass_for("prompt"))
    first_frame(prompt_)
    time.sleep(0.8)
    check("",
          prompt_.users() is not None and late_.users() is None and "first_frame" in main.__code__.co_names)
    hf_.close()
    shutil.rmtree(tf_, ignore_errors=True)
    old_sk, _, old_cookie = raw_hello(host, door=mac1_key(host.pk))
    new_sk, _, new_cookie = raw_hello(host)
    old_sk.close()
    new_sk.close()
    check("", old_cookie is None and new_cookie is not None
          and gate_key(gate) != gate and seat_wish(c.idn) == c.seat)
    rtmp = tempfile.mkdtemp(prefix="clossys_rv_")
    hr = Host(keys, field, gate, access=access_verifier(word, keys, gate), folder=rtmp, guard=Guard(rtmp))
    hr.start()
    os.makedirs(os.path.join(rtmp, "issued", "rita"))
    open(os.path.join(rtmp, "issued", "rita", "note.txt"), "w").close()
    rv1 = revoke_name(rtmp, "rita")
    enc0 = hr.stats["enc"]
    try:
        Client(*hr.pass_for("rita"))
        rita = "bound"
    except Sea as e:
        rita = str(e)
    enc_denied = hr.stats["enc"]
    moved = os.path.isdir(os.path.join(rtmp, "revoked", "rita")) and not os.path.isdir(os.path.join(rtmp, "issued", "rita"))
    restored = restore_name(rtmp, "rita")
    rita2 = Client(*hr.pass_for("rita"))
    check("",
          rv1 and rita == "GATE_SEALED" and enc_denied == enc0 and hr.stats["revoked"] == 1 and moved and restored
          and os.path.isdir(os.path.join(rtmp, "issued", "rita")) and rita2.name == "rita")
    rita2.gateway(word)
    hr.guard.mark("rita")
    shut = rita2.users()
    Guard(rtmp).unmark("rita")
    time.sleep(2.2)
    back_ = rita2.users()
    rita3 = Client(*hr.pass_for("rita"))
    rita3.gateway(word)
    revoke_name(rtmp, "rita")
    time.sleep(2.2)
    check("",
          shut is None and back_ is not None and rita3.name == "rita" and not hr.users["rita"]["on"]
          and rita3.users() is None)
    check("",
          Guard(gtmp).marked("vandal") or (host.guard.mark("someone") and Guard(gtmp).marked("someone")))
    hr.close()
    ra = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"rtch", 0, b"turn", c.idn, b"hop")
    rb = Session(keys, gate, b"\1" * 16, b"\2" * 16, b"rtch", 1, b"turn", c.idn, b"hop")
    old0 = ra.pack(b"epoch 0, held back")
    ok0 = rb.open(ra.pack(b"epoch 0"))
    ra.ctr = EPOCH
    ok1 = rb.open(ra.pack(b"epoch 1"))
    late0 = ra.ctr
    ra.ctr = 2 * EPOCH
    ok2 = rb.open(ra.pack(b"epoch 2"))
    check("",
          ok0 == b"epoch 0" and ok1 == b"epoch 1" and ok2 == b"epoch 2" and sorted(rb.rx.held) == [1, 2]
          and rb.open(old0) is None and rb.rx.peek(0) == (None, None) and sorted(ra.tx.held) == [1, 2]
          and rb.rx.peek(5) == (None, None))
    ltmp = tempfile.mkdtemp(prefix="clossys_lock_")
    for w_ in TABLES:
        shutil.copy(os.path.join(here(), w_) if os.path.isfile(os.path.join(here(), w_)) else w_, ltmp)
    lk = Keys(ltmp)
    own_ = dict(lk.carried("key.clos"))
    if "S" in own_ and "Q" in own_ and "L" not in own_:
        pw = secrets.token_hex(10)
        own_["A"] = access_verifier(word, lk, gate)
        t0 = time.time()
        rewrite_master(ltmp, lk, lock_block(own_, pw))
        took = time.time() - t0
        lk2 = Keys(ltmp)
        opened = master_keys(lk2, pw)
        try:
            master_keys(lk2, pw + "x")
            wrong = "opened"
        except Sea as e:
            wrong = str(e)
        hl = Host(lk2, field, lk2.gate(field), ticket_key=opened["Q"],
                  sk=mlkem.MLKEM1024PrivateKey.from_seed_bytes(opened["S"]), access=opened["A"], folder=ltmp)
        hl.start()
        ifold = os.path.join(ltmp, "issued", "ivy")
        hl.issue("ivy", 30, ifold)
        ik = Keys(ifold)
        ivy = Client(ik, gate, hl.addr, *read_invite(ik))
        check("", opened.get("Q") == own_["Q"] and opened.get("M") == own_["M"] and wrong ==
              "GATE_SEALED key.clos" and lk2.gate(field) == gate and set(lk2.carried("key.clos")) == {"N", "L"}
              and os.path.getsize(os.path.join(ltmp, "key.clos")) == os.path.getsize(os.path.join(ltmp, "key.clos.bak"))
              and ivy.name == "ivy" and ivy.gateway(word))
        hl.close()
    else:
        check("", True)
    shutil.rmtree(ltmp, ignore_errors=True)
    shutil.rmtree(rtmp, ignore_errors=True)

    def drive(keys_):
        it = iter(keys_)
        o_ = io.StringIO()
        try:
            NemesisGuard(fh_, keys=lambda: next(it), out_=o_).run()
            how = "left"
        except StopIteration:
            how = "ran out"
        return how, o_.getvalue()
    ftmp = tempfile.mkdtemp(prefix="clossys_fake_")
    fh_ = FakeGuardHost(ftmp)
    D, E, X = "down", "enter", "esc"
    left1 = drive([X, "y"])[0]
    left2 = drive([D] * 6 + [E, "y"])[0]
    drive([D, E, E, "n", X, X, "n"])
    kept = len(fh_.on) == 2
    drive([D, E, E, "y", X, X, "y"])
    kicked = len(fh_.on) == 1
    fh_.guard.strike("mallo", "test", GUARD_MARK)
    fh_.guard.strike("struck", "test", 1)
    drive([D, D, E, E, "y", X, X, "y"])
    unmarked = not fh_.guard.marked("mallo") and "mallo" not in fh_.guard.names
    drive([D, D, D, E, E, "y", X, X, "y"])
    revoked_ = os.path.isdir(os.path.join(ftmp, "revoked", "alice"))
    drive([D, D, D, E, D, E, "y", X, X, "y"])
    restored_ = os.path.isdir(os.path.join(ftmp, "issued", "alice"))
    drive([D, D, D, E, "n"] + list("zed") + [E] + list("7") + [E] + list("h.example") + [E, X, X, "y"])
    drive([D, D, D, D, E, E] + list("one") + [E] + list("two") + [E, X, X, "y"])
    differ = fh_.access is None
    drive([D, D, D, D, E, E] + list("same") + [E] + list("same") + [E, X, X, "y"])
    _, logs = drive([E, X, X, "y"])
    client_text = " ".join(COMMANDS) + " " + MESH_HELP + " " + CONSOLE_HELP
    words_ = re.compile(r"\b(log|debug|verbose|trace)\b", re.I)
    check("",
          left1 == left2 == "left" and kept and kicked and unmarked and "struck" in fh_.guard.names and revoked_
          and restored_ and fh_.invites == [("zed", 7, "h.example")] and differ and fh_.access == "same"
          and "NEMESIS GUARD" in logs and "guard.log" in logs and not words_.search(client_text))
    shutil.rmtree(ftmp, ignore_errors=True)
    good_ = [("Console:argument:start:address:203.0.113.7:9191", ["--connect", "203.0.113.7", "9191"]),
             ("start:address:", []), ("start", []), ("START:Address:gate.example", ["--connect", "gate.example"]),
             ("start:port:9191:address:[2001:db8::7]", ["--connect", "2001:db8::7", "9191"]),
             ("start:address:[2001:db8::7]:9000", ["--connect", "2001:db8::7", "9000"]),
             ("Console:tables:owner:X", ["--tables", "X"]), ("tables:name:X", ["--tables", "X"]), ("argument:lock", ["--lock"]),
             ("host:bind:[::]:port:9191:plain", ["--host", "9191", "--bind", "::", "--plain"]),
             ("host:name:V3RDAD:port:", ["--host", "--name", "V3RDAD"]), ("argument:host:", ["--host"]),
             ("invite:name:rita:days:7", ["--host", "--invite", "rita", "--days", "7"]),
             ("invite:user:rita:days:7", ["--host", "--invite", "rita", "--days", "7"]),
             ("invite:user:rita:days:7:address:gate.example:9000", ["--host", "--invite", "rita", "--days", "7", "--address", "gate.example:9000"]),
             ("invite:user:rita:address:[2001:db8::7]", ["--host", "--invite", "rita", "--address", "[2001:db8::7]"]),
             ("restore:user:rita", ["--guard", "restore", "rita"]), ("revoke:user:rita", ["--revoke", "rita"]),
             ("restore:name:rita", ["--guard", "restore", "rita"]), ("revoke:name:rita", ["--revoke", "rita"]),
             ("sign:file:C:\\out\\Clossys 4.5.3.zip", ["--sign", "C:\\out\\Clossys 4.5.3.zip"]), ("issuer", ["--issuer"])]
    bad_ = ["", "starts", "start:adress:1.2.3.4", "start:address:1.2.3.4:99999", "start:address:2001:db8::7",
            "start:port:9191", "host:port:1:port:2", "host:bind:[::1", "host:bind:[::1]x", "invite", "invite:name:a b",
            "invite:name:x:days:0", "sign", "lock:passphrase:hello", "access:password:hello", "start:address:--host",
            "invite:owner:x", "invite:user:x:address:--host", "invite:user:x:address:1.2.3.4:0", "tables:user:x", "tables:owner:x:name:y", "host:user:x", "revoke"]
    refused_ = 0
    for t_ in bad_:
        try:
            start_argv(*start_words(t_))
        except Sea as e:
            refused_ += str(e).startswith("WAVEVEC_NULL")
    fields_ = set(f for v in START_WORDS.values() for f in v)
    check("",
          all(start_argv(*start_words(t_)) == v for t_, v in good_) and refused_ == len(bad_)
          and fields_ == {"address", "port", "name", "owner", "user", "bind", "plain", "days", "file", "help"})

    def console_run(lines_, mode_, can):
        it, opened_, ran_, kid_ = iter(lines_), [], [], []

        def read_(prompt):
            try:
                return next(it)
            except StopIteration:
                raise EOFError
        keep_mode_ = globals()["start_mode"]
        globals()["start_mode"] = lambda: mode_
        o_ = io.StringIO()
        try:
            with contextlib.redirect_stdout(o_):
                start_main(["/fast"], relaunch=lambda argv, stay: can and (opened_.append((argv, stay)) or True),
                           runs=ran_.append, child=kid_.append, read=read_)
        finally:
            globals()["start_mode"] = keep_mode_
        return opened_, ran_, kid_, o_.getvalue()
    r1_ = console_run(["", "lock"], "close", True)
    r2_ = console_run(["host", "", "exit", "lock"], "stay", True)
    r3_ = console_run(["bad", "argument", "argument:host", "tables:name:X", "lock"], "close", False)
    r4_ = console_run(["selftest", ""], "stay", False)
    check("",
          r1_[:3] == ([(["/fast"], False)], [], []) and r2_[:3] == ([(["--host", "/fast"], True), (["/fast"], True)], [], [])
          and r3_[:3] == ([], [["--tables", "X"]], []) and r3_[3].startswith("[ WAVEVEC_NULL ]\nThe syntax of ARGUMENT")
          and "SIGN | START | TABLES | VERIFY | WHOAMI ]" in r3_[3] and "argument:host:port:NUMBER:name:NAME:plain:bind:ADDRESS" in r3_[3]
          .replace("bind:ADDRESS:plain", "plain:bind:ADDRESS") and r4_[:3] == ([], [], [["--selftest", "/fast"], ["/fast"]]))
    ini_ = {}
    keep_here = globals()["here"]
    with tempfile.TemporaryDirectory() as tmp:
        globals()["here"] = lambda: tmp
        try:
            for text_ in ("[start]\nconsole = close\n", "[start]\nconsole = stay\n", "[start]\nconsole = maybe\n"):
                with open(os.path.join(tmp, "flow.ini"), "w", encoding="ascii") as fh:
                    fh.write(text_)
                with contextlib.redirect_stdout(io.StringIO()):
                    ini_[text_.split()[3]] = start_mode()
        finally:
            globals()["here"] = keep_here
    check("",
          ini_ == {"close": "close", "stay": "stay", "maybe": "close"})
    inner_ = [("ping:%s" % site, "ping " + site), ("Console:map:00:1F", "map 00 1F"), ("mint:%s:bob.clos" % a, "mint %s bob.clos" % a),
              ("nemesis:mint:%s:x" % a, "nemesis mint %s x" % a), ("method:C", "method C"), ("speed", "speed"),
              ("NetPeer:bob@10.0.0.1:9292", "netpeer bob@10.0.0.1:9292"), ("netstart:dee:9292:bob@h:1", "netstart dee 9292 bob@h:1"),
              ("netstart:dee:bob@h:1", "netstart dee bob@h:1"), ("NetSay bob see: this", "NetSay bob see: this"),
              ("Connect:%s--1/2" % site, "Connect:%s--1/2" % site), ("ping -1/2/3", "ping -1/2/3")]
    said_ = []
    for t_ in ("tables:name:X", "Console:argument:start:address:1.2.3.4", "host", "lock", "argument", "issuer"):
        try:
            command(None, None, [], None, t_)
        except Sea as e:
            said_.append(str(e))
    check("",
          all(inner_words(t_) == v for t_, v in inner_) and said_ == ["TAG_MISSING start"] * 6)
    keep_ = globals()["here"], os.getcwd(), globals()["ask_secret"], globals()["oqs_missing"]
    wtmp = tempfile.mkdtemp(prefix="clossys_who_")
    asked_, shown_ = [], {}

    def who_(folder, help_=False):
        globals()["here"] = lambda: folder
        os.chdir(folder)
        o_ = io.StringIO()
        with contextlib.redirect_stdout(o_):
            command(None, None, [], None, "whoami:help" if help_ else "Console:whoami", only=("mint",))
        return o_.getvalue().splitlines()
    try:
        globals()["ask_secret"] = lambda *a_: asked_.append(1) or ""
        globals()["oqs_missing"] = lambda *a_: None
        w_own, w_guest, w_none = (os.path.join(wtmp, d_) for d_ in ("own", "guest", "none"))
        os.makedirs(w_none)
        make_tables(w_own, "V3RDAD")
        wk_ = Keys(w_own)
        issue(wk_, secrets.token_bytes(32), wk_.gate(Field()), "RITA", b"t" * 60, b"k" * KEM_PK, "V3RDAD", w_guest)
        before_ = sorted(os.listdir(w_own))
        shown_["own"], shown_["own?"] = who_(w_own), who_(w_own, True)
        unchanged_ = sorted(os.listdir(w_own)) == before_
        rewrite_master(w_own, wk_, lock_block(wk_.carried("key.clos"), "a word for the selftest"))
        shown_["locked"], shown_["locked?"] = who_(w_own), who_(w_own, True)
        shown_["guest"], shown_["guest?"] = who_(w_guest), who_(w_guest, True)
        write_gateway(w_guest, "2001:db8::7", 9000)
        shown_["there"], shown_["there?"] = who_(w_guest), who_(w_guest, True)
        os.remove(os.path.join(w_guest, "LT_SSY"))
        shown_["torn?"] = who_(w_guest, True)
        shown_["none"], shown_["none?"] = who_(w_none), who_(w_none, True)
    finally:
        globals()["here"], globals()["ask_secret"], globals()["oqs_missing"] = keep_[0], keep_[2], keep_[3]
        os.chdir(keep_[1])
        shutil.rmtree(wtmp, ignore_errors=True)
    has_ = lambda k_, a_, b_="": any(a_ in ln_ and b_ in ln_ for ln_ in shown_[k_])
    check("",
          shown_["own"][:4] == ["key.clos\\master\\unlocked", WEB + "\\V3RDAD", "access\\missing", "licence\\missing"]
          and has_("own?", "unlocked", "lock") and has_("own?", "access\\missing", "access ") and has_("own?", "licence", "issuer")
          and shown_["locked"][:4] == ["key.clos\\master\\locked", WEB + "\\V3RDAD", "access\\sealed", "licence\\sealed"]
          and has_("locked?", "key.clos.bak") and not has_("locked?", "access\\missing")
          and shown_["guest"][:3] == ["key.clos\\issued\\V3RDAD", WEB + "\\RITA", "licence\\missing"]
          and shown_["guest"][3] == "gateway\\missing" and has_("guest?", "gateway\\missing", "start:address:")
          and shown_["there"][3] == "gateway\\[2001:db8::7]:9000" and not has_("there?", "gateway\\")
          and has_("guest?", "hosts.clos", "mint A NAME") and has_("torn?", "LT_SSY\\missing")
          and shown_["none"][:2] == ["key.clos\\missing", WEB + "\\nobody"] and has_("none?", "tables:owner:NAME")
          and not asked_ and unchanged_
          and [who_asked(t_) for t_ in ("whoami", "Console:WhoAmI", "whoami /help", "whoami:help", "whoami /?", "whoami x", "whois")]
          == ["", "", "help", "help", "help", None, None])
    if mldsa is None:
        check("", False)
    else:
        itmp = tempfile.mkdtemp(prefix="clossys_isnp_")
        pw = "a passphrase for this run " + secrets.token_hex(8)
        for w_ in TABLES:
            shutil.copy(os.path.join(here(), w_) if os.path.isfile(os.path.join(here(), w_)) else w_, itmp)
        mk = Keys(itmp)
        own_ = {"N": b"V3RDAD", "M": b"m", "S": secrets.token_bytes(64), "Q": secrets.token_bytes(32),
                "A": access_verifier(word, mk, gate)}
        rewrite_master(itmp, mk, lock_block(own_, pw), backup=False)
        fini = find_file([here(), os.getcwd()], "flow.ini")
        if fini:
            shutil.copy(fini, itmp)
        globals()["here"] = lambda: itmp
        answers = []
        ASK_SECRET["ask"] = lambda prompt: answers.pop(0)
        o_ = io.StringIO()
        try:
            with contextlib.redirect_stdout(o_):
                answers[:] = [pw]
                issuer_main()
                pin_ = pinned()
                ipk = pin_[0]
                again_i = Keys(itmp)
                ownd = master_keys(again_i, pw)
                static_ = mlkem.MLKEM1024PrivateKey.from_seed_bytes(ownd["S"])
                spk = static_.public_key().public_bytes_raw()
                line_ = isnp_line(again_i, ownd["I"], spk)
                rel = os.path.join(itmp, "release.zip")
                with open(rel, "wb") as fh:
                    fh.write(os.urandom(100000))
                answers[:] = [pw]
                sign_main(rel)
                signed_ = verify_file(rel, ipk) and verify_main(rel)
                with open(rel, "r+b") as fh:
                    fh.seek(5000)
                    b_ = fh.read(1)
                    fh.seek(5000)
                    fh.write(bytes([b_[0] ^ 1]))
                changed_ = verify_file(rel, ipk)
                answers[:] = [pw + "x"]
                try:
                    sign_main(rel)
                    other_word = "signed"
                except Sea as e:
                    other_word = str(e)
                bundle = os.path.join(itmp, "bundle")
                os.makedirs(bundle)
                sys.frozen, sys._MEIPASS = True, bundle
                try:
                    exe_bare = pinned()
                    ek_, est_ = Keys(itmp), mlkem.MLKEM1024PrivateKey.from_seed_bytes(master_keys(Keys(itmp), pw)["S"])
                    est_, elic_ = est_.public_key().public_bytes_raw(), master_keys(ek_, pw)["I"]
                    exe_said = [isnp_line(ek_, elic_, est_), isnp_line(ek_, None, est_), no_key_words()]
                    os.rename(os.path.join(itmp, ISNP_PUB), os.path.join(itmp, "away"))
                    exe_said.append(isnp_line(ek_, elic_, est_))
                    os.rename(os.path.join(itmp, "away"), os.path.join(itmp, ISNP_PUB))
                    shutil.copy(os.path.join(itmp, ISNP_PUB), bundle)
                    exe_pin = pinned()
                finally:
                    del sys.frozen, sys._MEIPASS
        finally:
            globals()["here"] = keep_here
            ASK_SECRET["ask"] = None
        k_same, k_other = issuer_key(pw, b"V3RDAD"), issuer_key(pw + "x", b"V3RDAD")
        check("",
              k_same.public_key().public_bytes_raw() == ipk != k_other.public_key().public_bytes_raw()
              and line_.startswith("ISNP: %s signed" % PLATE.upper()) and set(again_i.carried("key.clos")) == {"N", "L"}
              and again_i.gate(field) == gate and pin_[1] == "file")
        full = licence_of(again_i, spk)
        spots = {"the plate": 14 + 4, "the gate columns": 14 + 4 + len(PLATE) + 4 + 777,
                 "LT_SSY": 14 + 4 + len(PLATE) + 4 + 5000 * GATE_COLS + 4 + 12345, "the static key": len(full) - 9}
        moved_ = {}
        for nm_, at_ in spots.items():
            m_ = bytearray(full)
            m_[at_] ^= 1
            moved_[nm_] = isnp_ok(ipk, ownd["I"], bytes(m_), ISNP_LICENCE)
        check("",
              isnp_ok(ipk, ownd["I"], full, ISNP_LICENCE) and not any(moved_.values())
              and not isnp_ok(ipk, k_same.sign(full, context=ISNP_FILE), full, ISNP_LICENCE)
              and not isnp_ok(ipk, ownd["I"], full, ISNP_FILE))
        check("", signed_ and not changed_ and other_word == "GATE_SEALED " + ISNP_PUB)
        check("",
              exe_bare == (None, "exe") and exe_pin == (ipk, "exe"))
        check("",
              exe_said[0].startswith("ISNP: %s signed  (%s beside" % (PLATE.upper(), ISNP_PUB))
              and "NOT signed" in exe_said[1] and exe_said[2].endswith("not taken") and exe_said[3] == "ISNP: no issuer key")
        hi = Host(again_i, field, gate, "V3RDAD", ticket_key=ownd["Q"], sk=static_, access=ownd["A"], folder=itmp,
                  licence=ownd["I"])
        hi.start()
        hi.issue("iris", 30, os.path.join(itmp, "issued", "iris"))
        ki = Keys(os.path.join(itmp, "issued", "iris"))
        ti, pi_ = read_invite(ki)
        iris = Client(ki, gate, hi.addr, ti, pi_)
        lic = ki.carried("LT2_SSY").get("I")

        def says(lic_, static__, pin__):
            try:
                return isnp_line(ki, lic_, static__, pin__)
            except Sea as e:
                return sealed_words(e)
        k_pk = k_other.public_key().public_bytes_raw()
        got_ = [says(lic, pi_, (ipk, "exe")), says(None, pi_, (ipk, "exe")), says(lic[:-1] + bytes([lic[-1] ^ 1]), pi_, (ipk, "exe")),
                says(k_other.sign(licence_of(ki, pi_), context=ISNP_LICENCE), pi_, (ipk, "exe")), says(lic, host.pk, (ipk, "exe")),
                says(lic, pi_, (k_pk, "exe")), says(lic, pi_, (None, "exe"))]
        shut_ = '[GATE_SEALED] "ISNP"'
        check("",
              iris.name == "iris" and got_ == ["ISNP: %s signed" % PLATE.upper()] + [shut_] * 5 + ["ISNP: no issuer key"])
        gdir, asks_ = os.path.join(itmp, "issued", "gwen"), []
        issue_invite(hi, "gwen", 30, "127.0.0.1")
        kg, keep_ask = Keys(gdir), globals()["ask"]
        globals()["here"] = lambda: gdir
        try:
            by_file = where_to(kg, None)
            os.remove(os.path.join(gdir, GATEWAY))
            lines_ = iter(["not an address", "127.0.0.1:%d" % hi.addr[1]])
            globals()["ask"] = lambda prompt: asks_.append(prompt) or next(lines_)
            with contextlib.redirect_stdout(io.StringIO()):
                by_word = where_to(kg, None)
            not_yet = read_gateway()
            gwen = Client(kg, gate, by_word, *read_invite(kg))
            keep_gateway(kg, by_word)
            kept_ = read_gateway()
            globals()["ask"] = lambda prompt: ""
            os.remove(os.path.join(gdir, GATEWAY))
            try:
                empty_ = where_to(kg, None)
            except Sea as e:
                empty_ = str(e)
            with open(os.path.join(gdir, GATEWAY), "w") as fh:
                fh.write("--host x")
            try:
                broken_ = where_to(kg, None)
            except Sea as e:
                broken_ = str(e)
            keep_gateway(kg, by_word)
            mended_ = read_gateway()
        finally:
            globals()["here"], globals()["ask"] = keep_here, keep_ask
        check("",
              by_file == by_word == kept_ == mended_ == ("127.0.0.1", hi.addr[1]) and len(asks_) == 2 and not_yet is None
              and gwen.name == "gwen" and empty_ == "TAG_MISSING " + GATEWAY and broken_ == "WAVEVEC_NULL " + GATEWAY
              and where_to(again_i, None) is None and where_to(kg, ("h.example", None)) == ("h.example", PORT))
        hi.close()
        shutil.rmtree(itmp, ignore_errors=True)
    LANES.close()
    stubs = [globals()[nm] for _, nm, _ in TODO]
    raised = 0
    for fn in stubs:
        try:
            fn()
        except NotBuilt:
            raised += 1
    book = find_file([here(), os.getcwd()], "next_session.md")
    if book:
        text = open(book, encoding="utf-8", errors="ignore").read()
        missing = [nm for _, nm, _ in TODO if nm not in text]
        listed = "next_session.md names %s" % ("all of them" if not missing else "not: " + ", ".join(missing))
    else:
        missing, listed = [], "no next_session.md beside the program to compare"
    check("",
          raised == len(TODO) == len(stubs) == 21 and not missing)
    try:
        raise KeyError("x")
    except KeyError as e:
        fl = fatal_line(e)
    check("",
          fl.startswith("[ FATAL ] KeyError at line ") and "(selftest)" in fl)
    out("%d of %d" % (sum(ok), len(ok)))
    return all(ok)

APP_ICON = "ipv9.ico"


def _icon_file(icon=None):
    if icon and os.path.isfile(icon):
        return icon
    base = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
    cand = os.path.join(base, APP_ICON)
    return cand if os.path.isfile(cand) else None


def console_icon(title=None, icon=None):
    if os.name != "nt":
        return False
    try:
        import ctypes
        from ctypes import wintypes
        k32, u32, sh32 = ctypes.windll.kernel32, ctypes.windll.user32, ctypes.windll.shell32
        k32.GetConsoleWindow.restype = wintypes.HWND
        u32.SendMessageW.argtypes = [wintypes.HWND, wintypes.UINT, wintypes.WPARAM, wintypes.LPARAM]
        u32.SendMessageW.restype = ctypes.c_ssize_t
        u32.LoadImageW.argtypes = [wintypes.HINSTANCE, wintypes.LPCWSTR, wintypes.UINT, ctypes.c_int, ctypes.c_int, wintypes.UINT]
        u32.LoadImageW.restype = wintypes.HANDLE
        sh32.ExtractIconExW.argtypes = [wintypes.LPCWSTR, ctypes.c_int, ctypes.POINTER(wintypes.HICON),
                                        ctypes.POINTER(wintypes.HICON), wintypes.UINT]
        sh32.ExtractIconExW.restype = wintypes.UINT
        if title:
            try:
                k32.SetConsoleTitleW(title)
            except Exception:
                pass
        hwnd = k32.GetConsoleWindow()
        if not hwnd:
            return False
        big = small = None
        if getattr(sys, "frozen", False):
            hb, hs = wintypes.HICON(), wintypes.HICON()
            if sh32.ExtractIconExW(sys.executable, 0, ctypes.byref(hb), ctypes.byref(hs), 1) > 0:
                big, small = hb.value, hs.value
        if not big:
            ico = _icon_file(icon)
            if ico:
                IMAGE_ICON, LR_LOADFROMFILE = 1, 0x0010
                big = u32.LoadImageW(None, ico, IMAGE_ICON, 32, 32, LR_LOADFROMFILE)
                small = u32.LoadImageW(None, ico, IMAGE_ICON, 16, 16, LR_LOADFROMFILE)
        if not big:
            return False
        WM_SETICON, ICON_SMALL, ICON_BIG = 0x0080, 0, 1
        u32.SendMessageW(hwnd, WM_SETICON, ICON_BIG, big)
        u32.SendMessageW(hwnd, WM_SETICON, ICON_SMALL, small or big)
        return True
    except Exception:
        return False


def relaunch_in_conhost(marker="CLOSSYS_CONHOST", argv=None, stay=False):
    if os.name != "nt" or not getattr(sys, "frozen", False):
        return False
    if os.environ.get(marker) or os.environ.get("CLOSSYS_NO_CONHOST"):
        return False
    try:
        import ctypes
        import subprocess
        from ctypes import wintypes
        k32, u32 = ctypes.windll.kernel32, ctypes.windll.user32
        k32.GetConsoleWindow.restype = wintypes.HWND
        hwnd = k32.GetConsoleWindow()
        if not hwnd:
            return False
        buf = ctypes.create_unicode_buffer(64)
        u32.GetClassNameW(hwnd, buf, 64)
        if argv is None and buf.value != "PseudoConsoleWindow":
            return False
        conhost = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "conhost.exe")
        if not os.path.isfile(conhost):
            return False
        token = "IPv9-%08x" % int.from_bytes(os.urandom(4), "big")
        try:
            if not stay:
                k32.SetConsoleTitleW("IPv9 " + token)
        except Exception:
            pass
        env = child_env(os.environ)
        env[marker] = token
        env[marker + "_PARENT"] = str(os.getpid())
        if stay:
            env[marker + "_STAY"] = "1"
        DETACHED_PROCESS = 0x00000008
        subprocess.Popen([conhost, sys.executable] + (sys.argv[1:] if argv is None else argv), env=env, cwd=os.getcwd(),
                         creationflags=DETACHED_PROCESS, close_fds=True)
        if stay:
            k32.SetConsoleTitleW(TITLE)
        return True
    except Exception:
        return False


def child_env(environ):
    return {k: v for k, v in environ.items() if k != "_MEIPASS2" and not k.startswith("_PYI_")}


def close_handoff_window(marker="CLOSSYS_CONHOST", wait_ms=4000):
    token = os.environ.get(marker)
    if os.name != "nt" or not token or not token.startswith("IPv9-"):
        return False
    try:
        import ctypes
        from ctypes import wintypes
        k32, u32 = ctypes.windll.kernel32, ctypes.windll.user32
        try:
            pid = int(os.environ.get(marker + "_PARENT", "0"))
            if pid:
                SYNCHRONIZE = 0x00100000
                h = k32.OpenProcess(SYNCHRONIZE, False, pid)
                if h:
                    k32.WaitForSingleObject(h, wait_ms)
                    k32.CloseHandle(h)
        except Exception:
            pass
        WM_CLOSE = 0x0010
        found = []
        EnumProc = ctypes.WINFUNCTYPE(ctypes.c_bool, wintypes.HWND, wintypes.LPARAM)

        def each(hwnd, _):
            cls = ctypes.create_unicode_buffer(64)
            u32.GetClassNameW(hwnd, cls, 64)
            if cls.value == "CASCADIA_HOSTING_WINDOW_CLASS":
                n = u32.GetWindowTextLengthW(hwnd)
                buf = ctypes.create_unicode_buffer(n + 1)
                u32.GetWindowTextW(hwnd, buf, n + 1)
                if token in buf.value:
                    found.append(hwnd)
            return True
        u32.EnumWindows(EnumProc(each), 0)
        for hwnd in found:
            u32.PostMessageW(hwnd, WM_CLOSE, 0, 0)
        return bool(found)
    except Exception:
        return False

TODO = []


class NotBuilt(Exception):
    pass


def todo(group):
    def mark(fn):
        TODO.append((group, fn.__name__, (fn.__doc__ or "").strip().split("\n")[0]))

        def stub(*a, **k):
            raise NotBuilt("NOT_BUILT " + fn.__name__)
        stub.__name__, stub.__doc__, stub.todo = fn.__name__, fn.__doc__, True
        return stub
    return mark


@todo("UNITRIUM")
def unitrium_proxy(port=1080):
    pass


@todo("UNITRIUM")
def clos_map():
    pass


@todo("TCP")
def tcp_stream(peer):
    pass


@todo("TCP")
def fake_tcp():
    pass


@todo("K2|K1")
def relay_hop(frame):
    pass


@todo("K2|K1")
def per_hop_kgt(stream):
    pass


@todo("K2|K1")
def mce_over_mesh(name):
    pass


@todo("K2|K1")
def axb_in_seed():
    pass


@todo("802")
def frame_802(load):
    pass


@todo("802")
def npcap_carrier():
    pass


@todo("802")
def ethertype_sweep():
    pass


@todo("802")
def tun_tap():
    pass


@todo("802")
def net_line():
    pass


@todo("AUTHORITY")
def method_c():
    pass


@todo("AUTHORITY")
def guard_alarms():
    pass


@todo("UNITRIUM")
def unitrium_adapter():
    pass


@todo("UNITRIUM")
def collision_watchdog():
    pass


@todo("UNITRIUM")
def httpd_listen_clos():
    pass


@todo("CONSOLE")
def net_config():
    pass


@todo("CONSOLE")
def net_users():
    pass


@todo("CONSOLE")
def rooms():
    pass


def list_todo():
    for group, name, doc in TODO:
        out("  %-10s %s" % (group, name))
    out("  %d not built" % len(TODO))

cs = sys.modules[__name__]
HERE = here()

MESH_VERSION = "0.0.5"
MESH_PORT = 9292
DEPTH = 1024
WINDOW = 16
TRIES, WAIT = 3, 1.0
M_HELLO, M_REPLY = 0x31, 0x32
M_COOKIE = 0x33
GOSSIP_MOST = 32
GOSSIP_HELLOS = 3
OFFERS_MOST = 8
DEVICES = {"con", "prn", "aux", "nul"} | {"com%d" % i for i in range(1, 10)} | {"lpt%d" % i for i in range(1, 10)}
PLAIN_ENDINGS = {".txt", ".png", ".jpg", ".jpeg", ".gif", ".pdf", ".zip", ".7z", ".mp3", ".mp4", ".wav", ".csv",
                 ".md", ".clos"}

PK = CT = 1568
MESH_NAME_OK = re.compile(r"^[A-Za-z0-9_-]{1,32}$")
LOCK = threading.Lock()
UNREACH = "Destination host unreachable."
MAXSAY = 900
CHUNK = 1024
BURST = 128
MAXFILE = 64 * 2 ** 20
ACCEPT_WAIT = 120
MISSLIST = 150
RECEIVED = "received"
LISTEN, AGAIN = 60, 2.0
RUNNABLE = {".bat", ".cmd", ".exe", ".com", ".scr", ".pif", ".ps1", ".psm1", ".vbs", ".vbe", ".js", ".jse",
            ".wsf", ".wsh", ".hta", ".msi", ".msp", ".lnk", ".reg", ".dll", ".cpl", ".jar", ".py", ".pyw",
            ".sh", ".url", ".inf", ".application", ".appref-ms"}
CONSOLE_HELP = ("Console: ping NAME, say NAME TEXT, chat NAME, send NAME PATH, accept ID, refuse ID, files, peers, "
                "peer NAME@HOST:PORT, exit")
USAGE = ("clossys4.3.5 --make NAME --entry A [--r NUM/DEN]\n"
         "clossys4.3.5 --node NAME [--port P] [--bind ADDR] [--peer NAME@HOST:PORT ...]\n"
         "clossys4.3.5 --meshtest")
FLAGS = {"--make": 1, "--entry": 1, "--r": 1, "--node": 1, "--port": 1, "--bind": 1, "--peer": 1, "--selftest": 0,
         "--meshtest": 0}


class Refused(Exception):
    pass

MCE_HELP = ("TAG_MISSING %s: the liboqs found was built without it. Build liboqs again with the cmake line of "
            "NOTES (in PowerShell: \"$PWD\\oqs\", not %%CD%%) into the folder oqs beside this program")


def unknown_word(args):
    i = 0
    while i < len(args):
        a = args[i]
        if a not in FLAGS:
            return a
        if FLAGS[a]:
            if i + 1 >= len(args) or args[i + 1] in FLAGS:
                return a + " (needs a value)"
            i += 2
        else:
            i += 1
    return None

_LOADED = {}


def tables():
    if not _LOADED:
        keys, field, _, gate = cs.load(need_hosts=False)
        _LOADED.update(keys=keys, field=field, gate=gate)
    return _LOADED["keys"], _LOADED["field"], _LOADED["gate"]

_X = cs.Held(1024)


def chain_of(entry, name, digits=cs.DIGITS):
    keys, field, gate = tables()
    idn = cs.id_of(gate, name)
    tag = (entry, idn, digits, cs.PLANE, cs.HEIGHT, cs.SAFE)
    if tag not in _X:
        walk = cs.Walk(keys, field, entry, idn)
        if digits == cs.DIGITS:
            walk.solve()
            _X[tag] = (walk.x, walk.b)
        else:
            with cs.MP_LOCK:
                x, b = cs.chain(walk.trains(), idn, digits)[:2]
            _X[tag] = (x, b)
    return _X[tag]


def window_at(transcript, who):
    h = hashlib.sha256(b"mesh window" + who.encode() + transcript).digest()
    return cs.DIGITS + int.from_bytes(h[:4], "big") % (DEPTH - cs.DIGITS - WINDOW)


def window(entry, name, at):
    return chain_of(entry, name, DEPTH)[0][at:at + WINDOW]


def safe_name(name):
    base = str(name).replace("\\", "/").split("/")[-1]
    base = re.sub(r"[^A-Za-z0-9._ ()-]", "_", base).strip(" .")
    if base.split(".")[0].strip().lower() in DEVICES:
        base = "_" + base
    return base[:120] or "file"


def held_name(name):
    return os.path.splitext(name)[1].lower() not in PLAIN_ENDINGS


def status_ok(st, n):
    if not isinstance(st, dict):
        return None
    if st.get("done") is True:
        return {"done": True, "ok": st.get("ok") is True}
    top, have, miss = st.get("top"), st.get("have"), st.get("miss")
    whole = lambda v: isinstance(v, int) and not isinstance(v, bool)
    if not (whole(top) and -1 <= top < n and whole(have) and 0 <= have <= n and isinstance(miss, list)
            and len(miss) <= MISSLIST and all(whole(i) and 0 <= i < n for i in miss)):
        return None
    return {"done": False, "top": top, "have": have, "miss": miss}


def host_path(folder, name):
    return os.path.join(folder, "hosts", name)


def write_host(folder, name, serie, link, pk):
    os.makedirs(os.path.join(folder, "hosts"), exist_ok=True)
    with open(host_path(folder, name) + ".pk", "wb") as fh:
        fh.write(pk)
    with open(host_path(folder, name), "w", encoding="ascii", newline="\r\n") as fh:
        fh.write("serie : %s\nlink  : %s\nmce   : %s\n" % (serie, link, hashlib.sha256(pk).hexdigest()))

_DEEP = {}


def deep_stack(fn, *args):
    with LOCK_STACK:
        if "q" not in _DEEP:
            q = queue.Queue()

            def worker():
                while True:
                    f, a, box, ev = q.get()
                    try:
                        box["v"] = f(*a)
                    except BaseException as e:
                        box["e"] = e
                    ev.set()
            old = threading.stack_size(64 * 2 ** 20)
            try:
                threading.Thread(target=worker, daemon=True, name="deep").start()
            finally:
                threading.stack_size(old)
            _DEEP["q"] = q
    if threading.current_thread().name == "deep":
        return fn(*args)
    COUNT["deep"] += 1
    box, ev = {}, threading.Event()
    _DEEP["q"].put((fn, args, box, ev))
    ev.wait()
    if "e" in box:
        raise box["e"]
    return box["v"]

LOCK_STACK = threading.Lock()


def mce_new():
    def gen():
        with oqs.KeyEncapsulation(MCE) as k:
            return k.generate_keypair(), k.export_secret_key()
    return deep_stack(gen)


def mce_encap(pk):
    def enc():
        with oqs.KeyEncapsulation(MCE) as k:
            return k.encap_secret(pk)
    return deep_stack(enc)


def mce_sizes():
    with oqs.KeyEncapsulation(MCE) as k:
        return k.details["length_public_key"], k.details["length_ciphertext"]


def read_host(folder, name):
    path = host_path(folder, name)
    if not MESH_NAME_OK.match(name) or not os.path.isfile(path):
        return None
    got = {}
    with open(path, "r", encoding="ascii", errors="ignore") as fh:
        for line in fh:
            head, _, rest = line.partition(":")
            if head.strip() in ("serie", "link", "mce"):
                got[head.strip()] = rest.strip()
    try:
        a, x, b, _ = cs.parse_link(got["link"])
        with open(path + ".pk", "rb") as fh:
            pk = fh.read()
    except Exception:
        return None
    if not hmac.compare_digest(hashlib.sha256(pk).hexdigest(), got.get("mce", "").lower()):
        return None
    return {"serie": got.get("serie", ""), "a": a, "x": x, "b": b, "pk": pk}


def check_link(name, host):
    try:
        x, b = chain_of(host["a"], name)
    except cs.Sea:
        return False
    return (x, b) == (host["x"], host["b"])


def make(folder, name, entry, r=None):
    if not MESH_NAME_OK.match(name):
        raise Refused("WAVEVEC_NULL name")
    if oqs_missing(MCE, HQC):
        raise Refused(MCE_HELP % oqs_missing(MCE, HQC))
    keys, _, _ = tables()
    if r is None:
        r = (secrets.randbelow(10 ** 39), 1 + secrets.randbelow(10 ** 38))
    x, b = chain_of(str(int(entry)), name)
    pk, sk = mce_new()
    with open(os.path.join(folder, name + ".mce"), "wb") as fh:
        fh.write(sk)
    serie = cs.aureus_serie(name, r[0], r[1], keys.kgt)
    write_host(folder, name, serie, "-%s/%s/%s" % (int(entry), x, b), pk)
    return r


class Peer:
    def __init__(self, name, host):
        self.name, self.host = name, host
        self.reach = None
        self.session = None
        self.proven = False
        self.pending = None
        self.waits = cs.Held(256, 10)
        self.door = cs.mac1_key(host["pk"])
        self.gossiped = False


class Node(threading.Thread):
    def __init__(self, name, folder=HERE, port=MESH_PORT, bind="127.0.0.1", deep=None, quiet=True):
        super().__init__(daemon=True)
        self.name, self.folder, self.quiet = name, folder, quiet
        self.keys, self.field, self.gate = tables()
        if oqs_missing(MCE, HQC):
            raise Refused(MCE_HELP % oqs_missing(MCE, HQC))
        own = self.keys.carried("key.clos")
        if own.get("N", b"").decode("ascii", "replace").lower() == name.lower() and "M" in own:
            self.sk = oqs.KeyEncapsulation(MCE, secret_key=own["M"])
        else:
            try:
                with open(os.path.join(folder, name + ".mce"), "rb") as fh:
                    self.sk = oqs.KeyEncapsulation(MCE, secret_key=fh.read())
            except (OSError, Exception):
                raise Refused("TAG_MISSING " + name + ".mce")
        me = read_host(folder, name)
        if me is None:
            raise Refused("TAG_MISSING hosts\\" + name)
        ct, ss = mce_encap(me["pk"])
        if not hmac.compare_digest(deep_stack(self.sk.decap_secret, ct), ss):
            raise Refused("TAG_MISSING hosts\\" + name)
        self.mce_ct = len(ct)
        self.me = me
        self.deep = deep or (lambda entry, nm, at: window(entry, nm, at))
        self.peers, self.by_sid = {}, {}
        self.halves = cs.Held(64, 30)
        self.door = cs.mac1_key(me["pk"])
        self.cookie_key = secrets.token_bytes(32)
        self.bad = 0
        self.v6 = ":" in bind
        try:
            self.sock = socket.socket(socket.AF_INET6 if self.v6 else socket.AF_INET, socket.SOCK_DGRAM)
        except OSError:
            if bind != "::":
                raise
            bind, self.v6 = "0.0.0.0", False
            self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        if self.v6:
            try:
                self.sock.setsockopt(socket.IPPROTO_IPV6, socket.IPV6_V6ONLY, 0 if bind == "::" else 1)
            except (OSError, AttributeError):
                pass
        try:
            self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4 << 20)
        except OSError:
            pass
        self.sock.bind((bind, port))
        self.sock.settimeout(0.2)
        self.port = self.sock.getsockname()[1]
        self.heard = 0
        self.opened = collections.deque(maxlen=4096)
        self.log = collections.deque(maxlen=4096)
        self.alive = True
        self.prompt = "Console:"
        self.seen, self.seen_order = set(), []
        self.msg_waits = cs.Held(256, 10)
        self.incoming, self.outgoing = {}, {}
        self.lossy = 0.0
        self.guard = cs.Guard(folder)

    def tell(self, text):
        self.log.append(text)
        if not self.quiet:
            print("\r" + text + "\n" + self.prompt, end="", flush=True)

    def warm(self):
        def work():
            chain_of(self.me["a"], self.name, DEPTH)
            try:
                names = sorted(os.listdir(os.path.join(self.folder, "hosts")))
            except OSError:
                names = []
            for nm in names:
                host = read_host(self.folder, nm) if nm != self.name else None
                if host and self.alive:
                    try:
                        if check_link(nm, host):
                            chain_of(host["a"], nm, DEPTH)
                    except cs.Sea:
                        pass
            self.warmed.set()
        self.warmed = threading.Event()
        threading.Thread(target=work, daemon=True).start()
        return self.warmed

    def say(self, text):
        self.log.append(text)
        if not self.quiet:
            print(text)

    def canon(self, name):
        if name.lower() == self.name.lower():
            return self.name
        try:
            for nm in os.listdir(os.path.join(self.folder, "hosts")):
                if nm.lower() == name.lower():
                    return nm
        except OSError:
            pass
        return name

    def peer(self, name):
        name = self.canon(name)
        if name == self.name or not MESH_NAME_OK.match(name):
            return None
        if name not in self.peers:
            host = read_host(self.folder, name)
            if host is None:
                return None
            if not check_link(name, host):
                self.say("[PFD_DIVERGE] \"hosts\\%s\": the link is not this name's chain" % name)
                return None
            self.peers[name] = Peer(name, host)
        return self.peers[name]

    def send(self, data, reach):
        if self.v6 and ":" not in reach[0]:
            reach = ("::ffff:" + reach[0], reach[1])
        elif not self.v6 and ":" in reach[0]:
            if not reach[0].startswith("::ffff:"):
                return
            reach = (reach[0][7:], reach[1])
        if self.lossy and data[:1] == bytes([cs.T_DATA]) and secrets.randbelow(10000) < self.lossy * 10000:
            return
        try:
            self.sock.sendto(data, reach)
        except OSError:
            pass

    def hello(self, p):
        if p.reach is None:
            raise Refused("JUNGLE_LOST \"%s\": no reach known (it has not reached %s yet, and no proven peer has"
                          " told where it is: start it with NetPeer %s@<this address>)" % (p.name, self.name, self.name))
        if p.pending is None:
            eph = mlkem.MLKEM1024PrivateKey.generate()
            hqc = oqs.KeyEncapsulation(HQC)
            hpk = hqc.generate_keypair()
            ct1, ss1 = mce_encap(p.host["pk"])
            sid, nc = secrets.token_bytes(4), secrets.token_bytes(16)
            p.pending = {"eph": eph, "hqc": hqc, "hpk": hpk, "ct1": ct1, "ss1": ss1, "sid": sid, "nc": nc,
                         "cookie": bytes(16), "done": threading.Event(), "since": time.time(), "sent": 0}
            p.pending["msg"] = self.hello_msg(p)
        p.pending["sent"] += 1
        self.send(p.pending["msg"], p.reach)

    def hello_msg(self, p):
        pend = p.pending
        return cs.with_mac1(p.door, bytes([M_HELLO]) + pend["sid"] + pend["nc"] + pend["cookie"]
                            + bytes([len(self.name)]) + self.name.encode() + pend["eph"].public_key().public_bytes_raw()
                            + pend["hpk"] + pend["ct1"])

    def _cookie(self, src, nc, minute):
        return hmac.new(self.cookie_key, repr(tuple(src[:2])).encode() + nc + minute.to_bytes(8, "big"),
                        hashlib.sha256).digest()[:16]

    def on_cookie(self, data, src):
        sid, nc = data[1:5], data[5:21]
        p = next((q for q in self.peers.values() if q.pending and q.pending["sid"] == sid and q.pending["nc"] == nc
                  and q.reach and tuple(src) == tuple(q.reach)), None)
        if p is None or p.pending["cookie"] == data[21:37]:
            return
        p.pending["cookie"] = data[21:37]
        p.pending["msg"] = self.hello_msg(p)
        self.send(p.pending["msg"], p.reach)

    def pair(self, first, second):
        return cs.id_of(self.gate, first) + cs.id_of(self.gate, second)

    def on_hello(self, data, src):
        sid, nc, cookie, n = data[1:5], data[5:21], data[21:37], data[37]
        name = data[38:38 + n].decode("ascii", "ignore")
        rest = data[38 + n:-cs.MAC1]
        if len(rest) != PK + HQC_PK + self.mce_ct:
            return
        minute = int(time.time()) // 60
        if not any(hmac.compare_digest(cookie, self._cookie(src, nc, m)) for m in (minute, minute - 1)):
            self.send(bytes([M_COOKIE]) + sid + nc + self._cookie(src, nc, minute), src)
            return
        if sid in self.by_sid:
            return
        p = self.peer(name)
        if p is None:
            return
        if not self.guard.handshake(p.name):
            return
        old = getattr(p, "replied", None)
        if old and old[0] == data:
            self.send(old[1], src)
            return
        pk_e, hpk, ct1 = rest[:PK], rest[PK:PK + HQC_PK], rest[PK + HQC_PK:]
        ss1 = deep_stack(self.sk.decap_secret, ct1)
        ct2, ss2 = mce_encap(p.host["pk"])
        ss3, ct3 = mlkem.MLKEM1024PublicKey.from_public_bytes(pk_e).encapsulate()
        with oqs.KeyEncapsulation(HQC) as k:
            ct4, ss4 = k.encap_secret(hpk)
        nh = secrets.token_bytes(16)
        head = bytes([M_REPLY]) + sid + nh + ct2 + ct3 + ct4
        transcript = data + head
        s = cs.Session(self.keys, self.gate, nc, nh, sid, 1, cs.kem_mix([ss1, ss2, ss3, ss4], transcript),
                       self.pair(p.name, self.name), cs.kem_mix([ss3], b"k1" + transcript))
        at = window_at(transcript, self.name)
        fin = s.pack(b"F" + self.deep(self.me["a"], self.name, at).encode())
        msg = cs.with_mac1(p.door, head + fin)
        p.replied = (data, msg)
        self.halves[sid] = (p, s, transcript)
        self.send(msg, src)

    def on_reply(self, data, src):
        sid = data[1:5]
        p = next((q for q in self.peers.values() if q.pending and q.pending["sid"] == sid), None)
        top = 21 + self.mce_ct + CT + HQC_CT
        if p is None or len(data) < top + 30 or (p.reach and tuple(src) != tuple(p.reach)):
            return
        data = data[:-cs.MAC1]
        pend = p.pending
        nh = data[5:21]
        ct2, ct3, ct4 = data[21:21 + self.mce_ct], data[21 + self.mce_ct:21 + self.mce_ct + CT], data[top - HQC_CT:top]
        head, fin = data[:top], data[top:]
        transcript = pend["msg"] + head
        ss2, ss3, ss4 = deep_stack(self.sk.decap_secret, ct2), pend["eph"].decapsulate(ct3), pend["hqc"].decap_secret(ct4)
        s = cs.Session(self.keys, self.gate, pend["nc"], nh, sid, 0,
                       cs.kem_mix([pend["ss1"], ss2, ss3, ss4], transcript), self.pair(self.name, p.name),
                       cs.kem_mix([ss3], b"k1" + transcript))
        pt = s.open(fin)
        if pt is None:
            self.bad += 1
            return
        if pt[1:].decode("ascii", "ignore") != self.deep(p.host["a"], p.name, window_at(transcript, p.name)):
            self.say("[PFD_DIVERGE] \"%s\": the window of its X is wrong" % p.name)
            self.guard.strike(p.name, "a wrong window in a sealed answer")
            pend["refused"] = "PFD_DIVERGE"
            p.pending = None if pend.get("late") else pend
            pend["done"].set()
            return
        at = window_at(transcript, self.name)
        self.send(s.pack(b"F" + self.deep(self.me["a"], self.name, at).encode()), src)
        p.session, p.proven, p.reach = s, True, src
        self.by_sid = {k: v for k, v in self.by_sid.items() if v is not p}
        self.by_sid[sid] = p
        p.pending = None
        try:
            pend["hqc"].free()
        except Exception:
            pass
        pend["done"].set()
        self.say("proven: %s%s" % (p.name, " (late answer)" if pend.get("late") else ""))

    def on_data(self, data, src):
        sid = data[1:5]
        half = self.halves.get(sid)
        pt = half[1].open(data) if half else None
        if pt is not None and pt[:1] == b"F":
            p, s, transcript = half
            self.halves.pop(sid)
            if pt[1:].decode("ascii", "ignore") != self.deep(p.host["a"], p.name, window_at(transcript, p.name)):
                self.say("[PFD_DIVERGE] \"%s\": the window of its X is wrong" % p.name)
                self.guard.strike(p.name, "a wrong window in a sealed FIN")
                return
            self.by_sid = {k: v for k, v in self.by_sid.items() if v is not p}
            self.by_sid[sid] = p
            p.session, p.proven, p.reach = s, True, src
            self.say("proven: %s" % p.name)
            self.gossip(p)
            return
        p = self.by_sid.get(sid)
        pt = p.session.open(data) if p and p.session and p.session.sid == sid else None
        if pt is None:
            return
        if self.guard.marked(p.name):
            return
        op, body = pt[:1], pt[1:]
        self.opened.append((op, src))
        if op == b"R":
            self.on_gossip(p, body)
        elif op == b"P":
            self.send(p.session.pack(b"O" + body), p.reach)
        elif op == b"O":
            w = p.waits.pop(body, None)
            if w:
                w[1].append(time.time() - w[2])
                w[0].set()
        elif op == b"M":
            mid = body[:8]
            self.send(p.session.pack(b"A" + mid), p.reach)
            if mid not in self.seen:
                self.seen.add(mid)
                self.seen_order.append(mid)
                if len(self.seen_order) > 1024:
                    self.seen.discard(self.seen_order.pop(0))
                self.tell("<%s> %s" % (p.name, cs.clean(body[8:].decode("utf-8", "replace"))))
        elif op == b"A":
            ev = self.msg_waits.pop(body[:8], None)
            if ev:
                ev.set()
        elif op == b"S":
            self.on_offer(p, body)
        elif op in (b"Y", b"X"):
            t = self.outgoing.get(body[:8])
            if t and t["peer"] is p and t["answer"] is None:
                t["answer"] = op
                t["answered"].set()
        elif op == b"C":
            self.on_chunk(p, body)
        elif op == b"Q":
            r = self.incoming.get(body[:8])
            if r and r["peer"] is p:
                self.send(p.session.pack(b"T" + body[:8] + json.dumps(self.status(r)).encode("ascii")), p.reach)
        elif op == b"T":
            self.on_status(p, body)

    def on_status(self, p, body):
        t = self.outgoing.get(body[:8])
        if t and t["peer"] is p:
            try:
                st = status_ok(json.loads(body[8:].decode("ascii")), t["n"])
            except (ValueError, UnicodeDecodeError):
                st = None
            t["status"] = st if st is not None else {"bad": True}
            t["got"].set()

    def on_gossip(self, p, body):
        try:
            rows = json.loads(body.decode("ascii"))
        except (ValueError, UnicodeDecodeError):
            return
        if not isinstance(rows, list):
            return
        for row_ in rows[:GOSSIP_MOST]:
            if not (isinstance(row_, list) and len(row_) == 3 and isinstance(row_[0], str) and isinstance(row_[1], str)
                    and isinstance(row_[2], int) and 1 <= row_[2] <= 65535):
                continue
            try:
                addr = str(ipaddress.ip_address(row_[1]))
            except ValueError:
                continue
            q = self.peer(row_[0])
            if q is not None and not q.proven:
                q.reach, q.gossiped = (addr, row_[2]), True
                self.say("reach of %s from %s" % (q.name, p.name))

    def say_to(self, name, text):
        data = text.encode("utf-8")
        if len(data) > MAXSAY:
            raise Refused("[WAVEVEC_NULL] the line is %d bytes, at most %d" % (len(data), MAXSAY))
        p = self.connect(name)
        mid, ev = secrets.token_bytes(8), threading.Event()
        with LOCK:
            self.msg_waits[mid] = ev
        for _ in range(TRIES):
            with LOCK:
                self.send(p.session.pack(b"M" + mid + data), p.reach)
            if ev.wait(WAIT):
                return True
        with LOCK:
            self.msg_waits.pop(mid, None)
        return False

    def on_offer(self, p, body):
        fid = body[:8]
        r = self.incoming.get(fid)
        if r is not None:
            if r["peer"] is p and r["state"] != "offered":
                self.send(p.session.pack((b"X" if r["state"] == "refused" else b"Y") + fid), p.reach)
            return
        try:
            o = json.loads(body[8:].decode("ascii"))
            size, sha, name, n = int(o["size"]), str(o["sha"]), safe_name(o["name"]), int(o["n"])
        except Exception:
            return
        if not 0 < n <= max(1, size) or len(self.incoming) > 4096:
            return
        now = time.time()
        for f_ in [f_ for f_, r_ in self.incoming.items()
                   if r_["state"] in ("done", "failed", "refused") and now - r_.get("since", now) > ACCEPT_WAIT]:
            del self.incoming[f_]
        if sum(1 for r_ in self.incoming.values() if r_["peer"] is p and r_["state"] in ("offered", "accepted")) \
                >= OFFERS_MOST:
            self.send(p.session.pack(b"X" + fid), p.reach)
            return
        cuts = p.session.deal(size) if 0 < size <= MAXFILE else []
        r = {"peer": p, "name": name, "size": size, "sha": sha, "n": n, "cuts": cuts,
             "chunks": {}, "top": -1, "state": "offered", "path": None, "since": now}
        self.incoming[fid] = r
        if 0 < size <= MAXFILE and n != len(cuts):
            r["state"] = "refused"
            self.send(p.session.pack(b"X" + fid), p.reach)
            return
        if not 0 < size <= MAXFILE:
            r["state"] = "refused"
            self.send(p.session.pack(b"X" + fid), p.reach)
            self.tell("[WAVEVEC_NULL] %s offered %s (%d bytes): refused, at most %d" % (p.name, name, size, MAXFILE))
            return
        self.tell("%s offers %s (%d bytes). Console:accept %s  or  refuse %s"
                  % (p.name, name, size, fid.hex()[:6], fid.hex()[:6]))

    def answer(self, short, yes):
        with LOCK:
            hits = [(f, r) for f, r in self.incoming.items()
                    if r["state"] == "offered" and f.hex().startswith(short.lower())]
            if len(hits) != 1:
                raise Refused("[JUNGLE_LOST] \"%s\": %s" % (short, "no such offer" if not hits else "more than one: type more signs"))
            fid, r = hits[0]
            r["state"] = "accepted" if yes else "refused"
            self.send(r["peer"].session.pack((b"Y" if yes else b"X") + fid), r["peer"].reach)
            return r

    def on_chunk(self, p, body):
        fid, idx, data = body[:8], int.from_bytes(body[8:12], "big"), body[12:]
        r = self.incoming.get(fid)
        if not r or r["peer"] is not p or r["state"] != "accepted" or idx >= r["n"]:
            return
        if len(data) != r["cuts"][idx]:
            r["state"], r["chunks"] = "failed", {}
            self.tell("[PFD_DIVERGE] %s from %s: a piece of the wrong length, nothing written" % (r["name"], p.name))
            return
        r["chunks"][idx] = data
        r["top"] = max(r["top"], idx)
        if len(r["chunks"]) == r["n"]:
            self.finish(r)

    def finish(self, r):
        data = b"".join(r["chunks"][i] for i in range(r["n"]))
        r["chunks"] = {}
        if len(data) != r["size"] or hashlib.sha256(data).hexdigest() != r["sha"]:
            r["state"] = "failed"
            self.tell("[PFD_DIVERGE] %s from %s: the sha256 differs, nothing written" % (r["name"], r["peer"].name))
            return
        folder = os.path.join(self.folder, RECEIVED)
        os.makedirs(folder, exist_ok=True)
        held = held_name(r["name"])
        name = r["name"] + ".held" if held else r["name"]
        stem, ext = os.path.splitext(name)
        path, k = os.path.join(folder, name), 1
        while os.path.exists(path):
            k += 1
            path = os.path.join(folder, "%s (%d)%s" % (stem, k, ext))
        with open(path, "wb") as fh:
            fh.write(data)
        if os.name == "nt":
            try:
                with open(path + ":Zone.Identifier", "w", encoding="ascii") as fh:
                    fh.write("[ZoneTransfer]\r\nZoneId=3\r\n")
            except OSError:
                pass
        r["state"], r["path"], r["held"] = "done", path, held
        self.tell("received: %s from %s (%d bytes, sha256 ok)" % (os.path.join(RECEIVED, os.path.basename(path)),
                                                               r["peer"].name, r["size"]))
        if held:
            self.tell("[EVIL_BAT] \"%s\" is not a plain file: held as %s. Rename it yourself if you trust %s."
                      % (r["name"], os.path.basename(path), r["peer"].name))

    def status(self, r):
        if r["state"] in ("done", "failed"):
            return {"done": True, "ok": r["state"] == "done"}
        miss = [i for i in range(r["top"] + 1) if i not in r["chunks"]][:MISSLIST]
        return {"done": False, "have": len(r["chunks"]), "top": r["top"], "miss": miss}

    def offer_file(self, name, path):
        try:
            with open(path, "rb") as fh:
                data = fh.read(MAXFILE + 1)
        except OSError:
            raise Refused("[TAG_MISSING] \"%s\"" % path)
        if not 0 < len(data) <= MAXFILE:
            raise Refused("[WAVEVEC_NULL] \"%s\": %s" % (path, "empty" if not data else "above %d bytes" % MAXFILE))
        p = self.connect(name)
        if sum(1 for t_ in self.outgoing.values() if t_["peer"] is p and not t_["done"].is_set()) >= OFFERS_MOST:
            raise Refused("[WAVEVEC_NULL] %d offers to %s wait already" % (OFFERS_MOST, name))
        fid = secrets.token_bytes(8)
        cuts = p.session.deal(len(data))
        at = [0]
        for c in cuts:
            at.append(at[-1] + c)
        t = {"peer": p, "name": safe_name(os.path.basename(path)), "data": data, "n": len(cuts), "at": at,
             "answer": None, "answered": threading.Event(), "status": None, "got": threading.Event(),
             "result": None, "done": threading.Event()}
        with LOCK:
            self.outgoing[fid] = t
        threading.Thread(target=self.send_file, args=(fid, t), daemon=True).start()
        return fid, t

    def sealed(self, p, payload):
        with LOCK:
            self.send(p.session.pack(payload), p.reach)

    def send_file(self, fid, t):
        p, data, n = t["peer"], t["data"], t["n"]
        offer = b"S" + fid + json.dumps({"name": t["name"], "size": len(data), "n": n,
                                         "sha": hashlib.sha256(data).hexdigest()}).encode("ascii")
        end = time.time() + ACCEPT_WAIT
        while t["answer"] is None and time.time() < end and self.alive:
            self.sealed(p, offer)
            t["answered"].wait(2.0)
        if t["answer"] != b"Y":
            t["result"] = "refused" if t["answer"] == b"X" else "no answer"
        else:
            self.tell("%s accepted %s: sending %d chunks" % (p.name, t["name"], n))
            start, nxt, resend, misses, shown = time.time(), 0, [], 0, 0
            while self.alive:
                batch, resend = resend[:BURST], resend[BURST:]
                new = list(range(nxt, min(n, nxt + BURST - len(batch))))
                nxt += len(new)
                for i in batch + new:
                    self.sealed(p, b"C" + fid + i.to_bytes(4, "big") + data[t["at"][i]:t["at"][i + 1]])
                t["got"].clear()
                self.sealed(p, b"Q" + fid)
                if not t["got"].wait(WAIT):
                    misses += 1
                    if misses > 10:
                        t["result"] = "lost (no answer from %s)" % p.name
                        break
                    continue
                misses, st = 0, t["status"]
                if st.get("bad"):
                    t["result"] = "%s sent a status that makes no sense" % p.name
                    break
                if st.get("done"):
                    t["result"] = "ok" if st.get("ok") else "the sha256 differs at %s" % p.name
                    break
                tail = list(range(st["top"] + 1, nxt))[:BURST]
                resend = st["miss"] + [i for i in tail if i not in st["miss"]]
                pct = st["have"] * 100 // n
                if pct >= shown + 25 and pct < 100:
                    shown = pct - pct % 25
                    self.tell("  %s: %d%%" % (t["name"], shown))
            secs = max(time.time() - start, 1e-6)
            if t["result"] == "ok":
                t["rate"] = len(data) * 8 / secs / 1e6
        if t["result"] == "ok":
            self.tell("sent: %s to %s (%d bytes, %.1f s, %.2f Mbps, sha256 ok)"
                      % (t["name"], p.name, len(data), secs, t["rate"]))
        else:
            self.tell("[GATE_SEALED] %s not sent to %s: %s" % (t["name"], p.name, t["result"]))
        t["data"] = None
        t["done"].set()

    def gossip(self, p):
        others = [q for q in self.peers.values() if q is not p and q.proven and q.reach][:GOSSIP_MOST]
        rows = [[q.name, q.reach[0], q.reach[1]] for q in others]
        if os.environ.get("MESH_DEBUG"):
            print("  gossip to %s: %s" % (p.name, rows))
        if rows:
            self.send(p.session.pack(b"R" + json.dumps(rows).encode("ascii")), p.reach)
        for q in others:
            self.send(q.session.pack(b"R" + json.dumps([[p.name, p.reach[0], p.reach[1]]]).encode("ascii")), q.reach)

    def again(self):
        for p in list(self.peers.values()):
            pend = p.pending
            if pend and pend.get("late") and not p.proven and p.reach:
                if p.gossiped and pend.get("sent", 0) >= GOSSIP_HELLOS + TRIES:
                    p.pending = None
                elif time.time() - pend["since"] < LISTEN:
                    self.send(pend["msg"], p.reach)
                else:
                    p.pending = None

    def run(self):
        last = time.time()
        while self.alive:
            if time.time() - last >= AGAIN:
                last = time.time()
                with LOCK:
                    self.again()
            try:
                data, src = self.sock.recvfrom(65535)
            except socket.timeout:
                continue
            except OSError:
                if not self.alive:
                    break
                continue
            src = (src[0][7:] if src[0].startswith("::ffff:") else src[0], src[1])
            self.heard += 1
            if os.environ.get("MESH_DEBUG"):
                print("  <%s %d bytes from %s:%d" % (hex(data[0]) if data else "-", len(data), src[0], src[1]))
            if not data:
                continue
            with LOCK:
                try:
                    if not self.fits(data):
                        self.bad += 1
                    elif data[0] == M_HELLO and cs.mac1_ok(self.door, data):
                        self.on_hello(data, src)
                    elif data[0] == M_REPLY and cs.mac1_ok(self.door, data):
                        self.on_reply(data, src)
                    elif data[0] == M_COOKIE:
                        self.on_cookie(data, src)
                    elif data[0] == cs.T_DATA:
                        self.on_data(data, src)
                    else:
                        self.bad += 1
                except Exception:
                    self.bad += 1

    def fits(self, data):
        if not data:
            return False
        t, n = data[0], len(data)
        if t == M_HELLO:
            return n > 38 and n == 38 + data[37] + PK + HQC_PK + self.mce_ct + cs.MAC1 and 0 < data[37] <= 32
        if t == M_REPLY:
            return n == 21 + self.mce_ct + CT + HQC_CT + cs.DATA_LEAST + 1 + WINDOW + cs.MAC1
        if t == M_COOKIE:
            return n == 37
        return t == cs.T_DATA and cs.fits(data)

    def connect(self, name, reach=None):
        name = self.canon(name)
        if name == self.name:
            raise Refused("JUNGLE_LOST \"%s\": that is this node" % name)
        with LOCK:
            p = self.peer(name)
            if p is None:
                raise Refused("JUNGLE_LOST \"hosts\\%s\"" % name)
            if reach:
                if p.pending and p.reach != reach:
                    p.pending = None
                p.reach = reach
            if p.proven:
                return p
            self.hello(p)
            p.pending["late"] = False
            p.pending["since"] = time.time()
            done = p.pending["done"]
        for _ in range(TRIES):
            if done.wait(WAIT):
                break
            with LOCK:
                if p.pending:
                    self.hello(p)
        with LOCK:
            pend = p.pending
            if pend is not None and pend.get("refused"):
                p.pending = None
            elif pend is not None:
                pend["late"] = True
        if not p.proven:
            why = (pend or {}).get("refused")
            if why:
                raise Refused("[%s] \"%s\"" % (why, name))
            raise Refused(UNREACH + "\n  (still listening for %s: a late answer opens the way)" % name)
        return p

    def ping(self, name, n=4):
        name = self.canon(name)
        if name == self.name:
            times = []
            for _ in range(n):
                t = time.perf_counter()
                with LOCK:
                    self.me["a"]
                times.append(time.perf_counter() - t)
            return times
        p = self.connect(name)
        times = []
        for _ in range(n):
            rid, ev, got = secrets.token_bytes(8), threading.Event(), []
            with LOCK:
                p.waits[rid] = (ev, got, time.time())
                self.send(p.session.pack(b"P" + rid), p.reach)
            if ev.wait(WAIT) and got:
                times.append(got[0])
        return times

    def close(self):
        self.alive = False
        self.sock.close()


def ping_lines(name, times, n=4):
    out = ["Pinging %s.clos with 32 bytes of data:" % name]
    out += ["Reply from %s.clos: bytes=32 time%s" % (name, "<1ms" if t < 0.0005 else "=%dms" % round(t * 1000))
            for t in times]
    out += ["Request timed out."] * (n - len(times))
    out.append("    Packets: Sent = %d, Received = %d, Lost = %d (%d%% loss)," % (n, len(times), n - len(times),
                                                                            100 * (n - len(times)) // n))
    return out


def mesh_start(name, port, bind, peers, quiet=False, prompt="Console:"):
    if bind == "0.0.0.0" and socket.has_ipv6:
        bind = "::"
    """Start the node NAME (its NAME.mce, hosts\\NAME and hosts\\NAME.pk beside the program), work out its chains, and send
    a hello to every --peer NAME@HOST:PORT. Returns the running node."""
    node = Node(name, folder=HERE, port=port, bind=bind, quiet=quiet)
    node.prompt = prompt
    node.start()
    where = node.sock.getsockname()[0]
    print("Net %s  %s  on %s:%d  (the reach is not written anywhere)"
          % (MESH_VERSION, name, "[%s]" % where if ":" in where else where, node.port))
    t = time.time()
    node.warm().wait()
    print("chains ready (%.1f s): %d host files" % (time.time() - t, len([n for n in os.listdir(os.path.join(HERE, "hosts"))
                                                                     if MESH_NAME_OK.match(n)])))
    for arg in peers:
        mesh_peer(node, arg)
    return node


def peer_reach(arg):
    m = re.match(r"^([A-Za-z0-9_-]{1,32})@(?:\[([0-9A-Fa-f:.]+)\]|([^:\[\]]+)):(\d+)$", arg)
    if not m:
        return None
    host = m.group(2) or m.group(3)
    try:
        addr = socket.getaddrinfo(host, int(m.group(4)), 0, socket.SOCK_DGRAM)[0][4][0]
    except (OSError, ValueError):
        return None
    return m.group(1), (addr[7:] if addr.startswith("::ffff:") else addr, int(m.group(4)))


def mesh_peer(node, arg):
    got = peer_reach(arg)
    if got is None:
        print("[WAVEVEC_NULL] NetPeer %s  (NAME@HOST:PORT, NAME@[IPv6]:PORT)" % arg)
        return
    try:
        node.connect(got[0], got[1])
    except (Refused, OSError) as e:
        print(str(e))


def mesh_command(node, line, chat=None):
    line = line.strip()
    if chat:
        if line.lower() in ("/exit", "/quit"):
            return None, True
        if line:
            try:
                if not node.say_to(chat, line):
                    print("Request timed out. (%s did not confirm the line)" % chat)
            except Refused as e:
                print(str(e))
        return chat, True
    f = line.split()
    if not f:
        return None, True
    cmd = f[0].lower()
    if cmd == "exit":
        return None, False
    elif cmd == "say" and len(f) >= 3:
        try:
            if not node.say_to(f[1], line.split(None, 2)[2]):
                print("Request timed out. (%s did not confirm the line)" % f[1])
        except Refused as e:
            print(str(e))
    elif cmd == "chat" and len(f) == 2:
        try:
            node.connect(f[1])
            print("chat with %s: every line goes to %s, /exit to leave" % (f[1], f[1]))
            return f[1], True
        except Refused as e:
            print(str(e))
    elif cmd == "send" and len(f) >= 3:
        path = line.split(None, 2)[2].strip().strip('"')
        try:
            fid, _ = node.offer_file(f[1], path)
            print("offered %s to %s (ID %s): waiting for accept" % (os.path.basename(path), f[1], fid.hex()[:6]))
        except Refused as e:
            print(str(e))
    elif cmd in ("accept", "refuse") and len(f) == 2:
        try:
            r = node.answer(f[1], cmd == "accept")
            print("%s %s from %s" % ("accepted" if cmd == "accept" else "refused", r["name"], r["peer"].name))
        except Refused as e:
            print(str(e))
    elif cmd == "files":
        for fid, r in node.incoming.items():
            print("  in   %s  %-24s from %-12s %d bytes  %s" % (fid.hex()[:6], r["name"], r["peer"].name, r["size"],
                                                               r["state"]))
        for fid, t in node.outgoing.items():
            print("  out  %s  %-24s to   %-12s %s" % (fid.hex()[:6], t["name"], t["peer"].name,
                                                     t["result"] or ("sending" if t["answer"] == b"Y" else "offered")))
        if not node.incoming and not node.outgoing:
            print("  no files yet")
    elif cmd == "peers":
        for q in sorted(node.peers.values(), key=lambda q: q.name):
            print("  %-16s %s" % (q.name, peer_state(q)))
    elif cmd == "peer" and len(f) == 2:
        mesh_peer(node, f[1])
    elif cmd == "ping" and len(f) == 2:
        target = f[1][:-5] if f[1].lower().endswith(".clos") else f[1]
        try:
            print("\n".join(ping_lines(target, node.ping(target))))
        except Refused as e:
            print(str(e))
    else:
        print(CONSOLE_HELP)
    return None, True


def peer_state(q):
    return ("proven" if q.proven else "listening for an answer" if q.pending
            else "reach known" if q.reach else "no reach")


def node_main(name, port, bind, peers):
    node = mesh_start(name, port, bind, peers)
    chat, go = None, True
    while go:
        node.prompt = "%s>" % chat if chat else "Console:"
        try:
            line = input(node.prompt)
        except EOFError:
            break
        chat, go = mesh_command(node, line, chat)
    node.close()


def mesh_selftest():
    import shutil, tempfile
    ok_all = []

    def check(ok, text):
        ok_all.append(bool(ok))
        print(("ok   " if ok else "FAIL ") + str(len(ok_all)))
    check(unknown_word(["python", "mesh0.0.4.py", "--node", "bravo"]) == "python"
          and unknown_word(["--node", "bravo", "--prot", "9301"]) == "--prot"
          and unknown_word(["--node", "--port", "9301"]) == "--node (needs a value)"
          and unknown_word(["--node", "bravo", "--port", "9301", "--peer", "a@127.0.0.1:1"]) is None,
          "")
    t0 = time.time()
    tables()
    print("tables loaded (%.1f s): lock aes256gcm; iD = Classic McEliece, each handshake + ML-KEM-1024 + HQC-5" % (time.time() - t0))
    root = tempfile.mkdtemp(prefix="mesh_")
    try:
        dirs = {n: os.path.join(root, n) for n in ("A", "B", "C", "M")}
        for d in dirs.values():
            os.makedirs(d)
        entries = {"alpha": "123456789", "bravo": "987654321", "charlie": "555000111"}
        made = os.path.join(root, "made")
        os.makedirs(made)
        r = {}
        for nm, a in entries.items():
            r[nm] = make(made, nm, a)
        make(made, "mallory", "424242")

        def give(to, *names):
            for nm in names:
                os.makedirs(os.path.join(dirs[to], "hosts"), exist_ok=True)
                shutil.copy(host_path(made, nm), host_path(dirs[to], nm))
                shutil.copy(host_path(made, nm) + ".pk", host_path(dirs[to], nm) + ".pk")
        for d, own in (("A", "alpha"), ("B", "bravo"), ("C", "charlie"), ("M", "mallory")):
            shutil.copy(os.path.join(made, own + ".mce"), dirs[d])
            give(d, own)
        give("A", "bravo", "charlie")
        give("B", "alpha", "charlie")
        give("C", "alpha", "bravo")
        lines = open(host_path(made, "alpha"), encoding="ascii").read().split("\n")
        heads = [ln.partition(":")[0].strip() for ln in lines if ln.strip()]
        check(heads == ["serie", "link", "mce"] and read_host(made, "alpha")["pk"] == open(host_path(made, "alpha") + ".pk", "rb").read()
              and len(read_host(made, "alpha")["pk"]) == mce_sizes()[0],
              "")
        pk_a = open(host_path(made, "alpha") + ".pk", "rb").read()
        with open(host_path(made, "alpha") + ".pk", "wb") as fh:
            fh.write(pk_a[:-1] + bytes([pk_a[-1] ^ 1]))
        swapped = read_host(made, "alpha")
        with open(host_path(made, "alpha") + ".pk", "wb") as fh:
            fh.write(pk_a)
        check(swapped is None, "")
        h = read_host(made, "alpha")
        keys, _, _ = tables()
        check(cs.read_back(h["serie"], r["alpha"][0], r["alpha"][1], keys.kgt) == "alpha",
              "")
        check(check_link("alpha", h), "")
        x256 = h["x"]
        deep = chain_of(h["a"], "alpha", DEPTH)[0]
        check(deep[:cs.DIGITS - 6] == x256[:-6] and len(deep) == DEPTH,
              "")
        A = Node("alpha", dirs["A"], 0); B = Node("bravo", dirs["B"], 0); C = Node("charlie", dirs["C"], 0)
        for n in (A, B, C):
            n.start()
        at = lambda n: ("127.0.0.1", n.port)

        def proven(n, nm, tries=40):
            for _ in range(tries):
                if n.peers.get(nm) and n.peers[nm].proven:
                    return True
                time.sleep(0.05)
            return False
        C.connect("bravo", at(B))
        check(C.peers["bravo"].proven and proven(B, "charlie"), "")
        check(A.peers.get("charlie") is None or A.peers["charlie"].reach is None,
              "")
        A.connect("bravo", at(B))
        check(A.peers["bravo"].proven and proven(B, "alpha"), "")
        for _ in range(20):
            if A.peers.get("charlie") and A.peers["charlie"].reach:
                break
            time.sleep(0.05)
        check(A.peers.get("charlie") is not None and A.peers["charlie"].reach == at(C),
              "")
        for _ in range(20):
            if C.peers.get("alpha") and C.peers["alpha"].reach:
                break
            time.sleep(0.05)
        check(C.peers.get("alpha") is not None and C.peers["alpha"].reach == at(A),
              "")
        heard, seen = B.heard, len(B.opened)
        times = A.ping("charlie")
        check(len(times) == 4, "")
        check(C.peers["alpha"].reach == at(A), "")
        time.sleep(0.2)
        later = list(B.opened)[seen:]
        check(B.heard - heard == len(later) and all(op == b"R" for op, _ in later)
              and not any(src == at(A) for _, src in later),
              "")
        times = C.ping("alpha")
        check(len(times) == 4, "")
        heard_c = C.heard
        times = C.ping("charlie")
        check(len(times) == 4 and C.heard == heard_c, "")
        B2 = Node("bravo", dirs["B"], 0)
        A4 = Node("alpha", dirs["A"], 0); A4.start()
        try:
            A4.connect("bravo", at(B2)); res = "connected"
        except Refused as e:
            res = str(e)
        listening = A4.peers["bravo"].pending is not None
        B2.start()
        check(res.startswith(UNREACH) and listening and proven(A4, "bravo", 100) and proven(B2, "alpha"),
              "")
        check(len(A4.ping("bravo")) == 4, "")
        check(len(A.ping("Charlie")) == 4 and A.peers.get("Charlie") is None,
              "")
        try:
            C.connect("charlie"); res = "connected"
        except Refused as e:
            res = str(e)
        check("this node" in res, "")
        probe = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); probe.bind(("127.0.0.1", 0))
        late_port = probe.getsockname()[1]; probe.close()
        A5 = Node("alpha", dirs["A"], 0); A5.start()
        try:
            A5.connect("bravo", ("127.0.0.1", late_port)); res = "connected"
        except Refused as e:
            res = str(e)
        B3 = Node("bravo", dirs["B"], late_port); B3.start()
        check(res.startswith(UNREACH) and proven(A5, "bravo", 120) and proven(B3, "alpha"),
              "")
        seen_b, heard_b = len(B.opened), B.heard

        def logged(n, text, tries=60):
            for _ in range(tries):
                if any(text in ln for ln in n.log):
                    return True
                time.sleep(0.05)
            return False
        line = "hello charlie, שלום :>"
        check(A.say_to("charlie", line) and logged(C, "<alpha> " + line),
              "")
        check(C.say_to("alpha", "hi alpha") and logged(A, "<charlie> hi alpha"), "")
        try:
            A.say_to("charlie", "x" * (MAXSAY + 1)); res = "sent"
        except Refused as e:
            res = str(e)
        check("WAVEVEC_NULL" in res, "")
        check(safe_name("..\\..\\Windows/evil.bat") == "evil.bat" and safe_name("...") == "file"
              and safe_name("my notes (1).txt") == "my notes (1).txt",
              "")

        def offer(nbytes, lossy=0.0, yes=True):
            src = os.path.join(root, "out_%d.bin" % nbytes)
            payload = secrets.token_bytes(nbytes)
            with open(src, "wb") as fh:
                fh.write(payload)
            A.lossy = lossy
            fid, t = A.offer_file("charlie", src)
            for _ in range(100):
                if fid in C.incoming:
                    break
                time.sleep(0.05)
            in_folder = not os.path.exists(os.path.join(dirs["C"], RECEIVED, os.path.basename(src)))
            C.answer(fid.hex()[:6], yes)
            t["done"].wait(60)
            A.lossy = 0.0
            r = C.incoming.get(fid, {})
            got = open(r["path"], "rb").read() if r.get("path") else None
            return t, got == payload, in_folder
        t, same, unasked = offer(300000)
        check(unasked and t["result"] == "ok" and same,
              "")
        t, same, _ = offer(200000, lossy=0.15)
        check(t["result"] == "ok" and same, "")
        evil = os.path.join(root, "evil.bat")
        with open(evil, "w") as fh:
            fh.write("@echo off\necho hello from alpha\n")
        fid, t = A.offer_file("charlie", evil)
        for _ in range(100):
            if fid in C.incoming:
                break
            time.sleep(0.05)
        C.answer(fid.hex()[:6], True)
        t["done"].wait(30)
        r = C.incoming.get(fid, {})
        check(t["result"] == "ok" and r.get("held") and os.path.basename(r.get("path") or "") == "evil.bat.held"
              and logged(C, "[EVIL_BAT]"), "")
        t, same, _ = offer(5000, yes=False)
        check(t["result"] == "refused" and not same, "")
        time.sleep(0.2)
        check(len(B.opened) == seen_b and B.heard == heard_b, "")
        M = Node("mallory", dirs["M"], 0); M.start()
        bad = os.path.join(root, "bad"); os.makedirs(bad)
        shutil.copy(os.path.join(made, "alpha.mce"), bad)
        shutil.copytree(os.path.join(dirs["A"], "hosts"), os.path.join(bad, "hosts"))
        hb = read_host(made, "bravo")
        write_host(bad, "bravo", hb["serie"], "-%s/%s/%s" % (hb["a"], hb["x"], hb["b"]), read_host(made, "mallory")["pk"])
        A2 = Node("alpha", bad, 0); A2.start()
        try:
            A2.connect("bravo", at(B)); res = "connected"
        except Refused as e:
            res = str(e)
        check(res.startswith(UNREACH) and A2.peers["bravo"].session is None,
              "")
        hc = read_host(made, "charlie")
        write_host(dirs["B"], "mallory", hc["serie"], "-%s/%s/%s" % (hc["a"], hc["x"], hc["b"]), read_host(made, "mallory")["pk"])
        give("M", "bravo")
        try:
            M.connect("bravo", at(B)); res = "connected"
        except Refused as e:
            res = str(e)
        check(res.startswith(UNREACH) and B.peers.get("mallory") is None,
              "")

        def other_flow(entry, nm, at):
            keep = cs.HEIGHT
            cs.HEIGHT = "1.6"
            try:
                return window(entry, nm, at)
            finally:
                cs.HEIGHT = keep
        C2dir = os.path.join(root, "C2"); shutil.copytree(dirs["C"], C2dir)
        C2 = Node("charlie", C2dir, 0, deep=other_flow); C2.start()
        A3 = Node("alpha", dirs["A"], 0); A3.start()
        try:
            A3.connect("charlie", at(C2)); res = "connected"
        except Refused as e:
            res = str(e)
        check("PFD_DIVERGE" in res, "")
        check(at_two_handshakes_differ(), "")
        stranger = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        stranger.settimeout(0.5)
        stranger.sendto(bytes([M_HELLO]) + b"\0" * 21 + bytes([5]) + b"zulu1" + b"\0" * (PK + HQC_PK + B.mce_ct), at(B))
        try:
            stranger.recvfrom(65535); res = False
        except socket.timeout:
            res = True
        stranger.close()
        check(res, "")

        def hello_from(node, to, sid, nc, cookie=bytes(16)):
            q = node.peer(to.name)
            eph = mlkem.MLKEM1024PrivateKey.generate()
            with oqs.KeyEncapsulation(HQC) as k_:
                hpk = k_.generate_keypair()
            pend = {"sid": sid, "nc": nc, "cookie": cookie, "eph": eph, "hpk": hpk, "ct1": b"\0" * node.mce_ct}
            keep, q.pending = q.pending, pend
            try:
                return node.hello_msg(q)
            finally:
                q.pending = keep

        def cookie_of(to, msg):
            sk_ = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sk_.settimeout(1.0)
            sk_.bind(("127.0.0.1", 0))
            sk_.sendto(msg, at(to))
            try:
                got_ = sk_.recvfrom(65535)[0]
            except socket.timeout:
                got_ = b""
            return sk_, got_
        deep0 = COUNT["deep"]
        nc12 = secrets.token_bytes(16)
        sk12, ck = cookie_of(B, hello_from(A, B, secrets.token_bytes(4), nc12))
        cheap = COUNT["deep"] == deep0 and len(ck) == 37 and ck[0] == M_COOKIE
        for _ in range(100):
            sk12.sendto(hello_from(A, B, secrets.token_bytes(4), nc12, ck[21:37]), at(B))
        time.sleep(1.5)
        check(cheap and len(B.halves) <= 64 and COUNT["deep"] > deep0,
              "")
        sk12.close()
        live = next(k for k, v in C.by_sid.items() if v.name == "alpha")
        sk13, ck = cookie_of(C, hello_from(A, C, live, nc12))
        sk13.sendto(hello_from(A, C, live, nc12, ck[21:37]), at(C))
        time.sleep(0.5)
        sk13.close()
        check(len(A.ping("charlie")) == 4 and C.by_sid.get(live) is C.peers["alpha"],
              "")
        A9, B9 = Node("alpha", dirs["A"], 0), Node("bravo", dirs["B"], 0)
        for n in (A9, B9):
            n.start()
        with LOCK:
            q9 = A9.peer("bravo")
            q9.reach = at(B9)
            A9.hello(q9)
            top9 = 21 + A9.mce_ct + CT + HQC_CT
            junk = bytes([M_REPLY]) + q9.pending["sid"] + os.urandom(top9 - 5 + cs.DATA_LEAST + 1 + WINDOW)
            A9.on_reply(cs.with_mac1(A9.door, junk), at(B9))
            survived = q9.pending is not None and not q9.pending.get("refused")
        A9.connect("bravo", at(B9))
        check(survived and A9.peers["bravo"].proven and proven(B9, "alpha"),
              "")
        for n in (A9, B9):
            n.close()
        line15 = "wipe\x1b[2J this \u202eright to left\x07 bell"
        check(A.say_to("charlie", line15) and logged(C, "<alpha> wipe")
              and not any("\x1b" in ln or "\u202e" in ln or "\x07" in ln for ln in C.log),
              "")
        fake = {"peer": C.peers["alpha"], "n": 5, "got": threading.Event(), "status": None}
        C.outgoing[b"F" * 8] = fake
        outs = []
        for body in (json.dumps({"top": -10 ** 10, "have": 0, "miss": []}), "[1, 2]",
                     json.dumps({"top": 1, "have": 1, "miss": ["x"]}), "{not json"):
            fake["got"].clear()
            C.on_status(C.peers["alpha"], b"F" * 8 + body.encode())
            outs.append(fake["got"].is_set() and fake["status"] == {"bad": True})
        del C.outgoing[b"F" * 8]
        check(all(outs) and status_ok({"top": 2, "have": 3, "miss": [0, 1]}, 5) is not None,
              "")
        pa = C.peers["alpha"]
        cuts = pa.session.deal(5000)
        C.on_offer(pa, b"O" * 8 + json.dumps({"name": "a.txt", "size": 5000, "n": len(cuts) + 3, "sha": "0"}).encode())
        wrong_n = C.incoming[b"O" * 8]["state"] == "refused"
        C.on_offer(pa, b"P" * 8 + json.dumps({"name": "b.txt", "size": 5000, "n": len(cuts), "sha": "0"}).encode())
        C.incoming[b"P" * 8]["state"] = "accepted"
        C.on_chunk(pa, b"P" * 8 + (0).to_bytes(4, "big") + b"x" * (cuts[0] + 1))
        wrong_len = C.incoming[b"P" * 8]["state"] == "failed"
        check(wrong_n and wrong_len and not os.path.exists(os.path.join(dirs["C"], RECEIVED, "b.txt")),
              "")
        for f_ in (b"O" * 8, b"P" * 8):
            C.incoming.pop(f_, None)
        check(safe_name("CON") == "_CON" and safe_name("nul.txt") == "_nul.txt" and safe_name("COM1.log") == "_COM1.log"
              and held_name("page.html") and held_name("x.svg") and not held_name("notes.txt")
              and safe_name("console.txt") == "console.txt",
              "")
        pc = A.peers["charlie"]
        keep19 = pc.reach
        pc.proven = False
        A.on_gossip(A.peers["bravo"], json.dumps([["charlie", "not an address", 9], ["charlie", "127.0.0.1", 0],
                                                  ["charlie", "127.0.0.1", 70000]]).encode())
        unchanged = pc.reach == keep19
        A.on_gossip(A.peers["bravo"], json.dumps([["charlie", "127.0.0.9", 9]]).encode())
        taken = pc.reach == ("127.0.0.9", 9) and pc.gossiped
        pc.reach, pc.proven, pc.gossiped = keep19, True, False
        check(unchanged and taken, "")
        check(isinstance(B.opened, collections.deque) and B.opened.maxlen == 4096 and B.log.maxlen == 4096
              and A.halves.most == 64 and A.msg_waits.most == 256,
              "")
        still, until = -1, time.time() + 120
        while still != COUNT["deep"] and time.time() < until:
            still = COUNT["deep"]
            time.sleep(1.0)
        B.guard.strike("alpha", "selftest", GUARD_MARK)
        quiet = A.ping("bravo")
        A7 = Node("alpha", dirs["A"], 0); A7.start()
        try:
            A7.connect("bravo", at(B)); first = "proven"
        except Refused as e:
            first = str(e)
        quiet7 = A7.ping("bravo") if first == "proven" else None
        A8 = Node("alpha", dirs["A"], 0); A8.start()
        try:
            A8.connect("bravo", at(B)); second = "proven"
        except Refused as e:
            second = str(e)
        glog = open(os.path.join(dirs["B"], "guard.log"), encoding="utf-8").read()
        check(quiet == [] and first == "proven" and quiet7 == [] and second.startswith(UNREACH)
              and "MARKED alpha" in glog and "held alpha" in glog and "dropped a knock of alpha" in glog
              and len(C.ping("bravo")) == 4,
              "")
        for n in (A7, A8):
            n.close()
        v6 = None
        if socket.has_ipv6:
            try:
                A6 = Node("alpha", dirs["A"], 0, bind="::1"); B6 = Node("bravo", dirs["B"], 0, bind="::")
                C4 = Node("charlie", dirs["C"], 0)
                B6.guard.unmark("alpha")
                for n in (A6, B6, C4):
                    n.start()
                A6.connect("bravo", ("::1", B6.port))
                C4.connect("bravo", ("127.0.0.1", B6.port))
                v6 = (len(A6.ping("bravo")) == 4 and len(C4.ping("bravo")) == 4 and proven(B6, "charlie")
                      and B6.peers["charlie"].reach == ("127.0.0.1", C4.port)
                      and peer_reach("bravo@[::1]:%d" % B6.port) == ("bravo", ("::1", B6.port))
                      and peer_reach("bravo@127.0.0.1:9292") == ("bravo", ("127.0.0.1", 9292)))
                for n in (A6, B6, C4):
                    n.close()
            except OSError as e:
                print("     IPv6 not on this machine: %s" % e)
        check(v6 is not False, "")
        global HERE
        import io, contextlib
        was_here, con, buf = HERE, os.path.join(root, "con"), io.StringIO()
        os.makedirs(con)
        E = None
        try:
            HERE = con
            with contextlib.redirect_stdout(buf):
                try:
                    command(None, None, [], None, "NetPing eve"); before = "ran"
                except cs.Sea as e:
                    before = str(e)
                command(None, None, [], None, "NetMake dee 246813579")
                command(None, None, [], None, "net make eve 135792468")
                E = Node("eve", con, 0); E.start(); E.warm().wait()
                command(None, None, [], None, "Net Start dee 0 eve@127.0.0.1:%d" % E.port)
                proven(MESH["node"], "eve")
                command(None, None, [], None, "netping eve")
                command(None, None, [], None, "NetSay eve hello from the Console")
                command(None, None, [], None, "Net Peers")
                tree = tree_lines([], MESH["node"])
                try:
                    command(None, None, [], None, "nemesis ping eve"); old = "ran"
                except cs.Sea as e:
                    old = str(e)
                command(None, None, [], None, "net stop")
        finally:
            HERE = was_here
            mesh_stop()
            if E is not None:
                E.close()
        text = buf.getvalue()
        check(before == "JUNGLE_LOST Net" and "Reply from eve.clos" in text and "Packets: Sent = 4, Received = 4" in text
              and "<dee> hello from the Console" in E.log and "eve" in text.split("Net Peers")[-1]
              and any("eve" in t and "proven" in t for t in tree) and MESH["node"] is None
              and not any("127.0.0.1" in t for t in tree) and old == "WAVEVEC_NULL"
              and [net_words(w) for w in ("NetStop", "netstop", "net stop", "Net Stop")] == ["net stop"] * 4
              and net_words("network") is None and net_words("ping eve") is None,
              "")
        for n in (A, B, C, M, A2, C2, A3, A4, B2, A5, B3):
            n.close()
    finally:
        shutil.rmtree(root, ignore_errors=True)
    print("%d of %d" % (sum(ok_all), len(ok_all)))
    return all(ok_all)


def at_two_handshakes_differ():
    t1, t2 = secrets.token_bytes(64), secrets.token_bytes(64)
    return window_at(t1, "alpha") != window_at(t2, "alpha")


def mesh_main(args):
    def opt(flag, default=None):
        return args[args.index(flag) + 1] if flag in args and args.index(flag) + 1 < len(args) else default
    try:
        bad = unknown_word(args)
        if bad:
            print("[WAVEVEC_NULL] \"%s\": not a word clossys4.3.5 knows" % bad)
            print(USAGE)
        elif "--make" in args:
            name, entry = opt("--make"), opt("--entry")
            if not name or not (entry or "").isdigit():
                raise Refused("clossys4.3.5 --make NAME --entry A [--r NUM/DEN]")
            given = split_r(opt("--r", "")) if opt("--r") else None
            rr = make(HERE, name, entry, given)
            print("written: %s.mce (keep it), hosts\\%s and hosts\\%s.pk (give both to the peers)" % (name, name, name))
            if not given:
                print("R (a stand-in, Aureus did not make it): %d/%d" % rr)
        else:
            peers = [args[i + 1] for i, a in enumerate(args) if a == "--peer" and i + 1 < len(args)]
            port = opt("--port", str(MESH_PORT))
            if not port.isdigit():
                raise Refused("WAVEVEC_NULL --port %s" % port)
            node_main(opt("--node"), int(port), opt("--bind", "0.0.0.0"), peers)
    except (Refused, Sea) as e:
        print("[%s]" % e)


def fatal_line(e):
    import traceback
    here_ = [f for f in traceback.extract_tb(e.__traceback__) if f.filename == os.path.abspath(__file__)
             or os.path.basename(f.filename) == os.path.basename(__file__)]
    where = " at line %d (%s)" % (here_[-1].lineno, here_[-1].name) if here_ else ""
    return "[ FATAL ] %s%s: %s" % (type(e).__name__, where, str(e)[:300])

START_WORDS = {"start": ("address", "port"), "host": ("port", "name", "bind", "plain"), "invite": ("user", "days", "address"),
               "revoke": ("user",), "restore": ("user",), "tables": ("owner",), "lock": (), "access": (), "issuer": (),
               "sign": ("file",), "verify": ("file",), "selftest": (), "meshtest": (), "whoami": ("help",)}
OLD_NAME = {"invite": "user", "revoke": "user", "restore": "user", "tables": "owner"}
FIELD_SAYS = {"owner": "NAME", "user": "NAME", "address": "ADDRESS[:PORT]", "port": "NUMBER", "name": "NAME", "bind": "ADDRESS", "days": "NUMBER",
              "file": "PATH"}


def port_ok(v):
    return v.isascii() and v.isdigit() and len(v) < 6 and 0 < int(v) < 65536


def split_addr(v):
    m = (re.fullmatch(r"\[([0-9A-Fa-f:.]+)\](?::(\d{1,5}))?", v)
         or re.fullmatch(r"([A-Za-z0-9][A-Za-z0-9.-]*)(?::(\d{1,5}))?", v))
    if not m or (m[2] and not port_ok(m[2])):
        raise Sea("WAVEVEC_NULL")
    return m[1], int(m[2]) if m[2] else None


def start_words(line):
    t = line.strip()
    if t.lower().startswith("console:"):
        t = t[8:].strip()
    if t.lower().startswith("argument:"):
        t = t[9:]
    w, _, r = t.partition(":")
    w = w.strip().lower()
    if w not in START_WORDS:
        raise Sea("WAVEVEC_NULL")
    got = {}
    while r:
        f, _, r = r.partition(":")
        f = f.strip().lower()
        if f == "name":
            f = OLD_NAME.get(w, f)
        if f not in START_WORDS[w] or f in got:
            raise Sea("WAVEVEC_NULL")
        if f in ("plain", "help"):
            got[f] = True
            continue
        if f in ("address", "file"):
            v, r = r, ""
        elif r.startswith("["):
            v, bracket, r = r.partition("]")
            v += bracket
            if r and not r.startswith(":"):
                raise Sea("WAVEVEC_NULL")
            r = r[1:]
        else:
            v, _, r = r.partition(":")
        got[f] = v.strip()
    return w, got


def start_argv(w, got):
    g = {f: v for f, v in got.items() if v != ""}
    for f, good in (("port", port_ok), ("name", NAME_OK.match), ("owner", NAME_OK.match), ("user", NAME_OK.match),
                    ("days", lambda v: v.isascii() and v.isdigit() and len(v) < 6 and int(v) > 0)):
        if f in g and not good(g[f]):
            raise Sea("WAVEVEC_NULL " + f)
    if w == "start":
        if "address" not in g:
            if "port" in g:
                raise Sea("WAVEVEC_NULL address")
            return []
        host, port = split_addr(g["address"])
        if port and "port" in g and int(g["port"]) != port:
            raise Sea("WAVEVEC_NULL port")
        port = port or g.get("port")
        return ["--connect", host] + ([str(port)] if port else [])
    if w == "host":
        bind = split_addr(g["bind"]) if "bind" in g else None
        if bind and bind[1]:
            raise Sea("WAVEVEC_NULL bind")
        return (["--host"] + ([g["port"]] if "port" in g else []) + (["--name", g["name"]] if "name" in g else [])
                + (["--bind", bind[0]] if bind else []) + (["--plain"] if "plain" in g else []))
    if w in ("invite", "revoke", "restore") and "user" not in g:
        raise Sea("WAVEVEC_NULL user")
    if w == "invite":
        to = split_addr(g["address"]) if "address" in g else None
        return (["--host", "--invite", g["user"]] + (["--days", g["days"]] if "days" in g else [])
                + (["--address", addr_text(*to) if to[1] else g["address"]] if to else []))
    if w == "restore":
        return ["--guard", "restore", g["user"]]
    if w == "revoke":
        return ["--revoke", g["user"]]
    if w == "tables":
        return ["--tables"] + ([g["owner"]] if "owner" in g else [])
    if w in ("sign", "verify"):
        if "file" not in g:
            raise Sea("WAVEVEC_NULL file")
        return ["--" + w, g["file"]]
    return ["--" + w] + (["help"] if "help" in g else [])


def who_asked(line):
    t = line.strip().lower()
    for front in ("console:", "argument:"):
        if t.startswith(front):
            t = t[len(front):].strip()
    m = re.fullmatch(r"whoami(?:[ :]*(/\?|/?help)?)[ :]*", t)
    return None if not m else "help" if m[1] else ""


def web_name():
    ini = configparser.ConfigParser()
    try:
        for folder in (here(), os.getcwd()):
            if ini.read(os.path.join(folder, "flow.ini"), encoding="ascii"):
                break
        web = ini.get("gate", "web", fallback=WEB).strip()
    except (configparser.Error, UnicodeDecodeError):
        web = ""
    return web if re.fullmatch(r"[A-Za-z0-9_-]{1,32}", web) else WEB


def who_reads(which):
    try:
        return unpack(Table(which), which), ""
    except Sea:
        return {}, who_gone(which)


def who_gone(which):
    folders = [here(), os.getcwd()]
    return "broken" if find_file(folders, which) or find_file(folders, which + ".txt") else "missing"


def who_lines():
    own, bad = who_reads("key.clos")
    said, bad2 = who_reads("LT2_SSY")
    folders = [here(), os.getcwd()]
    name = own.get("N", b"").decode("ascii", "replace")
    name = name if NAME_OK.match(name) else ""
    web, fix = web_name(), []
    locked, master = "L" in own, "L" in own or ("S" in own and "Q" in own)
    if name and master:
        lines = ["key.clos\\master\\" + ("locked" if locked else "unlocked"), web + "\\" + name]
        for what, tag, yes in (("access", "A", "set"), ("licence", "I", "carried")):
            lines.append(what + "\\" + ("sealed" if locked else yes if tag in own else "missing"))
        lines.append("words\\start host invite revoke restore access issuer lock tables sign verify")
        if not locked:
            fix.append(("key.clos\\unlocked", "lock"))
            if "A" not in own:
                fix.append(("access\\missing", "access       until then nobody can enter"))
        if "I" not in own and (not locked or find_file(folders, ISNP_PUB) is None):
            fix.append(("licence\\missing" if not locked else ISNP_PUB + "\\missing", "issuer"))
        if find_file(folders, "key.clos.bak"):
            fix.append(("key.clos.bak\\here", "the copy from before the lock: move it off this machine"))
    elif name:
        host = said.get("G", b"").decode("ascii", "replace")
        host = host if NAME_OK.match(host) else ""
        lines = ["key.clos\\issued\\" + (host or "unknown"), web + "\\" + name,
                 "licence\\" + ("carried" if "I" in said else "missing"), "gateway\\" + gateway_said(), "words\\start verify"]
        if ":" not in lines[3]:
            fix.append((lines[3], "start:address:HOST:PORT      kept once that gateway has answered"))
        if not bad2 and not ("T" in said and "K" in said):
            fix.append(("LT2_SSY\\no invite", "ask %s for the four tables again" % (host or "the owner")))
        elif "I" not in said and not bad2:
            fix.append(("licence\\missing", "ask %s for the four tables again" % (host or "the owner")))
        if find_file(folders, "hosts.clos") is None:
            fix.append(("hosts.clos\\missing", "start, then mint A NAME"))
    else:
        lines = ["key.clos\\" + (bad or "no name in it"), web + "\\nobody", "words\\tables verify"]
        fix.append(("I own a gateway", "tables:owner:NAME"))
        fix.append(("I was invited", "put the four tables from issued\\NAME beside the program"))
    if name:
        for which in ("KGT.clos", "LT_SSY", "LT2_SSY"):
            how = bad2 if which == "LT2_SSY" else who_there(which)
            if how:
                fix.append((which + "\\" + how, "all four tables belong together: put the whole set back"))
    if name and beside() is not None:
        fix.append((ISNP_PUB + "\\not in the exe", "put it beside nemesis.spec, then build.bat" if master
                    else "ask %s for the exe with the key in it" % (host or "the owner")))
    lacks = oqs_missing(HQC, MCE)
    if lacks:
        fix.append(("liboqs\\missing", "the folder oqs beside the program" + ("" if lacks == "liboqs" else " (no %s)" % lacks)))
    return lines, fix


def gateway_said():
    try:
        got = read_gateway()
    except Sea:
        return "broken"
    return addr_text(*got) if got else "missing"


def who_there(which):
    try:
        Table(which)
        return ""
    except Sea:
        return who_gone(which)


def who_am_i(help_=False):
    lines, fix = who_lines()
    if not help_:
        for ln in lines:
            out(ln)
        return
    out(lines[1])
    wide = max([len(a) for a, _ in fix] + [0])
    for what, mend in fix:
        out("  " + what.ljust(wide) + "    " + mend)
    if not fix:
        out("  nothing is missing here")
    if lines[0].endswith("\\locked"):
        out("  access and licence are sealed: they are seen when host asks for the passphrase")


def start_help(line):
    t = line.strip()
    if t.lower().startswith("console:"):
        t = t[8:].strip()
    head, _, w = t.lower().partition(":")
    w = w.strip()
    if head.strip() != "argument" or (w and not START_WORDS.get(w)):
        return False
    out("The syntax of ARGUMENT command is:")
    out()
    if w:
        out("argument:" + w + "".join(":" + f + (":" + FIELD_SAYS[f] if f in FIELD_SAYS else "")
                                      for f in sorted(START_WORDS[w], key=lambda f: f in ("address", "file"))))
    else:
        words = sorted(x.upper() for x in START_WORDS)
        out("ARGUMENT")
        out("    [ " + " | ".join(words[:7]) + " |")
        out("      " + " | ".join(words[7:]) + " ]")
    out()
    return True


def start_mode():
    ini = configparser.ConfigParser()
    try:
        for folder in (here(), os.getcwd()):
            if ini.read(os.path.join(folder, "flow.ini"), encoding="ascii"):
                break
        mode = ini.get("start", "console", fallback="close").strip().lower()
    except (configparser.Error, UnicodeDecodeError):
        mode = ""
    if mode not in ("close", "stay"):
        out("[ TAG_MISSING flow.ini ] [start] console = close | stay")
        return "close"
    return mode


def start_main(slash, relaunch=None, runs=None, child=None, read=input):
    relaunch, runs, child = relaunch or relaunch_in_conhost, runs or run, child or run_child
    mode = start_mode()
    while True:
        try:
            line = read("Console: ")
        except EOFError:
            out()
            return
        try:
            if line.strip().lower() in ("exit", "quit"):
                return
            if start_help(line):
                continue
            if who_asked(line) is not None:
                who_am_i(who_asked(line) == "help")
                continue
            argv = start_argv(*start_words(line)) if line.strip() else []
        except Sea as code:
            out("[ " + str(code) + " ]")
            continue
        opened = "/here" not in slash and relaunch(argv=argv + slash, stay=mode == "stay")
        if mode == "close":
            if not opened:
                runs(argv)
            return
        if not opened:
            child(argv + slash)


def run_child(argv):
    import subprocess
    me = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, os.path.abspath(__file__)]
    env = child_env(os.environ)
    env["CLOSSYS_CONHOST"] = "here"
    try:
        subprocess.call(me + argv, env=env)
    except KeyboardInterrupt:
        pass


def run(args):
    def opt(flag, default=None):
        return args[args.index(flag) + 1] if flag in args and args.index(flag) + 1 < len(args) else default
    try:
        if "--selftest" in args:
            sys.exit(0 if selftest() else 1)
        elif "--meshtest" in args:
            sys.exit(0 if mesh_selftest() else 1)
        elif "--make" in args or "--node" in args:
            mesh_main(args)
        elif "--tables" in args:
            name = opt("--tables", "V3RDAD")
            folder = os.path.join(here(), "fresh")
            out("making fresh tables for %s...." % name)
            try:
                flow()
                word = new_passphrase()
                if not word:
                    raise Sea("WAVEVEC_NULL passphrase")
                pk = make_tables(folder, name, word)
                fresh, field = Keys(folder), Field()
                gate = fresh.gate(field)
                idn = id_of(gate, name)
                entry = "%036d" % (sum(ALPH.index(ch) * 62 ** k for k, ch in enumerate(idn)) % 10 ** 36)
                walk = Walk(fresh, field, entry, idn).solve()
                serie = aureus_serie(name, secrets.randbelow(10 ** 39), 1 + secrets.randbelow(10 ** 38), fresh.kgt)
                write_host(folder, name, serie, "-%s/%s/%s" % (entry, walk.x, walk.b), pk)
            except Sea as code:
                out("[ " + str(code) + " ]")
            else:
                out("fresh\\: key.clos KGT.clos LT_SSY LT2_SSY, hosts\\%s, hosts\\%s.pk" % (name, name))
                out("move them beside the program to use them. Every user then needs new tables (--invite).")
                out("then: --access, to set the gateway's access password")
                out("DONE!")
        elif "--lock" in args:
            try:
                lock_main()
            except Sea as code:
                out("[ " + str(code) + " ]")
        elif "--access" in args:
            try:
                access_main()
            except Sea as code:
                out("[ " + str(code) + " ]")
        elif "--whoami" in args:
            who_am_i("help" in args or "/help" in args)
        elif "--issuer" in args or "--sign" in args or "--verify" in args:
            try:
                if "--issuer" in args:
                    issuer_main()
                elif "--sign" in args:
                    sign_main(opt("--sign", ""))
                elif not verify_main(opt("--verify", "")):
                    sys.exit(1)
            except Sea as code:
                out(sealed_words(code))
                sys.exit(1)
        elif "--guard" in args or "--revoke" in args:
            try:
                if "--revoke" in args:
                    guard_main(["revoke", opt("--revoke", "")])
                else:
                    guard_main(args[args.index("--guard") + 1:])
            except Sea as code:
                out("[ " + str(code) + " ]")
        elif "--host" in args:
            p, days = opt("--host", ""), opt("--days", "30")
            if not days.isdigit() or not 0 < int(days) < 100000:
                out("[ WAVEVEC_NULL --days ]")
            else:
                host_main(int(p) if p.isdigit() else None, opt("--name", "V3RDAD"), opt("--bind", "0.0.0.0"),
                          opt("--invite"), int(days), plain="--plain" in args, address=opt("--address"))
        elif "--connect" in args:
            i = args.index("--connect")
            port = int(args[i + 2]) if len(args) > i + 2 and args[i + 2].isdigit() else None
            main((args[i + 1], port))
        else:
            main()
    except KeyboardInterrupt:
        pass
    except Exception as e:
        out(fatal_line(e))
        pause()

if __name__ == "__main__":
    multiprocessing.freeze_support()
    slash = [a for a in sys.argv[1:] if a in ("/fast", "/here")]
    given = [a for a in sys.argv[1:] if a not in ("/fast", "/here")]
    if not given and not os.environ.get("CLOSSYS_CONHOST"):
        console_icon()
        start_main(slash)
        sys.exit(0)
    if "/here" not in slash and "--selftest" not in given and relaunch_in_conhost():
        sys.exit(0)
    if not os.environ.get("CLOSSYS_CONHOST_STAY"):
        close_handoff_window()
    console_icon()
    try:
        run(given)
    finally:
        if HOLD["key"] and os.environ.get("CLOSSYS_CONHOST", "").startswith("IPv9-"):
            pause()
