"""Small-base two-parity optimization at full period 720."""
import hashlib
import itertools
import json
import math
import sys
from functools import lru_cache
from pathlib import Path

BASE = (4, 6, 12, 16, 18, 36, 72)
FIFTHS = (2, 6, 8, 12, 36, 48)
FULL = (1 << 144) - 1
EVEN = FULL // 3


def require(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


def bucket(d, a):
    return sum(1 << x for x in range(a, 144, d))


MASK = {d: [bucket(d, a) for a in range(d)] for d in set(BASE + FIFTHS)}


def count(u):
    return bin(u).count("1")


@lru_cache(None)
def profile(u):
    return 5 * count(u), tuple(max(count(u & b) for b in MASK[d]) for d in FIFTHS)


def starts(a6):
    twelve = [a for a in range(12) if a % 4 and a % 6 != a6]
    eighteen = [a for a in range(6) if a != a6]
    for a12, a16, a18 in itertools.product(twelve, (1, 2, 3), eighteen):
        start = (0, a6, a12, a16, a18)
        holes = FULL
        for d, a in zip(BASE, start):
            holes &= ~MASK[d][a]
        for a36, c in enumerate(MASK[36]):
            if not holes & c:
                continue
            left = holes & ~c
            for a72, b in enumerate(MASK[72]):
                if left & b:
                    yield start + (a36, a72), left & ~b


def bounds(a6):
    total, worst = 720, 360
    best_total = best_worst = None
    tested = 0
    for start, u in starts(a6):
        tested += 1
        e, be = profile(u & EVEN)
        o, bo = profile(u & ~EVEN)
        gap = e + o - sum(map(max, be, bo))
        if gap >= total and gap >= 2 * worst:
            continue
        choices = [(e, o, 0)]
        for i, (x, y) in enumerate(zip(be, bo)):
            choices = ([(a - x, b, j) for a, b, j in choices] +
                       [(a, b - y, j | (1 << i)) for a, b, j in choices])
        for a, b, j in choices:
            item = (start, u, a, b, j)
            if a + b < total or (a + b == total and count(j) in range(1, 6)
                                 and max(a, b) < max(best_total[2:4])):
                total, best_total = a + b, item
            if max(a, b) < worst or (max(a, b) == worst and count(j) in range(1, 6)
                                      and a + b < sum(best_worst[2:4])):
                worst, best_worst = max(a, b), item
    return tested, best_total, best_worst


def realize(item):
    start, u, e, o, j = item
    rows = list(zip(BASE, start))
    digit = [0, 0]
    for i, d in enumerate(FIFTHS):
        parity = j >> i & 1
        a = max(range(parity, d, 2), key=lambda r: count(MASK[d][r] & u))
        require(digit[parity] < 5, "distinct digit capacity exceeded")
        r = next(x for x in range(a, 5 * d, d) if x % 5 == digit[parity])
        rows.append((5 * d, r))
        digit[parity] += 1
    return sorted(rows), (e, o)


def check(rows, expected, a6):
    admissible = [m for m in range(4, 721) if 720 % m == 0 and
                  all((m + 1) % i for i in range(2, math.isqrt(m + 1) + 1))]
    require([m for m, a in rows] == admissible, "incorrect divisors")
    require((rows[0][1] - rows[1][1]) % 2 == a6, "incorrect relative parity")
    gaps = [x for x in range(720) if not any(x % m == a for m, a in rows)]
    actual = tuple(sum(x % 2 == i for x in gaps) for i in (0, 1))
    require(actual == expected, f"gap count {actual}, expected {expected}")
    return actual


def main():
    tested, t, w = bounds(1)
    if "--self-test" in sys.argv:
        rows, (e, o) = realize(w)
        if "fault" in sys.argv:
            check(rows, (e, o - 1), 1)
            raise SystemExit("missed tightened target")
        check(rows, (e, o), 1)
        print("CONTROL_OK")
        return
    extra, t0, w0 = bounds(0)
    data = {"starts": tested, "overlap_starts": extra}
    for name, item, a6 in (("total", t, 1), ("worst", w, 1),
                           ("overlap_total", t0, 0), ("overlap_worst", w0, 0)):
        rows, expected = realize(item)
        e, o = check(rows, expected, a6)
        data[name] = e + o if name.endswith("total") else max(e, o)
        print(json.dumps({"objective": name, "rows": rows, "even": e, "odd": o}))
    print(json.dumps(data, sort_keys=True))
    print("bounds", data["overlap_total"], data["overlap_worst"], data["total"], data["worst"])
    script = Path(__file__)
    manifest = dict(constants=data, script=script.name,
                    script_sha256=hashlib.sha256(script.read_bytes()).hexdigest())
    script.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
