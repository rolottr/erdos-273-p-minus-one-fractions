"""Rational upper bounds for thirteen specified full periods."""
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

VIOLATION_CODE = 10

def require(cond, msg):
    if not cond:
        print("VIOLATION: %s" % msg, file=sys.stderr)
        raise SystemExit(VIOLATION_CODE)


def lcm2(a, b):
    return a // math.gcd(a, b) * b


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def divisors(n):
    out = []
    r = math.isqrt(n)
    for i in range(1, r + 1):
        if n % i == 0:
            out.append(i)
            if i * i != n:
                out.append(n // i)
    out.sort()
    return out


CORE6_273 = [2, 3, 6, 8, 9, 18]


def precompute_core8_table():
    tbl = {}
    for mask in range(64):
        qs = [CORE6_273[i] for i in range(6) if (mask >> i) & 1]
        n = len(qs)
        ssum = [0] * (n + 1)
        for i in range(n - 1, -1, -1):
            ssum[i] = ssum[i + 1] + 72 // qs[i]
        cov = [0] * 72
        best = [0, 0, 0]  # (max_c72, max(5c+m3), max(4c+m3))

        def dfs(idx, cur):
            if idx == n:
                if cur > best[0]:
                    best[0] = cur
                u3 = [0, 0, 0]
                for x in range(72):
                    if cov[x] == 0:
                        u3[x % 3] += 1
                m3 = max(u3)
                v1 = 5 * cur + m3
                v2 = 4 * cur + m3
                if v1 > best[1]:
                    best[1] = v1
                if v2 > best[2]:
                    best[2] = v2
                return
            rem = ssum[idx]
            max_c = 72 if cur + rem > 72 else cur + rem
            max_m3 = 24 if 72 - cur > 24 else 72 - cur
            if max_c <= best[0] and 5 * max_c + max_m3 <= best[1] and 4 * max_c + max_m3 <= best[2]:
                return
            q = qs[idx]
            rlim = 1 if idx == 0 else q
            for r in range(rlim):
                g = 0
                for x in range(r, 72, q):
                    if cov[x] == 0:
                        g += 1
                    cov[x] += 1
                dfs(idx + 1, cur + g)
                for x in range(r, 72, q):
                    cov[x] -= 1

        dfs(0, 0)
        tbl[mask] = tuple(best)
    return tbl


def split_235(q):
    d = 1
    m = q
    for p in (2, 3, 5):
        while m % p == 0:
            m //= p
            d *= p
    return d, m


def exact_p273_core8_pwl_ub(L, tbl):
    require(L % 2 == 0, "L=%d must be even" % L)
    M = L // 2
    qs = [q for q in divisors(M) if q >= 2 and is_prime(2 * q + 1)]
    amask = 0
    has5 = False
    has15 = False
    R = []
    for q in qs:
        if q in CORE6_273:
            amask |= (1 << CORE6_273.index(q))
        elif q == 5:
            has5 = True
        elif q == 15:
            has15 = True
        else:
            R.append(split_235(q))

    bps = sorted(set(Fraction(d - 1, d) for d, _ in R))

    def core_max_360(m6, u5, u15):
        c0, v15, v515 = tbl[m6]
        if not u5 and not u15:
            return 5 * c0
        if u5 and not u15:
            return 4 * c0 + 72
        if not u5 and u15:
            return v15
        return v515 + 72

    opts5 = [(True, False), (False, True)] if has5 else [(False, False)]
    opts15 = [(True, False), (False, True)] if has15 else [(False, False)]

    best_tot = Fraction(0)
    sub = amask
    while True:
        mA = sub
        mB = amask ^ mA
        if mA <= mB:
            for u5A, u5B in opts5:
                for u15A, u15B in opts15:
                    cA = Fraction(core_max_360(mA, u5A, u15A), 360)
                    cB = Fraction(core_max_360(mB, u5B, u15B), 360)
                    lo, hi = (cA, cB) if cA <= cB else (cB, cA)
                    cands = [Fraction(0), lo] + [bp for bp in bps if 0 < bp < lo]
                    for c in cands:
                        u = 1 - c
                        s = c + hi
                        for d, m in R:
                            inv_d = Fraction(1, d)
                            s += (u if u < inv_d else inv_d) / m
                        if s > best_tot:
                            best_tot = s
        if sub == 0:
            break
        sub = (sub - 1) & amask

    raw = sum((Fraction(1, 2 * q) for q in qs), Fraction(0))
    return best_tot / 2, len(qs), raw


def check_erdos_273_certificates(target_ub=Fraction(1, 1)):
    tbl = precompute_core8_table()
    unsat_lcms = [
        55440, 110880, 151200, 166320, 221760, 302400, 332640,
        360360, 443520, 554400, 604800, 720720, 1081080,
    ]
    res = {}
    for L in unsat_lcms:
        ub, cnt, raw = exact_p273_core8_pwl_ub(L, tbl)
        require(ub < target_ub,
                "Erdos #273 L=%d exact CORE8-PWL UB %s (%.6f) >= target %s"
                % (L, ub, float(ub), target_ub))
        res[L] = (ub, cnt, raw)

    # Also verify exact CORE8-PWL value at L=1441440
    ub144, cnt144, raw144 = exact_p273_core8_pwl_ub(1441440, tbl)
    require(ub144 == Fraction(1454771, 1441440), "unexpected CORE8-PWL UB at L=1441440: %s" % ub144)

    for L in (110880, 720720, 1081080):
        ub, cnt, raw = res[L]
        print("[#273] L=%d: moduli=%d raw=%.6f CORE8_PWL_UB=%s (%.6f) [CERTIFIED UNSAT]"
              % (L, cnt, float(raw), ub, float(ub)))
    print("[#273] Certified %d smooth LCMs UNSAT via exact CORE8+PWL (L=1441440 CORE8_UB=%s %.6f)"
          % (len(unsat_lcms), ub144, float(ub144)))
    return {
        "P273_CERT_LCMS": len(unsat_lcms),
        "P273_L110880_MODULI": res[110880][1],
        "P273_L110880_UB": str(res[110880][0]),
        "P273_L720720_MODULI": res[720720][1],
        "P273_L720720_UB": str(res[720720][0]),
        "P273_L1081080_MODULI": res[1081080][1],
        "P273_L1081080_UB": str(res[1081080][0]),
        "P273_L1441440_CORE8_UB": str(ub144),
    }


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test", "fault"]:
        check_erdos_273_certificates(Fraction(98, 100))
        raise SystemExit("missed tightened upper bound")
    values = check_erdos_273_certificates()
    if sys.argv[1:] == ["--self-test"]:
        print("CONTROL_OK")
    else:
        script = Path(__file__)
        manifest = dict(constants=values, script=script.name,
                        script_sha256=hashlib.sha256(script.read_bytes()).hexdigest())
        script.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")
