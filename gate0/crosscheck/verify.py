#!/usr/bin/env python3
"""Check parity splits, six fixed periods, residue tables and rational bounds."""
import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
from fractions import Fraction

VIOLATION_CODE = 10
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        print("VIOLATION: %s" % msg, file=sys.stderr)
        raise SystemExit(VIOLATION_CODE)


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def divisors(n):
    """Fast exact divisor enumeration via prime factorization."""
    factors = []
    x = n
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if x % p == 0:
            e = 0
            while x % p == 0:
                x //= p
                e += 1
            factors.append((p, e))
    d = 37
    while d * d <= x:
        if x % d == 0:
            e = 0
            while x % d == 0:
                x //= d
                e += 1
            factors.append((d, e))
        d += 2
    if x > 1:
        factors.append((x, 1))
    res = [1]
    for p, e in factors:
        nxt = []
        pk = 1
        for _ in range(e + 1):
            for v in res:
                nxt.append(v * pk)
            pk *= p
        res = nxt
    res.sort()
    return res


def lcm_int(a, b):
    return a // math.gcd(a, b) * b


# =============================================================================
# 1 & 2. EXACT CORE10(14) TABLE (COVERS BOTH S_11 2048-SPLIT AND CORE10(14)-PWL)
# =============================================================================

EVEN_MASK_72 = sum(1 << x for x in range(0, 72, 2))
ODD_MASK_72 = sum(1 << x for x in range(1, 72, 2))
FULL_MASK_72 = (1 << 72) - 1


def make_mask72(m, r):
    mask = 0
    for x in range(r, 72, m):
        mask |= (1 << x)
    return mask


def uncov_eo_72(cov):
    u = FULL_MASK_72 ^ cov
    return bin(u & EVEN_MASK_72).count("1"), bin(u & ODD_MASK_72).count("1")


def precompute_core10_table():
    """Exact minimum uncovered on Z/360Z (no 14) and Z/2520Z (with 14) for all 2^9 = 512 subsets
    of C9_360 = {2,3,6,8,9,18} U {5,15,20}."""
    c6 = (2, 3, 6, 8, 9, 18)
    cls6 = [[make_mask72(m, r) for r in range(m)] for m in c6]
    cls_m3 = [make_mask72(3, r) for r in range(3)]
    cls_m4 = [make_mask72(4, r) for r in range(4)]

    best_no14 = [10**9] * 512
    best_w14 = [10**9] * 512
    best_eo_no14 = [(180, 180)] * 512
    s_cache = {}

    for m6 in range(64):
        idx6 = [i for i in range(6) if (m6 >> i) & 1]
        fix2 = 3 if (m6 & 8) else (0 if (m6 & 1) else (2 if (m6 & 4) else (5 if (m6 & 32) else -1)))
        fix2_m = 8 if fix2 == 3 else (2 if fix2 >= 0 else 1)
        fix3 = 5 if (m6 & 32) else (4 if (m6 & 16) else (2 if (m6 & 4) else (1 if (m6 & 2) else -1)))
        fix3_m = 9 if fix3 in (4, 5) else (3 if fix3 >= 0 else 1)

        cur_set = {0}
        for i in idx6:
            m = c6[i]
            choices = [
                cls6[i][r]
                for r in range(m)
                if not (i == fix2 and r % fix2_m != 0)
                and not (i == fix3 and r % fix3_m != 0)
            ]
            cur_set = {cov | cm for cov in cur_set for cm in choices}

        for cov72 in cur_set:
            cached = s_cache.get(cov72)
            if cached is None:
                e0, o0 = uncov_eo_72(cov72)
                o1 = [uncov_eo_72(cov72 | m3) for m3 in cls_m3]
                o2 = [uncov_eo_72(cov72 | m4) for m4 in cls_m4]
                o3 = [uncov_eo_72(cov72 | m3 | m4) for m3 in cls_m3 for m4 in cls_m4]
                cached = (e0, o0, o1, o2, o3)
                s_cache[cov72] = cached
            else:
                e0, o0, o1, o2, o3 = cached

            for m3 in range(8):
                m9 = m6 | (m3 << 6)
                u5 = m3 & 1
                u15 = (m3 >> 1) & 1
                u20 = (m3 >> 2) & 1
                avail = 4 if u5 else 5
                bn = best_no14[m9]
                bw = best_w14[m9]
                beo = best_eo_no14[m9]
                if not u15 and not u20:
                    cands = ((avail * e0, avail * o0),)
                elif u15 and not u20:
                    cands = [((avail - 1) * e0 + de, (avail - 1) * o0 + do) for de, do in o1]
                elif not u15 and u20:
                    cands = [((avail - 1) * e0 + de, (avail - 1) * o0 + do) for de, do in o2]
                else:
                    cands = [((avail - 1) * e0 + de, (avail - 1) * o0 + do) for de, do in o3]
                    cands.extend(
                        ((avail - 2) * e0 + de1 + de2, (avail - 2) * o0 + do1 + do2)
                        for de1, do1 in o1
                        for de2, do2 in o2
                    )
                for te, to in cands:
                    tot = te + to
                    if tot < bn:
                        bn = tot
                        beo = (te, to)
                    elif tot == bn and abs(te - to) > abs(beo[0] - beo[1]):
                        beo = (te, to)
                    v14 = 6 * te + 7 * to if te >= to else 7 * te + 6 * to
                    if v14 < bw:
                        bw = v14
                best_no14[m9] = bn
                best_w14[m9] = bw
                best_eo_no14[m9] = beo

    return best_no14, best_w14, best_eo_no14


def check_s11_kill_test(best_no14, best_w14, best_eo_no14, minimax_ub=Fraction(6864, 27720)):
    """Verify all 2048 single-side S_11 minima, SHA-256 match with s11_asc_2048.txt,
    half-coverage survival counts, minimax & pooled optima, and direct Z/27720Z witness."""
    # C9 bit order: 0:2, 1:3, 2:6, 3:8, 4:9, 5:18, 6:5, 7:15, 8:20
    # S_11 ascending: [2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20]
    asc_c9_bit = {0: 0, 1: 1, 2: 6, 3: 2, 4: 3, 5: 4, 8: 7, 9: 5, 10: 8}
    D = 27720
    table_asc = []
    for mask_asc in range(2048):
        m9 = 0
        for b_asc, b_c9 in asc_c9_bit.items():
            if (mask_asc >> b_asc) & 1:
                m9 |= (1 << b_c9)
        u11 = (mask_asc >> 6) & 1
        u14 = (mask_asc >> 7) & 1
        num2520 = best_w14[m9] if u14 else 7 * best_no14[m9]
        holes = (10 * num2520) if u11 else (11 * num2520)
        table_asc.append(holes)

    serialized = "".join("%d\n" % h for h in table_asc).encode("ascii")
    calc_sha = hashlib.sha256(serialized).hexdigest()
    expected_sha = "aa891ffa256b031e9450bbc955518f2748f11a22d328586c81438eb013571424"
    require(calc_sha == expected_sha, "S11 2048-table SHA-256 mismatch: %s != %s" % (calc_sha, expected_sha))

    disk_path = os.path.join(SCRIPT_DIR, "s11_asc_2048.txt")
    with open(disk_path, "rb") as f:
        disk_sha = hashlib.sha256(f.read()).hexdigest()
    require(disk_sha == calc_sha, "on-disk s11_asc_2048.txt SHA-256 mismatch")

    cnt_le50 = 0
    cnt_lt50 = 0
    cnt_le40 = 0
    cnt_le35 = 0
    min_max_holes = D + 1
    min_sum_holes = 2 * D + 1
    for mA in range(2048):
        mB = 2047 ^ mA
        uA = table_asc[mA]
        uB = table_asc[mB]
        mx = uA if uA >= uB else uB
        sm = uA + uB
        if mx * 2 <= D:
            cnt_le50 += 1
        if mx * 2 < D:
            cnt_lt50 += 1
        if mx * 5 <= 2 * D:
            cnt_le40 += 1
        if mx * 20 <= 7 * D:
            cnt_le35 += 1
        if mx < min_max_holes:
            min_max_holes = mx
        if sm < min_sum_holes:
            min_sum_holes = sm

    min_max_frac = Fraction(min_max_holes, D)
    min_avg_frac = Fraction(min_sum_holes, 2 * D)
    require(min_max_frac <= minimax_ub,
            "S11 minimax %s (%.6f) exceeds target UB %s (%.6f)"
            % (min_max_frac, float(min_max_frac), minimax_ub, float(minimax_ub)))
    require(cnt_le50 == 1218 and cnt_lt50 == 1206 and cnt_le40 == 790 and cnt_le35 == 510,
            "unexpected S11 survival counts: %d/%d/%d/%d" % (cnt_le50, cnt_lt50, cnt_le40, cnt_le35))
    require(table_asc[1681] == 6864 and table_asc[366] == 6720,
            "unexpected minimax mask 1681/366 holes: %d/%d" % (table_asc[1681], table_asc[366]))
    require(table_asc[1233] == 7020 and table_asc[814] == 6160,
            "unexpected pooled mask 1233/814 holes: %d/%d" % (table_asc[1233], table_asc[814]))

    asym_wins = 0
    for m9 in range(512):
        te, to = best_eo_no14[m9]
        naive14 = 6 * te + 7 * to if te >= to else 7 * te + 6 * to
        if best_w14[m9] < naive14:
            asym_wins += 1
    require(asym_wins == 10, "expected 10 strict 14-asymmetry sacrifice cases out of 512, got %d" % asym_wins)

    # Direct Z/27720Z witness replay
    wit_A = ((2, 0), (8, 1), (18, 9), (20, 15), (14, 1))
    wit_B = ((3, 0), (5, 0), (6, 4), (9, 2), (15, 11), (11, 0))
    require(set(q for q, _ in wit_A).isdisjoint(q for q, _ in wit_B), "minimax witness overlap")
    for label, wit, exp_holes in (("A", wit_A, 6864), ("B", wit_B, 6720)):
        cov = bytearray(D)
        for q, r in wit:
            require(is_prime(2 * q + 1), "non-admissible q=%d" % q)
            cov[r::q] = b"\x01" * ((D - 1 - r) // q + 1)
        holes = cov.count(0)
        require(holes == exp_holes, "minimax witness %s holes %d != %d" % (label, holes, exp_holes))

    print("[#273 S11] 2048 splits exact (sha256=%s...): <=50%%=%d, <50%%=%d, minimax=%s (%.6f), avg=%s (%.6f), strict-14-asym=%d/512 [VERIFIED]"
          % (calc_sha[:12], cnt_le50, cnt_lt50, min_max_frac, float(min_max_frac),
             min_avg_frac, float(min_avg_frac), asym_wins))
    return {
        "S11_PASS_LE50": cnt_le50,
        "S11_PASS_LT50": cnt_lt50,
        "S11_PASS_LE40": cnt_le40,
        "S11_PASS_LE35": cnt_le35,
        "S11_MINIMAX_FRAC": str(min_max_frac),
        "S11_MINIMAX_PCT": "%.6f" % (100.0 * float(min_max_frac)),
        "S11_POOLED_AVG_FRAC": str(min_avg_frac),
        "S11_POOLED_AVG_PCT": "%.6f" % (100.0 * float(min_avg_frac)),
        "S11_14_ASYM_WINS": asym_wins,
        "S11_TABLE_SHA256": calc_sha,
    }


def check_core10_pwl_unsat(best_no14, best_w14, target_ub=Fraction(1, 1)):
    """Exact scaled-integer CORE10(14)-PWL UNSAT certificates for 6 smooth LCMs up to L = 10,090,080."""
    c10_q = (2, 3, 6, 8, 9, 18, 5, 15, 20, 14)
    c10_index = {q: i for i, q in enumerate(c10_q)}
    cov_2520 = [
        2520 - (best_w14[m & 511] if (m >> 9) & 1 else 7 * best_no14[m & 511])
        for m in range(1024)
    ]

    def exact_core10_ub(L):
        require(L % 2 == 0, "L=%d must be even" % L)
        M = L // 2
        qs = [q for q in divisors(M) if q >= 2 and is_prime(2 * q + 1)]
        amask = 0
        for q in qs:
            idx = c10_index.get(q)
            if idx is not None:
                amask |= (1 << idx)
        has14 = bool((amask >> 9) & 1)
        primes_core = (2, 3, 5, 7) if has14 else (2, 3, 5)

        # Common integer denominator S = lcm(2520, M) makes EVERY term an exact integer!
        S = lcm_int(2520, M)
        step_2520 = S // 2520

        # Group remainder moduli by smooth part d, keeping exact integer sum of (S // m)
        # Wait: term is (1/m) * min(u, 1/d) = (1/m) * min(u_int / S, (S // d) / S) = (1/S) * min(u_int, S // d) / m
        # Better: scale EVERYTHING by S_full = S * lcm_m where lcm_m | M, wait:
        # Since d * m = q | M | S, notice S / (d * m) is an INTEGER, AND S / m is an INTEGER, AND (S / 2520) is an INTEGER!
        # WAIT: min(u, 1/d) / m = min(u_2520 / 2520, 1/d) / m!
        # Multiply by DEN = 2520 * M:
        #   - c = c_2520 / 2520  ->  c_scaled = c_2520 * M
        #   - u = (2520 - c_2520) / 2520 -> u / m scaled by DEN is (2520 - c_2520) * (M // m) (EXACT INTEGER!)
        #   - (1 / d) / m scaled by DEN is 2520 * (M // (d * m)) = 2520 * (M // q) (EXACT INTEGER!)
        #   - At breakpoint c = 1 - 1/d (so u = 1/d), DEN * c = 2520 * (M - M // d) (EXACT INTEGER since d | M!)
        #   - And (1/m) * min(u, 1/d) scaled by DEN is:
        #     At u = 1/d_bp (so u_scaled_M = M // d_bp): min(M // d_bp, M // d) * (2520 // ?)
        #     Simply scale EVERY value by DEN = 2520 * M, with u_int = u * DEN_u where DEN_u = M * 2520:
        #     Check: for any u = num / den with den | 2520 * M:
        #     Wait: d | M and 2520 divides lcm(2520, M) = S!
        #     So EVERY breakpoint u = 1/d has S * u = S // d (EXACT INTEGER!),
        #     AND EVERY c_2520 has S * (1 - c_2520/2520) = (2520 - c_2520) * (S // 2520) (EXACT INTEGER!)!
        #     Now scale the objective f(c) by S_obj = S * M? No: for any term (1/m) * min(u, 1/d):
        #     S * min(u, 1/d) is an EXACT INTEGER, so dividing by m means scaling f(c) by S * m_lcm?
        #     Wait: m | M | S! Wait: if u = k / S, then (k / S) / m = k / (S * m), so scaling by S * M makes EVERY
        #     term EXACT INTEGER:
        #     f_int(u_S) = (S - u_S + hi_S) * M + sum_{(d, inv_m_M)} inv_m_M * min(u_S, S // d)
        #     where inv_m_M = sum (M // m) is an EXACT INTEGER!
        #     CHECK: divide f_int by (S * M):
        #       (S - u_S + hi_S) / S + sum (1/m) * min(u_S / S, 1/d) = c + hi + sum (1/m) * min(1 - c, 1/d)!!
        #     100% EXACT INTEGER ARITHMETIC, ZERO FRACTIONS IN THE INNER LOOP!!
        by_d = {}
        for q in qs:
            if q in c10_index and ((amask >> c10_index[q]) & 1):
                continue
            d, m = 1, q
            for p in primes_core:
                while m % p == 0:
                    d *= p
                    m //= p
            by_d[d] = by_d.get(d, 0) + (M // m)

        # Convert to list of (S // d, sum_M_over_m)
        d_items = sorted((S // d, coeff_m) for d, coeff_m in by_d.items())  # ascending by u_bp = S // d

        def eval_tail_int(u_S):
            acc = 0
            for u_bp, coeff_m in d_items:
                acc += coeff_m * (u_S if u_S < u_bp else u_bp)
            return acc

        bp_vals = [(S - u_bp, eval_tail_int(u_bp)) for u_bp, _ in d_items]
        bp_vals.sort()  # ascending by c_bp = S - u_bp
        tail_at_0 = eval_tail_int(S)

        mhi = {}
        sub = amask
        while True:
            mA = sub
            mB = amask ^ mA
            if mA <= mB:
                cA = cov_2520[mA]
                cB = cov_2520[mB]
                lo, hi = (cA, cB) if cA <= cB else (cB, cA)
                if hi > mhi.get(lo, -1):
                    mhi[lo] = hi
            if sub == 0:
                break
            sub = (sub - 1) & amask

        best_int = 0
        for lo_2520, hi_2520 in mhi.items():
            lo_S = lo_2520 * step_2520
            hi_S = hi_2520 * step_2520
            v0 = hi_S * M + tail_at_0
            if v0 > best_int:
                best_int = v0
            vlo = (lo_S + hi_S) * M + eval_tail_int(S - lo_S)
            if vlo > best_int:
                best_int = vlo
            for c_bp, tval in bp_vals:
                if c_bp >= lo_S:
                    break
                if c_bp > 0:
                    vb = (c_bp + hi_S) * M + tval
                    if vb > best_int:
                        best_int = vb

        return Fraction(best_int, 2 * S * M), len(qs)

    unsat_lcms = (1441440, 2162160, 2882880, 3603600, 5045040, 10090080)
    res = {}
    for L in unsat_lcms:
        ub, cnt = exact_core10_ub(L)
        require(ub < target_ub,
                "CORE10(14)-PWL L=%d exact UB %s (%.6f) >= target %s (%.6f)"
                % (L, ub, float(ub), target_ub, float(target_ub)))
        res[L] = (ub, cnt)

    ub_open, _ = exact_core10_ub(4324320)
    require(ub_open > Fraction(1, 1), "expected L=4324320 open under CORE10(14)-PWL, got %s" % ub_open)

    for L in (2882880, 3603600, 10090080):
        ub, cnt = res[L]
        print("[#273 CORE10(14)] L=%d (mods=%d): exact UB=%s (%.6f) < 1 [CERTIFIED UNSAT]"
              % (L, cnt, ub, float(ub)))
    print("[#273 CORE10(14)] Certified %d smooth LCMs UNSAT locally (inconclusive at L=4324320 UB=%.6f) [VERIFIED]"
          % (len(unsat_lcms), float(ub_open)))
    return {
        "CORE10_CERT_LCMS": len(unsat_lcms),
        "CORE10_L2882880_UB": str(res[2882880][0]),
        "CORE10_L2882880_FLOAT": "%.6f" % float(res[2882880][0]),
        "CORE10_L3603600_UB": str(res[3603600][0]),
        "CORE10_L3603600_FLOAT": "%.6f" % float(res[3603600][0]),
        "CORE10_L10090080_UB": str(res[10090080][0]),
        "CORE10_L10090080_FLOAT": "%.6f" % float(res[10090080][0]),
        "CORE10_L4324320_OPEN_FLOAT": "%.6f" % float(ub_open),
    }


# =============================================================================
# 3. EXACT REPLAY OF 34-MODULUS A=0% CHAMPION & JOINT BASE WITNESSES
# =============================================================================

def load_witness_file(filename):
    path = os.path.join(SCRIPT_DIR, filename)
    rows = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            s, q, r = map(int, line.split())
            rows.append((s, q, r))
    return rows


def verify_base_pair(rows, D, label, require_a_zero=False):
    seen_q = set()
    cov = [bytearray(D), bytearray(D)]
    cnt = [0, 0]
    sum_inv = [Fraction(0), Fraction(0)]
    q_sides = [set(), set()]
    for s, q, r in rows:
        require(s in (0, 1), "%s: invalid side %d" % (label, s))
        require(q >= 2 and D % q == 0, "%s: modulus q=%d does not divide D=%d" % (label, q, D))
        require(0 <= r < q, "%s: invalid residue %d mod %d" % (label, r, q))
        require(is_prime(2 * q + 1), "%s: 2*%d+1=%d is not prime" % (label, q, 2 * q + 1))
        require(q not in seen_q, "%s: duplicate/colliding modulus q=%d" % (label, q))
        seen_q.add(q)
        q_sides[s].add(q)
        cnt[s] += 1
        sum_inv[s] += Fraction(1, q)
        cov[s][r::q] = b"\x01" * ((D - 1 - r) // q + 1)
    uA = cov[0].count(0)
    uB = cov[1].count(0)
    if require_a_zero:
        require(uA == 0, "%s: expected exact uA=0 on D=%d, got %d uncovered" % (label, D, uA))
    return uA, uB, cnt[0], cnt[1], sum_inv[0], sum_inv[1], q_sides[0], q_sides[1]


def check_a0_champion(drop_a_modulus=None, inject_collision_q=None):
    rows_d1 = load_witness_file("champ_d1_a0.txt")
    rows_d2 = load_witness_file("champ_d2_a0.txt")

    if drop_a_modulus is not None:
        rows_d1 = [row for row in rows_d1 if not (row[0] == 0 and row[1] == drop_a_modulus)]
        rows_d2 = [row for row in rows_d2 if not (row[0] == 0 and row[1] == drop_a_modulus)]
    if inject_collision_q is not None:
        rows_d1 = list(rows_d1) + [(1, inject_collision_q, 0)]

    uA1, uB1, nA1, nB1, sA1, sB1, _, _ = verify_base_pair(rows_d1, 151200, "D1_A0", require_a_zero=True)
    require(nA1 == 34 and nB1 == 31 and uB1 == 51507,
            "D1_A0 unexpected counts: nA=%d nB=%d uB=%d" % (nA1, nB1, uB1))

    uA2, uB2, nA2, nB2, sA2, sB2, qA2, qB2 = verify_base_pair(rows_d2, 1663200, "D2_A0", require_a_zero=True)
    require(nA2 == 34 and nB2 == 81 and uB2 == 426667,
            "D2_A0 unexpected counts: nA=%d nB=%d uB=%d" % (nA2, nB2, uB2))

    # Independent audit of the head calculation’s exact 226,155 forced B base holes on D2
    s11_b = {5, 8, 11, 14, 15, 20}
    require(s11_b.issubset(qB2) and s11_b.isdisjoint(qA2), "expected S11_B={5,8,11,14,15,20} in B")
    sum_b_rest = sum((Fraction(1, q) for q in qB2 if q not in s11_b), Fraction(0))
    min_uB_frac = Fraction(13590, 27720) - sum_b_rest
    min_uB_holes = min_uB_frac * 1663200
    require(min_uB_holes.denominator == 1 and min_uB_holes.numerator == 226155,
            "expected exact 226155 forced B base holes on D2, got %s" % min_uB_holes)

    rows_bal = load_witness_file("base_d2_balanced.txt")
    uA_bal, uB_bal, _, _, _, _, _, _ = verify_base_pair(rows_bal, 1663200, "D2_BALANCED", require_a_zero=False)
    require(uA_bal == 196330 and uB_bal == 130552,
            "D2_BALANCED unexpected holes: %d, %d" % (uA_bal, uB_bal))

    rows_a85 = load_witness_file("base_d2_asym85.txt")
    uA_85, uB_85, _, _, _, _, _, _ = verify_base_pair(rows_a85, 1663200, "D2_ASYM85", require_a_zero=False)
    require(uA_85 == 1135 and uB_85 == 400209,
            "D2_ASYM85 unexpected holes: %d, %d" % (uA_85, uB_85))

    print("[#273 A=0%% CHAMP] D1=151200: A=%d mods (sum=%.6f) uA=0/151200 (0.000000%%), B=31 mods uB=%d/151200 (%.6f%%) [VERIFIED]"
          % (nA1, float(sA1), uB1, 100.0 * uB1 / 151200))
    print("[#273 A=0%% CHAMP] D2=1663200: uA=0, B=81 mods uB=%d/1663200 (%.6f%%); exact forced B holes >= %d/1663200 (%.6f%%) [VERIFIED]"
          % (uB2, 100.0 * uB2 / 1663200, min_uB_holes.numerator, 100.0 * float(min_uB_frac)))
    return {
        "A0_MODS_COUNT": nA1,
        "A0_SUM_INV_FLOAT": "%.6f" % float(sA1),
        "A0_D1_UB_HOLES": uB1,
        "A0_D1_UB_PCT": "%.6f" % (100.0 * uB1 / 151200),
        "A0_D2_UB_HOLES": uB2,
        "A0_D2_UB_PCT": "%.6f" % (100.0 * uB2 / 1663200),
        "A0_D2_FORCED_B_HOLES": min_uB_holes.numerator,
        "A0_D2_FORCED_B_PCT": "%.6f" % (100.0 * float(min_uB_frac)),
        "D2_BAL_UA_HOLES": uA_bal,
        "D2_BAL_UB_HOLES": uB_bal,
        "D2_BAL_AVG_PCT": "%.5f" % (50.0 * (uA_bal + uB_bal) / 1663200),
        "D2_ASYM85_UA_HOLES": uA_85,
        "D2_ASYM85_UB_HOLES": uB_85,
    }


# =============================================================================
# 4. INDEPENDENT EXACT AUDIT OF THE HEAD CALCULATION DIRECT + UNARY REMOVAL BOUND
# =============================================================================

def check_unary_audit(max_combined_loss=Fraction(2, 1)):
    """Exact rational audit of D + U(5..149) + tail(p > 150) < 2 on (parity, 2, 3) base,
    plus fan inequality |Z_p| > 2*i(p) for all primes 7 <= p <= 1000."""
    # 1. Exact Pierpont direct sum D over 0 <= a <= 20, 0 <= b <= 13 + exact geometric tail
    A_D, B_D = 20, 13
    D_fin = Fraction(0)
    pierpont_cnt = 0
    for a in range(A_D + 1):
        v2 = 1 << a
        for b in range(B_D + 1):
            q = v2 * (3 ** b)
            if q >= 2 and is_prime(2 * q + 1):
                D_fin += Fraction(1, q)
                pierpont_cnt += 1
    D_tail = Fraction(3, 2) * Fraction(1, 1 << A_D) + Fraction(1, 3 ** B_D)
    D_ub = D_fin + D_tail

    # 2. Exact integer-scaled 2D nested-rearrangement hinge bound for 5 <= p <= 149
    A_U, B_U = 11, 7
    primes_lo = [p for p in range(5, 150) if is_prime(p)]
    p2_num = [1 << (A_U - 1 - ia) for ia in range(A_U)] + [1]
    p3_num = [2 * (3 ** (B_U - 1 - ib)) for ib in range(B_U)] + [1]
    PROB_DEN = (1 << A_U) * (3 ** B_U)

    U_lo = Fraction(0)
    for p in primes_lo:
        if p == 5:
            th_num, th_den = 1, 1
        elif p in (7, 11, 13):
            th_num, th_den = (p + 1) // 2, p
        else:
            th_num, th_den = (p + 2) // 3, p

        # Scale W_SCALE = p^3 * (p - 1); exact k <= 3 for p <= 29, k <= 2 for p > 29
        p2 = p * p
        p3 = p2 * p
        pm1 = p - 1
        if p <= 29:
            W_SCALE = p3 * pm1
            w_k1, w_k2, w_k3, w_tail = p2 * pm1, p * pm1, pm1, 1
        else:
            W_SCALE = p2 * pm1
            w_k1, w_k2, w_k3, w_tail = p * pm1, pm1, 0, 1

        val = [[0] * (B_U + 1) for _ in range(A_U + 1)]
        for a in range(A_U + 1):
            v2 = 1 << a
            row = val[a]
            prev_row = val[a - 1] if a > 0 else None
            for b in range(B_U + 1):
                base_23 = 2 * v2 * (3 ** b)
                w = w_tail
                if is_prime(base_23 * p + 1):
                    w += w_k1
                if is_prime(base_23 * p2 + 1):
                    w += w_k2
                if w_k3 and is_prime(base_23 * p3 + 1):
                    w += w_k3
                if a > 0:
                    w += prev_row[b]
                if b > 0:
                    w += row[b - 1]
                if a > 0 and b > 0:
                    w -= prev_row[b - 1]
                row[b] = w

        tail_ab = Fraction(1, pm1) * (Fraction(3, 2) * Fraction(1, 1 << A_U) + Fraction(1, 3 ** B_U))
        best_p = None
        for s_num in (0, 2, 4, 5, 6, 7, 8, 9):
            b0_num = th_num * s_num
            b0_den = th_den * 10
            thresh_scaled = b0_num * W_SCALE
            num_acc = 0
            for ia in range(A_U + 1):
                p2v = p2_num[ia]
                row = val[ia]
                for ib in range(B_U + 1):
                    diff = row[ib] * b0_den - thresh_scaled
                    if diff > 0:
                        num_acc += p2v * p3_num[ib] * diff
            eh = Fraction(num_acc, PROB_DEN * W_SCALE * b0_den) + tail_ab
            ub = eh / Fraction(th_num * (10 - s_num), b0_den)
            if best_p is None or ub < best_p:
                best_p = ub
        U_lo += best_p

    # 3. Exact rational primality-free infinite tail for ALL primes p > 150 (b0 = 1/4, theta >= 1/3)
    IA_T, IB_T = 24, 15
    max_k = 2 * (IA_T + 1) * (IB_T + 1)
    h_even = [Fraction(0)] * (max_k + 1)
    acc = Fraction(0)
    for k in range(75, max_k + 1):
        acc += Fraction(1, 2 * k)
        h_even[k] = acc

    denom_tail = Fraction(1, 12)
    tail_hi_fin = Fraction(0)
    for ia in range(IA_T + 1):
        p2v = Fraction(1, 1 << (ia + 1))
        for ib in range(IB_T + 1):
            M = (ia + 1) * (ib + 1)
            k_hi = 2 * M - 1
            if k_hi < 75:
                continue
            p3v = Fraction(2, 3 ** (ib + 1))
            s = M * h_even[k_hi] - Fraction(k_hi - 74, 4)
            tail_hi_fin += p2v * p3v * s / denom_tail

    def geom_sq_tail(K, r):
        omr = 1 - r
        num = (K + 1) ** 2 * omr * omr + (2 * K + 3) * r * omr + r * (1 + r)
        return (r ** K) * num / (omr ** 3)

    s2_all = geom_sq_tail(0, Fraction(1, 2))
    s3_all = geom_sq_tail(0, Fraction(1, 3))
    s2_tail = geom_sq_tail(IA_T + 1, Fraction(1, 2))
    s3_tail = geom_sq_tail(IB_T + 1, Fraction(1, 3))
    tail_hi = tail_hi_fin + 16 * (s2_tail * s3_all + s2_all * s3_tail)

    combined = D_ub + U_lo + tail_hi
    surviving_full_z = (2 - combined) / 2
    require(combined < max_combined_loss,
            "audit combined loss %s (%.6f) >= %s (%.6f)"
            % (combined, float(combined), max_combined_loss, float(max_combined_loss)))
    require(surviving_full_z > Fraction(8, 1000),
            "surviving full-Z measure %.6f <= 0.008" % float(surviving_full_z))

    # Verify fan inequality |Z_p| > 2 * i(p) for all primes 7 <= p <= 1000
    i_count = 1
    for p in range(7, 1001):
        if is_prime(p):
            z_min = (p + 1) // 2 if p in (7, 11, 13) else (2 * p) // 3 + 1
            require(z_min > 2 * i_count, "fan inequality failed at p=%d: |Z_p|=%d <= 2*i(p)=%d"
                    % (p, z_min, 2 * i_count))
            i_count += 1

    print("[#273 UNARY AUDIT] D<=%.6f (%d Pierpont), U(5..149)<=%.6f, tail(p>150)<=%.6f => combined=%.6f < 2, surv=%.6f > 0.008 [VERIFIED]"
          % (float(D_ub), pierpont_cnt, float(U_lo), float(tail_hi), float(combined), float(surviving_full_z)))
    return {
        "AUDIT_PIERPONT_D_FLOAT": "%.6f" % float(D_ub),
        "AUDIT_UNARY_U_FLOAT": "%.6f" % float(U_lo),
        "AUDIT_TAIL_P150_FLOAT": "%.6f" % float(tail_hi),
        "AUDIT_COMBINED_LOSS_FLOAT": "%.6f" % float(combined),
        "AUDIT_SURVIVING_Z_FLOAT": "%.6f" % float(surviving_full_z),
    }


def run_all_checks():
    best_no14, best_w14, best_eo_no14 = precompute_core10_table()
    consts = {}
    consts.update(check_s11_kill_test(best_no14, best_w14, best_eo_no14))
    consts.update(check_core10_pwl_unsat(best_no14, best_w14))
    consts.update(check_a0_champion())
    consts.update(check_unary_audit())
    return consts


def run_planted_fault(fault_name):
    if fault_name == "s11_tight_minimax":
        b0, b14, beo = precompute_core10_table()
        check_s11_kill_test(b0, b14, beo, minimax_ub=Fraction(6863, 27720))
    elif fault_name == "core10_tight_ub":
        b0, b14, _ = precompute_core10_table()
        check_core10_pwl_unsat(b0, b14, target_ub=Fraction(99, 100))
    elif fault_name == "a0_drop_modulus":
        check_a0_champion(drop_a_modulus=2)
    elif fault_name == "a0_inject_collision":
        check_a0_champion(inject_collision_q=2)
    else:
        print("VIOLATION: unknown planted fault %s" % fault_name, file=sys.stderr)
        raise SystemExit(VIOLATION_CODE)


def run_self_test():
    script_path = os.path.abspath(__file__)
    faults = ["s11_tight_minimax", "core10_tight_ub", "a0_drop_modulus", "a0_inject_collision"]
    for fname in faults:
        proc = subprocess.run(
            [sys.executable, script_path, "--plant-fault", fname],
            capture_output=True,
            text=True,
        )
        require(proc.returncode == VIOLATION_CODE,
                "self-test fault %s exited %d instead of %d" % (fname, proc.returncode, VIOLATION_CODE))
        require("VIOLATION:" in proc.stderr,
                "self-test fault %s missing VIOLATION: in stderr" % fname)
    run_all_checks()
    print("CONTROL_OK")


def write_constants_file(out_path, consts):
    script_abs = os.path.abspath(__file__)
    with open(script_abs, "rb") as f:
        script_sha = hashlib.sha256(f.read()).hexdigest()
    payload = {
        "script": os.path.basename(script_abs),
        "script_sha256": script_sha,
        "constants": consts,
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2, sort_keys=True)
        f.write("\n")


def main():
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdős #273 parity cross-check.")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-fault self-test.")
    parser.add_argument("--plant-fault", type=str, default=None, help="Internal hook to run a single planted fault.")
    parser.add_argument("--write-constants", nargs="?", const="constants.json", default=None,
                        help="Write constants.json manifest alongside script.")
    args = parser.parse_args()

    if args.plant_fault is not None:
        run_planted_fault(args.plant_fault)
        return

    if args.self_test:
        run_self_test()
        return

    consts = run_all_checks()
    if args.write_constants is not None:
        out_path = args.write_constants
        if not os.path.isabs(out_path):
            out_path = os.path.join(SCRIPT_DIR, out_path)
        write_constants_file(out_path, consts)
        print("Wrote constants manifest: %s (%d entries)" % (out_path, len(consts)))
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
