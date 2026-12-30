#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for Erdős #273 layouts.

Uses exact integer and rational arithmetic only (Python 3 standard library).
Verifies:
  1. Selfridge-style 12-row p >= 3 covering system (M = 360, exact 0/360 uncovered).
  2. 16-row exact Class-O covering Q_O^{16} (M_O = 4320, exact 0/4320
     uncovered on odd integers 2n+1, distinct m_i = 2*q_i with p_i = 2*q_i + 1 >= 5
     deterministically prime, no q divisible by a prime >= 7 or by 25).
  3. Exact admissible budgets sum(1/q) for M = 55,440 and M = 1,663,200, plus exact
     {2,3}-smooth depletion of Q \\ Q_O^{16} (q = 8 is the only remaining {2,3}-smooth divisor of 1,663,200).
  4. Exact deterministic greedy layout and exact integer 1D tight h-cut
     upper bound for Q \\ Q_O^{16} on M = 55,440 over fresh primes 13 <= p <= 101.

Usage:
  python3 verify.py                  # Run full verification and emit constants.json
  python3 verify.py --no-write       # Run full verification without writing files
  python3 verify.py --self-test      # Planted failure (exit 10) + CONTROL_OK check
  python3 verify.py --self-test-fail # Direct planted violation -> exit 10 + VIOLATION:
"""

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
import subprocess
import sys


VIOLATION_EXIT_CODE = 10


class VerificationViolation(Exception):
    """Structured domain violation raised by real verification functions."""


def is_prime_u64(n):
    """Deterministic Miller-Rabin primality test exact for all 0 <= n < 2^64."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(1, s):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def divisors_of(n):
    """Return sorted list of all positive divisors of n."""
    small = []
    large = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            small.append(d)
            if d * d != n:
                large.append(n // d)
        d += 1
    return small + large[::-1]


def primes_in_range(lo, hi):
    """Return all primes p with lo <= p <= hi."""
    return [p for p in range(lo, hi + 1) if is_prime_u64(p)]


SELFRIDGE_P3_ROWS = [
    (2, 1),
    (4, 0),
    (6, 0),
    (10, 0),
    (12, 2),
    (18, 10),
    (30, 22),
    (36, 22),
    (40, 38),
    (60, 34),
    (72, 34),
    (180, 106),
]

# 16-row exact Class-O covering Q_O^{16}: pairs (q, b) covering Z / 4320 Z,
# corresponding to full-Z congruences x == 2*b + 1 (mod 2*q) with p = 2*q + 1 >= 5 prime.
QO16_PAIRS = [
    (2, 0),
    (3, 1),
    (6, 3),
    (9, 5),
    (18, 11),
    (36, 17),
    (48, 23),
    (54, 35),
    (90, 17),
    (96, 47),
    (120, 83),
    (135, 134),
    (216, 179),
    (270, 215),
    (288, 287),
    (1080, 971),
]


def verify_covering_system(name, rows, period, min_prime, expected_uncov_num):
    """Verify distinct moduli m_i = p_i - 1 (p_i >= min_prime prime) and exact residue count mod period."""
    seen_moduli = set()
    sum_inv = Fraction(0, 1)
    covered = bytearray(period)

    for m, a in rows:
        if m <= 0:
            raise VerificationViolation(f"{name}: non-positive modulus m={m}")
        if not (0 <= a < m):
            raise VerificationViolation(f"{name}: residue a={a} out of range [0, {m})")
        if m in seen_moduli:
            raise VerificationViolation(f"{name}: duplicate modulus m={m}")
        seen_moduli.add(m)
        p = m + 1
        if p < min_prime:
            raise VerificationViolation(f"{name}: prime p={p} below minimum {min_prime}")
        if not is_prime_u64(p):
            raise VerificationViolation(f"{name}: m+1={p} is composite for m={m}")
        if period % m != 0:
            raise VerificationViolation(f"{name}: modulus m={m} does not divide period={period}")
        sum_inv += Fraction(1, m)
        for x in range(a, period, m):
            covered[x] = 1

    uncov = period - sum(covered)
    if uncov != expected_uncov_num:
        raise VerificationViolation(
            f"{name}: uncovered count {uncov}/{period} != expected {expected_uncov_num}/{period}"
        )
    return {
        "name": name,
        "rows": len(rows),
        "period": period,
        "max_prime": max(m + 1 for m, _ in rows),
        "uncovered_count": uncov,
        "uncovered_frac": Fraction(uncov, period),
        "sum_inv": sum_inv,
    }


def verify_qo16_class_o(pairs, period=4320, expected_uncov_num=0):
    """Verify Q_O^{16} both on Z/4320Z (moduli q_i, p_i=2*q_i+1>=5) and on Z/8640Z (full-Z odd half)."""
    seen_q = set()
    sum_inv_q = Fraction(0, 1)
    covered_q = bytearray(period)
    full_z_rows = []

    for q, b in pairs:
        if q < 2:
            raise VerificationViolation(f"QO16: invalid q={q} < 2")
        if not (0 <= b < q):
            raise VerificationViolation(f"QO16: residue b={b} out of range [0, {q})")
        if q in seen_q:
            raise VerificationViolation(f"QO16: duplicate q={q}")
        seen_q.add(q)
        p = 2 * q + 1
        if p < 5 or not is_prime_u64(p):
            raise VerificationViolation(f"QO16: 2*q+1={p} is not prime >= 5 for q={q}")
        if period % q != 0:
            raise VerificationViolation(f"QO16: q={q} does not divide period={period}")
        # Verify 5-smoothness with zero factor of 25 and zero prime >= 7
        rem = q
        for pf in (2, 3):
            while rem % pf == 0:
                rem //= pf
        if rem % 25 == 0:
            raise VerificationViolation(f"QO16: q={q} divisible by 25")
        if rem % 5 == 0:
            rem //= 5
        if rem != 1:
            raise VerificationViolation(f"QO16: q={q} has prime factor >= 7 (residual {rem})")

        sum_inv_q += Fraction(1, q)
        for n in range(b, period, q):
            covered_q[n] = 1
        full_z_rows.append((2 * q, (2 * b + 1) % (2 * q)))

    uncov_q = period - sum(covered_q)
    if uncov_q != expected_uncov_num:
        raise VerificationViolation(
            f"QO16: Class-O uncovered count {uncov_q}/{period} != expected {expected_uncov_num}/{period}"
        )

    # Also verify full-Z odd-half equivalence: all odd residues covered, all even residues open.
    full_res = verify_covering_system(
        "QO16_full_Z_odd_half",
        full_z_rows,
        2 * period,
        min_prime=5,
        expected_uncov_num=period + expected_uncov_num,
    )
    return {
        "rows": len(pairs),
        "period": period,
        "max_q": max(q for q, _ in pairs),
        "max_prime": max(2 * q + 1 for q, _ in pairs),
        "uncovered_count": uncov_q,
        "sum_inv_q": sum_inv_q,
        "full_z_sum_inv_m": full_res["sum_inv"],
    }


def verify_budgets_and_23_depletion(qo16_set):
    """Compute exact admissible budgets for M=55440 and M=1663200 and {2,3}-smooth depletion of Q\\QO16."""
    divs_55440 = divisors_of(55440)
    adm_55440 = [q for q in divs_55440 if q >= 2 and is_prime_u64(2 * q + 1)]
    budget_55440 = sum((Fraction(1, q) for q in adm_55440), Fraction(0, 1))

    divs_1663200 = divisors_of(1663200)
    adm_1663200 = [q for q in divs_1663200 if q >= 2 and is_prime_u64(2 * q + 1)]
    budget_1663200 = sum((Fraction(1, q) for q in adm_1663200), Fraction(0, 1))

    comp_1663200 = [q for q in adm_1663200 if q not in qo16_set]
    budget_comp_1663200 = sum((Fraction(1, q) for q in comp_1663200), Fraction(0, 1))

    def is_23_smooth(x):
        while x % 2 == 0:
            x //= 2
        while x % 3 == 0:
            x //= 3
        return x == 1

    smooth23_comp = [q for q in comp_1663200 if is_23_smooth(q)]
    smooth23_below_81 = [q for q in smooth23_comp if q < 81]
    if smooth23_below_81 != [8]:
        raise VerificationViolation(
            f"23_depletion: expected unique {{2,3}}-smooth q<81 to be [8], got {smooth23_below_81}"
        )
    smooth23_sum = sum((Fraction(1, q) for q in smooth23_comp), Fraction(0, 1))
    if not (budget_comp_1663200 < Fraction(1, 1)):
        raise VerificationViolation(
            f"comp_budget: expected Q\\QO16 budget on 1.66M < 1, got {budget_comp_1663200}"
        )

    return {
        "adm_55440_count": len(adm_55440),
        "budget_55440": budget_55440,
        "adm_1663200_count": len(adm_1663200),
        "budget_1663200": budget_1663200,
        "comp_1663200_count": len(comp_1663200),
        "budget_comp_1663200": budget_comp_1663200,
        "smooth23_comp_1663200": smooth23_comp,
        "smooth23_comp_sum": smooth23_sum,
    }


def verify_exact_1d_hcut_55440(qo16_set, min_required_deficit=1):
    """Exact deterministic greedy layout and 1D tight h-cut on M=55,440 for Q \\ Q_O^{16}."""
    M = 55440
    divs = divisors_of(M)
    mods = [q for q in divs if q >= 2 and q not in qo16_set and is_prime_u64(2 * q + 1)]

    alive = bytearray(b"\x01") * M
    rem = M
    for q in mods:
        if rem == 0:
            break
        counts = [0] * q
        for x in range(M):
            if alive[x]:
                counts[x % q] += 1
        best_a = 0
        best_c = -1
        for a, c in enumerate(counts):
            if c > best_c:
                best_c = c
                best_a = a
        if best_c > 0:
            for x in range(best_a, M, q):
                if alive[x]:
                    alive[x] = 0
                    rem -= 1

    holes = [x for x in range(M) if alive[x]]
    U = len(holes)
    if U != rem:
        raise VerificationViolation(f"hcut_55440: internal hole count mismatch {U} != {rem}")

    # Exact B_d = max_a |{x in holes : x % d == a}| for all d | M
    B_map = {}
    for d in divs:
        cnt = [0] * d
        for x in holes:
            cnt[x % d] += 1
        B_map[d] = max(cnt)

    fresh_primes = [p for p in primes_in_range(13, 101) if M % p != 0]
    total_1d_bound = 0
    per_prime = {}
    for p in fresh_primes:
        Bp = sorted(
            (B_map[d] for d in divs if (p * d) not in qo16_set and is_prime_u64(2 * p * d + 1)),
            reverse=True,
        )
        sum_all = sum(Bp)
        pref = 0
        best_xp = U + 1
        for h in range(p):
            if h < len(Bp):
                val = (sum_all - pref) // (p - h)
                pref += Bp[h]
            else:
                val = 0
            if val < best_xp:
                best_xp = val
        per_prime[p] = best_xp
        total_1d_bound += best_xp

    deficit = U - total_1d_bound
    if deficit < min_required_deficit:
        raise VerificationViolation(
            f"hcut_55440: deficit {deficit} < required {min_required_deficit} "
            f"(U={U}, sum_1d_hcut={total_1d_bound})"
        )

    return {
        "M": M,
        "mods_count": len(mods),
        "U": U,
        "uncov_frac": Fraction(U, M),
        "sum_1d_hcut_13_101": total_1d_bound,
        "hcut_ratio": Fraction(total_1d_bound, U),
        "deficit": deficit,
        "per_prime_13_17_19": {p: per_prime[p] for p in (13, 17, 19)},
    }


def run_all_checks():
    """Execute all exact mathematical checks and return structured verified dictionary."""
    selfridge = verify_covering_system(
        "Selfridge_p3", SELFRIDGE_P3_ROWS, period=360, min_prime=3, expected_uncov_num=0
    )
    qo16 = verify_qo16_class_o(QO16_PAIRS, period=4320, expected_uncov_num=0)
    qo16_set = {q for q, _ in QO16_PAIRS}
    budgets = verify_budgets_and_23_depletion(qo16_set)
    hcut55 = verify_exact_1d_hcut_55440(qo16_set, min_required_deficit=1)
    return {
        "selfridge": selfridge,
        "qo16": qo16,
        "budgets": budgets,
        "hcut55": hcut55,
    }


def build_constants_dict(results, script_path):
    """Build single-source-of-truth constants.json dictionary."""
    with open(script_path, "rb") as f:
        script_sha = hashlib.sha256(f.read()).hexdigest()

    sr = results["selfridge"]
    qo = results["qo16"]
    bg = results["budgets"]
    hc = results["hcut55"]

    return {
        "script": os.path.basename(script_path),
        "script_sha256": script_sha,
        "selfridge_rows": str(sr["rows"]),
        "selfridge_period": str(sr["period"]),
        "selfridge_max_prime": str(sr["max_prime"]),
        "selfridge_sum_inv_exact": f"{sr['sum_inv'].numerator}/{sr['sum_inv'].denominator}",
        "selfridge_sum_inv_float": f"{float(sr['sum_inv']):.6f}",
        "qo16_rows": str(qo["rows"]),
        "qo16_period": str(qo["period"]),
        "qo16_max_q": str(qo["max_q"]),
        "qo16_max_prime": str(qo["max_prime"]),
        "qo16_sum_inv_q_exact": f"{qo['sum_inv_q'].numerator}/{qo['sum_inv_q'].denominator}",
        "qo16_sum_inv_q_float": f"{float(qo['sum_inv_q']):.6f}",
        "qo16_full_z_sum_inv_m_float": f"{float(qo['full_z_sum_inv_m']):.6f}",
        "adm_55440_count": str(bg["adm_55440_count"]),
        "budget_55440_float": f"{float(bg['budget_55440']):.6f}",
        "adm_1663200_count": str(bg["adm_1663200_count"]),
        "budget_1663200_float": f"{float(bg['budget_1663200']):.6f}",
        "comp_1663200_count": str(bg["comp_1663200_count"]),
        "budget_comp_1663200_float": f"{float(bg['budget_comp_1663200']):.6f}",
        "smooth23_comp_count": str(len(bg["smooth23_comp_1663200"])),
        "smooth23_comp_sum_float": f"{float(bg['smooth23_comp_sum']):.6f}",
        "hcut55_mods_count": str(hc["mods_count"]),
        "hcut55_U": str(hc["U"]),
        "hcut55_uncov_pct": f"{100.0 * float(hc['uncov_frac']):.4f}%",
        "hcut55_sum_1d": str(hc["sum_1d_hcut_13_101"]),
        "hcut55_ratio_pct": f"{100.0 * float(hc['hcut_ratio']):.4f}%",
        "hcut55_deficit": str(hc["deficit"]),
    }


def run_planted_failure():
    """Run one direct planted violation through the real verifier and exit 10."""
    dropped_qo16 = QO16_PAIRS[:-1]  # Drop (1080, 971) -> leaves uncovered Class-O holes
    try:
        verify_qo16_class_o(dropped_qo16, period=4320, expected_uncov_num=0)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_drop_qo16_row -> {exc}")
        return VIOLATION_EXIT_CODE
    print("ERROR: planted violation unexpectedly passed!")
    return 1


def run_self_test(script_path):
    """Direction-aware self-test: verify planted failures exit 10 + VIOLATION: and control exits 0 + CONTROL_OK."""
    # 1. Subprocess check: --self-test-fail MUST exit with dedicated code 10 and emit VIOLATION:
    proc = subprocess.run(
        [sys.executable, script_path, "--self-test-fail"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != VIOLATION_EXIT_CODE or "VIOLATION:" not in proc.stdout:
        print(
            f"SELF_TEST_ERROR: expected exit {VIOLATION_EXIT_CODE} + VIOLATION:, "
            f"got exit {proc.returncode}, stdout={proc.stdout!r}, stderr={proc.stderr!r}"
        )
        return 1

    # 2. Direct in-process check: composite prime p=2*4+1=9 MUST fail verify_qo16_class_o
    mutated_composite = [(4, 0)] + QO16_PAIRS[1:]
    try:
        verify_qo16_class_o(mutated_composite, period=4320, expected_uncov_num=0)
        print("SELF_TEST_ERROR: composite q=4 unexpectedly passed verify_qo16_class_o")
        return 1
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_composite_q4 -> {exc}")

    # 3. Direct in-process check: impossible deficit threshold MUST fail verify_exact_1d_hcut_55440
    qo16_set = {q for q, _ in QO16_PAIRS}
    try:
        verify_exact_1d_hcut_55440(qo16_set, min_required_deficit=55440)
        print("SELF_TEST_ERROR: impossible deficit threshold unexpectedly passed")
        return 1
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_impossible_deficit -> {exc}")

    # 4. Positive control: restore exact unmutated inputs and verify ALL checks pass
    results = run_all_checks()
    if results["qo16"]["uncovered_count"] != 0 or results["selfridge"]["uncovered_count"] != 0:
        print("SELF_TEST_ERROR: positive control did not hit exact 0 uncovered")
        return 1
    print("CONTROL_OK")
    return 0


def main():
    parser = argparse.ArgumentParser(description="Gate-0 deterministic verifier for Erdos #273 Compute Packet")
    parser.add_argument("--self-test", action="store_true", help="Run planted failures + CONTROL_OK")
    parser.add_argument("--self-test-fail", action="store_true", help="Run planted failure -> exit 10")
    parser.add_argument("--no-write", action="store_true", help="Do not write constants.json")
    args = parser.parse_args()

    script_path = os.path.abspath(__file__)

    if args.self_test_fail:
        sys.exit(run_planted_failure())
    if args.self_test:
        sys.exit(run_self_test(script_path))

    try:
        results = run_all_checks()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        sys.exit(VIOLATION_EXIT_CODE)

    consts = build_constants_dict(results, script_path)
    if not args.no_write:
        out_path = os.path.join(os.path.dirname(script_path), "constants.json")
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(consts, f, indent=2, sort_keys=True)
            f.write("\n")

    sr = results["selfridge"]
    qo = results["qo16"]
    bg = results["budgets"]
    hc = results["hcut55"]

    print("LAYOUTS: PASS")
    print(
        f"  Selfridge p>=3 : rows={sr['rows']} period={sr['period']} max_p={sr['max_prime']} "
        f"uncov={sr['uncovered_count']}/{sr['period']} "
        f"sum_inv={sr['sum_inv']} ({float(sr['sum_inv']):.6f})"
    )
    print(
        f"  Q_O^16: rows={qo['rows']} period={qo['period']} max_q={qo['max_q']} "
        f"max_p={qo['max_prime']} uncov_O={qo['uncovered_count']}/{qo['period']} "
        f"sum_inv_q={qo['sum_inv_q']} ({float(qo['sum_inv_q']):.6f}) "
        f"full_Z_sum_inv_m={float(qo['full_z_sum_inv_m']):.6f}"
    )
    print(
        f"  Budgets        : M=55440 ({bg['adm_55440_count']} mods, sum_q={float(bg['budget_55440']):.6f}) | "
        f"M=1663200 ({bg['adm_1663200_count']} mods, sum_q={float(bg['budget_1663200']):.6f}) | "
        f"Q\\QO16 on 1.66M ({bg['comp_1663200_count']} mods, sum_q={float(bg['budget_comp_1663200']):.6f})"
    )
    print(
        f"  2,3-Depletion  : Q\\QO16 smooth23 dividing 1.66M = {bg['smooth23_comp_1663200']} "
        f"(sum={bg['smooth23_comp_sum']} = {float(bg['smooth23_comp_sum']):.6f})"
    )
    print(
        f"  Exact h-Cut 55k: M={hc['M']} mods={hc['mods_count']} U={hc['U']} "
        f"({100.0 * float(hc['uncov_frac']):.4f}%) | "
        f"SUM_1D_HCUT(13..101)<={hc['sum_1d_hcut_13_101']} "
        f"({100.0 * float(hc['hcut_ratio']):.4f}% of U) | "
        f"exact_deficit={hc['deficit']} | p=13,17,19: {hc['per_prime_13_17_19']}"
    )


if __name__ == "__main__":
    main()
