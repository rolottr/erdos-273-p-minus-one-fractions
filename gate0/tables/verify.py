"""Check sorted or unsorted (full modulus, residue) rows and generate a Lean proof."""
import argparse
import hashlib
import json
import math
from functools import lru_cache
from pathlib import Path

# Selfridge-style rows from google-deepmind/formal-conjectures PR 8741.
TEST = [(2, 0), (4, 1), (6, 1), (10, 1), (12, 3), (18, 5), (30, 5),
        (36, 11), (40, 3), (60, 47), (72, 71), (180, 179)]


def require(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


# Half-moduli of the even cover. Residues obtained
# by reducing to 35 + 36k, then peeling by increasing q/gcd(q,36).
HALF = [(2, 0), (3, 1), (6, 3), (9, 5), (18, 11), (36, 17), (48, 23), (54, 35),
        (90, 17), (96, 47), (120, 83), (135, 134), (216, 179), (270, 215),
        (288, 287), (1080, 971)]


@lru_cache(None)
def factors(n):
    out = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return tuple(out)


@lru_cache(None)
def pratt(p):
    if p == 2:
        return ".two"
    fs = factors(p - 1)
    require(math.prod(fs) == p - 1, f"incomplete factorization for {p}")
    for g in range(2, p):
        require(pow(g, p - 1, p) == 1, f"Fermat witness {g} against {p}")
        if all(pow(g, (p - 1) // q, p) != 1 for q in set(fs)):
            return f".step {p} {g} [" + ", ".join(pratt(q) for q in fs) + "]"
    require(False, f"no Lucas witness for {p}")


def split(rows, indices, period, residue):
    possible = []
    for i in indices:
        m, a = rows[i]
        common = math.gcd(period, m)
        if (residue - a) % common == 0:
            if common == m:
                return f".leaf {i}", 1
            possible.append((m // common, i))
    require(possible, f"hole {residue} modulo {period}")
    # Minimize the shortest remaining quotient, then split by its least prime.
    radix = factors(min(possible)[0])[0]
    sub = [i for _, i in possible]
    children = [split(rows, sub, period * radix, residue + j * period) for j in range(radix)]
    return (f".branch {radix} [" + ", ".join(t for t, _ in children) + "]",
            sum(n for _, n in children))


def verify(rows, lower):
    rows = sorted(rows)
    require(len({m for m, _ in rows}) == len(rows), "repeated modulus")
    for m, a in rows:
        require(m > 1 and m + 1 >= lower, f"modulus below threshold: {m}")
        require(0 <= a < m, f"uncanonical residue {a} mod {m}")
        if m < 2**32:
            require(factors(m + 1) == (m + 1,), f"composite successor {m + 1}")
        # For large smooth m only the predecessor needs to be factored.
        pratt(m + 1)
    tree, leaves = split(rows, range(len(rows)), 1, 0)
    return rows, tree, leaves


def verify_half(pairs):
    period = math.lcm(*(q for q, _ in pairs))
    require(all(any(x % q == a for q, a in pairs) for x in range(period)),
            "uncovered even integer")
    rows = sorted((2*q, 2*a) for q, a in pairs)
    # A single odd sentinel checks the usual root without changing any even hits.
    verify([(2, 1)] + rows, 3)
    tree, leaves = split(rows, range(len(rows)), 2, 0)
    return period, leaves, table_source(rows, 16) + "\n\ndef tree16 : CoverTree :=\n  " + tree


def run_self_test(fault):
    if fault == "half":
        verify_half(HALF[:-1])
        raise SystemExit("missed half-cover fault")
    verify_half(HALF)
    bad = {
        "threshold": (TEST, 5),
        "hole": (TEST[1:], 3),
        "duplicate": (TEST + [TEST[0]], 3),
        "composite": (TEST + [(8, 0)], 3),
        "large": (TEST + [(2**33, 0)], 3),
        "residue": ([(2, 1)] + TEST[1:], 3),
    }
    if fault in bad:
        verify(*bad[fault])
        raise SystemExit("missed planted fault")
    if fault == "all":
        for args in bad.values():
            try:
                verify(*args)
            except SystemExit as exc:
                if exc.code != 10:
                    raise
            else:
                raise SystemExit("missed planted fault")
    verify(TEST, 3)
    large = 18 * 2**32
    require(factors(large + 1) == (large + 1,), "large calibration prime")
    verify(TEST + [(large, 0)], 3)
    print("CONTROL_OK")


def table_source(rows, lower):
    definitions = []

    def block(name, entries):
        definitions.append(f"def {name} : Table :=\n  [" + ",\n   ".join(entries) + "]")

    entries = [f"⟨{m}, {a}, {pratt(m + 1)}⟩" for m, a in rows]
    if len(entries) <= 128:
        block(f"rows{lower}", entries)
    else:
        # Keep individual declarations shallow even when there are thousands of rows.
        names = []
        for i in range(0, len(entries), 128):
            names.append(f"rows{lower}Part{i}")
            block(names[-1], entries[i:i + 128])
        definitions.append(f"def rows{lower} : Table := [" + ", ".join(names) + "].flatten")
    return "\n\n".join(definitions)


def source(rows, tree, lower):
    name = "variants.three" if lower == 3 else "erdos_273"
    domain = "ℕ" if lower == 3 else "ℤ"
    binder = "p" if lower == 3 else "(p : ℕ)"
    accepted = "accepted" if lower == 3 else "accepted5"
    proof = "natCover (verify accepted)" if lower == 3 else "of_certificate accepted5"
    small = lower == 3 and rows == TEST
    options = "" if small else "set_option maxRecDepth 65536\nset_option maxHeartbeats 32000000\n\n"
    depth = "set_option maxRecDepth 8192 in\n" if small else ""
    note = ("-- Test rows from google-deepmind/formal-conjectures PR 8741.\n"
            if small else "")
    return f"""module

public import Erdos273

@[expose] public section

namespace Checked

{options}{note}{table_source(rows, lower)}

def tree{lower} : CoverTree :=
  {tree}

{depth}theorem {accepted} : accept {lower} rows{lower} tree{lower} = true := by decide +kernel

theorem {name} : ∃ c : StrictCoveringSystem {domain}, ∀ i, ∃ {binder}, p.Prime ∧ {lower} ≤ p ∧
    c.moduli i = Ideal.span {{↑(p - 1)}} :=
  {proof}

end Checked
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", nargs="?", const="all", choices=[
        "all", "control", "threshold", "hole", "duplicate", "composite", "large", "residue", "half"])
    parser.add_argument("--rows", type=Path, help="Two integers per line, threshold 5")
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    if args.self_test:
        run_self_test(args.self_test)
        return
    if args.rows:
        rows = [tuple(map(int, line.split())) for line in args.rows.read_text().splitlines()
                if line.strip()]
        lower = 5
    else:
        rows, lower = TEST, 3
        period = math.lcm(*(m for m, a in TEST))
        require(all(any(x % m == a for m, a in TEST) for x in range(period)),
                "direct calibration failed")
    ordered, tree, leaves = verify(rows, lower)
    code = source(ordered, tree, lower)
    if args.lean:
        args.lean.write_text(code)
    constants = dict(moduli=len(rows), leaves=leaves, threshold=lower)
    if not args.rows:
        constants["period"] = period
        half_period, half_leaves, half_text = verify_half(HALF)
        constants.update(half_period=half_period, half_leaves=half_leaves, half_rows=len(HALF))
        print("half data sha256", hashlib.sha256(half_text.encode()).hexdigest())
        script = Path(__file__)
        manifest = dict(constants=constants, script=script.name,
                        script_sha256=hashlib.sha256(script.read_bytes()).hexdigest())
        script.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(dict(**constants, uncovered=0, unique=True, prime=True,
                          lean_sha256=hashlib.sha256(code.encode()).hexdigest()), sort_keys=True))


if __name__ == "__main__":
    main()
