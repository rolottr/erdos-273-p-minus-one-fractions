"""Upper bounds for independent single-prime lifts of fixed base layouts."""
import hashlib
import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path


D = (4, 6, 10, 12, 16, 18, 30, 36, 40, 60, 72, 180, 240)
A = (0, 1, 0, 3, 2, 5, 5, 9, 6, 2, 21, 11, 198)
BASE = 34927200


def need(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


def divisors(n):
    return sorted({x for d in range(1, math.isqrt(n)+1) if n % d == 0 for x in (d, n // d)})


def blocks(M):
    ds = [d for d in divisors(M) if d % 2 == 0]
    out = {}
    for p in range(2, len(ds)+2):
        if M % p == 0 or len(divisors(p)) != 2:
            continue
        # Keeping base-2 pseudoprimes can only weaken an upper bound.
        columns = [d for d in ds if pow(2, p*d, p*d+1) == 1]
        if len(columns) >= p-1:
            out[p] = columns
    return out


def cut(sizes, demand):
    if len(sizes) < demand:
        return 0
    sizes = sorted(sizes, reverse=True)
    total = sum(sizes)
    best = total // demand
    for j in range(1, demand):
        total -= sizes[j-1]
        best = min(best, total // (demand - j))
    return best


def caps(M, menu, residues):
    need(M % 720 == 0, "base period not divisible by 720")
    counts = [sum(x % d == a for d, a in zip(D, residues)) for x in range(720)]
    holes = [x for x in range(720) if counts[x] == 0]
    peak = {g: max(Counter(x % g for x in holes).values()) for g in divisors(720)}
    sizes = {d: (M // math.lcm(d, 720)) * peak[math.gcd(d, 720)] for d in divisors(M)}
    kill = fold = 0
    for p, ds in menu.items():
        b = [sizes[d] for d in ds]
        kill += cut(b, p)
        fold += cut(b, p-1)
    return counts.count(1), kill, fold


def main():
    menu = blocks(BASE)
    if "--self-test" in sys.argv:
        # With three lift columns every saturated hole must be in the smallest one.
        n = cut([100, 8, 3], 3)
        cap = 2 if "fault" in sys.argv else 3
        need(n <= cap and n == 3, f"three-column bound {n}, cap {cap}")
        need(cut([5, 4], 3) == 0, "absent column")
        print("CONTROL_OK")
        return
    _, k, f = caps(BASE, menu, A)
    data = {"base": BASE, "kill": k, "fold": f}
    out = {}
    for a10, a12, a16, a18 in itertools.product((0, 1), (2, 3, 5, 6, 9, 10, 11),
                                                (1, 2, 3), (0, 2, 3, 4, 5)):
        s, c, t = caps(BASE, menu, (0, 1, a10, a12, a16, a18))
        old = out.get(s, [0, 0])
        out[s] = [max(old[0], c), max(old[1], t)]
    data["six_max"] = max(x for x, _ in out.values())
    data["six_fold"] = max(y for _, y in out.values())
    print(json.dumps(out, sort_keys=True))
    print(json.dumps(data, sort_keys=True))
    print(f"kill={k}/{BASE} ({k/BASE:.8%}), fold={f}/{BASE} ({f/BASE:.8%})")
    script = Path(__file__)
    manifest = dict(constants=data, script=script.name,
                    script_sha256=hashlib.sha256(script.read_bytes()).hexdigest())
    script.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
