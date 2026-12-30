"""A finite obstruction for the complementary half of the 16-row starter."""
import hashlib
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

M = 1663200
FIXED = {2, 3, 6, 9, 18, 36, 48, 54, 90, 96, 120, 135, 216, 270, 288, 1080}
# Number of distinguished single-axis columns to discard. Any valid choices suffice.
PLAN = [
    ((13, 17, 19), (5, 6, 6)), ((23, 29), (14, 13)), ((31, 37), (17, 23)),
    ((41, 43), (25, 30)), ((47, 53), (34, 33)), ((59, 61), (43, 47)),
    ((67, 71), (50, 56)), ((73, 79), (62, 62)), ((83, 89), (71, 73)),
    ((97, 101), (71, 80)),
]


def need(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n)+1))


def divisors(n):
    return sorted({x for d in range(1, math.isqrt(n)+1) if n % d == 0 for x in (d, n // d)})


def multiplicities(ds):
    counts = {}
    for d in reversed(ds):
        counts[d] = M // d - sum(v for t, v in counts.items() if t % d == 0)
    need(sum(counts.values()) == M and min(counts.values()) > 0, "gcd counts")
    return counts


def capacity(d, earlier, counts):
    restrictions = [q for q in earlier if math.gcd(q, d) == 1]
    survivors = sum(n for t, n in counts.items() if all(t % q for q in restrictions))
    need(survivors % d == 0, "nonintegral conditional gain")
    return survivors // d


def charge(axes, discard, sizes):
    sides = {p: p-h for p, h in zip(axes, discard)}
    need(len(sides) == len(axes) == len(discard), "malformed block")
    need(all(0 <= h < p for p, h in zip(axes, discard)), "invalid truncation")
    volume = math.prod(sides.values())
    columns = []
    for order in range(1, len(axes)+1):
        for subset in itertools.combinations(axes, order):
            k = math.prod(subset)
            # Every prime successor passes. False positives only loosen the bound.
            gains = sorted((n for d, n in sizes.items() if pow(2, 2*d*k, 2*d*k+1) == 1),
                           reverse=True)
            if order == 1:
                gains = gains[k-sides[k]:]
            weight = volume // math.prod(sides[p] for p in subset)
            columns.extend((weight, n) for n in gains)
    # For p^e, e >= 1, each matching column occupies at most a fraction
    # 1 / ((p-h_p)*p^(e-1)) on the retained box. Price all nonsquarefree
    # columns with e <= 3, then drop primality for the geometric remainder.
    extra = Fraction(0)
    for es in itertools.product(range(4), repeat=len(axes)):
        if max(es) < 2:
            continue
        k = math.prod(p**e for p, e in zip(axes, es))
        den = math.prod(sides[p] * p**(e-1) for p, e in zip(axes, es) if e)
        extra += Fraction(sum(n for d, n in sizes.items() if 2*d*k >= 2**64 or
                              pow(2, 2*d*k, 2*d*k+1) == 1), den)
    infinite = math.prod(1 + Fraction(p, (p-1)*s) for p, s in sides.items())
    finite = math.prod(1 + Fraction(p*p+p+1, p*p*s) for p, s in sides.items())
    extra += (infinite - finite) * sum(sizes.values())
    bound = M
    # Fixed number of upper-bound refinements. No fixed-point assumption.
    for _ in range(10):
        charge_sum = sum(w * min(bound, n) for w, n in columns)
        bound = min(bound, (charge_sum + extra * volume) // volume)
    return bound


def evaluate():
    ds = divisors(M)
    eligible = [q for q in ds if q >= 2 and q not in FIXED and prime(2*q+1)]
    counts = multiplicities(ds)
    left = M - sum(capacity(q, eligible[:i], counts) for i, q in enumerate(eligible))
    sizes = {d: capacity(d, eligible, counts) for d in ds}
    primes = [p for axes, _ in PLAN for p in axes]
    need(len(primes) == len(set(primes)), "overlapping axes")
    need(primes == [p for p in range(2, 102) if prime(p) and M % p], "wrong prime list")
    heights = [h for _, hs in PLAN for h in hs]
    costs = [charge(axes, h, sizes) for axes, h in PLAN]
    pairs = [charge(primes[i:i+2], heights[i:i+2], sizes) for i in range(0, len(primes), 2)]
    triples = [charge(primes[i:i+3], heights[i:i+3], sizes) for i in range(0, len(primes), 3)]
    # For p > 101, scale surviving proportions by p-1 after singleton columns.
    # Above len(ds)+33, even using every divisor at every exponent leaves >= 32.
    for p in range(102, len(ds)+34):
        if prime(p):
            first = sum(pow(2, 2*d*p, 2*d*p+1) == 1 for d in ds)
            target = 21 if p == 103 else 27 if p == 107 else 32
            need((p-first)*(p-1) - len(ds) >= p * target, f"singleton {p}")
    sieve = max(sum(math.gcd(d*t + 1, 105) == 1 for d in ds)
                for t in range(105) if math.gcd(t, 105) == 1)
    need(sieve * (21+27+32+1) < 21*27*32, "external triples")
    worst = max(sum(costs), sum(pairs), sum(triples))
    return dict(period=M, divisors=len(ds), base_rows=len(eligible), minimum_left=left,
                sieve=sieve, first_triple=sum(costs), pairs=sum(pairs), triples=sum(triples),
                block_cap=worst, deficit=left - worst), costs + pairs + triples


def verify(data, minimum):
    need(data["minimum_left"] - data["block_cap"] >= minimum,
         f"residual deficit below {minimum}")


def main():
    data, costs = evaluate()
    if "--self-test" in sys.argv:
        verify(data, data["deficit"] + 1 if "fault" in sys.argv else 1)
        print("CONTROL_OK")
        return
    verify(data, 1)
    print(json.dumps({"data": data, "blocks": costs}, sort_keys=True))
    print("replay", M, data["divisors"], data["sieve"], data["base_rows"], data["minimum_left"], *costs,
          data["block_cap"], data["deficit"])
    print("base holes at least %.7f%%, independent saturation at most %.7f%%" %
          (100 * data["minimum_left"] / M, 100 * data["block_cap"] / M))
    script = Path(__file__)
    manifest = dict(constants=data, script=script.name,
                    script_sha256=hashlib.sha256(script.read_bytes()).hexdigest())
    script.with_name("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
