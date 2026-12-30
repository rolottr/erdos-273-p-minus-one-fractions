#!/usr/bin/env python3
"""Replay the normalized shifted-prime head and its exact two-colour bounds."""
import hashlib
import json
import math
import sys
from functools import lru_cache
from pathlib import Path

Q = (2, 3, 5, 6, 8, 9, 11, 14, 15, 18, 20)
L = math.lcm(*Q)
ALL = (1 << len(Q)) - 1
BITS = {q: 1 << i for i, q in enumerate(Q)}
pop = getattr(int, "bit_count", lambda x: bin(x).count("1"))


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def enumerate_heads():
    # The axes are successive base-p digits, least significant first.
    axes = ((2, 1), (2, 2), (2, 4), (3, 1), (3, 3), (5, 1))
    core = [q for q in Q if 360 % q == 0]
    erase = {q: [~sum(1 << x for x in range(a, 360, q)) for a in range(q)]
             for q in core}
    evens = ~erase[2][0]
    best = [L+1] * (ALL+1)
    rows = [None] * (ALL+1)

    @lru_cache(None)
    def choices(q, used):
        result = []
        for a in range(q):
            new = list(used)
            for i, (p, step) in enumerate(axes):
                if q % (p*step) == 0:
                    digit = (a//step) % p
                    if digit > used[i]:
                        break
                    new[i] = max(new[i], digit+1)
            else:
                result.append((a, tuple(new)))
        return result

    def visit(start, mask, holes, used, assigned):
        n = pop(holes)
        e = pop(holes & evens)
        for extra, h, word in ((0, 7*n, ()), (BITS[14], 7*n-max(e,n-e), ((14,int(e<n-e)),))):
            i = mask | extra
            if 11*h < best[i]:
                best[i] = 11*h
                rows[i] = assigned + word
        for j in range(start, len(core)):
            q = core[j]
            for a, more in choices(q, used):
                visit(j+1, mask | BITS[q], holes & erase[q][a], more, assigned+((q,a),))

    visit(0, 0, (1 << 360)-1, (0,)*len(axes), ())
    for m in range(ALL+1):
        if m & BITS[11]:
            s = m ^ BITS[11]
            best[m] = best[s]//11*10
            rows[m] = rows[s]+((11,0),)
    return best, rows

# Weights for independent geometric valuations in a 2 by 3 rank grid.
A, B = 22, 14
BOX = 2**A * 3**B
DEN = 3*BOX
SCALE = 10**12
CUTOFF = 601
WHEEL = math.prod(n for n in range(3, 54) if prime(n))


def may_be_prime(n):
    return math.gcd(n, WHEEL) == 1 or (n <= 53 and prime(n))


def ceildiv(x, y):
    return -(-x//y)


def reserve(p):
    if p == 5:
        return 0
    return (p-1)//2 if p < 17 else 2*p//3


def grid():
    return [(2**a*3**b, (a+1)*(b+1)) for a in range(A+1) for b in range(B+1)]


def stage(p, cells, omitted):
    unit = p*(p-1)
    target = unit*(p-reserve(p))
    counts = []
    terms = []
    for i, (d, tau) in enumerate(cells):
        value = unit*may_be_prime(2*p*d+1) + (p-1)*may_be_prime(2*p*p*d+1)
        if i % (B+1):
            value += counts[-1]
        counts.append(value)
    for i, (d, tau) in enumerate(cells):
        if i >= B+1:
            counts[i] += counts[i-B-1]
        terms.append((counts[i]+tau, BOX//d))

    # Sweep candidate hinge thresholds from above. Ignore the threshold
    # subtraction on omitted cells, which only increases the charge.
    load = omitted*p*p
    mass = 0
    best, pivot = DEN*SCALE, 0
    for z, w in sorted(terms, reverse=True)+[(0, 0)]:
        if z < target:
            val = ceildiv(SCALE*(load-z*mass), DEN*(target-z))
            if val < best:
                best, pivot = val, z
        load += z*w
        mass += w
    return pivot, best


def prices():
    cells = grid()
    direct = 3*BOX - sum(BOX//d for d, _ in cells if d == 1 or not may_be_prime(2*d+1))
    omitted = 3*DEN - sum(t*(BOX//d) for d,t in cells)
    require(omitted > 0, "rank remainder")
    rates = {p:stage(p, cells, omitted) for p in range(5, CUTOFF+1) if prime(p)}
    smooth = ceildiv(SCALE*direct, BOX)
    small = sum(s for _,s in rates.values())
    top = SCALE*81
    bottom = 3*(CUTOFF-1)**3
    for p in (2,3):
        top *= p*(p**3 + 11*p*p + 11*p + 1)
        bottom *= (p-1)**4
    tail = ceildiv(top, bottom)
    return smooth, small, tail, rates

D = 1663200
SEED = (
    (2, 1), (3, 1), (6, 0), (9, 5),
    (18, 2), (36, 8), (48, 38), (54, 8),
    (96, 14), (168, 50), (189, 98), (216, 26),
    (270, 152), (288, 62), (315, 44), (336, 242),
    (378, 152), (504, 458), (1008, 314), (1080, 98),
    (1260, 314), (1680, 410), (3150, 440), (3780, 3446),
    (4320, 2906), (6048, 746), (6300, 1070), (7200, 530),
    (7560, 2690), (10080, 1754), (10800, 7010), (15120, 1826),
    (21600, 11330), (75600, 4850),
)
AXES = ((2,5),(3,3),(5,2),(7,1),(11,1))


def seed_fibres(table, seed, reserve_ratio):
    periods = [1]
    for p,a in AXES:
        periods = [d*p**j for j in range(a+1) for d in periods]
    periods.sort()
    require(periods[-1] == D, "central period")
    moduli = {q for q, a in seed}
    require(len(seed) == len(moduli) and all(0 <= a < q and D % q == 0 and
            prime(2*q+1) for q,a in seed), "invalid seed")
    period = math.lcm(*moduli)
    covered = bytearray(period)
    for q,a in seed:
        covered[a::q] = bytes([1])*(period//q)
    require(all(covered), "one-sided witness")
    rest = [q for q in periods if q>1 and q not in moduli and prime(2*q+1)]
    head = sum(BITS[q] for q in rest if q in Q)
    holes = table[head]*(D//L)-sum(D//q for q in rest if q not in Q)
    rank = {}
    for d in periods:
        n = D//d
        rank[d] = n
        for p,a in AXES:
            if n%p == 0:
                rank[d] = rank[d]//p*(p-1)
    require(sum(rank.values()) == D, "rank count")
    pairs = {r:[(d,d//r) for d in periods if d%r == 0] for r,_ in AXES}
    costs = {}
    num, den = reserve_ratio
    for p in range(13, 2*len(periods)+3):
        if not prime(p):
            continue
        unit = p*(p-1)
        prices_p = {d:unit*may_be_prime(2*p*d+1) + (p-1)*may_be_prime(2*p*p*d+1)+1
                    for d in periods}
        for rp in pairs.values():
            for d,e in rp:
                prices_p[d] += prices_p[e]
        goal = p*unit*(den-num)
        best, pivot = D, 0
        zsum = mass = 0
        for z,d in sorted(((den*prices_p[d],d) for d in periods),reverse=True)+[(0,1)]:
            if z < goal:
                val = ceildiv(zsum-z*mass,goal-z)
                if val < best:
                    best, pivot = val, z
            zsum += z*rank[d]
            mass += rank[d]
        costs[p] = (pivot,best)
    return head, holes, sum(v for _,v in costs.values()), costs

def check_layout(rows, expected, label):
    used = set()
    covered = bytearray(L)
    for q,a in rows:
        require(q in Q and q not in used and 0 <= a < q, label+" illegal row")
        used.add(q)
        covered[a::q] = bytes([1])*(L//q)
    require(covered.count(0) == expected, label+" direct residue count")


def check_margin(direct, unary, tail, lower):
    margin = 2*SCALE-direct-unary-tail
    require(margin >= lower, "base survival lower bound")
    return margin


def fan_probe():
    # A Cartesian product of a 5-list and a 7-list. Every point has
    # a private row, and deleting one point destroys an entire 7-fibre.
    rows = [(a,b) for a in range(2) for b in range(4)]
    def peel(points):
        while True:
            new = [(a,b) for a,b in points if sum(i==a for i,j in points)>reserve(7)
                   and sum(j==b for i,j in points)>reserve(5)]
            if new == points:
                return new
            points = new
    require(peel(rows) == rows and peel(rows[1:]) == rows[4:], "fibre deletion probe")
    for p in (5,7,11,13,17,19,23,29,101,601,1009,10007):
        for e in (1,2,4,10):
            # Extremal survivors packed into as few first digits as possible.
            n = reserve(p)*p**(e-1)+1
            require(ceildiv(n,p**(e-1)) == reserve(p)+1, "digit boundary")
        if p >= 7:
            require(reserve(p) >= 2*sum(prime(r) for r in range(5,p)), "pair capacity")


def main():
    mode = sys.argv[1:]
    if mode and mode[0] == "--self-test":
        case = mode[1:] or ["layout"]
        if case == ["layout"]:
            check_layout(((2,0),(8,0)), 3*L//8, "nested 8 plant")
        elif case == ["margin"]:
            check_margin(*prices()[:3], SCALE//50)
        elif case == ["seed"]:
            seed_fibres([], SEED+SEED[:1], (1,4))
        elif case == ["control"]:
            check_layout(((2,0),(8,1)), 3*L//8, "disjoint")
            check_margin(*prices()[:3], SCALE//64)
            seed_fibres([L]*(ALL+1), SEED, (1,4))
            print("CONTROL_OK")
            return
        else:
            raise SystemExit(2)
        raise SystemExit("plant escaped")
    require(Q == tuple(q for q in range(2,21) if prime(2*q+1)), "head membership")
    table, layouts = enumerate_heads()
    raw = "".join(str(v)+"\n" for v in table)
    if mode == ["--table"]:
        print(raw,end="")
        return
    if mode not in ([],["--emit"]):
        raise SystemExit(2)
    digest = hashlib.sha256(raw.encode()).hexdigest()
    require(digest == "aa891ffa256b031e9450bbc955518f2748f11a22d328586c81438eb013571424",
            "reference head table")
    ordered = [(max(a,table[ALL^i]),a+table[ALL^i],i) for i,a in enumerate(table)]
    passes = sum(2*r<=L for r,_,_ in ordered)
    require(passes == 1218, "ordered threshold count")
    for index, mask, pair in ((0,1681,(6864,6720)),(1,1233,(7020,6160))):
        goal = min(v[index] for v in ordered)
        require([i for i in range(1,ALL+1,2) if ordered[i][index] == goal] == [mask],
                "unique optimum up to swap")
        for m,v in zip((mask,mask^ALL),pair):
            require(table[m]==v and sum(BITS[q] for q,a in layouts[m])==m, "mask layout")
            check_layout(layouts[m], v, str(m))
            print("mask",m,"holes",v,"fraction %.9f"%(v/L),"layout",layouts[m])
    print("ordered passes",passes,"of",ALL+1,"table",digest)
    fan_probe()
    direct, unary, tail, rates = prices()
    margin = check_margin(direct, unary, tail, SCALE//64)
    head, holes, bad, seed_rates = seed_fibres(table, SEED, (1,4))
    require((head,holes,bad)==(1492,226155,196278) and holes>bad, "partner deficit")
    require((direct,unary,tail)==(1412487561597,570297751684,562500000),
            "rational replay")
    costs = {"direct":direct, "unary":unary, "tail":tail, "margin":margin}
    for key,value in costs.items():
        print(key, value, "/", SCALE, "= %.12f"%(value/SCALE))
    print("seed",len(SEED),"head",head,"holes",holes,"bad",bad,"remaining",holes-bad,
          "fraction %.9f"%((holes-bad)/D))
    constants = dict(costs, passes=passes, balanced=table[1681], pooled=table[1233]+table[814],
                     seed_holes=holes, seed_bad=bad, seed_gap=holes-bad, table=digest)
    if mode == ["--emit"]:
        script = Path(__file__)
        manifest = {"script":script.name,"script_sha256":hashlib.sha256(script.read_bytes()).hexdigest(),
                    "constants":constants}
        script.with_name("constants.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
        script.with_name("pivots.json").write_text(json.dumps({"unary":rates,"seed":seed_rates},
                                                              sort_keys=True)+"\n")
    else:
        stored = json.loads(Path(__file__).with_name("pivots.json").read_text())
        require(stored == json.loads(json.dumps({"unary":rates,"seed":seed_rates})), "hinge certificate")
    print("EXACT_CHECKS_OK")


if __name__ == "__main__":
    main()
