#!/usr/bin/env python3
"""Independent arithmetic replay of the fixed #273 hinge witnesses."""
import json
import math
import sys
from pathlib import Path
from fractions import Fraction as F

ROOT = Path(__file__).resolve().parent
W = 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53
S = 10**12


def check(test, name):
    if not test:
        print("VIOLATION:", name)
        raise SystemExit(10)


def accept(x):
    return math.gcd(x, W) in (1, x) and (x > 53 or
            all(x % y for y in range(2, x)))


def weight(d, p):
    def passes(n):
        return math.gcd(n,W)==1 or (n<=53 and accept(n))
    return (p-1)*(p*passes(2*p*d+1)+passes(2*p*p*d+1))+1


def replay(certs):
    primes = set(range(5,602))
    for k in range(2,25):
        primes.difference_update(range(k*k,602,k))
    check(set(map(int,certs["unary"])) == primes, "base primes")
    check(set(map(int,certs["seed"])) == {p for p in primes if 11<p<=578}, "seed primes")
    grid = [[2**i*3**j for i in range(23)] for j in range(15)]
    base = grid[-1][-1]
    direct = 3*base - sum(base//d for line in grid for d in line if d==1 or
                         not (math.gcd(2*d+1,W)==1 or (2*d+1<=53 and accept(2*d+1))))
    rest = 9*base-sum((i+1)*(j+1)*(base//d)
                     for j,line in enumerate(grid) for i,d in enumerate(line))
    total = 0
    for p in sorted(primes):
        t,cost = certs["unary"][str(p)]
        cap = p if p==5 else ((p+1)//2 if p<=13 else (p+2)//3)
        gap = cap*p*(p-1)-t
        check(t>=0 and gap>0, "invalid unary witness")
        num = rest*p*p
        col = [0]*23
        for line in grid:
            partial = 0
            for i,d in enumerate(line):
                col[i] += weight(d,p)
                partial += col[i]
                if partial > t:
                    num += (partial-t)*(base//d)
        upper = math.ceil(F(num*S,3*base*gap))
        check(cost==upper, "unary hinge "+str(p))
        total += upper

    # Fourth moments from falling factorial expansion of (v+1)^4.
    tail = F(27,600**3)
    for r in (2,3):
        tail *= sum(F(c*math.factorial(k),(r-1)**k)
                    for k,c in enumerate((1,15,25,10,1)))
    D = 1663200
    ds = sorted(set(y for x in range(1,1291) if D%x==0 for y in (x,D//x)))
    divs = {d:[e for e in ds if d%e==0] for d in ds}
    multiplicity = {}
    for d in ds:
        multiplicity[d] = d-sum(multiplicity[e] for e in divs[d][:-1])
    bad = 0
    for key,(t,cost) in certs["seed"].items():
        p = int(key)
        gap = 3*p*p*(p-1)-t
        check(t>=0 and gap>0,"invalid seed witness")
        vals = {d:4*weight(d,p) for d in ds}
        num = sum(multiplicity[D//d]*max(0,sum(vals[e] for e in divs[d])-t) for d in ds)
        actual = math.ceil(F(num,gap))
        check(cost==actual, "seed hinge "+key)
        bad += actual
    result = (math.ceil(F(S*direct,base)),total,math.ceil(S*tail),bad)
    check(result==(1412487561597,570297751684,562500000,196278),"replay totals")
    return result


if __name__ == "__main__":
    data = json.loads((ROOT/"pivots.json").read_text())
    if sys.argv[1:] == ["--self-test"]:
        data["unary"]["5"][1] -= 1
    print(*replay(data))
    if sys.argv[1:] == ["--self-test","control"]:
        print("CONTROL_OK")
