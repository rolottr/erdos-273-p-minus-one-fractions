# Erdős 273 · Covering systems with prime-minus-one moduli

**Partial results · v0.1.0**

Nicolas Fernando Martini <nmartini.dev@gmail.com>

Can finitely many residue classes cover every integer if the moduli are
pairwise distinct and each is `p − 1` for a prime `p ≥ 5`?
This is [Erdős problem 273](https://www.erdosproblems.com/273). The reciprocal
sum measures the average number of hits in one period. A cover requires
a sum **at least** one, and overlaps can make it larger. The repository
name refers to these densities. Coverage requires checking each residue.

**Status on 2026-12-30.** The trackers list the question as open. Peilin Liu
has posted a [proposed negative answer](https://github.com/peilinliu66-dev/erdos-273-shifted-primes/tree/ec3898f6d3dc412abbd19744337d6791e5215e5f)
with an incomplete rerun. This project does not evaluate that argument
or settle the full question. See [prior work and attribution](PRIOR_WORK.md).

## What the kernel checks

| Module | Result |
| --- | --- |
| [Erdos273](Erdos273.lean) | `Checked.of_certificate` constructs a strict cover of ℤ **if** a table and a residue tree pass `Checked.accept 5`. No such input is supplied. |
| [Selfridge](Selfridge.lean) | `Checked.variants.three` proves the known case on ℕ with `p ≥ 3`. Its 12 rows, from [Jbsco’s PR 8741](https://github.com/google-deepmind/formal-conjectures/pull/8741), include modulus 2 and have period 360. |
| [Half](Half.lean) | `Checked.half_cover` proves that 16 distinct moduli with prime successors at least 5 cover every **even** integer. |
| [Bridge](Bridge.lean) | `matches_three` proves the upstream variant. `conditional_main` has the exact main conclusion under the explicit certificate hypothesis. |

For the 16 rows write `m = 2q` and `x = 2y`. The first six congruences leave
just `y ≡ 35 (mod 36)`. On this progression the remaining rows have effective
moduli `q / gcd(q,36)`. These may coincide because the original moduli are
distinct. The period in **y** is 4,320. Translating every residue by one
covers the odds, but combining the two copies repeats every modulus. The
full problem needs two covers with disjoint sets of half-moduli.

The checker verifies increasing moduli and recursive Pratt certificates
using modular squaring and Mathlib’s Lucas criterion. A node represents
`r + M k`. Splitting into `b > 0` children covers all choices of `k mod b`.
A leaf must identify a row covering the entire progression. To pass from
ℕ to ℤ the proof reduces modulo a common multiple of the moduli. The tree
checker itself never needs to scan that period.

## Reproduce

On Linux with Git, Elan, Python 3.10+ and g++ with C++17 support, run

```sh
./verify.sh
```

The first run needs network access for the Lean toolchain, dependencies
and Mathlib cache. The script checks the file manifest, clears local build
products, builds the four modules, runs one single-threaded `leanchecker`
process per module and checks `#print axioms` on public declarations.
The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
Dependencies are pinned and trusted. Replay covers the local modules.

The project uses Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
and [Formal Conjectures at 2512c458](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/273.lean).
[The comparison](scripts/check_types.py) checks file hashes and exact
proposition text, including the distinction between ℤ and ℕ. Lean uses
the pinned [covering definitions](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean)
directly. The upstream problem module is never imported.

## Gate-0 computations

Run `python3 -B scripts/gate0.py` for the computational checks alone.
These are reproducible arithmetic tests with planted faults. Their
mathematical arguments require separate review. No Lean theorem depends
on a Python or C++ result.

| Packet | Scope |
| --- | --- |
| [Tables](gate0/tables/verify.py) | Regenerate both Lean tables and trees, and scan one period of each example. |
| [Seed](gate0/seed/proof.md) | Among admissible divisors of 720, at least 168 positions remain uncovered. Optimizing the worse parity separately gives 86 gaps out of 360. |
| [Cut](gate0/cut/proof.md) | For specified starts at base 34,927,200, bound the effect of rows introducing one new prime to exponent one. |
| [Blocks](gate0/blocks/proof.md) | After reserving the 16 rows, at least 26,779 base residues have an uncovered lift under the stated three partition schedules and divisor restriction. |
| [Head](gate0/head/proof.md) | Enumerate 2,048 splits of eleven half-moduli, replay rational bounds, and study the complement of a separate 34-row cover. |
| [Cross-check](gate0/crosscheck/verify.py) | Check the split table by a second calculation, four residue files, a second rational estimate and six specified full periods. |
| [Periods](gate0/periods/verify.py) | Bound the covered fraction below one for thirteen specified full periods. This does not exclude arbitrary periods. |
| [Layouts](gate0/layouts/verify.py) | Check a second threshold-three layout, the parity translate of the 16 rows, divisor sums and a restricted extension calculation at 55,440. |

For the fixed-period bounds, split the small half-moduli between the two
parities and maximize their coverage separately. For any remaining
`q = d m`, take `d` supported on the primes of the small period and `m`
coprime to it. On a side already covered to fraction `c`, this row adds at
most `min(1/d, 1−c)/m` by independence of the outside coordinates. Charge
each row to the less covered side and maximize the resulting piecewise
linear bound over its allowed interval, including every breakpoint.
The two implementations use different sets of small moduli.

## License and citation

[Apache-2.0](LICENSE). See [CITATION.cff](CITATION.cff). The bridge adapts
statements by The Formal Conjectures Authors under Apache-2.0. No priority
is claimed for Selfridge’s example, tree certificates or covering one parity.
