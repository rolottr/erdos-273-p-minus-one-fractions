# A cap on independent fresh primes for one smooth base

Fix M = 34927200. Start with arbitrary admissible
rows whose moduli divide M. Let U denote the surviving residue classes modulo M.
Allow further distinct full moduli of the form pd, with p any prime coprime
to M, d even and dividing M, and pd+1 prime. **Mixed fresh factors and higher
powers of fresh primes are outside this calculation.**

For each p, group its rows into columns indexed by d. Among the p lifts of a
fixed x in U, a column hits one lift if it matches x modulo d and zero
otherwise. The Chinese remainder theorem makes the lift digits independent
across distinct p. Thus to finish a given x, at least one p needs p distinct
columns agreeing with x. We also count x for which some p can hit at least
p−1 lifts, calling this a fold and including complete coverage.

For each eligible d let B(d) bound the size of the largest bucket in U
modulo d. Order these numbers decreasingly for each p. Suppose X base gaps
each receive at least k hits with this p. Removing any h < k columns leaves
each of them with at least k−h hits. Removing the h largest bounds gives

    X ≤ min_{0 ≤ h < k} floor(sum_{j > h} B_j / (k−h))

with one-based indices. Fewer than k columns gives zero. Sum the bounds
over p for k=p or k=p−1. Only primes p up to one more than the number of
even divisors of M matter. The base-2 Fermat test retains every admissible
pd+1 and may add spurious columns, which only relaxes the cap.

For a prescribed seed on period 720 define P(g) as the maximum count of
its gaps in a residue modulo g. Put g=gcd(d,720). Each compatible seed gap
has M/lcm(d,720) representatives in a specified bucket modulo d, so take
B(d)=P(g)·M/lcm(d,720). Additional base rows can only reduce each B(d).

- With all 13 rows of the total-gap seed from [the 720 search](../seed/proof.md),
  the cap is 2569673 base gaps for complete coverage
  and 2853655 for folds.
- With just six rows at 4,6,10,12,16,18 normalized to 0,1,a,b,c,d, where
  a∈{0,1}, b∈{2,3,5,6,9,10,11}, c∈{1,2,3}, d∈{0,2,3,4,5}, the maximum caps
  are 3102284 and
  3449598, respectively. The script groups
  the results by the number of positions covered exactly once on period 720.

This is a diagnostic on specified starts. There is no lower bound here on
the actual size of U, no claim of optimality of the cap and no exclusion of
general covers. The calibration uses column capacities 100,8,3 and demand
3. Run `verify.py --self-test fault` for a cap tightened to 2 (exit 10)
and `verify.py --self-test` for the sharp control (exit 0).
