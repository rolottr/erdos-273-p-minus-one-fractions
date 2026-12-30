# A restriction on completing the 16-row half-cover

**Scope.** This is a computational obstruction for one fixed set of half-moduli
and three families of extensions. It does not settle Erdős 273. The reason
for considering these families is that searches split the external primes
into disjoint groups so that survival can be evaluated group by group.

## Claim tested

Reserve the 16 half-moduli in [Half.lean](../../Half.lean)
for one parity. On the other parity allow any finite collection of distinct
q ≥ 2 for which 2q+1 is prime and q is outside that reserved set. Write
q = d k, with d the part supported on 2,3,5,7,11. Impose two restrictions.

1. d divides M = 1663200.
2. All prime factors of k belong to one block of a single common partition.
   For primes from 13 through 101 inclusive, choose **one** of the following
   partitions of the increasing list. Take consecutive pairs and a final
   singleton, consecutive triples, or a first triple followed by consecutive
   pairs. Independently partition the primes above 101 into arbitrary blocks
   of size at most three. No block straddles the boundary. All exponents
   in k are unrestricted, including k = 1.

For every assignment of one residue per chosen q, at least
26779 residues modulo M still have an
uncovered integer lift. Counting such residues does not bound the density
of the uncovered integers by that count divided by M.

## Base estimate

One can include all 99 eligible q dividing
M, adding arbitrary rows if necessary. Charge x to the first matching row
in increasing q order. On a given class modulo d dividing M, every earlier
row r coprime to d restricts the multiplier in x = a + d t to one class
modulo r, since r divides M/d. Ignore all other restrictions.

Among assignments of these classes the union is smallest when all are
centered at zero. To see this, write the period in prime-power coordinates
and replace the specified residues on one axis by zeros, leaving all other
axes unchanged. On each fiber over the other coordinates, the active
classes on this axis become nested. Their union then has size equal to
the largest of their sizes, a lower bound before the change. Repeat over
all axes. This elementary compression is also consistent with the shifted
prime range calculations cited in [the prior-work record](../../PRIOR_WORK.md).

Consequently the maximum gain on d is bounded by the count avoiding all
of these centered r in a period M/d. Python groups the integers modulo M
by gcd with M and divides the resulting count by d. Summing over the base
rows gives at least 363089 base gaps.
For any divisor d let B(d) be the same bound using **all** base rows
coprime to d. It bounds the number of base gaps in any one d-class.

## Counting complete fibers

Fix a base gap x. Within its lifts, a row d k can act only when its chosen
d-residue agrees with x. It then specifies a single residue modulo k by
CRT. Across blocks, the choices of external coordinates are independent.
Unless one block covers all lifts of x on its own, combine one surviving
choice from each of the finitely many active blocks by CRT to get a
surviving integer. We therefore sum bounds for the number X of base gaps
fully covered by each individual block.

For a block of small external primes, discard h_p single-prime columns
d p with largest B(d) for each axis p, or all if fewer exist. The list
of h_p is given in the checkers and only 0 ≤ h_p < p matters for validity.
For each x discard h_p first digits on axis p, including all those hit by
the discarded columns, filling out the set arbitrarily. This leaves s_p =
p−h_p digits. A remaining column with external factor ∏p^e occupies at most

    c = ∏ over e>0 of 1/(s_p p^(e−1))

of this box because each higher digit remains unrestricted. Thus each
fully covered x needs total column charge at least one. A column appears
on at most min(X,B(d)) such x. If A is an upper bound on X, so is

    floor(Σ_squarefree c min(A,B(d)) + Σ_nonsquarefree c B(d)).

Start at A=M and apply this inequality ten times, keeping the smaller
bound. No convergence assumption is needed.

For exponents 0 through 3, keep every column with successor passing the
base-2 Fermat test, also retaining every successor above the unsigned
64-bit range. Pseudoprimes can only weaken the estimate, since we may
enlarge the menu before discarding columns. For terms with at least one
exponent above 3, drop primality and multiply Σ B(d) by

    ∏_p (1 + p/(s_p (p−1))) − ∏_p (1 + (p²+p+1)/(s_p p²)).

These products are the geometric sum and its truncation. The three
respective sums of the integer caps are
300999 for consecutive pairs,
336310 for consecutive triples and
318096 for the mixed partition.

## Arbitrary large-prime blocks

For p > 101 let N_p count d dividing M for which 2dp+1 passes the base-2
test. M has D = 288 divisors. Even
allowing all d at higher powers, the fraction surviving single-axis
columns on axis p is at least 1−N_p/p−D/(p(p−1)). Multiply this by p−1.
The check through D+33 gives lower bounds 21 for p=103, 27 for p=107
and 32 thereafter. Beyond that range use N_p ≤ D to get p−1−D.

For every mixed factor k on these axes, 2k is a unit modulo 105 and
2dk+1 must avoid divisibility by 3,5,7. Maximizing over the units gives
at most 214 possible d. Condition on
survival of the single-axis rows. Summing all positive exponents on
each involved axis p costs at most the reciprocal of its scaled surviving
fraction, by the geometric series. The total conditional cost of all mixed
rows in a block of at most three axes is therefore at most

    214 (21 + 27 + 32 + 1)/(21 · 27 · 32) < 1.

No such block can finish even one base gap. The maximum small-block sum
336310 therefore suffices for all
blocks combined. Subtract it from the base estimate to obtain the deficit.

## Reproduction and limits

Both implementations share the argument, partition schedule, chosen
truncations and Fermat filter. C++ marks residues directly and uses
unsigned 128-bit arithmetic with common denominator ∏ s_p p²(p−1).
Each factor is at most 101⁴, and even multiplying the denominator by
64 · D · M stays below 2¹²⁸. A Fermat multiplication uses two reduced
64-bit residues. Each k enumerated explicitly is at most 101⁹. Python
uses gcd multiplicities and exact rational arithmetic. The comparison
includes the base bound, the sieve, all 28 block bounds, the maximum
and the deficit. This is a same-author cross-check, pending independent
mathematical review.
