# Erdős 273 · Joint residue choices and necessary conditions on mixed moduli

## Target and scope

Write \(P-1=2q\). A row \(2a+s\bmod 2q\) covers exactly \(2x+s\) with \(x=a\bmod q\), for \(s=0,1\). Hence we need two covers with disjoint sets of \(q\ge2\) satisfying \(2q+1\) prime. This equivalence works in both directions. All periods and residues below refer to the half coordinates unless explicitly called full.

## 1. Two-parity test

Take \(Q=(2,3,5,6,8,9,11,14,15,18,20)\) and \(L=27720\). Bit zero selects 2 for side A. For each mask optimize the uncovered count independently on A and on its complementary mask B. Filling unused head moduli cannot increase either count. Exactly 1218 of 2048 ordered masks leave at most half on both sides.

| Objective | A mask | A holes | B holes | A and B residues as q ↦ a |
|---|---:|---:|---:|---|
| Minimize worse side | 1681 | 6864 | 6720 | 2↦0, 8↦1, 14↦1, 18↦9, 20↦15 · 3↦0, 5↦0, 6↦4, 9↦2, 11↦0, 15↦11 |
| Minimize sum | 1233 | 7020 | 6160 | 2↦0, 8↦1, 11↦0, 14↦1, 20↦15 · 3↦0, 5↦0, 6↦4, 9↦2, 15↦11, 18↦1 |

Both optimal masks are unique up to swapping sides. At least 13180 of \(2L\) positions remain. The test only concerns these eleven rows.

**Exhaustion.** The nine rows dividing 360 are cylinders in the first three binary, first two ternary and first quinary digits. Independently permuting the alphabet of each digit across all rows preserves all these cylinders and union sizes. Label symbols in order of first use. The recursion tries every previously seen symbol and the next unused one at each specified digit, with skips for every subset. If the holes total \(n\), of which \(e\) are even, adding 14 leaves \(7n-\max(e,n-e)\) holes on the sevenfold lift. This quantity is optimized over layouts before discarding them. The 11-coordinate multiplies the count by 10 when used and by 11 otherwise. The second Python enumeration checks all entries against the same table. SHA-256 of the newline-terminated counts in ascending mask order is aa891ffa256b031e9450bbc955518f2748f11a22d328586c81438eb013571424.

## 2. A restriction on every full cover

Call \(q\) direct if it is 3-smooth, unary if \(q=d p^j\) with \(d\) 3-smooth, \(p\ge5\) prime and \(j\ge1\), and mixed otherwise. Work on a common finite CRT period. The base is the parity and the entire 2- and 3-coordinates of \(x\). Write
\[
 b_5=0,\qquad b_p=(p-1)/2\quad(p=7,11,13),\qquad
 b_p=\lfloor 2p/3\rfloor\quad(p\ge17).
\]

**Survival claim.** At least \(0.0083260933595\) of the uniform bases avoid all direct rows and simultaneously retain a fraction strictly greater than \(b_p/p\) of every exterior \(p\)-coordinate after all unary rows. In particular there are at least \(b_p+1\) choices of first digit there. These are counts of distinct first digits with *some* surviving extension.

**Mixed classes forced on each such base.** The surviving product must be covered by compatible mixed boxes. Pass to any inclusion-minimal subcover. For each retained row choose a private point of the product. For every exterior \(p\) dividing that row, vary only the \(p\)-coordinate of this same point over all its survivors. Rows independent of \(p\) miss the whole line by privacy. Hence rows involving \(p\) that match this point on every other coordinate cover more than \(b_p/p\) of the full axis and use at least \(b_p+1\) different first digits. This works simultaneously for every prime of the row. Repeatedly deleting mixed rows without such a point cannot delete any member of a minimal subcover.

**Pair projection test.** Assign *any* two distinct exterior prime factors to each mixed row and keep only their first-digit conditions, enlarging the boxes. They still cover the product of surviving first-digit lists. In a minimal projected subcover take its largest active prime \(p\), necessarily at least 7. Vary it at a private point as above. Write \(i(p)=\#\{r\text{ prime}:5\le r<p\}\). We have \(b_p\ge 2i(p)\) by inspection through 13 and by counting residues \(1,5\bmod6\) for \(p\ge17\). Thus some pair \(r<p\) has at least **three distinct p-digits at the same r-digit**, with compatible base. In particular an assignment with at most two such digits everywhere rules out the proposed cover, even for mixed moduli with more than two exterior primes and arbitrary exponents.

Compare with the [ordered-coordinate criterion](https://github.com/1337isnot1337/solved-conjectures/blob/6aacd2bb/research/erdos-273-shifted-prime-cover/ordered-coordinates.md). Taking the two largest factors gives more than \(2i(p)\) distinct digits for some largest prime, with the smaller selected coordinates simultaneously matched. The unrestricted-box argument before projection also gives more than \(b_p\) in summed \(p^{1-v_p(q)}\) weight at the largest active prime. See also [Afwallah §7](https://github.com/srfahd/erdos-273/blob/main/PROOF.md) for a different threshold on two factors above 19.

**Limitation.** Local compatibility really is possible. Take \(q=35d\) for \(d=1,3,6,9\), with shifts \(71,211,421,631\), all prime. Require zero modulo \(5d\) and respectively \(0,1,2,3\bmod7\) on the same side. These satisfy the local digit counts on the common zero base, but miss the entire other side. The step from local obstructions to ruling out all mixed products is missing.

## 3. Proof and numerical certificate for survival

Use unit mass on each parity, total two. For fixed \(p\), a unary row contributes \(p^{1-j}\) to a load \(Z_p\) when its base matches. The fraction it forbids is at most this load divided by \(p\). Put \(g=p-b_p\). For any \(0\le t<g\), the event \(Z_p\ge g\) costs at most the expectation of \((Z_p-t)_+/(g-t)\).

For nonnegative \(a_i\),
\[
 E(\sum_i a_i1_{E_i}-t)_+=\sup_F(\sum_i a_i\Pr(F\cap E_i)-t\Pr(F)).
\]
For \(\Pr(F)=u\), intersections are bounded by \(\min(u,\Pr(E_i))\), attained together on nested initial intervals. Condition on all but one coordinate, replace that coordinate's events by initial intervals and iterate. This argument also applies to the fourth power by integrating hinges on the nonnegative axis. On each side the alignment replaces the match modulo \(d\) by \(d\mid Y\), with \(Y=2^I3^J\) and \(\Pr(Y=y)=1/(3y)\) on these products. The same ranks can be used on both sides. Since positive parts above a nonnegative threshold are superadditive on nonnegative loads, the sum of the two bounds is at most the pooled hinge. Distinctness across both sides allows each row once. All infinite majorants below enlarge a finite family.

Use the box \(0\le I\le22,0\le J\le14\). A candidate shift passes if coprime to the product of odd primes through 53 or itself a prime through 53. False positives only enlarge costs. For direct rows take \(3=\sum_{d\ 3\text{-smooth}}1/d\) and subtract \(d=1\) and the failed shifts inside the box. For \(5\le p\le601\) prime, let \(A_j(y)\) count divisors \(d\mid y\) passing the test on \(2dp^j+1\). Then
\[
 Z_p^{\rm aligned}\le A_1(y)+A_2(y)/p+\tau(y)/(p(p-1)).
\]
This sums all powers from the third on without primality screening. Outside the box use \(\tau(Y)p/(p-1)\) with no threshold subtraction in the numerator. The omitted first moment equals \(3-\sum_{\rm box}\tau(y)/(3y)\) by summing divisibility probabilities. The verifier sweeps the displayed right side's breakpoints and zero. Each stored pivot is in units \(1/[p(p-1)]\). Any one valid pivot suffices.

Beyond 601 use \(Z_p\le \tau(Y)p/(p-1)\) and \(g\ge p/3\). The summed cost is at most
\[
 81 E[\tau(Y)^4]\sum_{n>601}(n-1)^{-4}
 \le \frac{81}{3\cdot600^3}\prod_{r=2,3}
 \frac{r(r^3+11r^2+11r+1)}{(r-1)^4}.
\]
The factors follow by applying \(x\,d/dx+1\) four times to \(1/(1-x)\), multiplying by \(1-x\) and setting \(x=1/r\). The sum uses the integral from 600. The fourth-power bound pools both sides by superadditivity as before.

| Quantity | Outward numerator over \(10^{12}\) |
|---|---:|
| Direct upper | 1412487561597 |
| Unary through 601 upper | 570297751684 |
| Remainder upper | 562500000 |
| Remaining lower out of two | 16652186719 |

Divide the last quantity by two for the normalized survival claim.

## 4. A quantitative obstruction for the exact first side

The table in `../crosscheck/champ_d2_a0.txt` supplies the 34 A rows embedded as SEED. Direct counting checks that they cover modulo 151200, with distinct eligible moduli. Take \(D=1663200\). Allow B every unused divisor of \(D\) with eligible shift and every eligible \(d p^j\), \(d\mid D\), \(p>11\) prime, \(j\ge1\), at arbitrary residues. There is no restriction on the finite number of exterior primes or exponents.

The remaining head is mask 1492. Even adding missing rows for free, its optimum from §1, scaled by \(D/L\), less \(\sum D/q\) over all other eligible unused divisors leaves at least 226155 uncovered bases. Bound the number where *any* exterior axis is at least three quarters forbidden by the same hinge argument with \(g=3p/4\). The aligned rank is now \(\gcd(D,U)\) for uniform \(U\bmod D\), with multiplicity \(\varphi(D/y)\) at each divisor \(y\). There is no omitted box. Use the same two-power sieve and geometric remainder. Since \(\tau(D)=288\), for \(p>578\) even \(288p/(p-1)<3p/4\). The seed pivots are in units \(1/[4p(p-1)]\), each cost rounded up in whole base residues.

At most 196278 bases are lost this way. At least 29877 bases therefore retain more than one quarter of every exterior axis. CRT gives an actual hole over each one. The count is of base residues admitting a hole, not a density lower bound of 1.79% on the full expanded period.

Any completion retaining those A moduli must even satisfy
\[
 \sum_{q\ \text{outside this B family on B}}\frac{4^{\#\{p>11:p\mid q\}}}{q}
 \ \ge\ 29877/D.
\]
Indeed, sample each good base with mass \(1/D\), then take uniform independent surviving exterior strings and uniform extra digits above the powers in \(D\). Conditioning each exterior coordinate inflates a row probability by at most four. The base restriction and higher central digits together cost at most the reciprocal of the 11-smooth part. The exceptional rows must cover this entire subprobability measure.
