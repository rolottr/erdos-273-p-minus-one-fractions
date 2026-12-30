# A joint seed on period 720

Search all admissible full moduli dividing 720, one residue each. Adding
missing moduli can only reduce the gap count and the larger parity count.

Translate to 0 modulo 4 and either 1 (disjoint) or 0 (overlap) modulo 6 by
CRT. Translation may swap the two parities, preserving both objectives.
A class contained in an earlier one may be moved elsewhere without losing
coverage. Thus exclude at 12 all residues already taken by 4 or 6, at 16
multiples of 4, and at 18 the chosen residue modulo 6. Translation by a
multiple of 12 normalizes the residues at 16 and 18 to their least
representatives modulo 4 and 6 simultaneously. The translation parameter is
determined modulo 4 and 3, respectively. At 36 and 72 it suffices to hit at
least one current gap. The earlier reciprocal sum is below 1 at each step.
The loop checks 55812 disjoint and
87576 overlapping starts.

Each remaining modulus is 5d with d even and dividing 144. Among the five
lifts of a gap x modulo 144 it can hit exactly one if x matches its d-residue,
and none otherwise. For each d and parity take the maximum gap count of a
single residue modulo d. Subtracting these maxima independently ignores
overlaps, hence gives a lower bound for each of the 64 parity assignments.
A start whose total bound reaches the current total and twice the current
worst-parity incumbent cannot strictly improve either objective.

In all four winning assignments each parity gets at most five columns.
Assign distinct digits modulo 5 within that parity, so all the maxima are
realized. Direct enumeration checks the layouts.

| Relative position at 4 and 6 | Minimum gaps out of 720 | Minimum maximum parity gaps out of 360 |
|---|---:|---:|
| Disjoint | 168 | 86 |
| Overlap | 198 | 107 |

These finite computations cannot exclude a cover with a larger period.
The two objectives have separate witnesses. The C++ replay uses frequency
arrays and includes redundant classes. It shares the translation reduction
and the parity bound with Python. The cross-check compares all four numeric
optima only. Python also checks attainment directly.
