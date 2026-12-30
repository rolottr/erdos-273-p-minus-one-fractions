# Prior work on Erdős 273

All links and search results below were reviewed on **2026-12-30 UTC**.
Dates attached to entries refer to the source records. Reports of bounds
and proofs are attributed claims unless explicitly reproduced here.

## A same-day claim affecting interpretation

[Peilin Liu, 2026-12-30](https://github.com/peilinliu66-dev/erdos-273-shifted-primes/tree/ec3898f6d3dc412abbd19744337d6791e5215e5f)
proposes a **negative answer to the unrestricted problem**. The report
describes a traversal of 303 roots, distinguishes coverage of the search
domain from checking the local inequalities, and records that a subsequent
rerun stopped early. See the [manuscript](https://github.com/peilinliu66-dev/erdos-273-shifted-primes/blob/ec3898f6d3dc412abbd19744337d6791e5215e5f/E273-proof-en.md)
and [data release](https://github.com/peilinliu66-dev/erdos-273-shifted-primes/releases/tag/e273-data-1).
The author reports no independent verification. We have not replayed the
proof. A confirmed negative answer would rule out a passing threshold-five
certificate and subsume the restricted nonexistence results. It would
leave the known variant and the even-integer construction intact.

## Statement and trackers

- Erdős and Graham, *Old and New Problems and Results in Combinatorial
  Number Theory* (1980), p. 24. [T. F. Bloom’s catalogue](https://www.erdosproblems.com/273)
  (edited 2025-10-01) credits Selfridge with the example using divisors
  of 360 when 3 is allowed. The catalogue asks for a covering system.
- [Erdős Ledger API](https://erdosledger.com/api/problems/273), snapshot
  2026-12-26, and [erdosproblems.ai](https://erdosproblems.ai/problems/273)
  both list the main question as open. The Ledger snapshot predates Liu’s
  posting. Their records include Ideal Ombrer’s [range and parity work](https://github.com/idealombrer/erdos-273-covering-pm1)
  (2026-07-11), Rafik Zeraoulia’s [LCM claim](https://zenodo.org/records/21613011)
  (2026-07-26) and [Plasma AI’s bounded exclusion](https://github.com/plasma-ai/erdos/blob/main/wiki/problems/covering_systems/E0273/claims/2026_10_19_plasma_ai.md)
  (2026-10-19). The Ledger also records [sntntHb](https://zenodo.org/records/24786370)
  (2026-12-03), [Filip Majchrzak](https://zenodo.org/records/25027823)
  (2026-12-09) and [Lluis Eriksson](https://github.com/lluiseriksson/erdos-273-frontier)
  (2026-12-11) on restrictions on possible covers.
- [Erdős Problem a Day](https://erdosproblemaday.com/problem/273) shows
  OPEN from the 2025-08-31 database and a [skipped report](https://erdosproblemaday.com/report/273)
  dated 2026-07-28. [MathMining](https://mathmining.xyz/) lists 18
  submissions, all claiming partial results. The 16 partial verdicts,
  one unverified verdict and one verified verdict include multiple revisions.
  Seven entries are marked as replaced. Fahd Afwallah’s [submissions](https://erdosproblemaday.com/submission/8c4dxr)
  (2026-12-21 through 2026-12-25) address prime-factor restrictions.
  Sergio Pérez submitted [reductions](https://erdosproblemaday.com/submission/zpcdyk)
  on 2026-12-22 and [an update](https://erdosproblemaday.com/submission/cq112c)
  on 2026-12-27. The [verified entry by David Balsa](https://erdosproblemaday.com/submission/jkdkd7)
  (2026-12-25, reviewed 2026-12-26) is a conditional LCM bound using
  [Afwallah’s input](https://erdosproblemaday.com/submission/mzk6sk).
- Palomar Registry returned zero results for
  [erdos 273](https://data.palomar-registry.org/api/v1/results?q=erdos%20273)
  and [erdős 273](https://data.palomar-registry.org/api/v1/results?q=erd%C5%91s%20273)
  at revision 4680. A search miss cannot establish priority.

## Lean statements and related formalizations

[Formal Conjectures main at 384a0d0e](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/273.lean)
matched the [build pin](https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/273.lean)
byte for byte (Git blob `d6497d777260a0227a88277ca6c200edc5a45ba1`).
It labels the ℤ case open and the ℕ variant solved.
See [Paul-Lez’s original PR](https://github.com/google-deepmind/formal-conjectures/pull/597)
(2025-08-20), [the status correction](https://github.com/google-deepmind/formal-conjectures/pull/1166)
(2025-10-29), and [earlier work by theaustinhatfield](https://github.com/google-deepmind/formal-conjectures/pull/2431)
(2026-03-02) on the variant.

A changed-file scan of [2,544 open PRs](https://github.com/google-deepmind/formal-conjectures/pulls)
found three touching the problem file. [4198](https://github.com/google-deepmind/formal-conjectures/pull/4198)
(2026-06-08) and [7494](https://github.com/google-deepmind/formal-conjectures/pull/7494)
(2026-10-20) change imports there. [Jbsco’s 8741](https://github.com/google-deepmind/formal-conjectures/pull/8741/files)
(2026-11-30) proves the variant. Its explicit 12 rows are used in
`Selfridge.lean`. The current proof checks a tree and Pratt certificates.

The BoltonBailey audits of the
[main statement](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/273/Erdos273-erdos_273.json)
and [variant](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/273/Erdos273-erdos_273-variants-three.json)
both give severity 1, addressing distinctness and the change of domain.
Neither [open PR 2](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/2)
nor [PR 4](https://github.com/BoltonBailey/formal-conjectures-ai-review/pull/4)
touches these audits.

[LeanLab’s residue-tree formalization](https://github.com/sthubbar/lean-lab-ci/blob/411aeacf882cff52e2a8178999982fb7b5ffd1e8/LeanLab/LeanLab/OpenProblems/Erdos273Tree.lean)
(2026-12-29 mirror) includes soundness, completeness and a Selfridge
example. [Ahraz Arifuddin’s Foundation-0 work](https://github.com/Foundation-0/math0/pull/181)
(2026-12-18) reports conditional lifting, a Lean-checked parity cover
with [126 rows](https://github.com/Foundation-0/math0/blob/0086bf17e9962e128aca636a0db0d196efd263df/studies/erdos-open-progress/erdos_273/half/rows.txt),
necessary conditions and an incomplete full cover. Related one-parity
constructions include [Calvin Cheng](https://zenodo.org/records/24152450)
(2026-11-12, 128 rows), [Haosen Wang](https://github.com/haosenwang1018/erdos-273-shifted-prime-covering)
(2026-12-04) and [VyMath](https://github.com/VyMath/erdos-273-covering-bounds/tree/6382401d02f7f7f05bd57834227c2f76f0851915)
(2026-12-30). Some impose the stronger condition that the half-modulus is
at least 3. Our table uses 2. Row counts alone do not compare those tasks.

## Repository search

On 2026-12-30 the GitHub searches for [erdos-273](https://github.com/search?q=erdos-273&type=repositories)
and [erdos_273](https://github.com/search?q=erdos_273&type=repositories)
returned the same 21 repositories. A further [erdos273 search](https://github.com/search?q=erdos273&type=repositories)
returned five within those results. Alongside the work cited above, see
[Mohamed Zohdy’s Lean LCM bound](https://github.com/MohamedZohdy9/erdos273-lean),
[DenisUkranian’s partial Lean results](https://github.com/DenisUkranian/erdos-273-coverings/tree/f79f5a708fd975bd949fbf052cfeee5cc1181e0b),
[Afwallah](https://github.com/srfahd/erdos-273), [Pérez](https://github.com/sergiopereez/erdos-273),
[Balsa](https://github.com/davidbp87-droid/erdos-273-covering-lcm-bound),
[veljjanoski](https://github.com/veljjanoski/erdos273), [soto-kai](https://github.com/soto-kai/erdos273-lcm-bound),
[jounih](https://github.com/jounih/erdos-273-p59999), [reescalder](https://github.com/reescalder/erdos-273),
[Sanexxxx777](https://github.com/Sanexxxx777/erdos-computational-bounds),
[Jared Wilder’s parity and SAT work](https://github.com/jaredwilder/erdos273-covering-systems)
and [related searches](https://github.com/jaredwilder/erdos-computational-searches),
[LevityLeads](https://github.com/LevityLeads/erdos-solvers),
[zaidwhy](https://github.com/zaidwhy/erdos-swing) and
[Vibe Mathing](https://github.com/vibemathing/problem-um-ep-273-erd-s-problem-273-3b1201fb).
[One result](https://github.com/dlwognsdc610-maker/Erdos273) was empty.
The [ordered-coordinate argument](https://github.com/1337isnot1337/solved-conjectures/blob/6aacd2bb/research/erdos-273-shifted-prime-cover/ordered-coordinates.md)
is also relevant to the mixed-factor test. No public formalization located
in this review superseded the entire package.

A [Lean code search](https://github.com/search?q=erdos_273+extension%3Alean&type=code)
also found variant proofs by [xccElephant](https://github.com/xccElephant/justin-sun-prize-lean/blob/525151c24254f532093d0fb286710c66a1b0d169/JspBounties/Erdos273.lean)
and [vclm808](https://github.com/vclm808/lean-agent-proofs/blob/5330becf42dc961feef3e5301b422cbbf88653a2/formal-conjectures/erdos273/273.lean),
plus [conditional reductions](https://github.com/lefttosolve2/open-math-agents/blob/76b726561b719bdbc300c351f5cdfdf138831ffd/reductions/Erdos273.erdos_273.R3.lean).
A [separate Lean example](https://github.com/kavanaghpatrick/aristotle-math-problems/tree/2425339a625bf9e9edef22efee04471db6562bcb/results_v07/79b6d42e)
explicitly permits repeated moduli and uses modulus 4 four times. It solves
a weaker formulation.
