module

public import Erdos273

@[expose] public section

namespace Checked

-- Test rows from google-deepmind/formal-conjectures PR 8741.
def rows3 : Table :=
  [⟨2, 0, .step 3 2 [.two]⟩,
   ⟨4, 1, .step 5 2 [.two, .two]⟩,
   ⟨6, 1, .step 7 3 [.two, .step 3 2 [.two]]⟩,
   ⟨10, 1, .step 11 2 [.two, .step 5 2 [.two, .two]]⟩,
   ⟨12, 3, .step 13 2 [.two, .two, .step 3 2 [.two]]⟩,
   ⟨18, 5, .step 19 2 [.two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨30, 5, .step 31 3 [.two, .step 3 2 [.two], .step 5 2 [.two, .two]]⟩,
   ⟨36, 11, .step 37 2 [.two, .two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨40, 3, .step 41 6 [.two, .two, .two, .step 5 2 [.two, .two]]⟩,
   ⟨60, 47, .step 61 2 [.two, .two, .step 3 2 [.two], .step 5 2 [.two, .two]]⟩,
   ⟨72, 71, .step 73 5 [.two, .two, .two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨180, 179, .step 181 2 [.two, .two, .step 3 2 [.two], .step 3 2 [.two], .step 5 2 [.two, .two]]⟩]

def tree3 : CoverTree :=
  .branch 2 [.leaf 0, .branch 2 [.leaf 1, .branch 3 [.leaf 4, .leaf 2, .branch 3 [.leaf 7, .leaf 5, .branch 2 [.branch 5 [.leaf 6, .leaf 9, .leaf 11, .leaf 3, .leaf 8], .leaf 10]]]]]

set_option maxRecDepth 8192 in
theorem accepted : accept 3 rows3 tree3 = true := by decide +kernel

theorem variants.three : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} :=
  natCover (verify accepted)

end Checked
