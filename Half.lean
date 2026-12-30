module

public import Erdos273

/-! A 16-row certificate for the progression 0 modulo 2.
This certificate covers even integers only. -/

@[expose] public section

namespace Checked

def rows16 : Table :=
  [⟨4, 0, .step 5 2 [.two, .two]⟩,
   ⟨6, 2, .step 7 3 [.two, .step 3 2 [.two]]⟩,
   ⟨12, 6, .step 13 2 [.two, .two, .step 3 2 [.two]]⟩,
   ⟨18, 10, .step 19 2 [.two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨36, 22, .step 37 2 [.two, .two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨72, 34, .step 73 5 [.two, .two, .two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨96, 46, .step 97 5 [.two, .two, .two, .two, .two, .step 3 2 [.two]]⟩,
   ⟨108, 70, .step 109 6 [.two, .two, .step 3 2 [.two], .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨180, 34, .step 181 2 [.two, .two, .step 3 2 [.two], .step 3 2 [.two], .step 5 2 [.two, .two]]⟩,
   ⟨192, 94, .step 193 5 [.two, .two, .two, .two, .two, .two, .step 3 2 [.two]]⟩,
   ⟨240, 166, .step 241 7 [.two, .two, .two, .two, .step 3 2 [.two], .step 5 2 [.two, .two]]⟩,
   ⟨270, 268, .step 271 6 [.two, .step 3 2 [.two], .step 3 2 [.two], .step 3 2 [.two], .step 5 2 [.two, .two]]⟩,
   ⟨432, 358, .step 433 5 [.two, .two, .two, .two, .step 3 2 [.two], .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨540, 430, .step 541 2 [.two, .two, .step 3 2 [.two], .step 3 2 [.two], .step 3 2 [.two], .step 5 2 [.two, .two]]⟩,
   ⟨576, 574, .step 577 5 [.two, .two, .two, .two, .two, .two, .step 3 2 [.two], .step 3 2 [.two]]⟩,
   ⟨2160, 1942, .step 2161 23 [.two, .two, .two, .two, .step 3 2 [.two], .step 3 2 [.two], .step 3 2 [.two], .step 5 2 [.two, .two]]⟩]

def tree16 : CoverTree :=
  .branch 2 [.leaf 0, .branch 3 [.leaf 1, .leaf 2, .branch 3 [.leaf 3, .leaf 4, .branch 2 [.leaf 5, .branch 3 [.leaf 7, .branch 2 [.branch 2 [.leaf 6, .branch 2 [.leaf 14, .leaf 9]], .leaf 12], .branch 2 [.branch 5 [.leaf 8, .leaf 10, .leaf 11, .leaf 13, .leaf 15], .branch 2 [.leaf 6, .branch 2 [.leaf 9, .leaf 14]]]]]]]]

theorem half_cover :
    ∃ rows : Table, rows.length = 16 ∧ (rows.map Row.m).Nodup ∧
      (∀ i : Fin rows.length, 4 ≤ (rows.get i).m ∧ ((rows.get i).m + 1).Prime) ∧
      (∀ x : ℤ, ∃ i : Fin rows.length, 2 * x % (rows.get i).m = (rows.get i).a) := by
  have hc : checkTree rows16 2 0 tree16 := by decide +kernel
  have hg : rows16.all (Row.check 5) = true := by decide +kernel
  have hd : (rows16.map Row.m).IsChain (· < ·) := by decide +kernel
  have hp : ∀ i : Fin rows16.length, 4 ≤ (rows16.get i).m ∧ ((rows16.get i).m + 1).Prime := by
    intro i
    have h := List.all_eq_true.mp hg _ (rows16.get_mem i)
    simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨Nat.le_of_succ_le_succ h.1.1.2, h.1.2 ▸ Pratt.sound _ h.2⟩
  refine ⟨rows16, rfl, hd.pairwise.nodup, hp, ?_⟩
  intro x
  let m := fun i => (rows16.get i).m
  let L := ∏ i, m i
  have hL : 0 < L := Finset.prod_pos fun i _ => lt_of_lt_of_le (by decide : 0 < 4) (hp i).1
  have hn : (L : ℤ) ≠ 0 := by omega
  obtain ⟨i, hi⟩ := tree_sound rows16 tree16 2 0 hc (x % L).toNat
  have hmi : (m i : ℤ) ∣ L := Int.natCast_dvd_natCast.mpr
    (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  refine ⟨i, ?_⟩
  have hz := congrArg (Nat.cast : ℕ → ℤ) hi
  rw [zero_add, Int.natCast_emod, Nat.cast_mul, Nat.cast_ofNat,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn)] at hz
  have he : x % (L : ℤ) ≡ x [ZMOD m i] := Int.emod_emod_of_dvd _ hmi
  have eq : 2 * x % (m i : ℤ) = 2 * (x % L) % (m i : ℤ) := (he.mul_left 2).symm
  exact eq.trans hz

end Checked
