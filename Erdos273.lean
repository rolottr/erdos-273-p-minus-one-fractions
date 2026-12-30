module

public import FormalConjecturesForMathlib.NumberTheory.CoveringSystem
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.Ring

/-! A residue-tree checker for shifted-prime covers. No enumeration of a common period. -/

@[expose] public section

namespace Checked

/-- Binary exponentiation. The base case keeps the specification valid for any fuel.
The evaluator starts with fuel equal to the exponent, and exits when it reaches zero. -/
def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, e => a ^ e % p
  | n + 1, a, e =>
    if e = 0 then 1 % p else
      (modPow p n (a * a % p) (e / 2) * a ^ (e % 2)) % p

theorem modPow_cast (p n a e : ℕ) :
    (modPow p n a e : ZMod p) = (a : ZMod p) ^ e := by
  induction n generalizing a e with
  | zero => simp [modPow, ZMod.natCast_mod]
  | succ n ih =>
    rw [modPow]
    split
    · subst e
      simp [ZMod.natCast_mod]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
        ← sq, ← pow_mul, ← pow_add, Nat.div_add_mod]

inductive Pratt where
  | two
  | step (p g : ℕ) (factors : List Pratt)

def Pratt.num : Pratt → ℕ
  | .two => 2
  | .step p _ _ => p

def powerOne (p a e : ℕ) : Bool := modPow p e a e == 1 % p

theorem powerOne_iff (p a e : ℕ) : powerOne p a e ↔ (a : ZMod p) ^ e = 1 := by
  rw [← modPow_cast p e, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
  simp only [powerOne, beq_iff_eq, Nat.ModEq]
  suffices modPow p e a e % p = modPow p e a e by rw [this]
  cases e with
  | zero => simp [modPow]
  | succ n => simp [modPow]

mutual
  def Pratt.check : Pratt → Bool
    | .two => true
    | .step p g fs =>
      (fs.map Pratt.num).prod == p - 1 && powerOne p g (p - 1) && checkFactors p g fs
  def checkFactors (p g : ℕ) : List Pratt → Bool
    | [] => true
    | f :: fs => f.check && !powerOne p g ((p - 1) / f.num) && checkFactors p g fs
end

theorem Pratt.sound (c : Pratt) : c.check → c.num.Prime := by
  induction c using Pratt.rec (motive_2 := fun fs =>
      ∀ p g, checkFactors p g fs → ∀ q : ℕ, q.Prime → q ∣ (fs.map Pratt.num).prod →
        (g : ZMod p) ^ ((p - 1) / q) ≠ 1) with
  | two => exact fun _ => Nat.prime_two
  | step p g fs ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq, powerOne_iff, num]
    rintro ⟨⟨he, hpow⟩, h⟩
    exact lucas_primality p g hpow (he ▸ ih p g h)
  | nil =>
    rename_i p g _ q hq h
    exact (hq.ne_one (Nat.eq_one_of_dvd_one (by simpa using h))).elim
  | cons f fs hf ih =>
    rename_i p g h q hq hd
    simp only [checkFactors, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h
    rw [List.map_cons, List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h1 | h2
    · rw [(Nat.prime_dvd_prime_iff_eq hq (hf h.1.1)).mp h1]
      exact fun he => h.1.2 ((powerOne_iff _ _ _).mpr he)
    · exact ih p g h.2 q hq h2

structure Row where
  m : ℕ
  a : ℕ
  prime : Pratt

abbrev Table := List Row

def Row.check (lower : ℕ) (r : Row) : Bool :=
  1 < r.m && lower ≤ r.m + 1 && r.prime.num == r.m + 1 && r.prime.check

inductive CoverTree where
  | leaf (idx : ℕ)
  | branch (p : ℕ) (children : List CoverTree)

mutual
  def checkTree (rows : Table) (M r : ℕ) : CoverTree → Bool
    | .leaf i =>
      match rows[i]? with
      | none => false
      | some row => M % row.m == 0 && r % row.m == row.a
    | .branch p cs => 0 < p && cs.length == p && checkForest rows (M * p) r M cs
  def checkForest (rows : Table) (stride r step : ℕ) : List CoverTree → Bool
    | [] => true
    | c :: cs => checkTree rows stride r c && checkForest rows stride (r + step) step cs
end

def Hits (rows : Table) (x : ℕ) : Prop :=
  ∃ i : Fin rows.length, x % (rows.get i).m = (rows.get i).a

theorem tree_sound (rows : Table) (t : CoverTree) :
    ∀ M r, checkTree rows M r t → ∀ k, Hits rows (r + M * k) := by
  induction t using CoverTree.rec (motive_2 := fun cs =>
      ∀ s r m, checkForest rows s r m cs → ∀ j, j < cs.length → ∀ k,
        Hits rows (r + m * j + s * k)) with
  | leaf i =>
    intro M r h k
    rw [checkTree] at h
    split at h
    · contradiction
    next row heq =>
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp heq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨⟨i, hi⟩, ?_⟩
      change (r + M * k) % rows[i].m = rows[i].a
      rw [Nat.add_mod, Nat.mul_mod, h.1, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, h.2]
  | branch p cs ih =>
    intro M r h k
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hc := ih _ _ _ h.2 (k % p) (h.1.2.symm ▸ Nat.mod_lt k h.1.1) (k / p)
    rw [add_assoc, mul_assoc, ← mul_add, Nat.mod_add_div] at hc
    exact hc
  | nil => rename_i s r m h j hj k; simp at hj
  | cons c cs hc ih =>
    rename_i s r m h j hj k
    simp only [checkForest, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using hc _ _ h.1 k
    | succ j =>
      have hh := ih _ _ _ h.2 j (by simpa using hj) k
      convert hh using 1
      ring

/-- The order check is linear and implies distinctness. -/
def accept (lower : ℕ) (rows : Table) (t : CoverTree) : Bool :=
  rows.all (Row.check lower) &&
    decide ((rows.map Row.m).IsChain (· < ·)) && checkTree rows 1 0 t

structure Verified (lower : ℕ) (rows : Table) : Prop where
  good : ∀ i : Fin rows.length, 1 < (rows.get i).m ∧ lower ≤ (rows.get i).m + 1 ∧
    ((rows.get i).m + 1).Prime
  unique : (rows.map Row.m).Nodup
  hits : ∀ x, Hits rows x

theorem verify {lower : ℕ} {rows : Table} {t : CoverTree} (h : accept lower rows t) :
    Verified lower rows := by
  simp only [accept, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1.2.pairwise.nodup, fun x => ?_⟩
  · intro i
    have hg := h.1.1 _ (rows.get_mem i)
    simp only [Row.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg
    exact ⟨hg.1.1.1, hg.1.1.2, hg.1.2 ▸ Pratt.sound _ hg.2⟩
  · simpa using tree_sound rows t 1 0 h.2 x

theorem Verified.inj {lower : ℕ} {rows : Table} (v : Verified lower rows) :
    Function.Injective (fun i => (rows.get i).m) := by
  intro i j h
  have he : (rows.map Row.m).get (i.cast (by simp)) =
      (rows.map Row.m).get (j.cast (by simp)) := by simpa using h
  have hv := congrArg Fin.val (List.nodup_iff_injective_get.mp v.unique he)
  exact Fin.ext hv

open Pointwise

theorem natCover {lower : ℕ} {rows : Table} (v : Verified lower rows) :
    ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ lower ≤ p ∧
      c.moduli i = Ideal.span {↑(p - 1)} := by
  refine ⟨{
    ι := Fin rows.length
    residue := fun i => (rows.get i).a
    moduli := fun i => Ideal.span {(rows.get i).m}
    unionCovers := Set.eq_univ_of_forall fun x => ?_
    ne_bot := fun i => ?_
    ne_top := fun i => ?_
    injective_moduli := fun i j he => ?_ }, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := v.hits x
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_add.mpr ⟨_, rfl, (rows.get i).m * (x / (rows.get i).m),
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩⟩
    rw [← hi, Nat.mod_add_div]
  · have := (v.good i).1
    rw [Ne, Ideal.span_singleton_eq_bot]
    omega
  · have := (v.good i).1
    rw [Ne, Ideal.span_singleton_eq_top, Nat.isUnit_iff]
    omega
  · exact v.inj (associated_iff_eq.mp (Ideal.span_singleton_eq_span_singleton.mp he))
  · exact ⟨_, (v.good i).2.2, (v.good i).2.1, by simp⟩

theorem intCover {lower : ℕ} {rows : Table} (v : Verified lower rows) :
    ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ lower ≤ p ∧
      c.moduli i = Ideal.span {↑(p - 1)} := by
  let m := fun i => (rows.get i).m
  let a := fun i => (rows.get i).a
  refine ⟨{
    ι := Fin rows.length
    residue := fun i => ↑(a i)
    moduli := fun i => Ideal.span {↑(m i)}
    unionCovers := Set.eq_univ_of_forall fun x => ?_
    ne_bot := fun i => ?_
    ne_top := fun i => ?_
    injective_moduli := fun i j he => ?_ }, fun i => ?_⟩
  · let L := ∏ i, m i
    have hp : 0 < L := Finset.prod_pos fun i _ => Nat.zero_lt_of_lt (v.good i).1
    have hn : (L : ℤ) ≠ 0 := by omega
    obtain ⟨i, hi⟩ := v.hits (x % L).toNat
    have hd : (m i : ℤ) ∣ L := Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    have hx : x % (m i : ℤ) = a i := by
      change (x % (L : ℤ)).toNat % m i = a i at hi
      have hz := congrArg (Nat.cast : ℕ → ℤ) hi
      rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ hn),
        Int.emod_emod_of_dvd _ hd] at hz
      exact hz
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_add.mpr ⟨_, rfl, (m i : ℤ) * (x / m i),
      Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), ?_⟩⟩
    rw [← hx, Int.emod_add_mul_ediv]
  · have : 1 < m i := (v.good i).1
    rw [Ne, Ideal.span_singleton_eq_bot]
    omega
  · have : 1 < m i := (v.good i).1
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]
    omega
  · apply v.inj
    have hass := Ideal.span_singleton_eq_span_singleton.mp he
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hass.dvd)
      (Int.natCast_dvd_natCast.mp hass.symm.dvd)
  · exact ⟨_, (v.good i).2.2, (v.good i).2.1, by simp [m]⟩

theorem of_certificate {rows : Table} {t : CoverTree} (h : accept 5 rows t) :
    ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} :=
  intCover (verify h)

end Checked

namespace Checked

section Calibration

private def small : Row := ⟨2, 0, .step 3 2 [.two]⟩

example : checkTree [small] 2 0 (.leaf 0) = true := by decide +kernel
example : checkTree [small] 1 0 (.leaf 0) = false := by decide +kernel
example : checkTree [small] 2 1 (.leaf 0) = false := by decide +kernel
example : checkTree [small] 2 0 (.leaf 1) = false := by decide +kernel
example : checkTree [small] 1 0 (.branch 0 []) = false := by decide +kernel
example : checkTree [small] 1 0 (.branch 2 [.leaf 0]) = false := by decide +kernel
example : small.check 5 = false := by decide +kernel
example : Pratt.check (.step 3 1 [.two]) = false := by decide +kernel
example : Pratt.check (.step 5 2 [.two]) = false := by decide +kernel
example : Pratt.check (.step 9 2 [.two, .two, .two]) = false := by decide +kernel

end Calibration

end Checked
