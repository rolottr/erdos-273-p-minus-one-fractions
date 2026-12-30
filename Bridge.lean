/-
Adapted from FormalConjectures/ErdosProblems/273.lean.
Copyright 2025 The Formal Conjectures Authors. Apache-2.0.
The two types are reproduced here with local proofs and a certificate
hypothesis on the main statement. See scripts/check_types.py.
-/
module

public import Selfridge

@[expose] public section

theorem matches_three : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} :=
  Checked.variants.three

theorem conditional_main {rows : Checked.Table} {tree : Checked.CoverTree}
    (h : Checked.accept 5 rows tree) : ∃ c : StrictCoveringSystem ℤ, ∀ i, ∃ (p : ℕ), p.Prime ∧ 5 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} :=
  Checked.of_certificate h
