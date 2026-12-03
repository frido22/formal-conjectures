/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block

/-! # A strict spectral matching gap in every order at least three -/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

/-- In each order at least three, one pair of simple, disjoint spectra has orbit distance
36 under every finite repetition, while every eigenvalue matching costs more. -/
theorem exists_simple_disjoint_spectra_with_matching_gap (n : ℕ) :
    ∃ a b : Fin (3 + n) → ℂ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ k : ℕ, 0 < k →
        orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ Matrix.diagonal a)
          (Matrix.blockDiagonal fun _ : Fin k ↦ Matrix.diagonal b) = 36) ∧
      ∀ σ : Equiv.Perm (Fin (3 + n)), ∃ i, 36 < ‖a i - b (σ i)‖ := by
  sorry

end UnitaryOrbitAmplification
