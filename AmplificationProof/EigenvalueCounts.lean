/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

/-! # Strict and weak eigenvalue counts at zero -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Strict negative eigenvalue count, including multiplicities. -/
noncomputable def negativeCount (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ z.re < 0)

/-- Nonpositive eigenvalue count, including multiplicities at zero. -/
noncomputable def nonpositiveCount (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ z.re ≤ 0)

/-- Counting the strict negative spectrum of the opposite matrix counts precisely
the eigenvalues omitted by the original weak negative count. -/
theorem negativeCount_neg_add_nonpositiveCount (A : Mat J) (hA : A.IsHermitian) :
    negativeCount (-A) + nonpositiveCount A = Fintype.card J := by
  classical
  let U := hA.eigenvectorUnitary
  let D := diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have hspec : A = U.val * D * U.valᴴ := hA.spectral_theorem
  have hneg : -A = U.val * (-D) * U.valᴴ := by rw [hspec, Matrix.mul_neg, Matrix.neg_mul]
  have hp : (-A).charpoly = (diagonal fun i ↦ ((-hA.eigenvalues i : ℝ) : ℂ)).charpoly := by
    rw [hneg, charpoly_mul_comm, ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]
    simp [D, diagonal_neg]
  have hroots (f : J → ℝ) : (diagonal fun i ↦ (f i : ℂ)).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (f i : ℂ)) := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [negativeCount, hp, hroots, nonpositiveCount, hA.roots_charpoly_eq_eigenvalues,
    Multiset.countP_map, Multiset.countP_map]
  change (Finset.univ.filter fun i ↦ -hA.eigenvalues i < 0).card +
    (Finset.univ.filter fun i ↦ hA.eigenvalues i ≤ 0).card = Fintype.card J
  simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ 0 < hA.eigenvalues i)

end UnitaryOrbitAmplification
