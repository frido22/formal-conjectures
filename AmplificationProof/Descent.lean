/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import Mathlib.Analysis.Matrix.Order

/-! # Expressing matrix approximation as a positive semidefinite constraint -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator
local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open scoped ComplexOrder

/-- The finite Gram inequality for a candidate fit at radius `r`. -/
def gramFit (a b : ι → ℂ) (r : ℕ) (U : Mat ι) : Prop :=
  (algebraMap ℝ (Mat ι) ((r : ℝ) ^ 2) -
    (spectralResidual a b U)ᴴ * spectralResidual a b U).PosSemidef

private theorem gramFit_iff (a b : ι → ℂ) (r : ℕ) (U : Mat ι) :
    gramFit a b r U ↔ ‖spectralResidual a b U‖ ≤ (r : ℝ) := by
  open scoped MatrixOrder in
  rw [gramFit, ← Matrix.le_iff, ← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg,
    Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg r)]

/-- At an integer radius the diagonal orbit bound is equivalent to a unitary Gram certificate. -/
theorem diagonal_fit_iff [Nonempty ι] (a b : ι → ℂ) (r : ℕ) :
    orbitDist (diagonal a) (diagonal b) ≤ (r : ℝ) ↔
      ∃ U : unitaryGroup ι ℂ, gramFit a b r U := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
    exact ⟨U, (gramFit_iff ..).mpr (by rw [spectralResidual_eq, norm_intertwiner, ← hU]; exact h)⟩
  · rintro ⟨U, hU⟩
    have h := (gramFit_iff ..).mp hU
    rw [spectralResidual_eq, norm_intertwiner] at h
    exact (orbitDist_le _ _ U).trans h

end UnitaryOrbitAmplification
