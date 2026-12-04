/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil

/-! # A site-by-site criterion for a pencil to separate a radius -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The site matrix shifted by the cutoff at which negative inertia is measured. -/
noncomputable def shiftedSite {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (z : ℂ) (t : ℝ) :=
  S + (z • spinUpper m + (z • spinUpper m)ᴴ) - scalar _ (t : ℂ)

/-- A real cutoff shift preserves Hermiticity of the site. -/
theorem shiftedSite_hermitian {m : ℕ} {S : Mat (Fin m ⊕ Fin m)} (hS : S.IsHermitian)
    (z : ℂ) (t : ℝ) : (shiftedSite S z t).IsHermitian := by
  apply (hS.add (isHermitian_add_transpose_self _)).sub
  rw [scalar_apply, isHermitian_diagonal_iff]
  simp [IsSelfAdjoint]

end UnitaryOrbitAmplification
