/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Second variation at a common contact subspace -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K I : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

/-- The second-order Schur complement for a contact with positive transverse gap. -/
noncomputable def contactCurvature (A B : Mat J) : Mat J :=
  (B-A) - (B+A)*(B-A)⁻¹*(B+A)

/-- A continuous Hermitian path through a positive definite matrix stays positive near zero. -/
theorem eventually_posDef [Nonempty J] (F : ℝ → Mat J) (hF : ∀ t, (F t).IsHermitian)
    (hcont : Continuous F) (h₀ : (F 0).PosDef) : ∀ᶠ t in 𝓝 (0 : ℝ), (F t).PosDef := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < (hF t).eigenvalues i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t ↦ (hF t).eigenvalues i) := continuous_ordered_eigenvalue F hF hcont _
    exact continuousAt_const.eventually_lt hc.continuousAt (h₀.eigenvalues_pos i)
  filter_upwards [he] with t ht using (hF t).posDef_iff_eigenvalues_pos.mpr ht

end UnitaryOrbitAmplification
