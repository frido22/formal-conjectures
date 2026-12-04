/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Rank-one changes to a Hermitian pencil at a fixed cutoff -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J I : Type*} [Fintype J] [DecidableEq J]

/-- Each ordered eigenvalue is continuous along a continuous Hermitian path. -/
theorem continuous_ordered_eigenvalue [Nonempty J] (M : ℝ → Mat J)
    (hM : ∀ s, (M s).IsHermitian) (hc : Continuous M) (i : Fin (Fintype.card J)) :
    Continuous (fun s ↦ (hM s).eigenvalues₀ i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro e he
  obtain ⟨d, hd, hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := s)) e he
  refine ⟨d, hd, fun {t} ht ↦ ?_⟩
  have hx := abs_eigenvalue_sub_le_orbitDist _ _ (hM t) (hM s) i
  have hy : orbitDist (M t) (M s) ≤ ‖M t-M s‖ := by simpa using orbitDist_le (M t) (M s) 1
  rw [Real.dist_eq]
  exact (hx.trans hy).trans_lt ((dist_eq_norm (M t) (M s)) ▸ hδ ht)

end UnitaryOrbitAmplification
