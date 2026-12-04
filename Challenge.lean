/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # An irreducible four-dimensional optimal alignment at every finite copy count -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- The operator-norm distance between two unitary similarity orbits. -/
noncomputable def orbitDist {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)‖

/-- A pair of normal matrices with four distinct eigenvalues on each side has distance
one at every positive copy count. At any optimum every common reducing projection,
and more generally every matrix commuting with both aligned matrices, has rank divisible by four. -/
theorem unitary_orbit_amplification.variants.irreducible_four :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, IsStarNormal A ∧ IsStarNormal B ∧
      (spectrum ℂ A).ncard = 4 ∧ (spectrum ℂ B).ncard = 4 ∧ orbitDist A B = 1 ∧
      ∀ k > 0,
        let Ak := Matrix.blockDiagonal fun _ : Fin k ↦ A
        let Bk := Matrix.blockDiagonal fun _ : Fin k ↦ B
        orbitDist Ak Bk = 1 ∧ ∀ U : Matrix.unitaryGroup (Fin 4 × Fin k) ℂ,
          ‖Ak - star U.val * Bk * U.val‖ = orbitDist Ak Bk →
          ∀ X : Matrix (Fin 4 × Fin k) (Fin 4 × Fin k) ℂ,
            Commute X Ak → Commute X (star U.val * Bk * U.val) → 4 ∣ X.rank := by
  sorry

end UnitaryOrbitAmplification
