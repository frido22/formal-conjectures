/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourData
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! # Exact unit-radius upper bound for the quadratic four-site pair -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic
open scoped Matrix.Norms.L2Operator

theorem J_conjTranspose : Jᴴ = J := by
  ext i j
  by_cases h : i=j <;> simp [J, h, Ne.symm]

private theorem eval_weight (x : ℚ) : catSqrt radicand (rat x 0) = (x : ℂ) := by
  apply Complex.ext <;> simp [rat]

theorem J_mul_J : J*J=G := by
  have nonneg (i : Four) : 0 ≤ (weights i : ℝ) := by
    exact_mod_cast (by fin_cases i <;> decide +kernel : (0 : ℚ) ≤ weights i)
  rw [J, diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = j
  · subst j
    simp [G, evaluated, rawG, eval_weight, ← Complex.ofReal_mul, Real.mul_self_sqrt (nonneg i)]
  · simp [G, evaluated, rawG, hi]

end UnitaryOrbitAmplification.RadicalFourExample
