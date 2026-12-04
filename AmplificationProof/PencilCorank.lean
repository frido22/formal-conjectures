/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Complex.Basic

/-! # Vanishing three-by-three minors at rank at most two -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Polynomial

/-- Every cubic minor vanishes at rank at most two, including nonprincipal minors. -/
theorem det_three_minor_eq_zero_of_rank_le_two (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hr : M.rank ≤ 2) (rows cols : Fin 3 → Fin 4) : (M.submatrix rows cols).det = 0 := by
  by_contra nz
  have full := Matrix.rank_of_det_ne_zero nz
  have small := (M.rank_submatrix_le rows cols).trans hr
  rw [full, Fintype.card_fin] at small
  omega

end UnitaryOrbitAmplification
