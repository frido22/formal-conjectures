/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import AmplificationProof.Separation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # The commutant of a diagonal matrix with simple spectrum -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Four" => Fin 4
local notation "Pairs" => Fin 2 ⊕ Fin 2

/-- The commutant of a diagonal matrix with distinct entries is diagonal. -/
theorem diagonal_of_commute_simple {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℂ) (ha : Function.Injective a) (M : Matrix I I ℂ)
    (hm : Commute M (diagonal a)) : diagonal M.diag = M := by
  apply Matrix.IsDiag.diagonal_diag
  intro i j hij
  have he := congrFun (congrFun hm.eq i) j
  simp only [mul_diagonal, diagonal_mul] at he
  exact (mul_eq_zero.mp (show M i j * (a j-a i) = 0 by linear_combination he)).resolve_right
    (sub_ne_zero.mpr (ha.ne hij.symm))

end UnitaryOrbitAmplification
