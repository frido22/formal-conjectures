/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SecondVariation

/-! # Positivity from the trace and determinant of a two-dimensional block -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

local notation "Mat" i:arg => Matrix i i ℂ
local notation "J" => Fin 2

/-- A Hermitian two-dimensional matrix with positive trace and determinant is positive definite. -/
theorem two_spectator_posDef_of_trace_det (H : Mat J) (hH : H.IsHermitian)
    (ht : 0 < H.trace.re) (hd : 0 < H.det.re) : H.PosDef := by
  rw [hH.posDef_iff_eigenvalues_pos]
  rw [hH.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at ht
  rw [hH.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hd
  change 0 < ((hH.eigenvalues 0 : ℂ)+(hH.eigenvalues 1 : ℂ)).re at ht
  change 0 < ((hH.eigenvalues 0 : ℂ)*(hH.eigenvalues 1 : ℂ)).re at hd
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero,sub_zero] at ht hd
  rcases mul_pos_iff.mp hd with h|h
  · intro i
    fin_cases i
    · exact h.1
    · exact h.2
  · linarith [h.1,h.2]

end UnitaryOrbitAmplification
