/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourSourceInertia
public import AmplificationProof.RadicalFourOutputKernel

/-! # The four-dimensional input kernel and its physical full-rank contact -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic IrreducibleFourExample.PencilData
open scoped Kronecker

private def column (i s : Four) : ℚ := (rawT s i).re.re

private theorem column_kernel (i s : Four) : (sourceBlock i *ᵥ column i) s = 0 := by
  fin_cases i <;> fin_cases s <;> decide +kernel

private theorem column_eval (s i : Four) : evaluated rawT s i = (column i s : ℂ) := by
  have rat_eq : rawT s i = rat (column i s) 0 := by fin_cases s <;> fin_cases i <;> rfl
  change catSqrt radicand (rawT s i) = _
  rw [rat_eq]
  apply Complex.ext <;> simp [rat]

/-- The flattened physical matrix T·J lies in the source spin kernel. -/
theorem evaluated_contact_source : (RealFourSpin.pencil K A) *ᵥ
    (fun p : Four × Four ↦ (evaluated rawT * J) p.1 p.2) = 0 := by
  rw [source_block_diagonal]
  ext ⟨s,i⟩
  have h : ∑ j, (sourceBlock i s j : ℂ) * (column i j : ℂ) = 0 := by
    exact_mod_cast column_kernel i s
  simp only [J, Matrix.mul_diagonal, column_eval, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    liftQ, Pi.zero_apply, ← mul_assoc, ← Finset.sum_mul, h]

/-- The same invertible physical contact matrix is annihilated by the source and shifted output. -/
theorem physicalContactFrame_source : (RealFourSpin.pencil K A) *ᵥ
    (fun p : Four × Four ↦ physicalContactFrame p.1 p.2) = 0 := by
  rw [physicalContactFrame_eq]
  exact evaluated_contact_source

end UnitaryOrbitAmplification.RadicalFourExample
