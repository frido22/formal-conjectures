/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourData

/-! # Real quadratic entries of the shifted four-site output pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic

/-- The complex site matrix after inverse diagonal congruence. -/
def rawScaledOutput : Matrix Four Four Cq :=
  fun i j ↦ rawA i j * rat ((weights j)⁻¹) 0 - rawN i j

/-- Two identical real spin blocks, with real part on the diagonal and
imaginary part on the off-diagonal. -/
def rawRealSpinEntry (i j : Four) (z : Cq) : Qr :=
  !![z.re,z.im,0,0; z.im,-z.re,0,0; 0,0,z.re,z.im; 0,0,z.im,-z.re] i j

/-- The congruent shift by one, indexed by spin first and site second. -/
def rawShiftedOutput : Matrix (Four × Four) (Four × Four) Qr :=
  fun p q ↦ (if p.2 = q.2 then
    ((rawK p.1 q.1).re + (if p.1=q.1 then 1 else 0)) * ⟨(weights p.2)⁻¹,0⟩
   else 0) + rawRealSpinEntry p.1 q.1 (rawScaledOutput p.2 q.2)

/-- Evaluate the real quadratic field at its positive generator and include
the resulting real symmetric matrix in the complex matrices. -/
noncomputable def shiftedOutputForm : Matrix (Four × Four) (Four × Four) ℂ :=
  fun p q ↦ (atSqrt radicand (rawShiftedOutput p q) : ℝ)

end UnitaryOrbitAmplification.RadicalFourExample
