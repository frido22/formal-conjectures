/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.StrictGram

/-! # The current form for opening a scalar contact -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped MatrixOrder ComplexOrder

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "Mat" i:arg => Matrix i i ℂ

/-- Twice the Hermitian form on the two spectator currents. The two supports
have overlap `B`. -/
noncomputable def openingOverlapForm (M N B : Mat J) : Mat (J ⊕ J) :=
  fromBlocks (-M⁻¹ - (M⁻¹)ᴴ - 1) (-B) (-Bᴴ) (-N⁻¹ - (N⁻¹)ᴴ - 1)

/-- The current form at the coincident spectator planes. -/
noncomputable def openingForm (M N : Mat J) : Mat (J ⊕ J) := openingOverlapForm M N 1

theorem openingForm_eq (M N : Mat J) : openingForm M N =
    fromBlocks (-M⁻¹ - (M⁻¹)ᴴ - 1) (-1) (-1) (-N⁻¹ - (N⁻¹)ᴴ - 1) := by
  simp [openingForm, openingOverlapForm]

theorem openingForm_isHermitian (M N : Mat J) : (openingForm M N).IsHermitian := by
  rw [openingForm_eq]
  change _ᴴ=_
  rw [fromBlocks_conjTranspose]
  simp only [conjTranspose_sub, conjTranspose_neg, conjTranspose_conjTranspose, conjTranspose_one]
  congr 1 <;> abel

end UnitaryOrbitAmplification
