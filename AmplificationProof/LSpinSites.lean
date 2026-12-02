/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.HallCoreSpin
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Spin sites for three tight Hall edges -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

/-- The unshifted scalar Hermitian spin. -/
def lSpin (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0,z; star z,0]

/-- For unit `z`, this column spans the positive eigenspace of its spin. -/
def lRay (z : ℂ) : Matrix (Fin 2) Unit ℂ := fun i _ ↦ ![z,1] i

/-- Input-site matrix of the four-dimensional seed. -/
def lSpinInput (x : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (lSpin x) 0 0 (-1+lSpin (x-1))

/-- Output-site matrix of the four-dimensional seed. -/
def lSpinOutput (y : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (1+lSpin y) 0 0 (lSpin (y-1))

/-- The border column with relative squared weight `ρ`. -/
noncomputable def lSpinBorderVector (e s : ℂ) (ρ : ℝ) : Matrix (Fin 2 ⊕ Fin 2) Unit ℂ :=
  fromRows (lRay e) (((Real.sqrt ρ : ℝ) : ℂ) • lRay (1-s))

end UnitaryOrbitAmplification
