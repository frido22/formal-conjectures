/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.DeficientBorder
public import AmplificationProof.HallCoreInertia

/-! # Descent of strict positivity through a compressed Hall border -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped ComplexOrder
local notation "Mat" I:arg => Matrix I I ℂ

/-- For a deficient rectangle the full and uniform-triple borders have the
same inertia offset, equal to the deficiency times the copy count. -/
theorem far_border_multiplicity_offsets (n left right omittedLeft omittedRight k : ℕ)
    (hl : left + omittedLeft = n) (hr : right + omittedRight = n)
    (h : omittedLeft + omittedRight ≤ n) :
    let m := (n - omittedLeft - omittedRight)*k
    n*k + m = left*k + right*k ∧ 3*m + m = 2*m + 2*m := by
  intro m
  constructor
  · change n*k + (n-omittedLeft-omittedRight)*k = _
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  · omega

variable {X L J Y L' J' : Type*}
  [Fintype X] [DecidableEq X] [Nonempty X] [Fintype L] [DecidableEq L] [Nonempty L]
  [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype L'] [DecidableEq L'] [Nonempty L'] [Fintype J'] [DecidableEq J']

/-- Equal offsets on the two bordered Schur identities transfer a strict
physical fit through any isometric compression of the retained form. -/
theorem compressed_hallBorderFit_posDef
    (R : Mat X) (C : Mat L) (B : Mat J) (P : Matrix X L ℂ) (Q : Matrix X J ℂ)
    (R' : Mat Y) (C' : Mat L') (B' : Mat J') (P' : Matrix Y L' ℂ) (Q' : Matrix Y J' ℂ)
    (U : Matrix (L ⊕ J) (L' ⊕ J') ℂ) (q : ℕ)
    (hR : R.IsHermitian) (hC : C.IsHermitian) (hB : B.IsHermitian)
    (hR' : R'.IsHermitian) (hC' : C'.IsHermitian) (hB' : B'.IsHermitian)
    (hr : R.det ≠ 0) (hc : C.det ≠ 0) (hb : B.det ≠ 0)
    (hr' : R'.det ≠ 0) (hc' : C'.det ≠ 0) (hb' : B'.det ≠ 0)
    (hq : nonpositiveCount R + q = nonpositiveCount C⁻¹ + nonpositiveCount (-B⁻¹))
    (hq' : nonpositiveCount R' + q = nonpositiveCount C'⁻¹ + nonpositiveCount (-B'⁻¹))
    (hU : Uᴴ*U = 1)
    (hcore : hallBorderCore R' C' B' P' Q' = Uᴴ * hallBorderCore R C B P Q * U)
    (hfit : (hallBorderFit R C B P Q).PosDef) :
    (hallBorderFit R' C' B' P' Q').PosDef := by
  have hlarge := nonpositiveCount_hallBorderCore R C B P Q hR hC hB hr hc hb hq
  have hsmall := nonpositiveCount_hallBorderCore R' C' B' P' Q' hR' hC' hB' hr' hc' hb' hq'
  have hbound := nonpositiveCount_compression_le (hallBorderCore R C B P Q) U
    (hallBorderCore_isHermitian R C B P Q hR hC hB) hU
  rw [← hcore] at hbound
  have hzero := (nonpositiveCount_eq_zero_iff_posDef hfit.isHermitian).mpr hfit
  apply (nonpositiveCount_eq_zero_iff_posDef (hallBorderFit_isHermitian R' C' B' P' Q' hR' hC' hB')).mp
  omega

end UnitaryOrbitAmplification
