/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorGramForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Eliminating the two exterior Gram pivots -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

private theorem strict_of_semidef_det (A : Mat K) (D : Mat J) (c : ℂ) (hc : c ≠ 0)
    (hp : A.PosSemidef ↔ D.PosSemidef) (he : A.det = c * D.det) : A.PosDef ↔ D.PosDef := by
  constructor
  · intro h
    apply (hp.mp h.posSemidef).posDef_iff_det_ne_zero.mpr
    exact fun hz ↦ (ne_of_gt h.det_pos) (by simp [he, hz])
  · intro h
    apply (hp.mpr h.posSemidef).posDef_iff_det_ne_zero.mpr
    exact he.trans_ne (mul_ne_zero hc (ne_of_gt h.det_pos))

private theorem strict_schur_left (A : Mat K) (X : Matrix K J ℂ) (D : Mat J) (hA : A.PosDef) :
    (fromBlocks A X Xᴴ D).PosDef ↔ (D-Xᴴ*A⁻¹*X).PosDef := by
  let _ := A.invertibleOfIsUnitDet (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  exact strict_of_semidef_det _ _ A.det (ne_of_gt hA.det_pos) (PosDef.fromBlocks₁₁ X D hA)
    (by rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv])

private theorem strict_schur_right (A : Mat K) (X : Matrix K J ℂ) (D : Mat J) (hD : D.PosDef) :
    (fromBlocks A X Xᴴ D).PosDef ↔ (A-X*D⁻¹*Xᴴ).PosDef := by
  let _ := D.invertibleOfIsUnitDet (D.isUnit_iff_isUnit_det.mp hD.isUnit)
  exact strict_of_semidef_det _ _ D.det (ne_of_gt hD.det_pos) (PosDef.fromBlocks₂₂ A X hD)
    (by rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv])

/-- The two strict inequalities are the Schur complements of the same three-block
matrix, first at the exterior metric and then at the scalar pivot. -/
theorem exterior_schur_iff (κ : ℝ) (M : Matrix K J ℂ) (Q B N : Mat J) (hκ : 0 < κ)
    (hN : N.PosDef) :
    let T := fromCols Q (-(1 : Mat J))
    let A := fromBlocks ((κ : ℂ) • (1 : Mat K)) (M*Q) (M*Q)ᴴ B
    let L := fromRows (-M) (1 : Mat J)
    (A - L*N⁻¹*Lᴴ).PosDef ↔
      (fromBlocks B 1 1 N - (((κ⁻¹ : ℝ) : ℂ) • (Tᴴ*(Mᴴ*M)*T))).PosDef := by
  intro T A L
  let V := fromBlocks B (1 : Mat J) 1 N
  let U := fromCols (M*Q) (-M)
  let k := (κ : ℂ) • (1 : Mat K)
  have hk : k.PosDef := PosDef.one.smul (Complex.zero_lt_real.mpr hκ)
  have hi : k⁻¹ = (((κ⁻¹ : ℝ) : ℂ) • (1 : Mat K)) := by
    apply Matrix.inv_eq_left_inv
    have hkc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
    simp only [k, Complex.ofReal_inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, mul_inv_cancel₀ hkc, one_smul]
  have hu : U = M*T := by simp [U, T, mul_fromCols]
  let e := Equiv.sumAssoc K J J
  have he : fromBlocks A L Lᴴ N = (fromBlocks k U Uᴴ V).submatrix e e := by
    dsimp only [A,L,U,V,k]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_one]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> rfl
  calc
    _ ↔ (fromBlocks A L Lᴴ N).PosDef := (strict_schur_right A L N hN).symm
    _ ↔ (fromBlocks k U Uᴴ V).PosDef := by
      rw [he]
      refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.injective⟩
      simpa only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] using h.submatrix e.symm.injective
    _ ↔ (V - Uᴴ*k⁻¹*U).PosDef := strict_schur_left k U V hk
    _ ↔ _ := by
      simp only [V, hu, hi, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc]

end UnitaryOrbitAmplification
