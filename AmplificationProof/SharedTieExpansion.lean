/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieRowPeeling
public import AmplificationProof.StrictGram

/-! # Expanding two tied output sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Three" => Unit ⊕ Fin 2
local notation "Plane" => Matrix (Fin 2) (Fin 2) ℂ

private theorem norm_lt_of_strict_row_gram (M : Matrix (Fin 2) Three ℂ) {d : ℝ} (hd : 0 < d)
    (h : (((d^2 : ℝ) : ℂ) • (1 : Plane) - M*Mᴴ).PosDef) : ‖M‖ < d := by
  let G := M*Mᴴ
  change (algebraMap ℝ ℂ (d^2) • (1 : Plane) - G).PosDef at h
  rw [IsScalarTower.algebraMap_smul] at h
  have hpos := (posSemidef_self_mul_conjTranspose M).nonneg
  have hbound := CStarAlgebra.norm_le_iff_le_algebraMap G (sq_nonneg d) hpos
  rw [Algebra.algebraMap_eq_smul_one] at hbound
  have hlt : ‖G‖ < d^2 := by
    apply (hbound.mpr (Matrix.le_iff.mpr h.posSemidef)).lt_of_ne
    intro he
    have hm := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hpos
    change ‖G‖ ∈ spectrum ℝ G at hm
    rw [he, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hm
    exact hm h.isUnit
  have he := l2_opNorm_conjTranspose_mul_self Mᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at he
  exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp (by simpa only [G,he,sq] using hlt)

private theorem norm_sq_from_rows_le (A : Matrix Unit Three ℂ) (B : Matrix (Fin 2) Three ℂ) :
    ‖fromRows A B‖^2 ≤ ‖A‖^2 + ‖B‖^2 := by
  simp only [sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, norm_add_le]

/-- A fixed scalar trial with a strict bound on its two tied rows fits the full
triple for all sufficiently large radii along the two output rays. -/
theorem eventually_scalar_strict_of_tied_rows (e : Fin 2 → ℂ) (s t b : ℂ) {d : ℝ}
    (hd : 0 < d) (he : ∀ i, ‖e i‖ = 1) (U : unitaryGroup Three ℂ)
    (hrow : let M := tiedScalarRowResidual ((d : ℂ) • e) s t U.val.toCols₂
      (((d^2 : ℝ) : ℂ) • (1 : Plane) - M*Mᴴ).PosDef) :
    ∀ᶠ R : ℝ in atTop,
      ‖fromBlocks (b • (1 : Matrix Unit Unit ℂ)) 0 0 ((R : ℂ) • diagonal e) * U.valᴴ -
        U.valᴴ * fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (diagonal ![s,t])‖ < R := by
  let Q := U.val.toCols₂
  let T (R : ℝ) := tiedScalarRowResidual ((R : ℂ) • e) s t Q
  have hinit : ‖T d‖ < d := norm_lt_of_strict_row_gram _ hd hrow
  have hQ : Qᴴ*Q = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix Three Three ℂ ↦ M (Sum.inr i) (Sum.inr j))
      (show U.valᴴ*U.val=1 from U.property.1)
    simpa only [Q, Matrix.mul_apply,conjTranspose_apply,toCols₂_apply,Matrix.one_apply,Sum.inr.injEq] using h
  have hQnorm := l2_opNorm_conjTranspose_mul_self Q
  rw [hQ,norm_one] at hQnorm
  have hQle : ‖Q‖ ≤ 1 := by nlinarith [norm_nonneg Q]
  have hdiag : ‖diagonal e‖ ≤ 1 := by
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i ↦ (he i).le
  have hstep : ‖diagonal e * Qᴴ‖ ≤ 1 := by
    apply (l2_opNorm_mul _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact (mul_le_mul hdiag hQle (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hrad (R : ℝ) (hr : d ≤ R) : ‖T R‖ ≤ ‖T d‖ + (R-d) := by
    have hid : T R = T d + ((R-d : ℝ) : ℂ) • (diagonal e * Qᴴ) := by
      simp only [T,tiedScalarRowResidual, Matrix.diagonal_smul,Matrix.smul_mul,
        Complex.ofReal_sub, sub_smul]
      abel
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr)]
    exact add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr hr) hstep) _
  let J := diagonal (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) ![s,t])
  let A := b • U.val.toCols₁ᴴ - U.val.toCols₁ᴴ * J
  have hstack (R : ℝ) :
      fromBlocks (b • (1 : Matrix Unit Unit ℂ)) 0 0 ((R : ℂ) • diagonal e) * U.valᴴ -
        U.valᴴ * fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (diagonal ![s,t]) = fromRows A (T R) := by
    have hJ : fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (diagonal ![s,t]) = J := by
      ext (i|i) (j|j) <;> simp [J, Matrix.diagonal_apply]
    rw [hJ, ← fromCols_toCols U.val,conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromBlocks_mul_fromRows, fromRows_mul]
    simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.zero_mul,add_zero,zero_add]
    ext (i|i) j <;> simp [A,T,J,Q,tiedScalarRowResidual,Matrix.diagonal_smul,Matrix.smul_mul]
  let ε := d-‖T d‖
  have hε : 0 < ε := sub_pos.mpr hinit
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop ((‖A‖^2+ε^2)/(2*ε))]
    with R hr hR
  rw [hstack]
  have hstrict := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hε)).mp hR
  have hT : ‖T R‖ ≤ R-ε := by linarith [hrad R hr]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hT 2
  apply (sq_lt_sq₀ (norm_nonneg _) (hd.le.trans hr)).mp
  nlinarith [norm_sq_from_rows_le A (T R)]

end UnitaryOrbitAmplification
