/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Interpolation

/-! # Normality of a residual with a common singular plane -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K]

private theorem hermitian_zero_of_rank_one_trace_zero (H : Mat J) (hH : H.IsHermitian)
    (hr : H.rank ≤ 1) (ht : H.trace = 0) : H = 0 := by
  classical
  rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_le_one] at hr
  have hz (i) : hH.eigenvalues i = 0 := by
    by_contra hi
    have he (j) (_ : j ∈ Finset.univ) (hji : j ≠ i) : (hH.eigenvalues j : ℂ) = 0 := by
      apply Complex.ofReal_eq_zero.mpr
      by_contra hj
      exact hji (hr j (by simp [hj]) i (by simp [hi]))
    rw [hH.trace_eq_sum_eigenvalues] at ht
    change (∑ j, (hH.eigenvalues j : ℂ)) = 0 at ht
    rw [Finset.sum_eq_single i he (by simp)] at ht
    exact hi (Complex.ofReal_eq_zero.mp ht)
  rw [hH.spectral_theorem]
  simp [Function.comp_def, hz]

/-- If the left and right singular frames have the same range of codimension at
most one, their singular equations force the residual to be normal. -/
theorem normal_of_common_singular_range (D : Mat J) (X Y : Matrix J K ℂ) (d : ℝ)
    (hx : D*Y = d • X) (hy : Dᴴ*X = d • Y)
    (hXY : X.mulVecLin.range = Y.mulVecLin.range) (hr : Fintype.card J ≤ Y.rank + 1) :
    IsStarNormal D := by
  let H := Dᴴ*D-D*Dᴴ
  have hH : H.IsHermitian :=
    (isHermitian_conjTranspose_mul_self D).sub (isHermitian_mul_conjTranspose_self D)
  have hY : (Dᴴ*D)*Y = (d*d) • Y := by rw [Matrix.mul_assoc, hx, Matrix.mul_smul, hy, smul_smul]
  have hX : (D*Dᴴ)*X = (d*d) • X := by rw [Matrix.mul_assoc, hy, Matrix.mul_smul, hx, smul_smul]
  have he {L : Mat J} {W : Matrix J K ℂ} (hw : L*W = (d*d) • W) (v : J → ℂ)
      (hv : v ∈ W.mulVecLin.range) : L *ᵥ v = (d*d) • v := by
    obtain ⟨w, rfl⟩ := hv
    simp only [mulVecLin_apply, mulVec_mulVec, hw, Matrix.smul_mulVec]
  have hk : Y.mulVecLin.range ≤ H.mulVecLin.ker := by
    intro v hv
    change (Dᴴ*D-D*Dᴴ) *ᵥ v = 0
    rw [Matrix.sub_mulVec, he hY v hv, he hX v (hXY ▸ hv), sub_self]
  have hc := Submodule.finrank_mono hk
  have hh := H.mulVecLin.finrank_range_add_finrank_ker
  change Y.rank ≤ _ at hc
  change H.rank + _ = _ at hh
  rw [Module.finrank_pi] at hh
  have hrH : H.rank ≤ 1 := by omega
  have ht : H.trace = 0 := by rw [show H = _ from rfl, trace_sub, trace_mul_comm, sub_self]
  exact ⟨sub_eq_zero.mp (hermitian_zero_of_rank_one_trace_zero H hH hrH ht)⟩

/-- Two independent singular pairs of a three-dimensional residual force
normality when their combined physical span has dimension at most two. -/
theorem normal_of_degenerate_rank_two_frame (D : Mat (Fin 3)) (X Y : Matrix (Fin 3) (Fin 2) ℂ)
    (d : ℝ) (hd : d ≠ 0) (hx : D*Y = d • X) (hy : Dᴴ*X = d • Y)
    (hV : (fromRows X Y).rank = 2) (hT : (fromRows Yᴴ Xᴴ).rank ≤ 2) : IsStarNormal D := by
  let Z := fromCols Y X
  have hZ : Z.rank ≤ 2 := by
    have h := rank_conjTranspose (fromRows Yᴴ Xᴴ)
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at h
    exact h.le.trans hT
  have hsX : 2 ≤ X.rank := by
    have h : fromRows X Y = fromRows (1 : Mat (Fin 3)) (d⁻¹ • Dᴴ) * X := by
      rw [fromRows_mul, Matrix.one_mul, Matrix.smul_mul, hy, inv_smul_smul₀ hd]
    exact hV.symm.le.trans ((congrArg Matrix.rank h).le.trans (rank_mul_le_right _ _))
  have hsY : 2 ≤ Y.rank := by
    have h : fromRows X Y = fromRows (d⁻¹ • D) (1 : Mat (Fin 3)) * Y := by
      rw [fromRows_mul, Matrix.one_mul, Matrix.smul_mul, hx, inv_smul_smul₀ hd]
    exact hV.symm.le.trans ((congrArg Matrix.rank h).le.trans (rank_mul_le_right _ _))
  have hX : X.mulVecLin.range ≤ Z.mulVecLin.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Sum.elim 0 x, by simp [Z]⟩
  have hY : Y.mulVecLin.range ≤ Z.mulVecLin.range := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Sum.elim y 0, by simp [Z]⟩
  have heX := Submodule.eq_of_le_of_finrank_le hX (hZ.trans hsX)
  have heY := Submodule.eq_of_le_of_finrank_le hY (hZ.trans hsY)
  exact normal_of_common_singular_range D X Y d hx hy (heX.trans heY.symm) (by simpa using hsY)

omit [DecidableEq J] in
/-- Normality of two matrices and their difference implies normality of
every real linear combination. -/
theorem normal_real_linear_combination (A B : Mat J) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (hD : IsStarNormal (A-B)) (s t : ℝ) : IsStarNormal (s • A + t • B) := by
  have ha : Aᴴ*A = A*Aᴴ := hA.star_comm_self.eq
  have hb : Bᴴ*B = B*Bᴴ := hB.star_comm_self.eq
  have hd : (A-B)ᴴ*(A-B) = (A-B)*(A-B)ᴴ := hD.star_comm_self.eq
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, ha, hb] at hd
  have he : Aᴴ*B+Bᴴ*A = A*Bᴴ+B*Aᴴ := by
    linear_combination (norm := abel) -hd
  constructor
  change (s • A+t • B)ᴴ*(s • A+t • B) = (s • A+t • B)*(s • A+t • B)ᴴ
  simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, ha, hb, mul_comm t s]
  have H := congrArg ((s*t) • ·) he
  simp only [smul_add] at H
  linear_combination (norm := abel) H

omit [DecidableEq J] in
/-- The straight segment stays normal when the two endpoints and their difference are normal. -/
theorem normal_segment_of_normal_sub (A B : Mat J) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (hD : IsStarNormal (A-B)) (t : ℝ) : IsStarNormal ((1-t) • A + t • B) :=
  normal_real_linear_combination A B hA hB hD _ _

end UnitaryOrbitAmplification
