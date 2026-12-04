/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PhysicalContactRigidity
public import AmplificationProof.RadicalFourPencilCongruence
public import AmplificationProof.RadicalFourNormality

/-! # Four independent null directions in the shifted output spin pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic
open scoped Kronecker

private abbrev SpinMat := Matrix (Four × Four) (Four × Four) ℂ

private def rawContactFrame (i j : Four) : Qr := (rawT i j).re * ⟨weights j,0⟩

private noncomputable def realEval : Qr →+* ℂ := Complex.ofRealHom.comp (atSqrt radicand)

private noncomputable def contactFrame : Mat := (Matrix.of rawContactFrame).map realEval

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16000 in
private theorem raw_contact (s j : Four) :
    (rawShiftedOutput *ᵥ (fun p : Four × Four ↦ rawContactFrame p.1 p.2)) (s,j) = 0 := by
  fin_cases s <;> fin_cases j <;> decide +kernel

private theorem contact_in_kernel :
    shiftedOutputForm *ᵥ (fun p : Four × Four ↦ contactFrame p.1 p.2) = 0 := by
  ext ⟨s,j⟩
  have h := congrArg realEval (raw_contact s j)
  simpa only [mulVec,dotProduct,map_sum,map_mul,map_zero,realEval,contactFrame,Matrix.map_apply,
    Matrix.of_apply,shiftedOutputForm,RingHom.comp_apply,Complex.ofRealHom_eq_coe,Pi.zero_apply] using h

private theorem contactFrame_unit : IsUnit contactFrame := by
  have nz : Positive radicand (Matrix.of rawContactFrame).det ∨
      Positive radicand (-(Matrix.of rawContactFrame).det) := by
    rw [Matrix.det_succ_row_zero]
    simp only [Matrix.det_fin_three]
    decide +kernel
  apply contactFrame.isUnit_iff_isUnit_det.mpr
  apply isUnit_iff_ne_zero.mpr
  rw [show contactFrame.det=realEval (Matrix.of rawContactFrame).det from (realEval.map_det _).symm]
  change (((atSqrt radicand) (Matrix.of rawContactFrame).det : ℝ) : ℂ) ≠ 0
  apply Complex.ofReal_ne_zero.mpr
  intro he
  have no := (atSqrt_eq_zero_iff _ _).mp he
  exact nz.elim no.1 no.2

private theorem inverseWeight_unit : IsUnit ((1 : Mat) ⊗ₖ J⁻¹) := by
  rw [spin_inverse_eq_diagonal,Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr fun p ↦ isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (pencilInverseRoot_pos p).ne')

private theorem weight_unit : IsUnit J := by
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro j
  apply isUnit_iff_ne_zero.mpr
  apply Complex.ofReal_ne_zero.mpr
  intro hz
  exact (pencilInverseRoot_pos (0,j)).ne' (by simp [pencilInverseRoot,hz])

/-- The full-rank contact before diagonal congruence, in spin-by-site order. -/
noncomputable def physicalContactFrame : Mat := evaluated rawT * J

theorem physicalContactFrame_eq : physicalContactFrame = evaluated rawT * J := rfl

private theorem contactFrame_weighted : contactFrame*(J⁻¹)ᵀ = physicalContactFrame := by
  have evalWeight (x : ℚ) : catSqrt radicand (rat x 0) = (x : ℂ) := by
    apply Complex.ext <;> simp [rat]
  have gr : G=diagonal (fun j ↦ ((weights j : ℚ) : ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [G,evaluated,rawG,evalWeight]
    · simp [G,evaluated,rawG,h]
  have re (i j : Four) : (catSqrt radicand (rawT i j) : ℂ) =
      ((atSqrt radicand (rawT i j).re : ℝ) : ℂ) := by
    have zero : (rawT i j).im = 0 := by fin_cases i <;> fin_cases j <;> rfl
    apply Complex.ext
    · rfl
    · rw [catSqrt_im,zero,map_zero,Complex.ofReal_im]
  have source : contactFrame=evaluated rawT*G := by
    rw [gr]
    ext i j
    rw [Matrix.mul_diagonal]
    change realEval ((rawT i j).re*⟨weights j,0⟩) = catSqrt radicand (rawT i j) * (weights j : ℂ)
    rw [map_mul,re]
    simp [realEval]
  have jt : (J⁻¹)ᵀ=J⁻¹ := by rw [Matrix.transpose_nonsing_inv,J_transpose]
  unfold physicalContactFrame
  rw [source,← J_mul_J,jt,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv J (J.isUnit_iff_isUnit_det.mp weight_unit),Matrix.mul_one]

theorem physicalContactFrame_unit : IsUnit physicalContactFrame := by
  rw [← contactFrame_weighted]
  exact contactFrame_unit.mul (by simpa only [Matrix.isUnit_transpose,Matrix.isUnit_nonsing_inv_iff] using weight_unit)

theorem physicalContactFrame_output :
    (RealFourSpin.pencil K B+1) *ᵥ (fun p : Four × Four ↦ physicalContactFrame p.1 p.2)=0 := by
  rw [← contactFrame_weighted]
  let D : SpinMat := (1 : Mat) ⊗ₖ J⁻¹
  apply mulVec_injective_of_isUnit (show IsUnit Dᴴ from isUnit_star.mpr inverseWeight_unit)
  change Dᴴ *ᵥ ((RealFourSpin.pencil K B+1) *ᵥ physicalFrameVector (contactFrame*(J⁻¹)ᵀ))=Dᴴ *ᵥ 0
  rw [mulVec_zero,← physicalFrameVector_action,mulVec_mulVec,mulVec_mulVec]
  change (Dᴴ*(RealFourSpin.pencil K B+1)*D) *ᵥ physicalFrameVector contactFrame=0
  rw [← shiftedOutputForm_eq_congruence]
  exact contact_in_kernel

/-- The invertible purified contact produces at least four independent null vectors
in the shifted output form. -/
theorem shiftedOutput_four_kernel :
    4 ≤ Module.finrank ℂ shiftedOutputForm.mulVecLin.ker := by
  let D : SpinMat := (1 : Mat) ⊗ₖ J⁻¹
  let P := RealFourSpin.pencil K B+1
  have unitD : IsUnit D := inverseWeight_unit
  have unitDt : IsUnit Dᴴ := isUnit_star.mpr unitD
  have congruence : shiftedOutputForm=Dᴴ*P*D := shiftedOutputForm_eq_congruence
  obtain ⟨F,inj,_⟩ := kernel_family_of_full_contact B physicalContactFrame P B_normal
    physicalContactFrame_unit physicalContactFrame_output
    (fun C h ↦ (physical_lifted_commute_pencil K B B_normal C h).add_right (Commute.one_right _))
  have four : 4 ≤ Module.finrank ℂ P.mulVecLin.ker := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  have ranks : shiftedOutputForm.rank=P.rank := by
    rw [congruence,rank_mul_eq_left_of_isUnit_det D _ (D.isUnit_iff_isUnit_det.mp unitD),
      rank_mul_eq_right_of_isUnit_det Dᴴ _ (Dᴴ.isUnit_iff_isUnit_det.mp unitDt)]
  have d₁ := shiftedOutputForm.mulVecLin.finrank_range_add_finrank_ker
  have d₂ := P.mulVecLin.finrank_range_add_finrank_ker
  change shiftedOutputForm.rank + _ = _ at d₁
  change P.rank + Module.finrank ℂ P.mulVecLin.ker = Module.finrank ℂ (Four × Four → ℂ) at d₂
  omega

end UnitaryOrbitAmplification.RadicalFourExample
