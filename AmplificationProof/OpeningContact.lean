/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.OpeningForm
public import AmplificationProof.OpeningPositiveDirection
public import AmplificationProof.OpeningPositivity
public import AmplificationProof.OpeningRotation

/-! # Opening one active contact above a strictly fitting spectator -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
local notation "Mat" n:arg => Matrix n n ℂ

private theorem opening_gram (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (S T : Matrix I J ℂ) (hS : Sᴴ*S=1) (hT : Tᴴ*T=1) :
    let R := 1 + S*M*Sᴴ + T*N*Tᴴ
    let X := fromRows (M*Sᴴ) (N*Tᴴ)
    1-Rᴴ*R = Xᴴ*openingOverlapForm M N (Sᴴ*T)*X := by
  intro R X
  let L := fromCols S T
  let F := fromBlocks M⁻¹ (0 : Mat J) 0 N⁻¹
  have hF : F*X = Lᴴ := by
    simp only [F, X, L, fromBlocks_mul_fromRows, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.zero_mul, zero_add, add_zero, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.nonsing_inv_mul N ((Matrix.isUnit_iff_isUnit_det _).mp hN), Matrix.one_mul]
  have hFs : Xᴴ*Fᴴ=L := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose hF
  have hD : openingOverlapForm M N (Sᴴ*T) = -F - Fᴴ - Lᴴ*L := by
    simp only [openingOverlapForm, F, L, fromBlocks_neg, fromBlocks_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hS, hT,
      conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add, neg_zero, zero_add, add_zero]
  have hR : R=1+L*X := by
    simp only [R, L, X, fromCols_mul_fromRows, Matrix.mul_assoc, add_assoc]
  have h₁ : Xᴴ*F*X = (L*X)ᴴ := by rw [Matrix.mul_assoc, hF, conjTranspose_mul]
  have h₂ : Xᴴ*Fᴴ*X = L*X := by rw [hFs]
  have h₃ : Xᴴ*(Lᴴ*L)*X=(L*X)ᴴ*(L*X) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hR, hD]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, h₁, h₂, h₃,
    conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one]
  abel

private theorem opening_chart (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (w : Matrix (J ⊕ J) Unit ℂ) (d l : ℝ) (hl : l ≠ 0) :
    let r := M⁻¹*w.toRows₁
    let z := r - N⁻¹*w.toRows₂
    let B := 1 - (d:ℂ) • (z*zᴴ)
    let S := fromRows (0 : Matrix Unit J ℂ) (1 : Mat J)
    let T := fromRows (-(l:ℂ) • zᴴ) B
    ∃ C : Mat (Unit ⊕ J), IsUnit C ∧
      fromRows (M*Sᴴ) (N*Tᴴ) = fromCols w (fromRows M N)*C := by
  intro r z B S T
  let E := fromBlocks (1 : Mat Unit) (0 : Matrix Unit J ℂ) (-r) (1 : Mat J)
  let F := fromBlocks ((l:ℂ) • (1 : Mat Unit)) ((d:ℂ) • zᴴ) (0 : Matrix J Unit ℂ) (1 : Mat J)
  have hE : IsUnit E := Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one,isUnit_one⟩
  have hF : IsUnit F := by
    apply Matrix.isUnit_fromBlocks_zero₂₁.mpr
    refine ⟨?_,isUnit_one⟩
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (show (l:ℂ) ≠ 0 by exact_mod_cast hl)).map _
  refine ⟨E*F,hE.mul hF,?_⟩
  have hr : M*r = w.toRows₁ := by rw [show r=M⁻¹*w.toRows₁ from rfl, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mul]
  have hz : w.toRows₂ - N*r = -(N*z) := by
    simp only [z, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv N ((Matrix.isUnit_iff_isUnit_det _).mp hN), Matrix.one_mul]
    abel
  have he : fromCols w (fromRows M N)*E =
      fromCols (fromRows (0 : Matrix J Unit ℂ) (-(N*z))) (fromRows M N) := by
    rw [show E=fromBlocks (1 : Mat Unit) (0 : Matrix Unit J ℂ) (-r) (1 : Mat J) from rfl,
      fromCols_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.mul_neg, fromRows_mul]
    rw [← w.fromRows_toRows]
    congr 1
    ext (i|i) j
    · simp [hr]
    · exact congrFun (congrFun hz i) j
  rw [← Matrix.mul_assoc, he]
  simp only [F, fromCols_mul_fromBlocks, Matrix.mul_zero,add_zero, Matrix.mul_one,
    fromRows_mul, Matrix.zero_mul, Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · simp [S,T, conjTranspose_fromRows_eq_fromCols_conjTranspose, mul_fromCols]
  · simp [S,T, conjTranspose_fromRows_eq_fromCols_conjTranspose, mul_fromCols]
  · simp [S,T, conjTranspose_fromRows_eq_fromCols_conjTranspose, mul_fromCols]
  · simp [S,T,B, conjTranspose_fromRows_eq_fromCols_conjTranspose, mul_fromCols,
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
    abel

private theorem opening_form_line (M N : Mat J) (z : Matrix J Unit ℂ) (d : ℝ) :
    openingOverlapForm M N (1-(d:ℂ) • (z*zᴴ)) = openingForm M N +
      (d:ℂ) • fromBlocks 0 (z*zᴴ) (z*zᴴ) 0 := by
  rw [openingForm_eq]
  simp only [openingOverlapForm, fromBlocks_smul, fromBlocks_add, conjTranspose_sub,
    conjTranspose_one, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal, smul_zero, add_zero, neg_sub]
  congr 1 <;> abel

private theorem opening_contact_of_positive_frame {L : Type*} [Fintype L]
    (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (hs : ‖1+M+N‖<1) (T₀ : Matrix (J ⊕ J) L ℂ) (hdim : Fintype.card J < Fintype.card L)
    (hT₀ : (T₀ᴴ*openingForm M N*T₀).PosDef) :
    ∃ U : unitaryGroup (Unit ⊕ J) ℂ,
      ‖1 + fromBlocks (0 : Mat Unit) 0 0 M + U.val*fromBlocks (0 : Mat Unit) 0 0 N*U.valᴴ‖ < 1 := by
  let K := fromRows M N
  have hs' : (1-(1+M+N)ᴴ*(1+M+N)).PosDef := by
    cases isEmpty_or_nonempty J with
    | inl h =>
      let _ := h
      rw [show 1-(1+M+N)ᴴ*(1+M+N)=(1 : Mat J) from Subsingleton.elim _ _]
      exact Matrix.PosDef.one
    | inr h =>
      let _ := h
      simpa using (norm_lt_iff_posDef_complex_gram (1+M+N) 1 (by norm_num)).mp hs
  have hg₀ := opening_gram M N hM hN (1 : Mat J) 1 (by simp) (by simp)
  have hg : ((fromRows M N)ᴴ*openingForm M N*fromRows M N).PosDef := by
    simp only [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at hg₀
    rw [openingForm, ← hg₀]
    exact hs'
  obtain ⟨w,_,_,_,hw⟩ := exists_opening_positive_direction M N hM hN (openingForm M N)
    (openingForm_isHermitian M N) T₀ hdim hg hT₀
  let B₀ := fromCols w K
  let z := M⁻¹*w.toRows₁ - N⁻¹*w.toRows₂
  let E := fromBlocks (0 : Mat J) (z*zᴴ) (z*zᴴ) (0 : Mat J)
  have he : E.IsHermitian := by
    change _ᴴ=_
    simp [E, fromBlocks_conjTranspose]
  have he' : (B₀ᴴ*E*B₀).IsHermitian := by
    change _ᴴ=_
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,he.eq,Matrix.mul_assoc]
  obtain ⟨a,ha,hz⟩ := exists_opening_gram_scalar z
  obtain ⟨d,hd,hda,hpos⟩ := exists_pos_small_posDef_perturb (B₀ᴴ*openingForm M N*B₀)
    (B₀ᴴ*E*B₀) hw he' (1/(1+a)) (by positivity)
  have hd' : d*a<1 := by
    have := (lt_div_iff₀ (by linarith : 0<1+a)).mp hda
    linarith
  obtain ⟨l,hl,U,hU⟩ := exists_opening_rotation z a hz d hd hd'
  let B := 1-(d:ℂ) • (z*zᴴ)
  let S := fromRows (0 : Matrix Unit J ℂ) (1 : Mat J)
  let T := fromRows (-(l:ℂ) • zᴴ) B
  let X := fromRows (M*Sᴴ) (N*Tᴴ)
  obtain ⟨C,hC,hX⟩ := opening_chart M N hM hN w d l hl
  change X = B₀*C at hX
  have hpos' : (B₀ᴴ*openingOverlapForm M N B*B₀).PosDef := by
    rw [show openingOverlapForm M N B=openingForm M N+(d:ℂ) • E from opening_form_line M N z d]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using hpos
  have hstab : (Xᴴ*openingOverlapForm M N B*X).PosDef := by
    rw [hX]
    have hp := hC.posDef_star_left_conjugate_iff.mpr hpos'
    simpa only [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc] using hp
  have hS : Sᴴ*S=1 := by
    simp [S,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  have hUS : U.val*S=T := by
    calc
      U.val*S = fromCols U.val.toCols₁ U.val.toCols₂ * S := by rw [fromCols_toCols]
      _ = U.val.toCols₂ := by
        rw [show S=fromRows (0 : Matrix Unit J ℂ) (1 : Mat J) from rfl,
          fromCols_mul_fromRows, Matrix.mul_zero, zero_add, Matrix.mul_one]
      _ = T := hU
  have hT : Tᴴ*T=1 := by
    rw [← hUS, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
      show U.valᴴ*U.val=1 from U.property.1, Matrix.one_mul, hS]
  have hST : Sᴴ*T=B := by
    simp [S,T,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  have heq (Z : Mat J) : S*Z*Sᴴ = fromBlocks (0 : Mat Unit) 0 0 Z := by
    simp only [S,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul,mul_fromCols,
      conjTranspose_zero,conjTranspose_one,Matrix.zero_mul,Matrix.one_mul,Matrix.mul_zero,Matrix.mul_one]
    ext (i|i) (j|j) <;> rfl
  have hUN : U.val*fromBlocks (0 : Mat Unit) 0 0 N*U.valᴴ = T*N*Tᴴ := by
    rw [← heq, ← hUS]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨U, (norm_lt_iff_posDef_complex_gram _ 1 (by norm_num)).mpr ?_⟩
  rw [hUN, ← heq]
  have hf := opening_gram M N hM hN S T hS hT
  rw [hST] at hf
  simpa only [Complex.ofReal_one, one_pow, one_smul, hf] using hstab

/-- A strict spectator fit extends across an active contact if the current form
is positive on one more direction than the spectator dimension. -/
theorem opening_contact (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (hs : ‖1+M+N‖<1) (T : Matrix (J ⊕ J) (Unit ⊕ J) ℂ)
    (hT : (Tᴴ*openingForm M N*T).PosDef) :
    ∃ U : unitaryGroup (Unit ⊕ J) ℂ,
      ‖1 + fromBlocks (0 : Mat Unit) 0 0 M + U.val*fromBlocks (0 : Mat Unit) 0 0 N*U.valᴴ‖ < 1 :=
  opening_contact_of_positive_frame M N hM hN hs T (by simp) hT

end UnitaryOrbitAmplification
