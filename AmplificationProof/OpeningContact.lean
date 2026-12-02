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

/-- More positive eigenvalues than spectator sites give a strict fit across the contact. -/
theorem opening_contact_of_positive_index (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (hs : ‖1+M+N‖<1)
    (hc : Fintype.card J <
      Fintype.card {i // 0 < (openingForm_isHermitian M N).eigenvalues i}) :
    ∃ U : unitaryGroup (Unit ⊕ J) ℂ,
      ‖1 + fromBlocks (0 : Mat Unit) 0 0 M + U.val*fromBlocks (0 : Mat Unit) 0 0 N*U.valᴴ‖ < 1 := by
  classical
  let D := openingForm M N
  let hD : D.IsHermitian := openingForm_isHermitian M N
  let P := {i // 0 < hD.eigenvalues i}
  let Q := hD.eigenvectorUnitary.val
  let T : Matrix (J ⊕ J) P ℂ := Q.submatrix id Subtype.val
  apply opening_contact_of_positive_frame M N hM hN hs T hc
  have he : Qᴴ*D*Q=diagonal (RCLike.ofReal ∘ hD.eigenvalues : J ⊕ J → ℂ) := by
    simpa only [Q, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hD.conjStarAlgAut_star_eigenvectorUnitary
  change ((Q.submatrix id Subtype.val)ᴴ*D*Q.submatrix id (Subtype.val : P → _)).PosDef
  rw [conjTranspose_submatrix]
  change (Qᴴ.submatrix Subtype.val id * D.submatrix id id * Q.submatrix id Subtype.val).PosDef
  rw [← submatrix_mul _ _ _ id _ Function.bijective_id,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, he,
    submatrix_diagonal _ _ Subtype.val_injective, posDef_diagonal_iff]
  intro j
  exact Complex.zero_lt_real.mpr j.property

/-- If the isolated normalized contact is optimal and the spectator fit is strict,
the current form has at most the spectator dimension in positive eigenvalues. -/
theorem opening_positive_index_le_of_optimal (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (hs : ‖1+M+N‖<1)
    (hopt : 1 ≤ orbitDist (1+fromBlocks (0 : Mat Unit) 0 0 M)
      (-fromBlocks (0 : Mat Unit) 0 0 N)) :
    Fintype.card {i // 0 < (openingForm_isHermitian M N).eigenvalues i} ≤ Fintype.card J := by
  by_contra! hn
  obtain ⟨U,hU⟩ := opening_contact_of_positive_index M N hM hN hs hn
  have hu := orbitDist_le (1+fromBlocks (0 : Mat Unit) 0 0 M)
    (-fromBlocks (0 : Mat Unit) 0 0 N) (star U)
  rw [Unitary.coe_star,star_star,star_eq_conjTranspose,Matrix.mul_neg,Matrix.neg_mul,sub_neg_eq_add] at hu
  exact (hopt.trans hu).not_gt hU

/-- Restore the spectral arrays after opening a normalized matched pair at zero and one. -/
theorem strict_normalized_contact_orbit (s t : J → ℂ) (G : unitaryGroup J ℂ)
    (U : unitaryGroup (Unit ⊕ J) ℂ)
    (hU : ‖1 + fromBlocks (0 : Mat Unit) 0 0 (-diagonal s) +
      U.val*fromBlocks (0 : Mat Unit) 0 0 (G.val*diagonal (fun j ↦ t j-1)*G.valᴴ)*U.valᴴ‖<1) :
    orbitDist (diagonal (Sum.elim (fun _ : Unit ↦ 0) s))
      (diagonal (Sum.elim (fun _ : Unit ↦ 1) t)) < 1 := by
  let A := diagonal (Sum.elim (fun _ : Unit ↦ 0) s)
  let B := diagonal (Sum.elim (fun _ : Unit ↦ 1) t)
  let V : unitaryGroup (Unit ⊕ J) ℂ := ⟨fromBlocks (1 : Mat Unit) 0 0 G.val, by
    apply mem_unitaryGroup_iff'.mpr
    change _ᴴ * _ = 1
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, show G.valᴴ*G.val=1 from G.property.1]⟩
  let W := U*V
  have ha : fromBlocks (0 : Mat Unit) 0 0 (-diagonal s) = -A := by
    ext (i|i) (j|j) <;> simp [A, Matrix.diagonal_apply]
    split <;> simp_all
  have hb : B-1 = fromBlocks (0 : Mat Unit) 0 0 (diagonal (fun j ↦ t j-1)) := by
    ext (i|i) (j|j) <;> simp [B, Matrix.diagonal_apply, Matrix.one_apply]
    split <;> simp_all
  have hg : fromBlocks (0 : Mat Unit) 0 0 (G.val*diagonal (fun j ↦ t j-1)*G.valᴴ) =
      V.val*(B-1)*V.valᴴ := by simp [V, hb, fromBlocks_multiply, fromBlocks_conjTranspose]
  have hw : U.val*(V.val*(B-1)*V.valᴴ)*U.valᴴ = W.val*(B-1)*W.valᴴ := by
    change _=(U.val*V.val)*(B-1)*(U.val*V.val)ᴴ
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [ha, hg, hw, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    show W.val*W.valᴴ=1 from W.property.2] at hU
  have hfit : ‖A-W.val*B*W.valᴴ‖<1 := by
    rw [norm_sub_rev]
    rwa [show 1 + -A + (W.val*B*W.valᴴ-1)=W.val*B*W.valᴴ-A by abel] at hU
  have h := orbitDist_le A B (star W)
  rw [Unitary.coe_star,star_star,star_eq_conjTranspose] at h
  exact h.trans_lt hfit

end UnitaryOrbitAmplification
