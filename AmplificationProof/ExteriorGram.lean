/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorGramForm
public import AmplificationProof.StrictGram
public import AmplificationProof.ExteriorSchur

/-! # Exact elimination of a balanced corner with exterior output sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" I:arg => Matrix I I ℂ
variable {K J T : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

omit [DecidableEq K] [Fintype T] [DecidableEq T] in
private theorem column_gram (M : Matrix K J ℂ) (D : Mat J) (Z : Matrix J T ℂ)
    (hu : Mᴴ*M+Dᴴ*D=1) : (M*Z)ᴴ*(M*Z)+(D*Z)ᴴ*(D*Z)=Zᴴ*Z := by
  calc
    _ = Zᴴ*(Mᴴ*M+Dᴴ*D)*Z := by simp only [conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    _ = _ := by rw [hu,Matrix.mul_one]

omit [Fintype T] in
private theorem gram_coordinates (r : ℝ) (b : ℂ) (H E F N : Mat J)
    (Y : Matrix K T ℂ) (O Z : Matrix J T ℂ) (M : Matrix K J ℂ) (D : Mat J)
    (hu : Yᴴ*Y+Oᴴ*O=1) (hm : Mᴴ*M+Dᴴ*D=1) (hz : Mᴴ*Y+Dᴴ*O=Z)
    (hf : F*Dᴴ=Dᴴ*E) (he : Eᴴ*E-((r^2 : ℝ) : ℂ) • 1=D*N⁻¹*Dᴴ) :
    let U := fromRows (b • Y) (E*O)
    let V := fromRows (M*(H*Z)) (D*(H*Z))
    let C := fromRows Y Z
    let Q := exteriorCoupling b H F
    let Λ := fromBlocks (((r^2-‖b‖^2 : ℝ) : ℂ) • (1 : Mat K)) (M*Q) (M*Q)ᴴ (exteriorTop H F)
    let L := fromRows (-M) (1 : Mat J)
    ((r^2 : ℝ) : ℂ) • (1 : Mat T) - (U-V)ᴴ*(U-V) = Cᴴ*(Λ-L*N⁻¹*Lᴴ)*C := by
  intro U V C Q Λ L
  let d : ℂ := ((r^2 : ℝ) : ℂ)
  let c : ℂ := ((‖b‖^2 : ℝ) : ℂ)
  let κ := d-c
  have hκ : ((r^2-‖b‖^2 : ℝ) : ℂ) = κ := Complex.ofReal_sub _ _
  have hb : b*star b=c := by rw [mul_comm]; change star b*b=(_ : ℝ); rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]; rfl
  have hEU : Eᴴ*E=D*N⁻¹*Dᴴ+d • 1 := sub_eq_iff_eq_add.mp he
  have hUU : d • (1 : Mat T)-Uᴴ*U=κ • (Yᴴ*Y)-(Dᴴ*O)ᴴ*N⁻¹*(Dᴴ*O) := by
    have hh : (E*O)ᴴ*(E*O)=Oᴴ*(Eᴴ*E)*O := by simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp only [U,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hb]
    rw [hh,hEU]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      κ,sub_smul,← hu,smul_add,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    abel
  have hVV : Vᴴ*V=(H*Z)ᴴ*(H*Z) := by
    simpa only [V,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows] using column_gram M D (H*Z) hm
  have hz' : Zᴴ=Yᴴ*M+Oᴴ*D := by simpa only [conjTranspose_mul,conjTranspose_add,conjTranspose_conjTranspose] using (congrArg conjTranspose hz).symm
  have hf' : D*Fᴴ=Eᴴ*D := by simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose hf
  have hx : Yᴴ*M*(star b • (1 : Mat J)-Fᴴ)+Zᴴ*Fᴴ=(star b) • (Yᴴ*M)+Oᴴ*(Eᴴ*D) := by
    rw [hz',Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.mul_assoc Oᴴ,hf']
    abel
  have hUV : Yᴴ*(M*Q)*Z + Zᴴ*(Fᴴ*H)*Z = Uᴴ*V := by
    have h := congrArg (fun X : Matrix T J ℂ ↦ X*(H*Z)) hx
    simpa only [U,V,Q,exteriorCoupling,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows,conjTranspose_smul,conjTranspose_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc] using h
  have hVU : Zᴴ*(M*Q)ᴴ*Y+Zᴴ*(Hᴴ*F)*Z=Vᴴ*U := by
    simpa only [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using congrArg conjTranspose hUV
  have htop : Cᴴ*Λ*C=κ • (Yᴴ*Y)+Uᴴ*V+Vᴴ*U-Vᴴ*V := by
    rw [← hUV,← hVU,hVV]
    simp only [C,Λ,exteriorTop,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromBlocks,
      fromCols_mul_fromRows,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,hκ,conjTranspose_mul,Matrix.mul_assoc]
    abel
  have hbot : Lᴴ*C=Dᴴ*O := by
    simp only [L,C,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_neg,Matrix.neg_mul,conjTranspose_one,Matrix.one_mul,← hz]
    abel
  have hl : Cᴴ*(L*N⁻¹*Lᴴ)*C=(Dᴴ*O)ᴴ*N⁻¹*(Dᴴ*O) := by
    calc
      _ = (Lᴴ*C)ᴴ*N⁻¹*(Lᴴ*C) := by simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by rw [hbot]
  change d • 1 - (U-V)ᴴ*(U-V) = _
  simp only [conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,htop,hl]
  linear_combination (norm := abel) hUU


/-- Before the final Schur elimination, the physical norm inequality is a
strict bordered Gram inequality in the exceptional output coordinates. -/
theorem exterior_physical_gram_iff [Nonempty (K ⊕ J)] (r : ℝ) (b : ℂ) (H E F N : Mat J)
    (W : unitaryGroup (K ⊕ J) ℂ) (hr : 0 < r) (hC : IsUnit W.val.toBlocks₁₁)
    (hf : F*W.val.toBlocks₂₂ᴴ=W.val.toBlocks₂₂ᴴ*E)
    (he : Eᴴ*E-((r^2 : ℝ) : ℂ) • 1=W.val.toBlocks₂₂*N⁻¹*W.val.toBlocks₂₂ᴴ) :
    let M := W.val.toBlocks₁₂
    let Q := exteriorCoupling b H F
    let Λ := fromBlocks (((r^2-‖b‖^2 : ℝ) : ℂ) • (1 : Mat K)) (M*Q) (M*Q)ᴴ (exteriorTop H F)
    let L := fromRows (-M) (1 : Mat J)
    ‖exteriorBlockResidual b H E W.val‖ < r ↔ (Λ-L*N⁻¹*Lᴴ).PosDef := by
  intro M Q Λ L
  let C := W.val.toBlocks₁₁
  let D := W.val.toBlocks₂₂
  let T := W.val.toBlocks₂₁
  let Y := fromCols C M
  let O := fromCols T D
  let Z := fromCols (0 : Matrix J K ℂ) (1 : Mat J)
  have hW : fromBlocks C M T D = W.val := fromBlocks_toBlocks _
  have hW' : fromRows Y O = W.val := by rw [show fromRows Y O = fromBlocks C M T D from fromRows_fromCols_eq_fromBlocks ..,hW]
  have hu : Yᴴ*Y+Oᴴ*O=1 := by
    have hh : (fromRows Y O)ᴴ*fromRows Y O=1 := hW' ▸ W.property.1
    simpa only [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows] using hh
  have hh : (fromBlocks C M T D)ᴴ*fromBlocks C M T D=1 := hW ▸ W.property.1
  rw [fromBlocks_conjTranspose,fromBlocks_multiply] at hh
  have hm : Mᴴ*M+Dᴴ*D=1 := by
    simpa only [← fromBlocks_one,toBlocks_fromBlocks₂₂] using congrArg toBlocks₂₂ hh
  have ht : Mᴴ*C+Dᴴ*T=0 := by
    simpa only [← fromBlocks_one,toBlocks_fromBlocks₂₁] using congrArg toBlocks₂₁ hh
  have hz : Mᴴ*Y+Dᴴ*O=Z := by
    simp only [Y,O,mul_fromCols]
    ext i (j|j)
    · exact congrFun (congrFun ht i) j
    · exact congrFun (congrFun hm i) j
  have hU : fromRows (b • Y) (E*O) = fromBlocks (b • (1 : Mat K)) 0 0 E * W.val := by
    rw [← hW',fromBlocks_mul_fromRows]
    simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.zero_mul,add_zero,zero_add]
  have hV : fromRows (M*(H*Z)) (D*(H*Z)) = W.val*fromBlocks (0 : Mat K) 0 0 H := by
    rw [← hW,fromBlocks_multiply]
    simp only [Z,mul_fromCols,Matrix.mul_zero,Matrix.mul_one,fromRows_fromCols_eq_fromBlocks,
      add_zero,zero_add]
  have htrans : IsUnit (fromRows Y Z) := by
    rw [show fromRows Y Z=fromBlocks C M 0 (1 : Mat J) from fromRows_fromCols_eq_fromBlocks ..]
    exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hC,isUnit_one⟩
  have hgram := gram_coordinates r b H E F N Y O Z M D hu hm hz hf he
  dsimp only at hgram
  rw [hU,hV] at hgram
  rw [norm_lt_iff_posDef_complex_gram _ r hr]
  change (((r : ℂ)^2) • 1 -
    (fromBlocks (b • (1 : Mat K)) 0 0 E * W.val - W.val * fromBlocks (0 : Mat K) 0 0 H)ᴴ *
      (fromBlocks (b • (1 : Mat K)) 0 0 E * W.val - W.val * fromBlocks (0 : Mat K) 0 0 H)).PosDef ↔ _
  rw [← Complex.ofReal_pow,hgram]
  exact htrans.posDef_star_left_conjugate_iff


/-- A strict fit at the exterior sites is equivalent to the doubled effective
inequality. The exceptional input and output have equal multiplicity. -/
theorem exterior_gram_iff [Nonempty (K ⊕ J)] (r : ℝ) (b : ℂ) (H E F N : Mat J)
    (W : unitaryGroup (K ⊕ J) ℂ) (hr : 0 < r) (hκ : 0 < r^2-‖b‖^2)
    (hC : IsUnit W.val.toBlocks₁₁) (hN : N.PosDef)
    (hf : F*W.val.toBlocks₂₂ᴴ=W.val.toBlocks₂₂ᴴ*E)
    (he : Eᴴ*E-((r^2 : ℝ) : ℂ) • 1=W.val.toBlocks₂₂*N⁻¹*W.val.toBlocks₂₂ᴴ) :
    ‖exteriorBlockResidual b H E W.val‖ < r ↔
      (exteriorGramForm r b H F (W.val.toBlocks₂₂ᴴ*W.val.toBlocks₂₂) N).PosDef := by
  have h := (exterior_physical_gram_iff r b H E F N W hr hC hf he).trans
    (exterior_schur_iff (r^2-‖b‖^2) W.val.toBlocks₁₂ (exteriorCoupling b H F) (exteriorTop H F) N hκ hN)
  have hw : (fromBlocks W.val.toBlocks₁₁ W.val.toBlocks₁₂ W.val.toBlocks₂₁ W.val.toBlocks₂₂)ᴴ *
      fromBlocks W.val.toBlocks₁₁ W.val.toBlocks₁₂ W.val.toBlocks₂₁ W.val.toBlocks₂₂=1 := by
    simpa only [fromBlocks_toBlocks,star_eq_conjTranspose] using W.property.1
  have hM := congrArg toBlocks₂₂ hw
  simp only [fromBlocks_conjTranspose,fromBlocks_multiply,toBlocks_fromBlocks₂₂,← fromBlocks_one] at hM
  have heq := eq_sub_of_add_eq hM
  simpa only [exteriorGramForm,heq] using h


/-- A strict fit forces the square exceptional corner to be invertible when
the other output block has every singular value at least the threshold. -/
theorem exterior_corner_isUnit [Nonempty (K ⊕ J)] (r : ℝ) (b : ℂ) (H E : Mat J)
    (W : unitaryGroup (K ⊕ J) ℂ) (hr : 0 < r)
    (hp : (Eᴴ*E-((r^2 : ℝ) : ℂ) • 1).PosSemidef)
    (hfit : ‖exteriorBlockResidual b H E W.val‖ < r) : IsUnit W.val.toBlocks₁₁ := by
  let C := W.val.toBlocks₁₁
  let T := W.val.toBlocks₂₁
  let R := exteriorBlockResidual b H E W.val
  let d : ℂ := ((r^2 : ℝ) : ℂ)
  let c : ℂ := ((‖b‖^2 : ℝ) : ℂ)
  let V := fromRows (1 : Mat K) (0 : Matrix J K ℂ)
  have hV : Vᴴ*V=1 := by
    simp only [V,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_zero,conjTranspose_one,Matrix.one_mul,Matrix.zero_mul,add_zero]
  have hi : Function.Injective V.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec,hV,one_mulVec] using congrArg Vᴴ.mulVec h
  have hg : (d • (1 : Mat (K ⊕ J))-Rᴴ*R).PosDef := by
    simpa only [d,Complex.ofReal_pow] using (norm_lt_iff_posDef_complex_gram R r hr).mp hfit
  have hc := hg.conjTranspose_mul_mul_same hi
  have hWV : W.val*V = fromRows C T := by
    conv_lhs => rw [← W.val.fromBlocks_toBlocks]
    simp only [V,fromBlocks_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero,C,T]
  have hRV : R*V = fromRows (b • C) (E*T) := by
    simp only [R,exteriorBlockResidual,Matrix.sub_mul,Matrix.mul_assoc,hWV]
    simp only [V,fromBlocks_mul_fromRows,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
      fromRows_zero,sub_zero,Matrix.smul_mul,Matrix.one_mul]
  have hb : b*star b=c := by
    rw [mul_comm]
    change star b*b=(_ : ℝ)
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  have hcol : Cᴴ*C+Tᴴ*T=1 := by
    calc
      _ = (W.val*V)ᴴ*(W.val*V) := by
        rw [hWV,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
      _ = Vᴴ*(W.valᴴ*W.val)*V := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [show W.valᴴ*W.val=1 from W.property.1,Matrix.mul_one,hV]
  have he : Vᴴ*(d • (1 : Mat (K ⊕ J))-Rᴴ*R)*V =
      d • (1 : Mat K) - (c • (Cᴴ*C)+Tᴴ*(Eᴴ*E)*T) := by
    calc
      _ = d • (Vᴴ*V) - (R*V)ᴴ*(R*V) := by
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
          conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by
        rw [hV,hRV,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
        simp only [conjTranspose_smul,conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hb,Matrix.mul_assoc]
  rw [he] at hc
  have hsum := hc.add_posSemidef (hp.conjTranspose_mul_mul_same T)
  have hs : d • (1 : Mat K) - (c • (Cᴴ*C)+Tᴴ*(Eᴴ*E)*T) + Tᴴ*(Eᴴ*E-d • 1)*T =
      (d-c) • (Cᴴ*C) := by
    rw [← hcol]
    simp only [smul_add,sub_smul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    abel
  change (_ + Tᴴ*(Eᴴ*E-d • 1)*T).PosDef at hsum
  rw [hs] at hsum
  by_contra hC
  have hdet : C.det = 0 := by
    by_contra h
    exact hC ((Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr h))
  have hne := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hsum.isUnit)
  exact hne (by rw [Matrix.det_smul, Matrix.det_mul, hdet]; simp)

end UnitaryOrbitAmplification
