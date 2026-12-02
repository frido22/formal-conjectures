/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The Gram form at two output sites on one bottleneck circle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" J:arg => Matrix J J ℂ
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]



private theorem gram_expansion {N : Type*} [Fintype N] [DecidableEq N]
    (A B W : Mat N) (d : ℝ) (hw : Wᴴ*W = 1) :
    ((d^2 : ℝ) : ℂ) • (1 : Mat N) - (B*W-W*A)ᴴ*(B*W-W*A) =
      Wᴴ*(((d^2 : ℝ) : ℂ) • 1-Bᴴ*B)*W + Wᴴ*Bᴴ*W*A + (Wᴴ*Bᴴ*W*A)ᴴ - Aᴴ*A := by
  have he : Wᴴ*(W*A) = A := by rw [← Matrix.mul_assoc, hw, Matrix.one_mul]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hw, Matrix.mul_assoc, he]
  abel

omit [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] in
private theorem sub_blocks (A A' : Mat K) (B B' : Matrix K J ℂ) (C C' : Matrix J K ℂ) (D D' : Mat J) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A-A') (B-B') (C-C') (D-D') := by
  simp only [sub_eq_add_neg,fromBlocks_neg,fromBlocks_add]

private theorem output_defect (d : ℝ) (b : ℂ) (E : Mat J) (hE : Eᴴ*E=1) :
    let B := fromBlocks (b • (1 : Mat K)) 0 0 ((d : ℂ) • E)
    ((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - Bᴴ*B =
      fromBlocks (((d^2-‖b‖^2 : ℝ) : ℂ) • (1 : Mat K)) 0 0 0 := by
  have hb : star b*b = (‖b‖^2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    rfl
  dsimp only
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_conjTranspose, fromBlocks_multiply, sub_blocks]
  have hb' : b * (starRingEnd ℂ) b = (‖b‖^2 : ℝ) := (mul_comm ..).trans hb
  simp [Matrix.mul_smul, smul_smul, hE, hb', ← sub_smul, Complex.ofReal_sub, pow_two]
  rw [← Complex.ofReal_mul]
  exact sub_self _

private theorem shared_gram_blocks (d : ℝ) (b : ℂ) (H E F : Mat J)
    (C : Mat K) (M : Matrix K J ℂ) (T : Matrix J K ℂ) (D : Mat J)
    (hw : (fromBlocks C M T D)ᴴ*(fromBlocks C M T D)=1) (hE : Eᴴ*E=1)
    (hF : D*Fᴴ=Eᴴ*D) :
    let k := ((d^2-‖b‖^2 : ℝ) : ℂ)
    let Q := sharedTieFactor d b F * H
    let A := fromBlocks (0 : Mat K) 0 0 H
    let B := fromBlocks (b • (1 : Mat K)) 0 0 ((d : ℂ) • E)
    let W := fromBlocks C M T D
    ((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - (B*W-W*A)ᴴ*(B*W-W*A) =
      fromBlocks (k • (Cᴴ*C)) (k • (Cᴴ*M)+Cᴴ*M*Q)
        ((k • (Cᴴ*M)+Cᴴ*M*Q)ᴴ)
        (k • (Mᴴ*M) + (d : ℂ) • (Fᴴ*H+Hᴴ*F) - Hᴴ*H + Mᴴ*M*Q + (Mᴴ*M*Q)ᴴ) := by
  let k := ((d^2-‖b‖^2 : ℝ) : ℂ)
  let Q := sharedTieFactor d b F * H
  let A := fromBlocks (0 : Mat K) 0 0 H
  let B := fromBlocks (b • (1 : Mat K)) 0 0 ((d : ℂ) • E)
  let W := fromBlocks C M T D
  have hoff : Tᴴ*D = -(Cᴴ*M) := by
    have h := congrArg Matrix.toBlocks₁₂ hw
    simp [fromBlocks_conjTranspose, fromBlocks_multiply] at h
    exact eq_neg_of_add_eq_zero_right h
  have hbottom : Mᴴ*M+Dᴴ*D=1 := by
    have h := congrArg Matrix.toBlocks₂₂ hw
    rwa [fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₂₂, ← fromBlocks_one,
      toBlocks_fromBlocks₂₂] at h
  have hd' : Dᴴ*D = 1-Mᴴ*M := by rw [← hbottom]; abel
  have hL (X : Matrix K J ℂ) : X * (Eᴴ*D) = (X*D)*Fᴴ := by
    rw [← hF, Matrix.mul_assoc]
  have hD : Dᴴ*(Eᴴ*D) = (1-Mᴴ*M)*Fᴴ := by rw [← hF, ← Matrix.mul_assoc, hd']
  have hT := (hL Tᴴ).trans (congrArg (· * Fᴴ) hoff)
  have hp : Wᴴ*Bᴴ*W*A = fromBlocks (0 : Mat K) (Cᴴ*M*Q) 0 ((d : ℂ) • (Fᴴ*H) + Mᴴ*M*Q) := by
    simp only [W,B,A,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,conjTranspose_smul,
      conjTranspose_one, Matrix.mul_zero,add_zero,zero_add,
      Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_one,Complex.star_def,Complex.conj_ofReal]
    unfold Q sharedTieFactor
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Eᴴ D H, ← Matrix.mul_assoc Dᴴ (Eᴴ*D) H,
      ← Matrix.mul_assoc Tᴴ (Eᴴ*D) H, hD,hT]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul,smul_neg,smul_sub,
      Matrix.mul_assoc, Complex.star_def]
    congr 1
    abel
  change _ - (B*W-W*A)ᴴ*(B*W-W*A) = _
  rw [gram_expansion A B W d hw, hp, output_defect d b E hE]
  simp only [A,W,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,conjTranspose_smul,
    Matrix.zero_mul,Matrix.mul_zero, add_zero,zero_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, conjTranspose_add,conjTranspose_mul, conjTranspose_conjTranspose,
    fromBlocks_add, sub_blocks, Complex.star_def, Complex.conj_ofReal, Q, smul_add]
  congr 1 <;> abel

private theorem gram_completion (k : ℂ) (hk : k ≠ 0) (hks : star k = k)
    (C : Mat K) (M : Matrix K J ℂ) (Q N : Mat J) :
    let P := fromBlocks C (M+k⁻¹ • (M*Q)) 0 (1 : Mat J)
    let V := N-k⁻¹ • (Qᴴ*(Mᴴ*M)*Q)
    fromBlocks (k • (Cᴴ*C)) (k • (Cᴴ*M)+Cᴴ*M*Q)
      ((k • (Cᴴ*M)+Cᴴ*M*Q)ᴴ) (k • (Mᴴ*M) + N + Mᴴ*M*Q + (Mᴴ*M*Q)ᴴ) =
      Pᴴ * fromBlocks (k • (1 : Mat K)) 0 0 V * P := by
  dsimp only
  have hki : star k⁻¹ = k⁻¹ := by rw [star_inv₀,hks]
  simp only [fromBlocks_conjTranspose,fromBlocks_multiply, conjTranspose_smul,conjTranspose_add,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul, hki, hks,
    inv_mul_cancel₀ hk,mul_inv_cancel₀ hk,mul_one,one_smul,Matrix.mul_assoc]
  congr 1
  abel

private theorem diagonal_gram_posDef (κ : ℝ) (hκ : 0 < κ) (V : Mat J) :
    (fromBlocks ((κ : ℂ) • (1 : Mat K)) 0 0 V).PosDef ↔ V.PosDef := by
  constructor
  · exact fun h ↦ h.submatrix Sum.inr_injective
  · intro hV
    let A := (κ : ℂ) • (1 : Mat K)
    have hA : A.PosDef := PosDef.one.smul (Complex.zero_lt_real.mpr hκ)
    let _ := hA.isUnit.invertible
    have hs := (PosDef.fromBlocks₁₁ (0 : Matrix K J ℂ) V hA).mpr (by simpa using hV.posSemidef)
    change (fromBlocks A 0 0 V).PosDef
    have hp : (fromBlocks A 0 0 V).PosSemidef := by simpa using hs
    exact hp.posDef_iff_isUnit.mpr (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hA.isUnit,hV.isUnit⟩)

private theorem gram_first_block (d : ℝ) (b : ℂ) (H E : Mat J)
    (C : Mat K) (M : Matrix K J ℂ) (T : Matrix J K ℂ) (D : Mat J)
    (hw : (fromBlocks C M T D)ᴴ * (fromBlocks C M T D) = 1) (hE : Eᴴ*E=1) :
    let R := sharedTieBlockResidual d b H E (fromBlocks C M T D)
    (((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - Rᴴ*R).toBlocks₁₁ =
      ((d^2-‖b‖^2 : ℝ) : ℂ) • (Cᴴ*C) := by
  dsimp only [sharedTieBlockResidual]
  rw [gram_expansion _ _ _ d hw, output_defect d b E hE]
  simp [fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_add,sub_blocks,Matrix.smul_mul,
    Matrix.mul_smul]

/-- Strict positivity of the full Gram makes the transition from the zero input to the arm
output invertible before any similarity of the two remaining blocks is chosen. -/
theorem shared_tie_corner_isUnit (d : ℝ) (b : ℂ) (H E : Mat J)
    (W : unitaryGroup (K ⊕ J) ℂ) (hE : Eᴴ*E=1)
    (hpos : let R := sharedTieBlockResidual d b H E W.val
      (((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - Rᴴ*R).PosDef) :
    IsUnit W.val.toBlocks₁₁ := by
  let R := sharedTieBlockResidual d b H E W.val
  have hA : ((((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - Rᴴ*R).toBlocks₁₁).PosDef :=
    hpos.submatrix Sum.inl_injective
  have hw : W.valᴴ*W.val = 1 := W.property.1
  have h := gram_first_block d b H E W.val.toBlocks₁₁ W.val.toBlocks₁₂ W.val.toBlocks₂₁
    W.val.toBlocks₂₂ (by simpa only [fromBlocks_toBlocks] using hw) hE
  simp only [fromBlocks_toBlocks] at h
  rw [show (((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - Rᴴ*R).toBlocks₁₁ = _ from h] at hA
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective W.val.toBlocks₁₁.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hg := Matrix.mulVec_injective_of_isUnit hA.isUnit
  apply hg
  change _ *ᵥ x = _ *ᵥ 0
  change W.val.toBlocks₁₁ *ᵥ x = 0 at hx
  simp [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hx]

/-- The exact positive-definite Schur criterion at two tied output sites. -/
theorem shared_tie_gram_iff (d : ℝ) (b : ℂ) (H E F : Mat J)
    (W : unitaryGroup (K ⊕ J) ℂ) (hE : Eᴴ*E=1) (hκ : 0 < d^2-‖b‖^2)
    (hF : W.val.toBlocks₂₂*Fᴴ = Eᴴ*W.val.toBlocks₂₂) (hC : IsUnit W.val.toBlocks₁₁) :
    let R := sharedTieBlockResidual d b H E W.val
    (((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ J)) - Rᴴ*R).PosDef ↔
      (sharedTieForm d b H F (W.val.toBlocks₂₂ᴴ*W.val.toBlocks₂₂)).PosDef := by
  let k := ((d^2-‖b‖^2 : ℝ) : ℂ)
  let Q := sharedTieFactor d b F*H
  let M := W.val.toBlocks₁₂
  let C := W.val.toBlocks₁₁
  let D := W.val.toBlocks₂₂
  let N := (d : ℂ) • (Fᴴ*H+Hᴴ*F)-Hᴴ*H
  have hk : k ≠ 0 := by dsimp only [k]; exact_mod_cast hκ.ne'
  have hw : W.valᴴ*W.val = 1 := W.property.1
  have hb := shared_gram_blocks d b H E F C M W.val.toBlocks₂₁ D
    (by simpa only [C,M,D,fromBlocks_toBlocks] using hw) hE hF
  simp only [C,M,D,fromBlocks_toBlocks] at hb
  have hbottom : Mᴴ*M+Dᴴ*D = 1 := by
    rw [← fromBlocks_toBlocks W.val] at hw
    simpa only [fromBlocks_conjTranspose,fromBlocks_multiply,toBlocks_fromBlocks₂₂,← fromBlocks_one]
      using congrArg Matrix.toBlocks₂₂ hw
  have hM : 1-Dᴴ*D = Mᴴ*M := by rw [← hbottom]; abel
  let P := fromBlocks C (M + k⁻¹ • (M*Q)) 0 (1 : Mat J)
  have hp : IsUnit P := Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hC,isUnit_one⟩
  have hc := gram_completion k hk (by simp [k]) C M Q N
  have he : sharedTieForm d b H F (Dᴴ*D) = N-k⁻¹ • (Qᴴ*(Mᴴ*M)*Q) := by
    simp only [sharedTieForm, N, Q, k, hM, Complex.ofReal_inv]
  change (_ - (sharedTieBlockResidual d b H E W.val)ᴴ * _).PosDef ↔
    (sharedTieForm d b H F (Dᴴ*D)).PosDef
  rw [he]
  unfold sharedTieBlockResidual
  rw [hb]
  change (fromBlocks _ _ _ (k • (Mᴴ*M) + (d:ℂ) • (Fᴴ*H+Hᴴ*F) - Hᴴ*H + Mᴴ*M*Q + (Mᴴ*M*Q)ᴴ)).PosDef ↔ _
  rw [show k • (Mᴴ*M) + (d:ℂ) • (Fᴴ*H+Hᴴ*F) - Hᴴ*H = k • (Mᴴ*M)+N from by dsimp only [N]; abel, hc]
  change (star P * fromBlocks (k • (1 : Mat K)) 0 0 _ * P).PosDef ↔ _
  rw [hp.posDef_star_left_conjugate_iff]
  exact diagonal_gram_posDef _ hκ _

end UnitaryOrbitAmplification
