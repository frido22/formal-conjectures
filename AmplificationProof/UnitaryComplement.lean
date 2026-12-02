/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent

/-! # Complementary blocks of a finite unitary matrix -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

/-- Complementary principal minors of a unitary differ by its determinant and
complex conjugation, even when the two diagonal blocks have different sizes. -/
theorem det_complementary_unitary_block (W : unitaryGroup (K ⊕ J) ℂ) :
    W.val.toBlocks₂₂.det = W.val.det * star W.val.toBlocks₁₁.det := by
  let C := W.val.toBlocks₁₁
  let M := W.val.toBlocks₁₂
  let T := W.val.toBlocks₂₁
  let D := W.val.toBlocks₂₂
  have hw : fromBlocks C M T D * (fromBlocks C M T D)ᴴ = 1 := by
    simpa only [C,M,T,D,fromBlocks_toBlocks,star_eq_conjTranspose] using W.property.2
  rw [fromBlocks_conjTranspose,fromBlocks_multiply] at hw
  have hC : C*Cᴴ+M*Mᴴ = 1 := by simpa only [← fromBlocks_one, toBlocks_fromBlocks₁₁] using congrArg toBlocks₁₁ hw
  have hT : T*Cᴴ+D*Mᴴ = 0 := by simpa only [← fromBlocks_one, toBlocks_fromBlocks₂₁] using congrArg toBlocks₂₁ hw
  have he : fromBlocks C M T D * fromBlocks Cᴴ 0 Mᴴ (1 : Mat J) =
      fromBlocks (1 : Mat K) M 0 D := by
    simp [fromBlocks_multiply, hC, hT]
  have hd := congrArg det he
  simpa only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_conjTranspose, det_one,
    one_mul, mul_one, C, M, T, D, fromBlocks_toBlocks] using hd.symm

/-- Either complementary diagonal block is invertible precisely when the other is. -/
theorem isUnit_block_iff_of_unitary (W : unitaryGroup (K ⊕ J) ℂ) :
    IsUnit W.val.toBlocks₁₁ ↔ IsUnit W.val.toBlocks₂₂ := by
  have hdet : IsUnit W.val.det := W.val.isUnit_iff_isUnit_det.mp Unitary.isUnit_coe
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_complementary_unitary_block]
  simp [isUnit_iff_ne_zero, hdet.ne_zero]

/-- The Gram matrix of the second diagonal block of a unitary is a contraction
in the positive semidefinite order. -/
theorem unitary_block_gram_le_one (W : unitaryGroup (K ⊕ J) ℂ) :
    W.val.toBlocks₂₂ᴴ * W.val.toBlocks₂₂ ≤ 1 := by
  let C := W.val.toBlocks₁₁
  let M := W.val.toBlocks₁₂
  let T := W.val.toBlocks₂₁
  let D := W.val.toBlocks₂₂
  have hw : (fromBlocks C M T D)ᴴ * fromBlocks C M T D = 1 := by
    simpa only [C,M,T,D,fromBlocks_toBlocks,star_eq_conjTranspose] using W.property.1
  rw [fromBlocks_conjTranspose,fromBlocks_multiply] at hw
  have hd : Mᴴ*M + Dᴴ*D = 1 := by simpa only [← fromBlocks_one, toBlocks_fromBlocks₂₂] using congrArg toBlocks₂₂ hw
  change Dᴴ * D ≤ 1
  rw [← hd]
  exact le_add_of_nonneg_left (posSemidef_conjTranspose_mul_self M).nonneg

/-- The second block Gram matrix has operator norm at most one. -/
theorem norm_unitary_block_gram_le (W : unitaryGroup (K ⊕ J) ℂ) :
    ‖W.val.toBlocks₂₂ᴴ * W.val.toBlocks₂₂‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self _).nonneg).mpr
    (unitary_block_gram_le_one W)

/-- An invertible second block has a positive definite Gram matrix. -/
theorem unitary_block_gram_posDef (W : unitaryGroup (K ⊕ J) ℂ) (hD : IsUnit W.val.toBlocks₂₂) :
    (W.val.toBlocks₂₂ᴴ * W.val.toBlocks₂₂).PosDef :=
  (posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr (hD.star.mul hD)

/-- A positive semidefinite matrix of rank at most one is the Gram matrix of
a single column. The zero matrix and empty index types are allowed. -/
theorem exists_column_of_posSemidef_rank_one (H : Mat J) (hH : H.PosSemidef) (hr : H.rank ≤ 1) :
    ∃ u : Matrix J Unit ℂ, u*uᴴ = H := by
  classical
  let evals := hH.1.eigenvalues
  let v : Matrix J Unit ℂ := of fun i _ ↦ (Real.sqrt (evals i) : ℂ)
  have hpos (i : J) : 0 ≤ evals i := hH.eigenvalues_nonneg i
  rw [hH.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype, Finset.card_le_one] at hr
  have hv : v*vᴴ = diagonal (fun i : J ↦ (evals i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [v, mul_apply, conjTranspose_apply, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hpos i)]
    · have hz : evals i = 0 ∨ evals j = 0 := by
        by_contra! hn
        exact hij (hr i (by simpa [evals] using hn.1) j (by simpa [evals] using hn.2))
      rcases hz with h | h <;> simp [v, mul_apply, conjTranspose_apply, Matrix.diagonal_apply_ne _ hij, h]
  let U := hH.1.eigenvectorUnitary.val
  refine ⟨U*v, ?_⟩
  calc
    (U*v)*(U*v)ᴴ = U*(v*vᴴ)*Uᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = H := by rw [hv]; exact hH.1.spectral_theorem.symm

end UnitaryOrbitAmplification
