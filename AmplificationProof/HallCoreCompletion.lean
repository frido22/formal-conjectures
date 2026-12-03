/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.UnitaryComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Unitary completion with a prescribed finite defect rank -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped MatrixOrder ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ
variable {J Z : Type*} [Fintype J] [DecidableEq J] [Fintype Z] [DecidableEq Z]

/-- A positive semidefinite matrix factors through any finite space large enough
for its nonzero eigenvalues. -/
theorem exists_factor_of_posSemidef_rank_le (H : Mat J) (hH : H.PosSemidef)
    (hr : H.rank ≤ Fintype.card Z) : ∃ V : Matrix J Z ℂ, V*Vᴴ = H := by
  classical
  let e := hH.1.eigenvalues
  let A := {i : J // e i ≠ 0}
  obtain ⟨f⟩ : Nonempty (A ↪ Z) := Function.Embedding.nonempty_of_card_le
    (by simpa only [hH.1.rank_eq_card_non_zero_eigs] using hr)
  let S : Matrix J Z ℂ := of fun i z ↦
    if hi : e i ≠ 0 then if z = f ⟨i,hi⟩ then (Real.sqrt (e i) : ℂ) else 0 else 0
  have hS : S*Sᴴ = diagonal (fun i : J ↦ (e i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : e i = 0
      · simp [S,mul_apply,conjTranspose_apply,hi]
      · simp [S,mul_apply,conjTranspose_apply,hi,apply_ite,ite_mul,
          ← Complex.ofReal_mul]
        exact Real.mul_self_sqrt (hH.eigenvalues_nonneg i)
    · rw [diagonal_apply_ne _ hij, mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hi : e i = 0
      · simp [S,hi]
      by_cases hj : e j = 0
      · simp [S,conjTranspose_apply,hj]
      have hf : f ⟨i,hi⟩ ≠ f ⟨j,hj⟩ := fun he ↦ hij (congrArg Subtype.val (f.injective he))
      by_cases hz : z = f ⟨i,hi⟩
      · subst z
        simp [S,hi,hj,conjTranspose_apply,hf]
      · simp [S,hi,hz]
  let U := hH.1.eigenvectorUnitary.val
  refine ⟨U*S, ?_⟩
  calc
    (U*S)*(U*S)ᴴ = U*(S*Sᴴ)*Uᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = H := by rw [hS]; exact hH.1.spectral_theorem.symm

/-- Extend a prescribed orthonormal family in the last columns to a square unitary. -/
theorem exists_unitary_of_right_columns (R : Matrix (Z ⊕ J) J ℂ) (hR : Rᴴ*R=1) :
    ∃ W : unitaryGroup (Z ⊕ J) ℂ, W.val.toCols₂=R := by
  classical
  let x (j : J) : EuclideanSpace ℂ (Z ⊕ J) := toLp 2 (R.col j)
  have hx (i j : J) : ⟪x i,x j⟫_ℂ = if i=j then 1 else 0 := by
    have h := congrArg (fun H : Mat J ↦ H i j) hR
    simpa [x, PiLp.inner_apply, RCLike.inner_apply, mul_comm, Matrix.mul_apply,
      conjTranspose_apply, Matrix.one_apply] using h
  let s : Set (Z ⊕ J) := Set.range Sum.inr
  let g : Z ⊕ J → EuclideanSpace ℂ (Z ⊕ J) := Sum.elim (fun _ ↦ 0) x
  have ho : Orthonormal ℂ (s.domRestrict g) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simpa [Set.domRestrict,g,Subtype.ext_iff] using hx i j
  obtain ⟨B,hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Z ⊕ J)) ho
  let B₀ := EuclideanSpace.basisFun (Z ⊕ J) ℂ
  let W : Mat (Z ⊕ J) := B₀.toBasis.toMatrix B
  refine ⟨⟨W,mem_unitaryGroup_iff'.mpr (B₀.toMatrix_orthonormalBasis_conjTranspose_mul_self B)⟩,?_⟩
  ext i j
  change B₀.toBasis.toMatrix B i (.inr j) = R i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, hB (.inr j) ⟨j,rfl⟩]
  rfl

/-- A contraction is a complementary diagonal block of a unitary as soon as
the omitted block dimension is at least the rank of its defect. -/
theorem exists_unitary_with_core_of_defect_rank (D : Mat J) (hD : (1-Dᴴ*D).PosSemidef)
    (hr : (1-Dᴴ*D).rank ≤ Fintype.card Z) :
    ∃ W : unitaryGroup (Z ⊕ J) ℂ, W.val.toBlocks₂₂ = D := by
  obtain ⟨V,hV⟩ := exists_factor_of_posSemidef_rank_le _ hD hr
  let R := fromRows Vᴴ D
  have hR : Rᴴ*R=1 := by
    dsimp only [R]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,conjTranspose_conjTranspose,
      fromCols_mul_fromRows,hV,sub_add_cancel]
  obtain ⟨W,hW⟩ := exists_unitary_of_right_columns R hR
  exact ⟨W,congrArg (fun M ↦ M.toRows₂) hW⟩

/-- Directions on which the defect vanishes count toward the isometric part
of the core. -/
theorem defect_rank_le_of_exact_directions {L : Type*} [Fintype L]
    (D : Mat J) (X : Matrix J L ℂ) (hX : (1-Dᴴ*D)*X=0) :
    (1-Dᴴ*D).rank + X.rank ≤ Fintype.card J := by
  let H := 1-Dᴴ*D
  have hker : X.mulVecLin.range ≤ H.mulVecLin.ker := by
    rintro _ ⟨v,rfl⟩
    change H *ᵥ (X *ᵥ v) = 0
    rw [mulVec_mulVec,hX,zero_mulVec]
  have hle := Submodule.finrank_mono hker
  have hdim := H.mulVecLin.finrank_range_add_finrank_ker
  change X.rank ≤ _ at hle
  change H.rank + _ = _ at hdim
  rw [Module.finrank_pi] at hdim
  change H.rank + X.rank ≤ _
  omega

/-- On two retained sites of size `h`, an isometric family of `h` directions
suffices to adjoin a single site of that size. -/
theorem exists_hall_core_completion {h : ℕ} (D : Mat (Fin h ⊕ Fin h))
    (hD : (1-Dᴴ*D).PosSemidef) (X : Matrix (Fin h ⊕ Fin h) (Fin h) ℂ)
    (hX : Xᴴ*X=1) (hker : (1-Dᴴ*D)*X=0) :
    ∃ W : unitaryGroup (Fin h ⊕ (Fin h ⊕ Fin h)) ℂ, W.val.toBlocks₂₂ = D := by
  apply exists_unitary_with_core_of_defect_rank D hD
  have hr := defect_rank_le_of_exact_directions D X hker
  have hx := rank_conjTranspose_mul_self X
  rw [hX,rank_one,Fintype.card_fin] at hx
  simp only [Fintype.card_sum,Fintype.card_fin] at hr ⊢
  omega

end UnitaryOrbitAmplification
