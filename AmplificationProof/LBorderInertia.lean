/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.HallCoreInertia
public import AmplificationProof.EndpointContact
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Inertia of a one-column border at a singular Hermitian matrix -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
local notation "Mat" I:arg => Matrix I I ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Add one column and its adjoint with a real diagonal entry. -/
noncomputable def lBorder (H : Mat J) (u : Matrix J Unit ℂ) (t : ℝ) : Mat (J ⊕ Unit) :=
  fromBlocks H u uᴴ ((t : ℂ) • (1 : Mat Unit))

omit [Fintype J] [DecidableEq J] in
theorem lBorder_isHermitian (H : Mat J) (u : Matrix J Unit ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (lBorder H u t).IsHermitian := hH.fromBlocks (by rfl) (by simp [IsHermitian])

/-- A range column has a single scalar Schur cutoff, including at singular pivots. -/
theorem lBorder_counts_of_range (H : Mat J) (u v : Matrix J Unit ℂ) (hH : H.IsHermitian)
    (hv : H*v=u) (t : ℝ) :
    let r := ((uᴴ*v) () ()).re
    negativeCount (lBorder H u t) = negativeCount H + (if t<r then 1 else 0) ∧
    nonpositiveCount (lBorder H u t) = nonpositiveCount H + (if t≤r then 1 else 0) := by
  have hs : vᴴ*H=uᴴ := by simpa only [conjTranspose_mul,hH.eq] using congrArg conjTranspose hv
  have hd : diagonal (fun _ : Unit ↦ (t : ℂ)) = (t : ℂ) • (1 : Mat Unit) := by
    ext ⟨⟩ ⟨⟩
    simp
  simpa only [zero_add,sub_zero,hs,hd,lBorder] using hyperplane_pivot_counts H hH u v hv 0 t

/-- The weak index adds the dimension of the kernel to the strict index. -/
theorem weak_count_add_nullity (H : Mat J) (hH : H.IsHermitian) :
    nonpositiveCount H = negativeCount H + Module.finrank ℂ H.mulVecLin.ker := by
  classical
  let ev := hH.eigenvalues
  let s := Finset.univ.filter fun i ↦ ev i≤0
  have hs : nonpositiveCount H=s.card := by
    rw [nonpositiveCount,hH.roots_charpoly_eq_eigenvalues,Multiset.countP_map]
    rfl
  have hn : negativeCount H=(Finset.univ.filter fun i ↦ ev i<0).card := by
    rw [negativeCount,hH.roots_charpoly_eq_eigenvalues,Multiset.countP_map]
    rfl
  have hs₁ : s.filter (fun i ↦ ev i<0) = Finset.univ.filter (fun i ↦ ev i<0) := by
    ext i
    simp [s, and_iff_right_of_imp (show ev i<0 → ev i≤0 from le_of_lt)]
  have hs₂ : s.filter (fun i ↦ ¬ev i<0) = Finset.univ.filter (fun i ↦ ev i=0) := by
    ext i
    simp [s, le_antisymm_iff]
  have hp := Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ ev i<0)
  rw [hs₁,hs₂] at hp
  have hr := hH.rank_eq_card_non_zero_eigs
  rw [Fintype.card_subtype] at hr
  have hz := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ ev i=0)
  rw [Finset.card_univ] at hz
  have hk := H.mulVecLin.finrank_range_add_finrank_ker
  change H.rank + _ = _ at hk
  rw [Module.finrank_pi] at hk
  change H.rank = (Finset.univ.filter fun i ↦ ev i≠0).card at hr
  have hz' : (Finset.univ.filter fun i ↦ ev i=0).card + H.rank = Fintype.card J := by
    rw [hr]
    exact hz
  omega

omit [DecidableEq J] in
private theorem lBorder_nullity_lt (H : Mat J) (u v : Matrix J Unit ℂ) (hH : H.IsHermitian)
    (hv : H*v=0) (hvu : vᴴ*u≠0) (t : ℝ) :
    Module.finrank ℂ (lBorder H u t).mulVecLin.ker < Module.finrank ℂ H.mulVecLin.ker := by
  let M := lBorder H u t
  have hw : vᴴ*H=0 := by simpa only [conjTranspose_mul,hH.eq,conjTranspose_zero] using congrArg conjTranspose hv
  have hscalar : (vᴴ*u) () () ≠ 0 := fun h ↦ hvu (by ext ⟨⟩ ⟨⟩; exact h)
  have parts (z : M.mulVecLin.ker) : z.val ∘ Sum.inr=0 ∧
      H *ᵥ (z.val ∘ Sum.inl)=0 ∧ uᴴ *ᵥ (z.val ∘ Sum.inl)=0 := by
    have hz : M *ᵥ z.val=0 := z.property
    change fromBlocks H u uᴴ ((t:ℂ) • (1 : Mat Unit)) *ᵥ z.val = 0 at hz
    rw [fromBlocks_mulVec] at hz
    have htop : H *ᵥ (z.val ∘ Sum.inl) + u *ᵥ (z.val ∘ Sum.inr)=0 :=
      funext fun i ↦ congrFun hz (Sum.inl i)
    have hbot : uᴴ *ᵥ (z.val ∘ Sum.inl) + ((t:ℂ) • (1 : Mat Unit)) *ᵥ (z.val ∘ Sum.inr)=0 :=
      funext fun i ↦ congrFun hz (Sum.inr i)
    have hproj := congrArg (vᴴ *ᵥ ·) htop
    simp only [mulVec_add,mulVec_mulVec,hw,zero_mulVec,zero_add,mulVec_zero] at hproj
    have hlast : z.val ∘ Sum.inr=0 := by
      funext ⟨⟩
      apply (mul_eq_zero.mp _).resolve_left hscalar
      simpa [mulVec,dotProduct] using congrFun hproj ()
    rw [hlast,mulVec_zero,add_zero] at htop hbot
    exact ⟨hlast,htop,hbot⟩
  let L : M.mulVecLin.ker →ₗ[ℂ] H.mulVecLin.ker :=
    { toFun := fun z ↦ ⟨z.val ∘ Sum.inl,(parts z).2.1⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  have hi : Function.Injective L := by
    intro x y he
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact congrFun (congrArg Subtype.val he) i
    | inr i => exact (congrFun (parts x).1 i).trans (congrFun (parts y).1 i).symm
  have hns : ¬ Function.Surjective L := by
    intro hs
    have hk : H *ᵥ v.col ()=0 := funext fun i ↦ congrFun₂ hv i ()
    obtain ⟨x,hx⟩ := hs ⟨v.col (),hk⟩
    have hx' : x.val ∘ Sum.inl = v.col () := congrArg Subtype.val hx
    have hux := (parts x).2.2
    rw [hx'] at hux
    have huv : uᴴ*v=0 := by ext i ⟨⟩; exact congrFun hux i
    exact hvu (by simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
                  using congrArg conjTranspose huv)
  exact lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi)
    (fun he ↦ hns ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi))

/-- Coupling to a null vector adds one strictly negative eigenvalue and
preserves the number of nonpositive eigenvalues, independently of the new diagonal entry. -/
theorem lBorder_counts_of_kernel (H : Mat J) (u v : Matrix J Unit ℂ) (hH : H.IsHermitian)
    (hv : H*v=0) (hvu : vᴴ*u≠0) (t : ℝ) :
    negativeCount (lBorder H u t)=negativeCount H+1 ∧
    nonpositiveCount (lBorder H u t)=nonpositiveCount H := by
  let M := lBorder H u t
  let V : Matrix (J ⊕ Unit) J ℂ := fromRows 1 0
  have hM : M.IsHermitian := lBorder_isHermitian H u hH t
  have hV : Vᴴ*V=1 := by simp [V,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  have hc : Vᴴ*M*V=H := by
    simp [M,V,lBorder,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  have hw := nonpositiveCount_compression_le M V hM hV
  rw [hc] at hw
  have hn := nonpositiveCount_compression_le (-M) V hM.neg hV
  rw [Matrix.mul_neg,Matrix.neg_mul,hc] at hn
  have h₁ := negativeCount_neg_add_nonpositiveCount (-M) hM.neg
  have h₂ := negativeCount_neg_add_nonpositiveCount (-H) hH.neg
  simp only [neg_neg,Fintype.card_sum,Fintype.card_unit] at h₁ h₂
  have h₃ := weak_count_add_nullity M hM
  have h₄ := weak_count_add_nullity H hH
  have h₅ := lBorder_nullity_lt H u v hH hv hvu t
  change Module.finrank ℂ M.mulVecLin.ker < _ at h₅
  change negativeCount M=negativeCount H+1 ∧ nonpositiveCount M=nonpositiveCount H
  omega

end UnitaryOrbitAmplification
