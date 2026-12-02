/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.FarBorderDescent
public import AmplificationProof.HallBorderCompression
public import AmplificationProof.HallCoreCompression
public import AmplificationProof.HallCoreSites
public import AmplificationProof.HallCoreSpin
public import AmplificationProof.HallSiteCompression

/-! # Strict descent when the two omitted sites are farther apart than the cutoff -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

local notation "Mat" X:arg => Matrix X X ℂ

private theorem offset_pivot {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (s t : ℂ) (hs : s≠0) (ht : t≠0) :
    let C := hallSpin 0 (hallSiteOffsets s t : Mat (L ⊕ M))
    C.IsHermitian ∧ C.det≠0 ∧ nonpositiveCount C⁻¹=Fintype.card (L ⊕ M) ∧
      nonpositiveCount (-C⁻¹)=Fintype.card (L ⊕ M) := by
  let f : L ⊕ M → ℂ := Sum.elim (fun _ ↦ s) (fun _ ↦ t)
  have he : hallSiteOffsets s t = diagonal f := by
    ext (i|i) (j|j) <;> simp [hallSiteOffsets, f, diagonal_apply, Matrix.one_apply]
  rw [he]
  exact hallSpin_offset_pivot f (fun i ↦ by cases i <;> assumption)

variable {Ω A B C D : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Extract a uniform three-site unitary. Its retained cross Gram realizes a
strict fit whenever the input and output frames have that cross Gram. -/
theorem far_core_strict_fit (h : ℕ) [NeZero h] (r : ℝ) (z s t u v : ℂ)
    (P : Matrix Ω (A ⊕ B) ℂ) (Q : Matrix Ω (C ⊕ D) ℂ) (hP : Pᴴ*P=1) (hQ : Qᴴ*Q=1)
    (hsize : Fintype.card Ω+h=Fintype.card (A ⊕ B)+Fintype.card (C ⊕ D))
    (ha : h≤Fintype.card A) (hb : h≤Fintype.card B) (hc : h≤Fintype.card C) (hd : h≤Fintype.card D)
    (hr : 0<r) (hz : r<‖z‖) (hs : s≠0) (ht : t≠0) (hu : u≠0) (hv : v≠0)
    (hfit : ‖z • (1 : Mat Ω)-P*(hallSiteOffsets s t : Mat (A ⊕ B))*Pᴴ+Q*(hallSiteOffsets u v : Mat (C ⊕ D))*Qᴴ‖<r) :
    ∃ W : unitaryGroup (Fin h ⊕ (Fin h ⊕ Fin h)) ℂ,
      ∀ P' Q' : Matrix (Fin h ⊕ (Fin h ⊕ Fin h)) (Fin h ⊕ Fin h) ℂ,
        P'ᴴ*P'=1 → Q'ᴴ*Q'=1 → Q'ᴴ*P'=W.val.toBlocks₂₂ →
          ‖z • (1 : Mat (Fin h ⊕ (Fin h ⊕ Fin h)))-P'*(hallSiteOffsets s t : Mat (Fin h ⊕ Fin h))*P'ᴴ+
            Q'*(hallSiteOffsets u v : Mat (Fin h ⊕ Fin h))*Q'ᴴ‖<r := by
  obtain ⟨E₀,E₁,T₀,T₁,W,hE₀,hE₁,hT₀,hT₁,hW⟩ :=
    hall_core_extract_unitary h P Q hP hQ hsize.le ha hb hc hd
  refine ⟨W,?_⟩
  intro P' Q' hP' hQ' hW'
  let E := fromBlocks E₀ 0 0 E₁
  let T := fromBlocks T₀ 0 0 T₁
  have hE : Eᴴ*E=1 := by simp [E,fromBlocks_conjTranspose,fromBlocks_multiply,hE₀,hE₁,fromBlocks_one]
  have hT : Tᴴ*T=1 := by simp [T,fromBlocks_conjTranspose,fromBlocks_multiply,hT₀,hT₁,fromBlocks_one]
  have hcross : Q'ᴴ*P'=Tᴴ*(Qᴴ*P)*E := by
    rw [hW',hW]
    simp only [T,E,conjTranspose_mul,Matrix.mul_assoc]
  let S := hallSpinSite r z
  let L := hallSpin 0 (hallSiteOffsets s t : Mat (A ⊕ B))
  let J := hallSpin 0 (hallSiteOffsets u v : Mat (C ⊕ D))
  let L' := hallSpin 0 (hallSiteOffsets s t : Mat (Fin h ⊕ Fin h))
  let J' := hallSpin 0 (hallSiteOffsets u v : Mat (Fin h ⊕ Fin h))
  let I₂ : Mat (Fin 2) := 1
  let V := fromBlocks (I₂ ⊗ₖ E) 0 0 (I₂ ⊗ₖ T)
  have hV : Vᴴ*V=1 := by
    have he := hallSpin_site_gram E₀ E₁ hE₀ hE₁
    have ht' := hallSpin_site_gram T₀ T₁ hT₀ hT₁
    simp only [V,I₂,E,T,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,
      Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,he,ht',fromBlocks_one]
  obtain ⟨hR,hdR,hnR⟩ := hallSpin_far_pivot (I:=Ω) r z hr hz
  obtain ⟨hR',hdR',hnR'⟩ := hallSpin_far_pivot (I:=Fin h ⊕ (Fin h ⊕ Fin h)) r z hr hz
  obtain ⟨hL,hdL,hnL,_⟩ := offset_pivot (L:=A) (M:=B) s t hs ht
  obtain ⟨hJ,hdJ,_,hnJ⟩ := offset_pivot (L:=C) (M:=D) u v hu hv
  obtain ⟨hL',hdL',hnL',_⟩ := offset_pivot (L:=Fin h) (M:=Fin h) s t hs ht
  obtain ⟨hJ',hdJ',_,hnJ'⟩ := offset_pivot (L:=Fin h) (M:=Fin h) u v hu hv
  have hcore := hallBorderCore_spin_compress S L J L' J' P Q P' Q' E T hP hQ hP' hQ' hE hT hcross
    (hallSpin_offset_inverse_compress s t E₀ E₁ hE₀ hE₁ hdL hdL')
    (hallSpin_offset_inverse_compress u v T₀ T₁ hT₀ hT₁ hdJ hdJ')
  have hbig : (hallBorderFit (S ⊗ₖ (1 : Mat Ω)) L J (I₂ ⊗ₖ P) (I₂ ⊗ₖ Q)).PosDef := by
    simpa only [hallBorderFit,hallSpinLift_eq_kronecker] using
      (hallSpin_retained_posDef_iff r z P Q _ _ hr).mpr hfit
  have ho : nonpositiveCount (S ⊗ₖ (1 : Mat Ω))+h=nonpositiveCount L⁻¹+nonpositiveCount (-J⁻¹) := by
    exact (congrArg₂ (·+·) hnR rfl).trans (hsize.trans (congrArg₂ (·+·) hnL hnJ).symm)
  have hs' : nonpositiveCount (S ⊗ₖ (1 : Mat (Fin h ⊕ (Fin h ⊕ Fin h))))+h =
      nonpositiveCount L'⁻¹+nonpositiveCount (-J'⁻¹) := by
    rw [hnR',hnL',hnJ']
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have hsmall := compressed_hallBorderFit_posDef (S ⊗ₖ (1 : Mat Ω)) L J (I₂ ⊗ₖ P) (I₂ ⊗ₖ Q)
    _ L' J' (I₂ ⊗ₖ P') (I₂ ⊗ₖ Q') V h hR hL hJ hR' hL' hJ'
    hdR hdL hdJ hdR' hdL' hdJ' ho hs' hV hcore.symm hbig
  apply (hallSpin_retained_posDef_iff r z P' Q' _ _ hr).mp
  simpa only [hallBorderFit,hallSpinLift_eq_kronecker] using hsmall

end UnitaryOrbitAmplification
