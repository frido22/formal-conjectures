/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieForm
public import AmplificationProof.SharedTieCompression
public import AmplificationProof.StrictGram
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import AmplificationProof.SharedTieReconstruction
public import AmplificationProof.SharedTiePlane
public import AmplificationProof.WeightedSharedTie

/-! # Balanced Hall rectangles for three spectral types through dimension six -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem fin_three_omitted : ∀ (s : Finset (Fin 3)) (o : Fin 3), 1<s.card → o∉s →
    ∀ i, i≠o → i∈s := by decide

omit [DecidableEq I] [Nonempty I] in
/-- Relabeling a three-type list preserves the corresponding fiber multiplicity. -/
theorem relabeled_fiber_card (f : I → Fin 3) (P : Equiv.Perm (Fin 3)) (i : Fin 3) :
    Fintype.card {p // (P.symm ∘ f) p=i} = Fintype.card {p // f p=P i} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ P.symm_apply_eq)

omit [Nonempty I] in
private theorem avoided_fiber_size (f : I → Fin 3) (s : Finset I) (u : Fin 3) (hu : u∉s.image f) :
    s.card + Fintype.card {p // f p=u} ≤ Fintype.card I := by
  classical
  let t := Finset.univ.filter fun p ↦ f p=u
  have h : s ⊆ tᶜ := by
    intro p hp
    apply Finset.mem_compl.mpr
    exact fun ht ↦ hu ((Finset.mem_filter.mp ht).2 ▸ Finset.mem_image_of_mem f hp)
  have he := t.card_add_card_compl
  have hh := Finset.card_le_card h
  rw [Fintype.card_subtype]
  change s.card+t.card ≤ _
  omega

/-- A deficient rectangle at a three-type cutoff omits one type on each side. Their combined multiplicity is strictly smaller than the physical dimension. -/
theorem omitted_three_types (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (d : ℝ) (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (hunfit : d ≤ orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    ∃ u v : Fin 3, Fintype.card {p // f p=u} + Fintype.card {p // g p=v} < Fintype.card I ∧
      ∀ i, i≠u → ∀ j, j≠v → d≤‖a i-b j‖ := by
  classical
  obtain ⟨s,t,hsize,hfar,hs,ht,_,_⟩ := hall_rectangle_of_strict_fit k (a ∘ f) (b ∘ g) hfit hunfit
  have hsc : 1<(s.image f).card := by
    have he : (s.image f).image a = s.image (a ∘ f) := Finset.image_image ..
    exact hs.trans_le (he ▸ Finset.card_image_le)
  have htc : 1<(t.image g).card := by
    have he : (t.image g).image b = t.image (b ∘ g) := Finset.image_image ..
    exact ht.trans_le (he ▸ Finset.card_image_le)
  have far {i j : Fin 3} (hi : i∈s.image f) (hj : j∈t.image g) : d≤‖a i-b j‖ := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    exact hfar p hp q hq
  have hspos : 0<s.card := by have := t.card_le_univ; omega
  have htpos : 0<t.card := by have := s.card_le_univ; omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hspos
  obtain ⟨q,hq⟩ := Finset.card_pos.mp htpos
  obtain ⟨y,hy⟩ := exists_near_of_amplified_fit k (a ∘ f) (b ∘ g) hfit p
  obtain ⟨x,hx⟩ := exists_near_of_amplified_fit k (b ∘ g) (a ∘ f) ((orbitDist_comm _ _).trans_lt hfit) q
  rw [norm_sub_rev] at hx
  have hu : f x∉s.image f := fun hh ↦ (far hh (Finset.mem_image_of_mem g hq)).not_gt hx
  have hv : g y∉t.image g := fun hh ↦ (far (Finset.mem_image_of_mem f hp) hh).not_gt hy
  refine ⟨f x,g y,?_,fun i hi j hj ↦ far (fin_three_omitted _ _ hsc hu _ hi) (fin_three_omitted _ _ htc hv _ hj)⟩
  have hs' := avoided_fiber_size f s _ hu
  have ht' := avoided_fiber_size g t _ hv
  omega

/-- Any strict three-type gain has a deficient two-by-two rectangle after
permuting the type labels. The other four arms are short and satisfy the
fiber capacity inequalities on both sides. -/
theorem three_type_deficient_presentation_of_gap (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (r d : ℝ) (hr : r<d)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r)
    (hunfit : d ≤ orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    ∃ P Q : Equiv.Perm (Fin 3),
      let A := a ∘ P
      let B := b ∘ Q
      let F := P.symm ∘ f
      let G := Q.symm ∘ g
      A ∘ F=a ∘ f ∧ B ∘ G=b ∘ g ∧ Function.Surjective F ∧ Function.Surjective G ∧
      Fintype.card {p // F p=2}+Fintype.card {p // G p=0}<Fintype.card I ∧
      (∀ i, i≠2 → ∀ j, j≠0 → r<‖A i-B j‖) ∧
      (∀ i, i≠2 → Fintype.card {p // F p=i}≤Fintype.card {p // G p=0} ∧ ‖A i-B 0‖<r) ∧
      ∀ j, j≠0 → Fintype.card {p // G p=j}≤Fintype.card {p // F p=2} ∧ ‖A 2-B j‖<r := by
  classical
  obtain ⟨u,v,hs,far⟩ := omitted_three_types k a b f g d (hfit.trans hr) hunfit
  let P := Equiv.swap (2 : Fin 3) u
  let Q := Equiv.swap (0 : Fin 3) v
  let F := P.symm ∘ f
  let G := Q.symm ∘ g
  let A := a ∘ P
  let B := b ∘ Q
  have hP : P 2=u := Equiv.swap_apply_left _ _
  have hQ : Q 0=v := Equiv.swap_apply_left _ _
  have hF : A ∘ F=a ∘ f := by funext p; simp [A,F]
  have hG : B ∘ G=b ∘ g := by funext p; simp [B,G]
  have hfar (i : Fin 3) (hi : i≠2) (j : Fin 3) (hj : j≠0) : r<‖A i-B j‖ :=
    hr.trans_le (far _ (hP ▸ P.injective.ne hi) _ (hQ ▸ Q.injective.ne hj))
  have hsurF : Function.Surjective F := P.symm.surjective.comp hf
  have hsurG : Function.Surjective G := Q.symm.surjective.comp hg
  obtain ⟨left,right⟩ := weighted_hall_arms k A B F G hsurF hsurG (fun i hi j hj ↦ (hfar i hi j hj).le)
    (show orbitDist (amplify k (diagonal (A ∘ F))) (amplify k (diagonal (B ∘ G))) < r by rwa [hF,hG])
  have hsum : Fintype.card {p // F p=2}+Fintype.card {p // G p=0}<Fintype.card I := by
    simpa only [F,G,relabeled_fiber_card,hP,hQ] using hs
  exact ⟨P,Q,hF,hG,hsurF,hsurG,hsum,hfar,left,right⟩

omit [Nonempty I] [DecidableEq I] in
/-- A list with exactly three distinct entries factors through three surjective labels with injective values. -/
theorem three_labeling (x : I → ℂ) (hx : (Finset.univ.image x).card=3) :
    ∃ (a : Fin 3 → ℂ) (f : I → Fin 3), a ∘ f=x ∧ Function.Surjective f ∧ Function.Injective a := by
  classical
  let S := Finset.univ.image x
  let e : S ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hx)
  let f (i : I) := e ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let a (i : Fin 3) := (e.symm i).val
  refine ⟨a,f,?_,?_,Subtype.val_injective.comp e.symm.injective⟩
  · funext i; simp [a,f]
  · intro j
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (e.symm j).property
    refine ⟨p,?_⟩
    apply e.symm.injective
    apply Subtype.ext
    simpa [f] using hp

/-- A strict amplification gain would require at least three distinct values on its left side. -/
theorem three_values_needed_for_gap (k : ℕ) [NeZero k] (x y : I → ℂ)
    (hgap : orbitDist (amplify k (diagonal x)) (amplify k (diagonal y)) < orbitDist (diagonal x) (diagonal y)) :
    3 ≤ (Finset.univ.image x).card := by
  classical
  obtain ⟨s,t,hsize,hfar,hs,_,_,_⟩ := hall_rectangle_of_strict_fit k x y hgap le_rfl
  have htpos : 0<t.card := by have := s.card_le_univ; omega
  obtain ⟨j,hj⟩ := Finset.card_pos.mp htpos
  obtain ⟨p,hp⟩ := exists_near_of_amplified_fit k y x ((orbitDist_comm _ _).trans_lt hgap) j
  rw [norm_sub_rev] at hp
  have hp' : x p ∉ s.image x := by
    rintro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact hp.not_ge (he ▸ hfar i hi j hj)
  have hsub : insert (x p) (s.image x) ⊆ Finset.univ.image x := by
    apply Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact Finset.image_subset_image (Finset.subset_univ _)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hp'] at hh
  omega

omit [Nonempty I] in
/-- Diagonalize a normal complex matrix indexed by any finite type. -/
theorem finite_normal_diagonalization (M : Matrix I I ℂ) (hM : IsStarNormal M) :
    ∃ (x : I → ℂ) (V : unitaryGroup I ℂ), M = Unitary.conjStarAlgAut ℂ _ V (diagonal x) := by
  classical
  let e := Fintype.equivFin I
  let φ := reindexStarAlgEquiv e
  have hm : IsStarNormal (φ M) := by
    constructor
    change star (φ M) * φ M = φ M * star (φ M)
    simpa only [map_mul, map_star] using congrArg φ hM.star_comm_self.eq
  obtain ⟨x,U,h⟩ := Matrix.exists_unitary_diagonal_of_normal (φ M) hm
  let V : unitaryGroup I ℂ := ⟨φ.symm U.val,Unitary.map_mem φ.symm U.property⟩
  have hdiag : φ.symm (diagonal x)=diagonal (x ∘ e) := submatrix_diagonal x e e.injective
  refine ⟨x ∘ e,V,?_⟩
  calc
    _ = φ.symm (φ M) := (φ.symm_apply_apply M).symm
    _ = φ.symm (U.val*diagonal x*star U.val) := congrArg φ.symm h
    _ = _ := by rw [map_mul,map_mul,map_star,hdiag]; rfl

end UnitaryOrbitAmplification
