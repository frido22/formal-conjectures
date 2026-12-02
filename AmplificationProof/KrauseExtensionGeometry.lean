/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ClusterIsolation
public import AmplificationProof.NonmatchingGadget

/-! # Nonmatching extensions of the Krause spectra -/

@[expose] public section

namespace UnitaryOrbitAmplification.Krause

open Matrix
open scoped Matrix.Norms.L2Operator

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The original three-dimensional fit and the identity matches on the
appended pairs give a joined unitary fit of radius 36. -/
theorem extended_one_copy_le (x y : J → ℂ) (hxy : ∀ j, ‖x j-y j‖≤36) :
    orbitDist (diagonal (Sum.elim sites x)) (diagonal (Sum.elim (-sites) y)) ≤ (36 : ℝ) := by
  rcases isEmpty_or_nonempty J with h | h
  · let _ : IsEmpty J := h
    let e := Equiv.sumEmpty (Fin 3) J
    have he (a : Fin 3 → ℂ) (b : J → ℂ) : Sum.elim a b=a ∘ e := by
      funext i
      rcases i with i|i
      · rfl
      · exact isEmptyElim i
    rw [he sites x,he (-sites) y,diagonal_reindex]
    exact upper_bound
  · let _ : Nonempty J := h
    rw [← fromBlocks_diagonal,← fromBlocks_diagonal]
    apply (orbitDist_cluster_blocks_le _ _ _ _).trans
    apply max_le upper_bound
    apply (orbitDist_diagonal_match x y (Equiv.refl _)).trans
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤36)).mpr hxy

private theorem old_square_far (i j : Fin 3) (hi : i ∈ gadgetSquare) (hj : j ∈ gadgetSquare) :
    (36 : ℝ)<‖sites i-(-sites) j‖ := (by norm_num : (36:ℝ)<73/2).trans (square_cost i j hi hj)

omit [DecidableEq J] in
private theorem extended_hall_square_of_far (x y : J → ℂ)
    (hx : ∀ i j, j ∈ gadgetSquare → (36:ℝ)<‖x i-(-sites) j‖) :
    let p := gadgetSquare.disjSum (Finset.univ : Finset J)
    let q := gadgetSquare.disjSum (∅ : Finset J)
    p.card+q.card=Fintype.card (Fin 3 ⊕ J)+1 ∧
      ∀ i ∈ p, ∀ j ∈ q, (36 : ℝ)<‖Sum.elim sites x i-Sum.elim (-sites) y j‖ := by
  intro p q
  constructor
  · have hc : gadgetSquare.card=2 := by decide
    simp [p,q,hc,Fintype.card_sum]
    omega
  · rintro (i|i) hi (j|j) hj
    · exact old_square_far i j (Finset.inl_mem_disjSum.mp hi) (Finset.inl_mem_disjSum.mp hj)
    · exact (Finset.notMem_empty j (Finset.inr_mem_disjSum.mp hj)).elim
    · exact hx i j (Finset.inl_mem_disjSum.mp hj)
    · exact (Finset.notMem_empty j (Finset.inr_mem_disjSum.mp hj)).elim

omit [DecidableEq J] in
/-- The original two columns and all repeated retained input rows form a
forbidden rectangle with Hall deficiency exactly one. -/
theorem extended_hall_square (x y : J → ℂ) (hx : ∀ j, x j=sites 0 ∨ x j=sites 1) :
    let p := gadgetSquare.disjSum (Finset.univ : Finset J)
    let q := gadgetSquare.disjSum (∅ : Finset J)
    p.card+q.card=Fintype.card (Fin 3 ⊕ J)+1 ∧
      ∀ i ∈ p, ∀ j ∈ q, (36 : ℝ)<‖Sum.elim sites x i-Sum.elim (-sites) y j‖ := by
  apply extended_hall_square_of_far
  intro i j hj
  rcases hx i with h|h
  · exact h ▸ old_square_far 0 j (by decide) hj
  · exact h ▸ old_square_far 1 j (by decide) hj

omit [DecidableEq J] in
/-- New input sites outside both retained output disks preserve the obstruction
to every occurrence permutation. The appended output sites are arbitrary. -/
theorem extended_nonmatching_of_far (x y : J → ℂ)
    (hx : ∀ i j, j ∈ gadgetSquare → (36:ℝ)<‖x i-(-sites) j‖) (σ : Equiv.Perm (Fin 3 ⊕ J)) :
    ∃ i, (36 : ℝ)<‖Sum.elim sites x i-Sum.elim (-sites) y (σ i)‖ := by
  obtain ⟨hs,hfar⟩ := extended_hall_square_of_far x y hx
  exact exists_far_match_of_rectangle _ _ _ _ (by omega) hfar σ

omit [DecidableEq J] in
/-- Every occurrence permutation in the extension uses an edge longer than 36. -/
theorem extended_nonmatching (x y : J → ℂ) (hx : ∀ j, x j=sites 0 ∨ x j=sites 1)
    (σ : Equiv.Perm (Fin 3 ⊕ J)) :
    ∃ i, (36 : ℝ)<‖Sum.elim sites x i-Sum.elim (-sites) y (σ i)‖ := by
  obtain ⟨hs,hfar⟩ := extended_hall_square x y hx
  exact exists_far_match_of_rectangle _ _ _ _ (by omega) hfar σ

/-- The zero spectator is within radius 36 of the first Krause site. -/
theorem site_zero_cost_le : ‖sites 0-0‖ ≤ (36:ℝ) := by
  rw [sub_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤36)).mp
  rw [Complex.sq_norm]
  norm_num [sites,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

/-- Repeating the first Krause input and adjoining zero on the output gives
exactly three distinct input values and four distinct output values. -/
theorem extended_zero_site_counts :
    (Finset.univ.image (Sum.elim sites (fun _ : Unit ↦ sites 0))).card=3 ∧
    (Finset.univ.image (Sum.elim (-sites) (fun _ : Unit ↦ (0:ℂ)))).card=4 := by
  classical
  have hinj : Function.Injective sites := by
    simpa [gadgetSites] using gadgetSites_injective (t := 1) (by norm_num)
  have hn (i : Fin 3) : sites i ≠ 0 := by
    intro he
    have h := gadgetSites_ne_neg (t := 1) (by norm_num) i i
    simp [gadgetSites,he] at h
  let F : Fin 3 ⊕ Unit → Fin 3 := Sum.elim id (fun _ ↦ 0)
  have hF : Function.Surjective F := fun i ↦ ⟨Sum.inl i,rfl⟩
  have hA : Sum.elim sites (fun _ : Unit ↦ sites 0)=sites ∘ F := by
    funext i
    cases i <;> rfl
  have hB : Function.Injective (Sum.elim (-sites) (fun _ : Unit ↦ (0:ℂ))) := by
    rintro (i|⟨⟩) (j|⟨⟩) he
    · exact congrArg Sum.inl (hinj (neg_inj.mp he))
    · exact (hn i (neg_eq_zero.mp he)).elim
    · exact (hn j (neg_eq_zero.mp he.symm)).elim
    · rfl
  constructor
  · rw [hA,← Finset.image_image, Finset.image_univ_of_surjective hF,
      Finset.card_image_of_injective _ hinj]
    simp
  · rw [Finset.card_image_of_injective _ hB]
    simp

private theorem injective_append_singleton (a : Fin 3 → ℂ) (z : ℂ) (ha : Function.Injective a)
    (hne : ∀ i, z ≠ a i) : Function.Injective (Sum.elim a (fun _ : Unit ↦ z)) := by
  rintro (i|⟨⟩) (j|⟨⟩) he
  · exact congrArg Sum.inl (ha he)
  · exact (hne i he.symm).elim
  · exact (hne j he).elim
  · rfl

/-- Distant scalar spectators one unit apart produce two disjoint lists of
four distinct sites. Every permutation of the two lists has cost above 36. -/
theorem singleton_far_geometry :
    ∀ᶠ s : ℝ in Filter.atTop,
      let a := Sum.elim sites (fun _ : Unit ↦ (s:ℂ))
      let b := Sum.elim (-sites) (fun _ : Unit ↦ (s:ℂ)+1)
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
        ∀ σ : Equiv.Perm (Fin 3 ⊕ Unit), ∃ i, (36:ℝ)<‖a i-b (σ i)‖ := by
  have far (z e : ℂ) : ∀ᶠ s : ℝ in Filter.atTop, (36:ℝ)<‖(s:ℂ)+e-z‖ := by
    filter_upwards [Filter.eventually_gt_atTop (36+‖z-e‖)] with s hs
    have he : ((s:ℂ)+e-z)+(z-e)=(s:ℂ) := by ring
    have h := norm_add_le ((s:ℂ)+e-z) (z-e)
    have hs₀ : 0 ≤ s := by linarith [norm_nonneg (z-e)]
    rw [he, Complex.norm_real, Real.norm_of_nonneg hs₀] at h
    linarith
  have both (z : ℂ) : ∀ᶠ s : ℝ in Filter.atTop,
      (s:ℂ)≠z ∧ (s:ℂ)+1≠z ∧ (36:ℝ)<‖(s:ℂ)-z‖ := by
    filter_upwards [far z 0,far z 1] with s hs hs'
    rw [add_zero] at hs
    refine ⟨?_,?_,hs⟩
    · intro h
      rw [h,sub_self,norm_zero] at hs
      norm_num at hs
    · intro h
      rw [h,sub_self,norm_zero] at hs'
      norm_num at hs'
  have hinj : Function.Injective sites := by
    simpa [gadgetSites] using gadgetSites_injective (t := 1) (by norm_num)
  have hneg : Function.Injective (-sites) := fun i j h ↦ hinj (neg_inj.mp h)
  have hdis (i j : Fin 3) : sites i ≠ (-sites) j := by
    simpa [gadgetSites] using gadgetSites_ne_neg (t := 1) (by norm_num) i j
  filter_upwards [Filter.eventually_all.mpr fun i : Fin 3 ↦ (both (sites i)).and (both ((-sites) i))]
    with s hs
  refine ⟨injective_append_singleton _ _ hinj (fun i ↦ (hs i).1.1),
    injective_append_singleton _ _ hneg (fun i ↦ (hs i).2.2.1),?_,
    extended_nonmatching_of_far _ _ (fun _ j _ ↦ (hs j).2.2.2)⟩
  rintro (i|⟨⟩) (j|⟨⟩) he
  · exact hdis i j he
  · exact (hs i).1.2.1 he.symm
  · exact (hs j).2.1 he
  · have hh := congrArg Complex.re he
    change s = s+1 at hh
    linarith

end UnitaryOrbitAmplification.Krause
