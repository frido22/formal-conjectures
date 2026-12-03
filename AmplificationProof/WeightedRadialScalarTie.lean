/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedTieSymmetry
public import AmplificationProof.RadialScalarCrossing

/-! # Using a radial scalar fit to force a third tight edge -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem three_at_normal_row {a b : Fin 3 → ℂ} {d : ℝ}
    (h₁ : ‖a 0-b 1‖=d) (h₂ : ‖a 0-b 2‖=d)
    (h : ∃ j ≠ 0, ‖a 1-b j‖=d) : ThreeRetainedTies a b d := by
  obtain ⟨j,hj,he⟩ := h
  rcases (by decide : ∀ j : Fin 3, j ≠ 0 → j=1 ∨ j=2) j hj with rfl|rfl
  · exact ⟨0,1,1,2,by decide,by decide,by decide,by decide,by decide,by decide,h₁,h₂,he⟩
  · exact ⟨0,1,2,1,by decide,by decide,by decide,by decide,by decide,by decide,h₂,h₁,he⟩

/-- An eventual strict fit on the two radial rays forces the other retained row
to touch one of them while the weighted fit still beats the uniform optimum. -/
theorem weighted_three_ties_of_radial_fit (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hdef : Fintype.card {p // f p=2}+Fintype.card {p // g p=0} < Fintype.card I)
    {d : ℝ} (H : WeightedScalarHallGap k a b f g d) (ha : a 0=0) (h₁ : ‖b 1‖=d) (h₂ : ‖b 2‖=d)
    (htrial : ∃ T : ℝ, 0 ≤ T ∧ orbitDist (diagonal a) (diagonal (radialTiedOutputs b d T)) < d+T) :
    ∃ (x y : Fin 3 → ℂ) (s : ℝ), WeightedScalarHallGap k x y f g s ∧ ThreeRetainedTies x y s := by
  have hd : 0<d := (norm_nonneg _).trans_lt (H.left 0 (by decide))
  let B := radialTiedOutputs b d
  have hz : B 0=b := radialTiedOutputs_zero b hd
  have hn (j : Fin 3) (hj : j ≠ 0) : ‖b j‖=d := by
    rcases (by decide : ∀ j : Fin 3, j ≠ 0 → j=1 ∨ j=2) j hj with rfl|rfl <;> assumption
  have tight (u : ℝ) (hu : 0≤u) (j : Fin 3) (hj : j≠0) : ‖a 0-B u j‖=d+u := by
    simpa only [ha,zero_sub,norm_neg,B] using radialTiedOutputs_norm b hd hu hj (hn j hj)
  obtain ⟨δ,hδ,hw,hl,hr⟩ := H.exists_margin
  have move (u : ℝ) (hu : 0≤u) (j : Fin 3) : ‖B u j-b j‖≤u :=
    radialTiedOutputs_displacement b hd hu hn j
  have many (u : ℝ) (hu : 0≤u) :
      orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (B u ∘ g))) ≤ d+u-δ := by
    have hb : ‖amplify k (diagonal (B u ∘ g))-amplify k (diagonal (b ∘ g))‖≤u := by
      rw [amplify_diagonal,amplify_diagonal,Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hu).mpr fun v ↦ move u hu (g v.1)
    have hp := orbitDist_perturb_le (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (B u ∘ g)))
      (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g)))
    rw [sub_self,norm_zero,add_zero] at hp
    linarith
  have left (u : ℝ) (hu : 0≤u) (i : Fin 3) (hi : i≠2) : ‖a i-B u 0‖ ≤ d+u-δ := by
    rw [show B u 0 = b 0 from radialTiedOutputs_at_omitted b d u]
    linarith [hl i hi]
  have right (u : ℝ) (hu : 0≤u) (j : Fin 3) (hj : j≠0) : ‖a 2-B u j‖ ≤ d+u-δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (a 2) (b j) (B u j)
    rw [norm_sub_rev (b j) (B u j)] at h
    linarith [hr j hj,move u hu j]
  have pinned {t : ℝ} (ht : 0≤t)
      (hone : ∀ u ∈ Icc 0 t, ∀ j ≠ 0, d+u ≤ ‖a 1-B u j‖) :
      WeightedScalarHallGap k a (B t) f g (d+t) := by
    have far (u : ℝ) (hu : u ∈ Icc 0 t) (i : Fin 3) (hi : i≠2) (j : Fin 3) (hj : j≠0) :
        d+u ≤ ‖a i-B u j‖ := by
      rcases (by decide : ∀ i : Fin 3, i≠2 → i=0 ∨ i=1) i hi with rfl|rfl
      · exact (tight u hu.1 j hj).ge
      · exact hone u hu j hj
    have hbase : orbitDist (diagonal a) (diagonal (B 0)) = d+0 := by simpa [hz] using H.scalar
    have he := weighted_scalar_radius_pinned k f g hdef (fun _ ↦ a) B continuous_const
      (radialTiedOutputs_continuous b d) (fun u ↦ d+u) (by fun_prop)
      (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht⟩) hδ hbase
      (fun u hu ↦ many u hu.1) (fun u hu ↦ left u hu.1) (fun u hu ↦ right u hu.1) far
      (fun u hu ↦ ⟨0,by decide,1,by decide,tight u hu.1 1 (by decide)⟩) t ⟨ht,le_rfl⟩
    have hgap : d+t-δ < d+t := sub_lt_self _ hδ
    exact ⟨he,(many t ht).trans_lt hgap,far t ⟨ht,le_rfl⟩,
      fun i hi ↦ (left t ht i hi).trans_lt hgap,fun j hj ↦ (right t ht j hj).trans_lt hgap⟩
  by_cases old : ∃ j≠0, ‖a 1-b j‖=d
  · exact ⟨a,b,d,H,three_at_normal_row (by simpa [ha] using h₁) (by simpa [ha] using h₂) old⟩
  have init (j : Fin 3) (hj : j≠0) : d < ‖a 1-b j‖ :=
    (H.far 1 (by decide) j hj).lt_of_ne fun he ↦ old ⟨j,hj,he.symm⟩
  obtain ⟨T,hT,hfit⟩ := htrial
  have below : ∃ u ∈ Icc 0 T, ∃ j≠0, ‖a 1-B u j‖ < d+u := by
    by_contra! h
    have he := (pinned hT h).scalar
    exact hfit.ne he
  obtain ⟨u,hu,below⟩ := below
  obtain ⟨t,ht,_,hfar,j,hj,hh⟩ := exists_first_radial_crossing b (a 1) hd hu.1 hn init below
  exact ⟨a,B t,d+t,pinned ht.le hfar,three_at_normal_row (tight t ht.le 1 (by decide))
    (tight t ht.le 2 (by decide)) ⟨j,hj,hh⟩⟩

end UnitaryOrbitAmplification
