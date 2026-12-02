/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedCoreSites

/-! # Pinning the uniform triple distance during a weighted deformation -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A strict weighted fit below the uniform triple optimum at a deficient square.
The four arms are strict and the retained square is at or above the scalar optimum. -/
structure WeightedScalarHallGap (k : ℕ) (a b : Fin 3 → ℂ) (f g : I → Fin 3) (d : ℝ) : Prop where
  scalar : orbitDist (diagonal a) (diagonal b) = d
  weighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d
  far : ∀ i ≠ 2, ∀ j ≠ 0, d ≤ ‖a i-b j‖
  left : ∀ i ≠ 2, ‖a i-b 0‖ < d
  right : ∀ j ≠ 0, ‖a 2-b j‖ < d

/-- Two retained edges at the scalar radius meet at a common row or column. -/
def SharedRetainedTie (a b : Fin 3 → ℂ) (d : ℝ) : Prop :=
  (∃ i : Fin 3, i ≠ 2 ∧ ‖a i-b 1‖ = d ∧ ‖a i-b 2‖ = d) ∨
  (∃ j : Fin 3, j ≠ 0 ∧ ‖a 0-b j‖ = d ∧ ‖a 1-b j‖ = d)

/-- A common positive margin separates the four arms and the weighted distance
from the uniform optimum. -/
theorem WeightedScalarHallGap.exists_margin {k : ℕ} {a b : Fin 3 → ℂ} {f g : I → Fin 3} {d : ℝ}
    (H : WeightedScalarHallGap k a b f g d) :
    ∃ δ : ℝ, 0 < δ ∧
      orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) ≤ d-δ ∧
      (∀ i ≠ 2, ‖a i-b 0‖ ≤ d-δ) ∧ (∀ j ≠ 0, ‖a 2-b j‖ ≤ d-δ) := by
  let G := orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g)))
  let l := max ‖a 0-b 0‖ ‖a 1-b 0‖
  let r := max ‖a 2-b 1‖ ‖a 2-b 2‖
  let m := max G (max l r)
  have hm : m < d := max_lt H.weighted <| max_lt
    (max_lt (H.left 0 (by decide)) (H.left 1 (by decide)))
    (max_lt (H.right 1 (by decide)) (H.right 2 (by decide)))
  refine ⟨d-m, sub_pos.mpr hm, ?_⟩
  rw [sub_sub_cancel]
  refine ⟨le_max_left .., ?_, ?_⟩
  · intro i hi
    have h : ‖a i-b 0‖ ≤ l := by
      rcases (by decide : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1) i hi with rfl|rfl
      · exact le_max_left ..
      · exact le_max_right ..
    exact h.trans ((le_max_left l r).trans (le_max_right G _))
  · intro j hj
    have h : ‖a 2-b j‖ ≤ r := by
      rcases (by decide : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2) j hj with rfl|rfl
      · exact le_max_left ..
      · exact le_max_right ..
    exact h.trans ((le_max_right l r).trans (le_max_right G _))

private theorem perm_hits_core : ∀ σ : Equiv.Perm (Fin 3), ∃ i : Fin 3, i ≠ 2 ∧ σ i ≠ 0 := by decide

private theorem core_bound (a b : Fin 3 → ℂ) {r : ℝ}
    (hl : ∀ i ≠ 2, ‖a i-b 0‖ ≤ r) (hr : ∀ j ≠ 0, ‖a 2-b j‖ ≤ r)
    (ht : ∃ i ≠ 2, ∃ j ≠ 0, ‖a i-b j‖ = r) : orbitDist (diagonal a) (diagonal b) ≤ r := by
  obtain ⟨i,hi,j,hj,he⟩ := ht
  obtain ⟨σ,hσ,hother⟩ := extend_core_edge i j hi hj
  apply (orbitDist_diagonal_match a b σ).trans
  apply (pi_norm_le_iff_of_nonneg (he ▸ norm_nonneg _)).mpr
  intro l
  by_cases h : l=i
  · simpa only [h,hσ] using he.le
  rcases hother l h with ⟨rfl,hj'⟩|⟨hl',hj'⟩
  · exact hr _ hj'
  · simpa only [hj'] using hl l hl'

/-- A weighted amplification gap with a selected deficient square supplies a
strict weighted fit below the scalar triple optimum at the same sites. -/
theorem weighted_scalarHallGap_of_deficient_gap (k : ℕ) [NeZero k] [Nonempty I]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {r : ℝ} (hfar : ∀ i ≠ 2, ∀ j ≠ 0, r ≤ ‖a i-b j‖)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0} < Fintype.card I)
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r)
    (hbase : r ≤ orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    WeightedScalarHallGap k a b f g (orbitDist (diagonal a) (diagonal b)) := by
  let d := orbitDist (diagonal a) (diagonal b)
  have hrd : r ≤ d := le_of_not_gt fun h ↦ hbase.not_gt <|
    weighted_hall_reassembly_of_triple_fit k a b f g hf hg hfar hdef hweighted h
  obtain ⟨hL,hR⟩ := weighted_hall_arms k a b f g hf hg hfar hweighted
  have hl (i) (hi : i ≠ 2) : ‖a i-b 0‖ < d := ((hL i hi).2).trans_le hrd
  have hr (j) (hj : j ≠ 0) : ‖a 2-b j‖ < d := ((hR j hj).2).trans_le hrd
  refine ⟨rfl,hweighted.trans_le hrd,?_,hl,hr⟩
  intro i hi j hj
  by_contra! he
  obtain ⟨σ,hσ,H⟩ := extend_core_edge i j hi hj
  have hlt : ∀ p, ‖a p-b (σ p)‖ < d := by
    intro p
    by_cases h : p=i
    · simpa [h,hσ] using he
    rcases H p h with ⟨rfl,hq⟩|⟨hp,hq⟩
    · exact hr _ hq
    · simpa only [hq] using hl p hp
  have hd : 0 < d := (norm_nonneg _).trans_lt (hl 0 (by decide))
  exact ((orbitDist_diagonal_match a b σ).trans_lt ((pi_norm_lt_iff hd).mpr hlt)).false

/-- At least one retained edge attains the uniform scalar optimum. -/
theorem WeightedScalarHallGap.exists_tight {k : ℕ} [NeZero k] [Nonempty I]
    {a b : Fin 3 → ℂ} {f g : I → Fin 3} {d : ℝ} (H : WeightedScalarHallGap k a b f g d)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0} < Fintype.card I) :
    ∃ i ≠ 2, ∃ j ≠ 0, ‖a i-b j‖=d := by
  obtain ⟨ha,hb⟩ := weighted_far_core_injective k a b f g hdef H.far H.left H.right H.weighted
  by_contra! hnone
  have hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ d := by
    rintro ⟨σ,hσ⟩
    obtain ⟨i,hi,hj⟩ := perm_hits_core σ
    exact hnone i hi _ hj (le_antisymm (hσ i) (H.far i hi _ hj))
  have h := weighted_nonmatching_lower_bound k a b f g ha hb hdef
  rw [H.scalar] at h
  exact H.weighted.not_ge (h H.left H.right hn)

/-- If the weighted distance and the four arms stay uniformly below a moving
retained edge, continuity pins the uniform triple distance wherever it starts
at that edge. -/
theorem weighted_scalar_radius_pinned (k : ℕ) [NeZero k] [Nonempty I] (f g : I → Fin 3)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0} < Fintype.card I)
    (A B : ℝ → Fin 3 → ℂ) (hA : Continuous A) (hB : Continuous B)
    (cut : ℝ → ℝ) (hc : Continuous cut) {s t u₀ : ℝ} (hu₀ : u₀ ∈ Icc s t)
    {δ : ℝ} (hδ : 0 < δ)
    (hbase : orbitDist (diagonal (A u₀)) (diagonal (B u₀)) = cut u₀)
    (hweighted : ∀ u ∈ Icc s t, orbitDist (amplify k (diagonal (A u ∘ f)))
      (amplify k (diagonal (B u ∘ g))) ≤ cut u-δ)
    (hleft : ∀ u ∈ Icc s t, ∀ i ≠ 2, ‖A u i-B u 0‖ ≤ cut u-δ)
    (hright : ∀ u ∈ Icc s t, ∀ j ≠ 0, ‖A u 2-B u j‖ ≤ cut u-δ)
    (hfar : ∀ u ∈ Icc s t, ∀ i ≠ 2, ∀ j ≠ 0, cut u ≤ ‖A u i-B u j‖)
    (htight : ∀ u ∈ Icc s t, ∃ i ≠ 2, ∃ j ≠ 0, ‖A u i-B u j‖ = cut u) :
    ∀ u ∈ Icc s t, orbitDist (diagonal (A u)) (diagonal (B u)) = cut u := by
  let F (u : ℝ) := orbitDist (diagonal (A u)) (diagonal (B u))
  let v (u : ℝ) := F u-cut u
  have hvc : Continuous v :=
    (continuous_orbit_paths _ _ hA.matrix_diagonal hB.matrix_diagonal).sub hc
  have hzero : v u₀=0 := sub_eq_zero.mpr hbase
  have hbound (u) (hu : u ∈ Icc s t) : F u ≤ cut u := core_bound _ _
    (fun i hi ↦ (hleft u hu i hi).trans (sub_le_self _ hδ.le))
    (fun j hj ↦ (hright u hu j hj).trans (sub_le_self _ hδ.le)) (htight u hu)
  have no_middle (u) (hu : u ∈ Icc s t) (hlt : F u < cut u) : F u ≤ cut u-δ := by
    by_contra! h
    have hgap : cut u-δ < cut u := sub_lt_self _ hδ
    obtain ⟨ha,hb⟩ := weighted_far_core_injective k (A u) (B u) f g hdef (hfar u hu)
      (fun i hi ↦ (hleft u hu i hi).trans_lt hgap)
      (fun j hj ↦ (hright u hu j hj).trans_lt hgap) ((hweighted u hu).trans_lt hgap)
    have hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖A u i-B u (σ i)‖ ≤ F u := by
      rintro ⟨σ,hσ⟩
      obtain ⟨i,hi,hj⟩ := perm_hits_core σ
      exact hlt.not_ge ((hfar u hu i hi _ hj).trans (hσ i))
    have hw := weighted_nonmatching_lower_bound k (A u) (B u) f g ha hb hdef
      (fun i hi ↦ (hleft u hu i hi).trans_lt h) (fun j hj ↦ (hright u hu j hj).trans_lt h) hn
    exact h.not_ge (hw.trans (hweighted u hu))
  intro u hu
  refine le_antisymm (hbound u hu) ?_
  by_contra! h
  have hl := no_middle u hu h
  have hmem : -(δ/2) ∈ Icc (v u) (v u₀) := by
    rw [hzero]
    change F u-cut u ≤ _ ∧ _
    constructor <;> linarith
  obtain ⟨w,hw,he⟩ := isPreconnected_Icc.intermediate_value hu hu₀ hvc.continuousOn hmem
  change F w-cut w = -(δ/2) at he
  have hh := no_middle w hw (by linarith)
  linarith

end UnitaryOrbitAmplification
