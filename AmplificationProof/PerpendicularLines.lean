/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Overlap
public import AmplificationProof.SpectralCompression
public import Mathlib.Combinatorics.Hall.Basic

/-! # Matching on rectangles with additive squared distances -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem weighted_overlap_bound (W : unitaryGroup (I × K) ℂ)
    (x : EuclideanSpace ℂ (I × K)) (c : ℝ) (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    c * ‖x‖ ^ 2 ≤ ∑ i, ∑ j, (c + p i + q j) * spectralOverlap W x i j := by
  have hr : (∑ i, ∑ j, p i * spectralOverlap W x i j) ≥ 0 :=
    Finset.sum_nonneg fun i _ ↦ by rw [← Finset.mul_sum, spectralOverlap_row]; positivity [hp i]
  have hc : (∑ i, ∑ j, q j * spectralOverlap W x i j) ≥ 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun j _ ↦ by rw [← Finset.mul_sum, spectralOverlap_col]; positivity [hq j]
  rw [← sum_spectralOverlap W x]
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

/-- If squared distances split as an input cost plus an output cost on a Hall rectangle,
some pair in that rectangle is at least as close as the amplified unitary fit. -/
theorem exists_close_pair_of_additive_rectangle [Nonempty K] (a b : I → ℂ)
    (W : unitaryGroup (I × K) ℂ) (s t : Finset I) (hsz : Fintype.card I < s.card + t.card)
    (p q : I → ℝ) (hsplit : ∀ i ∈ s, ∀ j ∈ t, ‖a i - b j‖ ^ 2 = p i + q j) :
    ∃ i ∈ s, ∃ j ∈ t, ‖a i - b j‖ ≤ ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  have hsc := Finset.card_le_univ s
  have htc := Finset.card_le_univ t
  obtain ⟨i₀, hi₀, hp⟩ := Finset.exists_min_image s p (Finset.card_pos.mp (by omega))
  obtain ⟨j₀, hj₀, hq⟩ := Finset.exists_min_image t q (Finset.card_pos.mp (by omega))
  obtain ⟨u, hu, hinput, houtput⟩ := Matrix.exists_vector_on_fibers W.val s t hsz
  let x : EuclideanSpace ℂ (I × K) := toLp 2 u
  have hxn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hu (congrArg ofLp h)))
  let c := ‖a i₀ - b j₀‖ ^ 2
  let P (i : I) := max 0 (p i - p i₀)
  let Q (j : I) := max 0 (q j - q j₀)
  have he i j : (c + P i + Q j) * spectralOverlap W x i j =
      ‖a i - b j‖ ^ 2 * spectralOverlap W x i j := by
    by_cases h : i ∈ s ∧ j ∈ t
    · congr 1
      rw [show c = _ from hsplit i₀ hi₀ j₀ hj₀, hsplit i h.1 j h.2]
      simp only [P, Q, max_eq_right (sub_nonneg.mpr (hp i h.1)),
        max_eq_right (sub_nonneg.mpr (hq j h.2))]
      ring
    · suffices spectralOverlap W x i j = 0 by simp [this]
      rw [spectralOverlap_eq_block]
      rcases not_and_or.mp h with hi | hj
      · have hz : (fun l ↦ x (i,l)) = 0 := funext (hinput i hi)
        rw [hz]; simp
      · have hz : (fun l ↦ (W.val *ᵥ x.ofLp) (j,l)) = 0 := funext (houtput j hj)
        rw [hz]; simp
  have hlo := weighted_overlap_bound W x c P Q (fun _ ↦ le_max_left ..) (fun _ ↦ le_max_left ..)
  simp_rw [he] at hlo
  have hsq := (mul_le_mul_iff_left₀ hxn).mp (hlo.trans (spectralOverlap_cost_le a b W x))
  exact ⟨i₀, hi₀, j₀, hj₀, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq⟩

/-- For additive squared cross-distances, a permutation attains at most the error of
any amplified unitary, in every finite dimension. -/
theorem exists_spectral_matching_of_additive_cost [Nonempty K] (a b : I → ℂ)
    (p q : I → ℝ) (hsplit : ∀ i j, ‖a i - b j‖ ^ 2 = p i + q j)
    (W : unitaryGroup (I × K) ℂ) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i - b (σ i)‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖a i - b j‖ ≤
    ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖
  have hall (s : Finset I) : s.card ≤ (s.biUnion N).card := by
    by_contra! h
    let t := (s.biUnion N)ᶜ
    have hsz : Fintype.card I < s.card + t.card := by
      have := (s.biUnion N).card_add_card_compl
      dsimp [t]
      omega
    obtain ⟨i, hi, j, hj, hfit⟩ := exists_close_pair_of_additive_rectangle a b W s t hsz p q
      (fun i _ j _ ↦ hsplit i j)
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit⟩⟩)
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj),
    fun i ↦ (Finset.mem_filter.mp (hf i)).2⟩

/-- Finite amplification preserves the orbit distance if the squared cross-distances
split additively over the two spectra. -/
theorem orbitDist_amplify_of_additive_cost [Nonempty I] (k : ℕ) [NeZero k] (a b : I → ℂ)
    (p q : I → ℝ) (hsplit : ∀ i j, ‖a i - b j‖ ^ 2 = p i + q j) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) =
      orbitDist (diagonal a) (diagonal b) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨σ, hσ⟩ := exists_spectral_matching_of_additive_cost a b p q hsplit W
  rw [hW, ← norm_intertwiner, amplify_diagonal, amplify_diagonal, ← spectralResidual_eq]
  exact (orbitDist_diagonal_match a b σ).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hσ)

/-- In particular this gives the full distance equality for spectra on any two
perpendicular affine lines, with arbitrary multiplicities. -/
theorem orbitDist_amplify_perpendicular_lines [Nonempty I] (k : ℕ) [NeZero k] (c d : ℂ)
    (x y : I → ℝ) :
    let a := fun i ↦ c + d * (x i : ℂ)
    let b := fun j ↦ c + d * (Complex.I * (y j : ℂ))
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) =
      orbitDist (diagonal a) (diagonal b) := by
  dsimp only
  apply orbitDist_amplify_of_additive_cost k _ _ (fun i ↦ ‖d‖ ^ 2 * x i ^ 2)
    (fun j ↦ ‖d‖ ^ 2 * y j ^ 2)
  intro i j
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, mul_pow, Complex.sq_norm ((x i : ℂ) - Complex.I * (y j : ℂ))]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

end UnitaryOrbitAmplification
