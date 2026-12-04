/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Overlap

/-! # A quadrilateral obstruction on a two-input Hall rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Subtracting a common squared cutoff on a deficient rectangle gives an
all-copy lower bound whenever the resulting lengths are Euclidean distances. -/
theorem hall_euclidean_distance_lower (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hs : Fintype.card I < S.card + T.card) {r : ℝ} (hr : 0 ≤ r)
    (c e : I → ℂ) (hd : ∀ i ∈ S, ∀ j ∈ T, ‖a i - b j‖^2 = r^2 + ‖c i - e j‖^2) :
    r ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  rw [hW, ← norm_intertwiner, amplify_diagonal, amplify_diagonal, ← spectralResidual_eq]
  obtain ⟨z, hz, hin, hout⟩ := Matrix.exists_vector_on_fibers W.val S T hs
  let x : EuclideanSpace ℂ (I × Fin k) := toLp 2 z
  have hx : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hz (congrArg ofLp h))
  have he (i j : I) : ‖a i - b j‖^2 * spectralOverlap W x i j =
      (r^2 + ‖c i - e j‖^2) * spectralOverlap W x i j := by
    by_cases h : i ∈ S ∧ j ∈ T
    · rw [hd i h.1 j h.2]
    · suffices spectralOverlap W x i j = 0 by simp [this]
      rw [spectralOverlap_eq_block]
      rcases not_and_or.mp h with hi | hj
      · have h₀ : (fun l ↦ x (i,l)) = 0 := funext (hin i hi)
        simp [h₀]
      · have h₀ : (fun l ↦ (W.val *ᵥ x.ofLp) (j,l)) = 0 := funext (hout j hj)
        simp [h₀]
  have h := spectralOverlap_cost_le a b W x
  simp_rw [he, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [sum_spectralOverlap] at h
  exact (sq_le_sq₀ hr (norm_nonneg _)).mp ((mul_le_mul_iff_left₀ hx).mp
    ((le_add_of_nonneg_right (spectralOverlap_cost_nonneg c e W x)).trans h))

private theorem triangle_point {p q L : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hlo : |p-q| ≤ L) (hhi : L ≤ p+q) :
    ∃ z : ℂ, ‖z‖^2 = p^2 ∧ ‖(L : ℂ)-z‖^2 = q^2 := by
  have hL := (abs_nonneg _).trans hlo
  obtain ⟨h₁,h₂⟩ := abs_le.mp hlo
  rcases hL.eq_or_lt with h | h
  · subst L
    have he : p=q := by linarith
    exact ⟨p, by simp [Complex.norm_real, Real.norm_of_nonneg hp],
      by simp [← he, Complex.norm_real, Real.norm_of_nonneg hp]⟩
  let x := (p^2 + L^2 - q^2) / (2*L)
  have hpos : 0 < 2*L := by positivity
  have hx : -p ≤ x := (le_div_iff₀ hpos).mpr (by
    nlinarith only [mul_nonneg (show 0 ≤ p+L-q by linarith)
      (show 0 ≤ p+L+q by linarith only [hp,hL,hq])])
  have hx' : x ≤ p := (div_le_iff₀ hpos).mpr (by
    nlinarith only [mul_nonneg (show 0 ≤ q-(p-L) by linarith)
      (show 0 ≤ q+(p-L) by linarith)])
  have hh : 0 ≤ p^2-x^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ p+x by linarith)]
  have hxl : x*(2*L) = p^2+L^2-q^2 := div_mul_cancel₀ _ hpos.ne'
  refine ⟨⟨x, Real.sqrt (p^2-x^2)⟩, ?_, ?_⟩ <;>
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im] <;>
    nlinarith only [Real.sq_sqrt hh, hxl]

/-- The side length left after subtracting the squared error threshold. -/
noncomputable def reducedLength (r : ℝ) (s z : ℂ) : ℝ := Real.sqrt (‖s-z‖^2-r^2)

/-- With two input values the Euclidean lower bound needs just one real
number lying in all the triangle intervals of the retained outputs. -/
theorem two_site_triangle_interval_lower (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hs : Fintype.card I < S.card + T.card) (s t : ℂ)
    (ha : ∀ i ∈ S, a i = s ∨ a i = t) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ j ∈ T, r ≤ ‖s-b j‖ ∧ r ≤ ‖t-b j‖) (L : ℝ)
    (hL : ∀ j ∈ T, |reducedLength r s (b j)-reducedLength r t (b j)| ≤ L ∧
      L ≤ reducedLength r s (b j)+reducedLength r t (b j)) :
    r ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  choose z hz₁ hz₂ using fun j : {j // j ∈ T} ↦ triangle_point
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hL j j.property).1 (hL j j.property).2
  let e (j : I) := if hj : j ∈ T then z ⟨j,hj⟩ else 0
  have sq (v : ℂ) (j : I) (h : r ≤ ‖v-b j‖) :
      (reducedLength r v (b j))^2 = ‖v-b j‖^2-r^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hr h 2))
  apply hall_euclidean_distance_lower k a b S T hs hr (fun i ↦ if a i=s then 0 else (L : ℂ)) e
  intro i hi j hj
  simp only [e, dif_pos hj]
  split_ifs with h
  · rw [h, zero_sub, norm_neg, hz₁ ⟨j,hj⟩]
    exact (eq_add_of_sub_eq' (sq s j (hf j hj).1).symm)
  · rw [(ha i hi).resolve_left h, hz₂ ⟨j,hj⟩]
    exact (eq_add_of_sub_eq' (sq t j (hf j hj).2).symm)

end UnitaryOrbitAmplification
