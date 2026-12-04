/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AmplificationProof.HallQuadrilateral

/-! # Inversion bounds for the unitary orbit distance -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Inversion scaled by lower bounds on the two distances to its pole. -/
noncomputable def spectralInversion (p : ℂ) (l m : ℝ) (z : ℂ) : ℂ := (l : ℂ)*m/(z-p)

theorem spectralInversion_sq_distance (p : ℂ) (l m : ℝ) (x y : ℂ)
    (hx : x ≠ p) (hy : y ≠ p) :
    ‖spectralInversion p l m x - spectralInversion p l m y‖^2 =
      l^2*m^2*‖x-y‖^2/(‖x-p‖^2*‖y-p‖^2) := by
  have he : spectralInversion p l m x-spectralInversion p l m y =
      -((l : ℂ)*m*(x-y)/((x-p)*(y-p))) := by
    dsimp only [spectralInversion]
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy]
    ring
  rw [he]
  simp only [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    div_pow, mul_pow, sq_abs]

/-- The scaled inversion contracts every diagonal orbit alignment when the
two spectra lie outside their respective open disks about the pole. -/
theorem orbitDist_spectralInversion_le (a b : I → ℂ) (p : ℂ) (l m : ℝ)
    (hl : 0 < l) (hm : 0 < m) (ha : ∀ i, l ≤ ‖a i-p‖) (hb : ∀ j, m ≤ ‖b j-p‖) :
    orbitDist (diagonal (spectralInversion p l m ∘ a)) (diagonal (spectralInversion p l m ∘ b)) ≤
      orbitDist (diagonal a) (diagonal b) := by
  have norm_diag (v : I → ℂ) (s : ℝ) (hs : 0 < s) (bound : ∀ i, s ≤ ‖v i-p‖) :
      ‖diagonal (fun i ↦ (s : ℂ)/(v i-p))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (div_le_one (hs.trans_le (bound i))).mpr (bound i)
  let L := diagonal (fun j ↦ (m : ℂ)/(b j-p))
  let T := diagonal (fun i ↦ (l : ℂ)/(a i-p))
  obtain ⟨U,hu⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
  have factor : spectralResidual (spectralInversion p l m ∘ a) (spectralInversion p l m ∘ b) U.val =
      -(L*spectralResidual a b U.val*T) := by
    ext j i
    have ai : a i-p ≠ 0 := norm_pos_iff.mp (hl.trans_le (ha i))
    have bj : b j-p ≠ 0 := norm_pos_iff.mp (hm.trans_le (hb j))
    simp only [L, T, diagonal_mul, mul_diagonal, spectralResidual, Matrix.neg_apply,
      Matrix.of_apply, Function.comp_apply, spectralInversion]
    field_simp [ai, bj]
    ring
  apply (orbitDist_le _ _ U).trans
  rw [hu, ← norm_intertwiner, ← norm_intertwiner, ← spectralResidual_eq, ← spectralResidual_eq,
    factor, norm_neg]
  calc
    _ ≤ ‖L*spectralResidual a b U.val‖ * ‖T‖ := l2_opNorm_mul ..
    _ ≤ ‖L*spectralResidual a b U.val‖ := mul_le_of_le_one_right (norm_nonneg _) (norm_diag a l hl ha)
    _ ≤ ‖L‖ * ‖spectralResidual a b U.val‖ := l2_opNorm_mul ..
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (norm_diag b m hm hb)

theorem orbitDist_amplify_spectralInversion_le (k : ℕ) [NeZero k] (a b : I → ℂ) (p : ℂ) (l m : ℝ)
    (hl : 0 < l) (hm : 0 < m) (ha : ∀ i, l ≤ ‖a i-p‖) (hb : ∀ j, m ≤ ‖b j-p‖) :
    orbitDist (amplify k (diagonal (spectralInversion p l m ∘ a)))
      (amplify k (diagonal (spectralInversion p l m ∘ b))) ≤
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  simp only [amplify_diagonal]
  exact orbitDist_spectralInversion_le (a ∘ Prod.fst) (b ∘ Prod.fst) p l m hl hm
    (fun i ↦ ha i.1) (fun j ↦ hb j.1)

private theorem sqrt_triangle {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (disc : (x+y-t)^2 ≤ 4*x*y) :
    |Real.sqrt x-Real.sqrt y| ≤ Real.sqrt t ∧ Real.sqrt t ≤ Real.sqrt x+Real.sqrt y := by
  have s₁ := Real.sq_sqrt hx
  have s₂ := Real.sq_sqrt hy
  have h : |x+y-t| ≤ 2*Real.sqrt x*Real.sqrt y := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, mul_pow, s₁, s₂]; linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, sub_sq, s₁, s₂, Real.sq_sqrt ht]; linarith
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [add_sq, s₁, s₂, Real.sq_sqrt ht]; linarith

/-- A polynomial triangle certificate on the inverted rectangle gives a
lower bound at every copy count for the original pair. -/
theorem spectralInversion_triangle_lower (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hc : Fintype.card I < S.card+T.card) (s t p : ℂ) (l m r d : ℝ)
    (hl : 0 < l) (hm : 0 < m) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (ha : ∀ i, l ≤ ‖a i-p‖) (hb : ∀ j, m ≤ ‖b j-p‖)
    (rows : ∀ i ∈ S, a i=s ∨ a i=t) :
    let f := spectralInversion p l m
    (∀ j ∈ T, let x := ‖f s-f (b j)‖^2-r^2
              let y := ‖f t-f (b j)‖^2-r^2
              0 ≤ x ∧ 0 ≤ y ∧ (x+y-d)^2 ≤ 4*x*y) →
    r ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  intro f h
  apply le_trans _ (orbitDist_amplify_spectralInversion_le k a b p l m hl hm ha hb)
  apply two_site_triangle_interval_lower k (f ∘ a) (f ∘ b) S T hc (f s) (f t)
    (fun i hi ↦ (rows i hi).imp (congrArg f) (congrArg f)) hr _ (Real.sqrt d)
  · intro j hj
    exact sqrt_triangle (h j hj).1 (h j hj).2.1 hd (h j hj).2.2
  · intro j hj
    exact ⟨(sq_le_sq₀ hr (norm_nonneg _)).mp (sub_nonneg.mp (h j hj).1),
      (sq_le_sq₀ hr (norm_nonneg _)).mp (sub_nonneg.mp (h j hj).2.1)⟩

end UnitaryOrbitAmplification
