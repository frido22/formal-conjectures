/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.FourPointHall
public import AmplificationProof.VarianceLine
public import AmplificationProof.VarianceGeometry

/-! # Symmetrized variance on two input fibers -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

private theorem variance_site_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) (p C Δ : ℝ) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ) (hp : p ^ 2 ≤ C * Δ) :
    -C * ‖v‖ ^ 2 ≤ Δ * ‖u‖ ^ 2 - 2 * p * (⟪v, u⟫_ℂ).re := by
  by_cases hc : C = 0
  · subst C
    have hz : p = 0 := by nlinarith only [hp, sq_nonneg p]
    simpa [hz] using mul_nonneg hΔ (sq_nonneg ‖u‖)
  have hP : p * (⟪v, u⟫_ℂ).re ≤ |p| * (‖v‖ * ‖u‖) := calc
    _ ≤ |p * (⟪v, u⟫_ℂ).re| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; gcongr; exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)
  rw [← sq_abs p] at hp
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hC (Ne.symm hc))).mp
  nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_left hP hC, sq_nonneg (|p| * ‖u‖ - C * ‖v‖)]

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "Space" => EuclideanSpace ℂ (I × K)
local notation "toOp" => Matrix.toEuclideanCLM (n := I × K) (𝕜 := ℂ)

omit [DecidableEq K] in
private theorem variance_site_mass (v : Space) : (∑ j, ‖sitePart j v‖ ^ 2) = ‖v‖ ^ 2 := by
  have fiber (j : I) : ‖sitePart j v‖ ^ 2 = ∑ l : K, ‖v (j, l)‖ ^ 2 := by
    simp [sitePart, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, apply_ite]
    rw [Finset.sum_comm]
    simp
  simp only [fiber, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

omit [DecidableEq K] in
private theorem variance_site_inner (j : I) (v u : Space) :
    ⟪v, sitePart j u⟫_ℂ = ⟪sitePart j v, sitePart j u⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 = j <;> simp [sitePart, h]

/-- A Hall vector transported off the missing output yields a stronger
lower bound after averaging the forward and conjugated spectral costs. -/
theorem two_fiber_symmetric_variance (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (s t w : I) (hst : s ≠ t) {D : ℝ} (hD : 0 ≤ D)
    (far : ∀ j ≠ w, D ≤ ‖a s - b j‖ ∧ D ≤ ‖a t - b j‖) (hsmall : ‖(a s - a t) / 2‖ ≤ D)
    (v : Space) (hv : ‖v‖ = 1) (hin : ∀ p : I × K, p.1 ≠ s → p.1 ≠ t → v p = 0)
    (hout : ∀ l, (toOp W.val v) (w, l) = 0) :
    let z := toOp W.val (sitePart s v - sitePart t v)
    let h := ‖(a s - a t) / 2‖
    2 * (D ^ 2 - ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ^ 2) ≤
      h * (D + h) * (1 - ‖sitePart w z‖ ^ 2) := by
  intro z H
  let y := toOp W.val v
  let m := (a s + a t) / 2
  let h := (a s - a t) / 2
  let c (j : I) := b j - m
  let p (j : I) := (star h * c j).re
  let C := H * (D + H) / 2
  let L := spectralOverlap W v
  have hC : 0 ≤ C := by
    dsimp only [C, H]
    positivity
  have left_dist (j : I) : ‖a s - b j‖ = ‖c j - h‖ := by
    have e : a s - b j = -(c j - h) := by dsimp [c, h, m]; ring
    rw [e, norm_neg]
  have right_dist (j : I) : ‖a t - b j‖ = ‖c j + h‖ := by
    have e : a t - b j = -(c j + h) := by dsimp [c, h, m]; ring
    rw [e, norm_neg]
  have edge (j : I) :
      ‖a s - b j‖ ^ 2 = ‖c j‖ ^ 2 + H ^ 2 - 2 * p j ∧
      ‖a t - b j‖ ^ 2 = ‖c j‖ ^ 2 + H ^ 2 + 2 * p j := by
    rw [left_dist, right_dist, show H = ‖h‖ from rfl]
    simpa only [p, Complex.sq_norm, Complex.star_def, mul_comm (c j)] using
      And.intro (Complex.normSq_sub (c j) h) (Complex.normSq_add (c j) h)
  have part0 (i : I) (hs : i ≠ s) (ht : i ≠ t) : sitePart i v = 0 := by
    ext p
    by_cases hp : p.1 = i
    · simp [sitePart, hp, hin p (hp ▸ hs) (hp ▸ ht)]
    · simp [sitePart, hp]
  have hpair (f : I → ℝ) (j : I) : (∑ i, f i * L i j) = f s * L s j + f t * L t j := calc
    _ = ∑ i ∈ ({s, t} : Finset I), f i * L i j := (Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [L, spectralOverlap, part0 i hi.1 hi.2])).symm
    _ = _ := by simp [hst]
  have hsum (j : I) : L s j + L t j = ‖sitePart j y‖ ^ 2 := by
    have hs := hpair (fun _ ↦ 1) j
    simpa only [one_mul, L, spectralOverlap_col, y] using hs.symm
  have hdiff (j : I) : L s j - L t j = (⟪sitePart j z, sitePart j y⟫_ℂ).re := by
    simp only [L, spectralOverlap, ← Complex.sub_re, ← inner_sub_left, ← map_sub]
    exact congrArg Complex.re (variance_site_inner j z y)
  have unit (x : Space) : ‖toOp W.val x‖ = ‖x‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem toOp W.property) x
  have hy : ‖y‖ = 1 := (unit v).trans hv
  have hz : ‖z‖ = 1 := by
    rw [show ‖z‖ = ‖sitePart s v - sitePart t v‖ from unit _, ← hv]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hs : q.1 = s
    · simp [sitePart, hs, hst]
    · by_cases ht : q.1 = t
      · simp [sitePart, ht, hst.symm]
      · simp [sitePart, hs, ht, hin q hs ht]
  have mass (j : I) : D ^ 2 * ‖sitePart j y‖ ^ 2 - C * ‖sitePart j z‖ ^ 2 +
      (if j = w then C * ‖sitePart w z‖ ^ 2 else 0) ≤ ∑ i, ‖a i - b j‖ ^ 2 * L i j := by
    rw [hpair, (edge j).1, (edge j).2]
    by_cases hj : j = w
    · subst j
      have hyw : sitePart w y = 0 := by
        ext ⟨i, l⟩
        by_cases he : i = w
        · subst i
          simp [sitePart, y]
          exact hout l
        · simp [sitePart, he]
      have hs := hsum w
      have hd := hdiff w
      rw [hyw] at hs hd
      simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), inner_zero_right, Complex.zero_re] at hs hd
      simp [show L s w = 0 by linarith only [hs, hd], show L t w = 0 by linarith only [hs, hd], hyw]
    · simp only [if_neg hj, add_zero]
      have hc := variance_far_site_geometry h (c j) hD hsmall
        ((far j hj).1.trans_eq (left_dist j)) ((far j hj).2.trans_eq (right_dist j))
      let Δ := ‖c j‖ ^ 2 + H ^ 2 - D ^ 2
      have hΔ : 0 ≤ Δ := by
        dsimp only [Δ]
        linarith only [(edge j).1, (edge j).2, pow_le_pow_left₀ hD (far j hj).1 2,
          pow_le_pow_left₀ hD (far j hj).2 2]
      have hP : (p j) ^ 2 ≤ C * Δ := by
        change 2 * (p j) ^ 2 ≤ H * (D + H) * Δ at hc
        dsimp only [C]
        linarith only [hc]
      have loss := variance_site_loss (sitePart j y) (sitePart j z) (p j) C Δ hC hΔ hP
      rw [← hsum, ← hdiff] at loss
      rw [← hsum]
      dsimp only [Δ] at loss
      linarith only [loss]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ mass j)
  rw [Finset.sum_comm] at total
  have cost := spectralOverlap_cost_le a b W v
  rw [hv, one_pow, mul_one] at cost
  have hw : D ^ 2 - C * 1 + C * ‖sitePart w z‖ ^ 2 ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ^ 2 := by
    apply le_trans _ cost
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ← Finset.mul_sum, variance_site_mass, hy, hz, one_pow, mul_one, L] using total
  dsimp only [C] at hw
  linarith only [hw]

private theorem variance_deficit {D H δ P : ℝ} (hD : 0 < D) (hH : 0 ≤ H) (hHD : H ≤ D)
    (hres : 2 * δ ≤ H * (D + H) * (1 - P)) (hmiss : 4 * δ ≤ 2 * (D ^ 2 - H ^ 2) * P) :
    3 * Real.sqrt 3 * δ ≤ D ^ 2 := by
  have hΔ : 0 ≤ D ^ 2 - H ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hH hHD 2)
  have hsum : 0 < D + H := add_pos_of_pos_of_nonneg hD hH
  have hc : 0 ≤ H * (D + H) / 2 := by positivity
  have halg : (2 * D * δ) * (D + H) ≤ (H * (D ^ 2 - H ^ 2)) * (D + H) := calc
    _ = (2 * δ) * (D ^ 2 - H ^ 2) + (4 * δ) * (H * (D + H) / 2) := by ring
    _ ≤ (H * (D + H) * (1 - P)) * (D ^ 2 - H ^ 2) + (2 * (D ^ 2 - H ^ 2) * P) * (H * (D + H) / 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hres hΔ) (mul_le_mul_of_nonneg_right hmiss hc)
    _ = _ := by ring
  have HH := (mul_le_mul_iff_left₀ hsum).mp halg
  have HC := mul_le_mul_of_nonneg_left HH (show 0 ≤ 3 * Real.sqrt 3 by positivity)
  have cap := variance_cubic_cap hD.le hH
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * D by positivity)).mp
  nlinarith only [HC, cap]

/-- Two inputs with one possible near output force a squared error of at
least $(1 - 1/(3\sqrt{3}))D^2$. -/
theorem two_fiber_far_symmetric_variance_bound (k : ℕ) [NeZero k] (a b : I → ℂ) (s t w : I)
    (hst : s ≠ t) {D : ℝ} (hD : 0 ≤ D) (far : ∀ j ≠ w, D ≤ ‖a s - b j‖ ∧ D ≤ ‖a t - b j‖) :
    3 * Real.sqrt 3 * (D ^ 2 - orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) ^ 2) ≤ D ^ 2 := by
  have : Nonempty I := ⟨s⟩
  let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hR : g = ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
    calc
      g = _ := hW
      _ = _ := by rw [← norm_intertwiner, amplify_diagonal, amplify_diagonal, spectralResidual_eq]; rfl
  have hg : 0 ≤ g := hR.trans_ge (norm_nonneg _)
  change 3 * Real.sqrt 3 * (D ^ 2 - g ^ 2) ≤ D ^ 2
  by_cases hlarge : D ≤ g
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (pow_le_pow_left₀ hD hlarge 2))).trans (sq_nonneg _)
  have hfit : g < D := lt_of_not_ge hlarge
  let H := ‖(a s - a t) / 2‖
  have hH : 0 ≤ H := norm_nonneg _
  have hdist : 2 * H ^ 2 ≤ ‖a s - b w‖ ^ 2 + ‖a t - b w‖ ^ 2 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (a s) (b w) (a t)
    rw [norm_sub_rev (b w) (a t)] at htri
    have hHn : H = ‖a s - a t‖ / 2 := by simp [H]
    rw [hHn]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖a s - b w‖ - ‖a t - b w‖)]
  obtain ⟨v, hv, hin, hout, hmiss⟩ := exists_two_fiber_variance_line k a b W s t w hst hD far
  rw [← hR, norm_sub_rev (b w) (a s), norm_sub_rev (b w) (a t)] at hmiss
  have hgap : 0 < D ^ 2 - g ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hg hD).mpr hfit)
  have hnear := pos_of_mul_pos_left ((mul_pos (by norm_num : (0 : ℝ) < 4) hgap).trans_le hmiss)
    (sq_nonneg _)
  have hsmall : H ≤ D := (sq_le_sq₀ hH hD).mp (by linarith only [hnear, hdist])
  have hres := two_fiber_symmetric_variance a b W s t w hst hD far hsmall v hv hin hout
  let z := Matrix.toEuclideanCLM (𝕜 := ℂ) W.val (sitePart s v - sitePart t v)
  let P := ‖sitePart w z‖ ^ 2
  rw [← hR] at hres
  apply variance_deficit (hg.trans_lt hfit) hH hsmall
    (show 2 * (D ^ 2 - g ^ 2) ≤ H * (D + H) * (1 - P) from hres)
  exact hmiss.trans (mul_le_mul_of_nonneg_right (by linarith only [hdist]) (sq_nonneg _))

/-- The matching factor supplied by the two-fiber symmetrized variance bound. -/
noncomputable def fourPointVarianceFactor : ℝ := Real.sqrt ((3 * Real.sqrt 3) / (3 * Real.sqrt 3 - 1))

/-- Every pair of spectra of order at most four has a scalar matching within the stated
variance factor of its distance at any positive amplification. -/
theorem matching_le_symmetric_variance_of_le_four {n : ℕ} [NeZero n] (hn : n ≤ 4)
    (k : ℕ) [NeZero k] (a b : Fin n → ℂ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖a i - b (σ i)‖ ≤ fourPointVarianceFactor *
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  let Q := 3 * Real.sqrt 3
  have q : 1 < Q := by
    have hh : 1 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    dsimp only [Q]
    linarith
  have den := sub_pos.mpr q
  have hr : 1 ≤ Q / (Q - 1) := (le_div_iff₀ den).mpr (by linarith)
  have hC : 0 ≤ fourPointVarianceFactor := Real.sqrt_nonneg _
  have hC₂ : fourPointVarianceFactor ^ 2 = Q / (Q - 1) := Real.sq_sqrt (zero_le_one.trans hr)
  have hC₁ : 1 ≤ fourPointVarianceFactor := (sq_le_sq₀ zero_le_one hC).mp (by simpa [hC₂])
  apply matching_of_two_fiber_bound_of_le_four hn k _ hC₁ _ a b
  intro a b s t w hst D hD far
  let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hG : 0 ≤ g := hW.trans_ge (norm_nonneg _)
  have hbound := two_fiber_far_symmetric_variance_bound k a b s t w hst hD far
  change Q * (D ^ 2 - g ^ 2) ≤ D ^ 2 at hbound
  apply (sq_le_sq₀ hD (mul_nonneg hC hG)).mp
  rw [mul_pow, hC₂, div_mul_eq_mul_div]
  apply (le_div_iff₀ den).mpr
  linarith only [hbound]

/-- Every pair of four-point spectra has a scalar matching within the stated
variance factor of its distance at any positive amplification. -/
theorem order_four_matching_le_symmetric_variance (k : ℕ) [NeZero k] (a b : Fin 4 → ℂ) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, ‖a i - b (σ i)‖ ≤ fourPointVarianceFactor *
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) :=
  matching_le_symmetric_variance_of_le_four (by decide) k a b

/-- For normal matrices of order four the same constant bounds the one-copy
orbit distance by every positive amplified orbit distance. -/
theorem order_four_normal_orbitDist_le_symmetric_variance (k : ℕ) [NeZero k]
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B ≤ fourPointVarianceFactor * orbitDist (amplify k A) (amplify k B) := by
  obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
  obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change A = Unitary.conjStarAlgAut ℂ _ P (diagonal a) at hP
  change B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b) at hQ
  rw [hP, hQ, orbitDist_conj, orbitDist_amplify_conj]
  obtain ⟨σ, hσ⟩ := order_four_matching_le_symmetric_variance k a b
  exact (orbitDist_diagonal_match a b σ).trans
    ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hσ 0))).mpr hσ)

end UnitaryOrbitAmplification
