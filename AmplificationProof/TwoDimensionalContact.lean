/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Separation
public import AmplificationProof.RectangleMatching

/-! # Two-dimensional contacts on a deficient Hall rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
private abbrev Spin := Fin 1 ⊕ Fin 1
private abbrev l : Spin := .inl 0
private abbrev v : Spin := .inr 0

private theorem det_shiftedSite_two (S : Mat Spin) (hS : S.IsHermitian) (z : ℂ) (t : ℝ) :
    (shiftedSite S z t).det = (S l l-t)*(S v v-t) - ((‖z - (-S l v)‖^2 : ℝ) : ℂ) := by
  rw [← det_submatrix_equiv_self finSumFinEquiv.symm (shiftedSite S z t), det_fin_two]
  change shiftedSite S z t l l * shiftedSite S z t v v -
    shiftedSite S z t l v * shiftedSite S z t v l = _
  have hll : shiftedSite S z t l l = S l l-t := by simp [shiftedSite, spinUpper, l]
  have hvv : shiftedSite S z t v v = S v v-t := by simp [shiftedSite, spinUpper, v]
  have hlv : shiftedSite S z t l v = z + S l v := by simp [shiftedSite, spinUpper, l, v, add_comm]
  have hvl : shiftedSite S z t v l = star (z + S l v) := by
    rw [← (shiftedSite_hermitian hS z t).apply v l, hlv]
  rw [hll, hvv, hlv, hvl, Complex.star_def, Complex.mul_conj, sub_neg_eq_add, Complex.sq_norm]

/-- Every contact at one spin copy satisfies a circle equation with the same center. -/
theorem two_dimensional_contact_radius (S : Mat (Fin 1 ⊕ Fin 1)) (hS : S.IsHermitian) (z : ℂ) (t : ℝ)
    (h : (shiftedSite S z t).det = 0) :
    ‖z - (-S (.inl 0) (.inr 0))‖ ^ 2 + (((S (.inl 0) (.inl 0)).re - (S (.inr 0) (.inr 0)).re) / 2) ^ 2 =
      (t - ((S (.inl 0) (.inl 0)).re + (S (.inr 0) (.inr 0)).re) / 2) ^ 2 := by
  have hd (i : Spin) : S i i = ((S i i).re : ℂ) := by
    obtain ⟨x, hx⟩ := RCLike.conj_eq_iff_real.mp (hS.apply i i)
    simp [hx]
  rw [det_shiftedSite_two S hS, hd l, hd v] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_self, mul_zero, sub_zero, Complex.zero_re] at hr
  linarith only [hr]

/-- The difference of two contact cutoffs lies outside the open radial triangle interval. -/
theorem contact_radii_dichotomy {x y h e g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x^2 + g^2 = h^2) (h₂ : y^2 + g^2 = e^2) :
    h-e ≤ |x-y| ∨ x+y ≤ h-e := by
  have length (s t : ℝ) (hs : s^2 + g^2 = t^2) : ‖(⟨s,g⟩ : ℂ)‖ = |t| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    simpa only [pow_two] using hs
  have hd := abs_norm_sub_norm_le (⟨x,g⟩ : ℂ) ⟨y,g⟩
  have hv : (⟨x,g⟩ : ℂ) - ⟨y,g⟩ = ((x-y : ℝ) : ℂ) := by apply Complex.ext <;> simp
  rw [length x h h₁, length y e h₂, hv, Complex.norm_real, Real.norm_eq_abs] at hd
  by_cases he : 0 ≤ e
  · left
    have H := (le_abs_self (|h|-|e|)).trans hd
    rw [abs_of_nonneg he] at H
    linarith [le_abs_self h]
  by_cases hh : h ≤ 0
  · left
    rw [abs_of_nonpos hh, abs_of_neg (lt_of_not_ge he)] at hd
    linarith [neg_le_abs (-h - -e)]
  · right
    have hx' : x ≤ h := (sq_le_sq₀ hx (le_of_not_ge hh)).mp (by nlinarith [sq_nonneg g])
    have hy' : y ≤ -e := (sq_le_sq₀ hy (by linarith)).mp (by nlinarith [sq_nonneg g])
    linarith

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem siteCount_eq_of_radius (S : Mat Spin) (hS : S.IsHermitian) {x y : ℂ}
    (he : ‖x - (-S l v)‖ = ‖y - (-S l v)‖) (p : ℝ → Prop) [DecidablePred p] :
    siteCount S x p = siteCount S y p := by
  have hchar : (shiftedSite S x 0).charpoly = (shiftedSite S y 0).charpoly := by
    have hdim : Fintype.card Spin = 2 := by decide
    rw [charpoly_of_card_eq_two _ hdim, charpoly_of_card_eq_two _ hdim,
      det_shiftedSite_two S hS, det_shiftedSite_two S hS, he]
    congr 3
    simp [trace, shiftedSite, spinUpper, Fintype.sum_sum_type]
  simpa only [siteCount, shiftedSite, Complex.ofReal_zero, map_zero, sub_zero] using
    congrArg (fun f : Polynomial ℂ ↦ f.roots.countP (fun z ↦ p z.re)) hchar

/-- In two auxiliary dimensions, matching the radii about the negative off-diagonal
entry bounds the orbit distance of the pencil. The two diagonal entries may be arbitrary. -/
theorem two_dimensional_pencil_le_radial_matching (a b : I → ℂ) (S : Mat (Fin 1 ⊕ Fin 1))
    (hS : S.IsHermitian) (σ : Equiv.Perm I) (r : ℝ) (hr : 0 ≤ r)
    (hm : ∀ i, |‖a i - (-S (.inl 0) (.inr 0))‖ - ‖b (σ i) - (-S (.inl 0) (.inr 0))‖| ≤ r) :
    orbitDist (hermitianPencil S (diagonal a)) (hermitianPencil S (diagonal b)) ≤ r := by
  let z := -S l v
  let f (w : ℂ) := z + (‖w-z‖ : ℂ)
  have hf (w) : ‖f w-z‖ = ‖w-z‖ := by simp [f, Complex.norm_real]
  have hc (w) (p : ℝ → Prop) [DecidablePred p] : siteCount S (f w) p = siteCount S w p :=
    siteCount_eq_of_radius S hS (hf w) p
  have transfer (x y : I → ℂ) : siteCountGap S x y r → siteCountGap S (f ∘ x) (f ∘ y) r := by
    rintro ⟨lo, hi, hdiff, hgap⟩
    exact ⟨lo, hi, hdiff, by simpa only [Function.comp_apply, hc] using hgap⟩
  have hmatch := orbitDist_diagonal_match (f ∘ a) (f ∘ b) σ
  have hdist : orbitDist (diagonal (f ∘ a)) (diagonal (f ∘ b)) ≤ r := by
    apply hmatch.trans ((pi_norm_le_iff_of_nonneg hr).mpr ?_)
    intro i
    change ‖(z + (‖a i-z‖ : ℂ)) - (z + (‖b (σ i)-z‖ : ℂ))‖ ≤ r
    simpa only [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hm i
  by_contra! h
  have hx := (pencil_separates_iff_siteCountGap S hS a b r hr).mp h
  have hy := (pencil_separates_iff_siteCountGap S hS (f ∘ a) (f ∘ b) r hr).mpr
    (hx.imp (transfer a b) (transfer b a))
  exact hy.not_ge ((orbitDist_hermitianPencil_le S _ _).trans hdist)

/-- If a deficient rectangle has all distances at least the contact width,
simultaneous contacts there in a two-dimensional auxiliary pencil certify the
same lower bound at every copy count. Other sites need no contact equations. -/
theorem two_dimensional_contact_rectangle (k : ℕ) [NeZero k] (a b : I → ℂ)
    (s t : Finset I) (hsz : Fintype.card I < s.card + t.card)
    (S : Mat (Fin 1 ⊕ Fin 1)) (hS : S.IsHermitian) (lo hi : ℝ)
    (ha : ∀ i ∈ s, (shiftedSite S (a i) hi).det = 0)
    (hb : ∀ j ∈ t, (shiftedSite S (b j) lo).det = 0)
    (hfar : ∀ i ∈ s, ∀ j ∈ t, hi-lo ≤ ‖a i-b j‖) :
    hi-lo ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  by_contra! hfit
  have hs := Finset.card_le_univ s
  have ht := Finset.card_le_univ t
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < t.card by omega)
  let z := -S l v
  let x := ‖a i₀-z‖
  let y := ‖b j₀-z‖
  let g := ((S l l).re - (S v v).re)/2
  let o := ((S l l).re + (S v v).re)/2
  have hx : x^2 + g^2 = (hi-o)^2 := two_dimensional_contact_radius S hS _ _ (ha i₀ hi₀)
  have hy : y^2 + g^2 = (lo-o)^2 := two_dimensional_contact_radius S hS _ _ (hb j₀ hj₀)
  have h₁ (i) (hi' : i ∈ s) : ‖a i-z‖ = x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have := two_dimensional_contact_radius S hS _ _ (ha i hi')
    change ‖a i-z‖^2 + g^2 = (hi-o)^2 at this
    linarith
  have h₂ (j) (hj' : j ∈ t) : ‖b j-z‖ = y := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have := two_dimensional_contact_radius S hS _ _ (hb j hj')
    change ‖b j-z‖^2 + g^2 = (lo-o)^2 at this
    linarith
  rcases contact_radii_dichotomy (norm_nonneg _) (norm_nonneg _) hx hy with h | h
  · rw [show (hi-o)-(lo-o) = hi-lo by ring] at h
    by_cases hxy : x ≤ y
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
      have hc := diagonal_disk_count k a b s tᶜ z (norm_nonneg (a i₀-z)) (fun i hi' ↦ (h₁ i hi').le)
        (fun j hj ↦ by rw [h₂ j (by simpa using hj)]; change x + (hi-lo) ≤ y; linarith) hfit
      have := t.card_add_card_compl
      omega
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hxy))] at h
      rw [orbitDist_comm] at hfit
      have hc := diagonal_disk_count k b a t sᶜ z (norm_nonneg (b j₀-z)) (fun j hj ↦ (h₂ j hj).le)
        (fun i hi' ↦ by rw [h₁ i (by simpa using hi')]; change y + (hi-lo) ≤ x; linarith) hfit
      have := s.card_add_card_compl
      omega
  · have hclose (i) (hi' : i ∈ s) (j) (hj' : j ∈ t) : ‖a i-b j‖ = hi-lo := by
      apply le_antisymm _ (hfar i hi' j hj')
      have H := norm_sub_le (a i-z) (b j-z)
      rw [sub_sub_sub_cancel_right, h₁ i hi', h₂ j hj'] at H
      linarith
    obtain ⟨W, hw⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
    rw [hw, ← norm_intertwiner, amplify_diagonal, amplify_diagonal, ← spectralResidual_eq] at hfit
    obtain ⟨i, hi', j, hj', he⟩ := exists_close_pair_of_additive_rectangle a b W s t hsz
      (fun _ ↦ (hi-lo)^2) (fun _ ↦ 0) (by intro i hi' j hj'; simp [hclose i hi' j hj'])
    exact (hfar i hi' j hj').not_gt (he.trans_lt hfit)

/-- Exact contacts at both cutoffs at every site in a two-dimensional pencil
at the one-copy distance prove the amplification conjecture for that pair. -/
theorem orbitDist_amplify_of_two_dimensional_contacts (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S : Mat (Fin 1 ⊕ Fin 1)) (hS : S.IsHermitian) (lo hi : ℝ)
    (hd : hi-lo = orbitDist (diagonal a) (diagonal b))
    (ha : ∀ i, (shiftedSite S (a i) hi).det = 0) (hb : ∀ j, (shiftedSite S (b j) lo).det = 0) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = orbitDist (diagonal a) (diagonal b) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  rw [← hd]
  by_contra! hfit
  obtain ⟨s, t, hsz, hfar, _⟩ := hall_rectangle_of_strict_fit k a b hfit hd.le
  exact hfit.not_ge (two_dimensional_contact_rectangle k a b s t hsz S hS lo hi
    (fun i _ ↦ ha i) (fun j _ ↦ hb j) hfar)

end UnitaryOrbitAmplification
