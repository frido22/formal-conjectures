/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Krause

/-! # A strict gap between a scalar orbit distance and all spectral matchings -/

@[expose] public section

namespace UnitaryOrbitAmplification.Krause

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Scale both reflected Krause spectra by the same real factor. -/
noncomputable def gadgetSites (t : ℝ) : Fin 3 → ℂ := (t : ℂ) • sites

/-- The three scaled sites have distinct real parts. -/
theorem gadgetSites_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (gadgetSites t) := by
  intro i j hij
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have he := congrArg Complex.re (mul_left_cancel₀ htc (show (t : ℂ)*sites i = (t : ℂ)*sites j from hij))
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [sites, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.mul_re, Complex.mul_im] at he

/-- The reflected spectra also have no complex site in common. -/
theorem gadgetSites_ne_neg {t : ℝ} (ht : t ≠ 0) (i j : Fin 3) : gadgetSites t i ≠ -gadgetSites t j := by
  intro he
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  change (t : ℂ)*sites i = -((t : ℂ)*sites j) at he
  have he' : sites i = -sites j := mul_left_cancel₀ htc (by rwa [mul_neg])
  have hr := congrArg Complex.re he'
  have hi := congrArg Complex.im he'
  fin_cases i <;> fin_cases j <;> norm_num [sites, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Complex.mul_re, Complex.mul_im] at hr
  norm_num [sites, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.mul_re, Complex.mul_im] at hi
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

/-- The two rows and two columns on which every matching cost exceeds 36. -/
def gadgetSquare : Finset (Fin 3) := {0, 1}

/-- Each of the four retained Krause edges is longer than (73/2). -/
theorem square_cost (i j : Fin 3) (hi : i ∈ gadgetSquare) (hj : j ∈ gadgetSquare) :
    (73 : ℝ)/2 < ‖sites i - (-sites j)‖ := by
  have h₃ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq : (73/2 : ℝ)^2 < ‖sites i - (-sites j)‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases (show i = 0 ∨ i = 1 by simpa [gadgetSquare] using hi) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by simpa [gadgetSquare] using hj) with rfl | rfl <;>
      norm_num [sites, Complex.mul_re, Complex.mul_im] <;> nlinarith only [h₃]
  exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp hsq

private theorem gadget_distance {t : ℝ} (ht : 0 ≤ t) :
    orbitDist (diagonal (gadgetSites t)) (diagonal (-gadgetSites t)) = 36*t := by
  have he : orbitDist (diagonal sites) (diagonal (-sites)) = 36 :=
    le_antisymm upper_bound ((lower_bound 1).trans (orbitDist_amplify_le ..))
  have hb : -gadgetSites t = (t : ℂ) • (-sites) := (smul_neg _ _).symm
  rw [hb, gadgetSites, diagonal_smul, diagonal_smul, orbitDist_smul, he,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, mul_comm]

/-- The midpoint scale places the one-copy distance strictly between the given
radii while every pair on the two-by-two square is farther than the larger radius. -/
theorem exists_nonmatching_gadget {u d : ℝ} (hu : 0 ≤ u) (hud : u < d) :
    ∃ t : ℝ, 0 < t ∧ u < 36*t ∧ 36*t < d ∧
      orbitDist (diagonal (gadgetSites t)) (diagonal (-gadgetSites t)) = 36*t ∧
      ∀ i ∈ gadgetSquare, ∀ j ∈ gadgetSquare, d < ‖gadgetSites t i - (-gadgetSites t j)‖ := by
  let q := max (u/36) (2*d/73)
  let t := (q+d/36)/2
  have hd : 0 < d := hu.trans_lt hud
  have hq : q < d/36 := max_lt (by linarith) (by linarith)
  have h₁ : u/36 ≤ q := le_max_left _ _
  have h₂ : 2*d/73 ≤ q := le_max_right _ _
  have ht : 0 < t := by dsimp only [t]; linarith
  refine ⟨t, ht, by dsimp only [t]; linarith, by dsimp only [t]; linarith, gadget_distance ht.le, ?_⟩
  intro i hi j hj
  have he : gadgetSites t i - (-gadgetSites t j) = (t : ℂ) * (sites i - (-sites j)) := by
    change (t : ℂ)*sites i - -((t : ℂ)*sites j) = _
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have h := mul_lt_mul_of_pos_left (square_cost i j hi hj) ht
  apply lt_trans _ h
  dsimp only [t]
  linarith

/-- After translation, the two gadget rows are farther than `d` from all old
columns as well as the two gadget columns. These rows and columns form a
deficient rectangle for the combined spectra. -/
theorem eventually_gadget_hall_rectangle {I : Type*} [Fintype I] (a b : I → ℂ) (t d : ℝ)
    (hfar : ∀ i ∈ gadgetSquare, ∀ j ∈ gadgetSquare, d < ‖gadgetSites t i - (-gadgetSites t j)‖) :
    ∀ᶠ s : ℝ in Filter.atTop, ∃ p q : Finset (I ⊕ Fin 3),
      Fintype.card (I ⊕ Fin 3) < p.card + q.card ∧
      ∀ i ∈ p, ∀ j ∈ q,
        d < ‖Sum.elim a (fun k ↦ gadgetSites t k + (s : ℂ)) i -
          Sum.elim b (fun k ↦ -gadgetSites t k + (s : ℂ)) j‖ := by
  classical
  have hcross : ∀ᶠ s : ℝ in Filter.atTop, ∀ i j, d < ‖(gadgetSites t i + (s : ℂ)) - b j‖ := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    filter_upwards [Filter.eventually_gt_atTop (d-(gadgetSites t i).re+(b j).re)] with s hs
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    linarith
  filter_upwards [hcross] with s hs
  refine ⟨(∅ : Finset I).disjSum gadgetSquare, (Finset.univ : Finset I).disjSum gadgetSquare, ?_, ?_⟩
  · have hsq : gadgetSquare.card = 2 := by decide
    simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      hsq]
    omega
  · rintro (i | i) hi (j | j) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.notMem_empty, Sum.elim_inl, Sum.elim_inr, add_sub_add_right_eq_sub] at *
    · exact hs i j
    · exact hfar i hi j hj

/-- A rectangle whose two cardinalities sum to more than the total forces every
permutation to use a pair in the rectangle. -/
theorem exists_far_match_of_rectangle {I : Type*} [Fintype I] (a b : I → ℂ) {d : ℝ}
    (p q : Finset I) (hsz : Fintype.card I < p.card+q.card)
    (hfar : ∀ i ∈ p, ∀ j ∈ q, d < ‖a i-b j‖) (σ : Equiv.Perm I) :
    ∃ i, d < ‖a i-b (σ i)‖ := by
  classical
  by_contra! h
  have hsub : p.image σ ⊆ qᶜ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_compl.mpr fun hj ↦ (hfar i hi (σ i) hj).not_ge (h i)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective] at hcard
  have := q.card_add_card_compl
  omega

end UnitaryOrbitAmplification.Krause
