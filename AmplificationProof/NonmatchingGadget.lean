/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Krause

/-! # A strict matching obstruction for the three spectral sites -/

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
