/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent
public import AmplificationProof.RowComparison

/-! # Transition blocks in the first unresolved matrix order -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

private theorem third_index : ∀ x y : Fin 3, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y := by decide

private theorem exhaust_three : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y →
    ∀ v, v = x ∨ v = y ∨ v = z := by decide

private theorem nonzero_on_square (a b : Fin 3 → ℂ) (i₀ j₀ : Fin 3) (Z : Mat (Fin 3))
    {r : ℝ} (hn : ‖Z‖ = 1) (hz : ∀ i j, i = j₀ ∨ j = i₀ → Z i j = 0)
    (hfar : ∀ i ≠ i₀, ∀ j ≠ j₀, r ≤ ‖a i - b j‖) (hfit : ‖spectralResidual a b Z‖ < r)
    (i j : Fin 3) (hi : i ≠ i₀) (hj : j ≠ j₀) : Z j i ≠ 0 := by
  intro hmiss
  obtain ⟨i', hi'₀, hi'i⟩ := third_index i₀ i hi.symm
  obtain ⟨j', hj'₀, hj'j⟩ := third_index j₀ j hj.symm
  have hrow (w : Fin 3) (hw : w ≠ j') : ∃ v₀, ∀ v ≠ v₀, spectralResidual a b Z w v = 0 := by
    refine ⟨i', fun v hv ↦ ?_⟩
    suffices Z w v = 0 by simp [spectralResidual, this]
    rcases exhaust_three j₀ j j' hj.symm hj'₀ hj'j w with h | h | h
    · exact hz w v (.inl h)
    · rcases exhaust_three i₀ i i' hi.symm hi'₀ hi'i v with h' | h' | h'
      · exact hz w v (.inr h')
      · rwa [h, h']
      · exact (hv h').elim
    · exact (hw h).elim
  have hr := (norm_nonneg _).trans hfit.le
  have he (u v : Fin 3) : ‖((r : ℂ) • Z) u v‖ ≤ ‖spectralResidual a b Z u v‖ := by
    change ‖(r : ℂ) * Z u v‖ ≤ ‖(b u - a v) * Z u v‖
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    by_cases h : u = j₀ ∨ v = i₀
    · simp [hz u v h]
    · rw [not_or] at h
      have hvu := hfar v h.2 u h.1
      rw [norm_sub_rev] at hvu
      exact mul_le_mul_of_nonneg_right hvu (norm_nonneg _)
  have h := Matrix.opNorm_le_of_one_unrestricted_row _ _ j' hrow he
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hn, mul_one] at h
  exact hfit.not_ge h

/-- A strict improvement for triples forces eight of the nine transition blocks
of the amplified unitary to be invertible. The exceptional position is the one
outside both sides of the forbidden square. -/
theorem order_three_eight_invertible_blocks (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) {r : ℝ}
    (hW : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ i₀ j₀ : Fin 3, (∀ i ≠ i₀, ∀ j ≠ j₀, r ≤ ‖a i - b j‖) ∧
      ∀ i j, i ≠ i₀ ∨ j ≠ j₀ → IsUnit (W.val.submatrix (Prod.mk j) (Prod.mk i)) := by
  obtain ⟨i₀, j₀, hfar, hcol, hrow⟩ := order_three_invertible_arms k a b W hW hunfit
  let block (j i : Fin 3) := W.val.submatrix (Prod.mk j) (Prod.mk i)
  have inner (i j : Fin 3) (hi : i ≠ i₀) (hj : j ≠ j₀) : IsUnit (block j i) := by
    by_contra hsing
    have hk : ∃ v : Fin k → ℂ, (block j i) *ᵥ v = 0 ∧ v ≠ 0 := by
      by_contra! hker
      have hker' : Function.Injective (block j i).mulVecLin :=
        LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
      exact hsing (Matrix.mulVec_injective_iff_isUnit.mp hker')
    obtain ⟨v, hv, hne⟩ := hk
    obtain ⟨i', hi'₀, hi'i⟩ := third_index i₀ i hi.symm
    obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (hcol i' hi'₀) (-((block j₀ i) *ᵥ v))
    let x (p : Fin 3 × Fin k) := (if p.1 = i then v p.2 else 0) + (if p.1 = i' then w p.2 else 0)
    have hx (l) : x (i,l) = v l := by simp [x, Ne.symm hi'i]
    have hx₀ (l) : x (i₀,l) = 0 := by simp [x, Ne.symm hi, Ne.symm hi'₀]
    have hy₀ (l) : (W.val *ᵥ x) (j₀,l) = 0 := by
      have heq : (W.val *ᵥ x) (j₀,l) = ((block j₀ i) *ᵥ v) l + ((block j₀ i') *ᵥ w) l := by
        simp [x, block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_add, mul_ite, Finset.sum_add_distrib]
      rw [heq, show (block j₀ i') *ᵥ w = _ from hw]
      simp
    have hxne : x ≠ 0 := by
      intro h
      exact hne (funext fun l ↦ (hx l).symm.trans (congrFun h (i,l)))
    have hlen : Matrix.fiberLengths x i ≠ 0 := fun h ↦ hne (funext fun l ↦
      (hx l).symm.trans ((Matrix.fiberLengths_eq_zero x i).mp h l))
    obtain ⟨Z, hn, hz, hzero, hres⟩ := Matrix.exists_supported_compression a b W
      ({i₀}ᶜ : Finset (Fin 3)) ({j₀}ᶜ : Finset (Fin 3)) x hxne
      (fun t ht ↦ by
        have he : t = i₀ := by simpa using ht
        rw [he]; exact hx₀)
      (fun t ht ↦ by
        have he : t = j₀ := by simpa using ht
        rw [he]; exact hy₀)
    have hgood : ‖spectralResidual a b Z‖ < r := by
      rw [spectralResidual_eq] at hW ⊢
      exact hres.trans_lt hW
    exact nonzero_on_square a b i₀ j₀ Z hn (fun u t h ↦ hz u t (by simpa using h)) hfar hgood i j hi hj
      (hzero j i hlen (by simpa only [hx] using hv))
  refine ⟨i₀, j₀, hfar, fun i j h ↦ ?_⟩
  by_cases hi : i = i₀
  · subst i
    exact hrow j (by simpa using h)
  · by_cases hj : j = j₀
    · subst j
      exact hcol i hi
    · exact inner i j hi hj

/-- For arbitrary complex triples, two singular transition blocks suffice to descend an
amplified unitary to a single-copy unitary with at most the same error. -/
theorem order_three_descent_of_two_singular_blocks (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) (p q : Fin 3 × Fin 3) (hpq : p ≠ q)
    (hp : ¬IsUnit (W.val.submatrix (Prod.mk p.2) (Prod.mk p.1)))
    (hq : ¬IsUnit (W.val.submatrix (Prod.mk q.2) (Prod.mk q.1))) :
    ∃ U : unitaryGroup (Fin 3) ℂ, ‖spectralResidual a b U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  obtain ⟨U, hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
  refine ⟨U, ?_⟩
  rw [spectralResidual_eq a b U.val, norm_intertwiner, ← hU]
  by_contra! hgap
  obtain ⟨r, hr, hr'⟩ := exists_between hgap
  obtain ⟨i₀, j₀, _, hb⟩ := order_three_eight_invertible_blocks k a b W hr hr'
  have only (s : Fin 3 × Fin 3) (hs : ¬IsUnit (W.val.submatrix (Prod.mk s.2) (Prod.mk s.1))) :
      s = (i₀, j₀) := by
    apply Prod.ext
    · by_contra h
      exact hs (hb _ _ (.inl h))
    · by_contra h
      exact hs (hb _ _ (.inr h))
  exact hpq ((only p hp).trans (only q hq).symm)


end UnitaryOrbitAmplification
