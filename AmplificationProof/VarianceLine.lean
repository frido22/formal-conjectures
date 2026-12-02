/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SchurRectangle

/-! # A variance bound along a two-fiber Hall kernel -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem single_site_variance (k : ℕ) (a b : I → ℂ) (W : unitaryGroup (I × Fin k) ℂ)
    (i w : I) {D : ℝ} (hD : 0 ≤ D) (far : ∀ j ≠ w, D ≤ ‖a i - b j‖)
    (v : EuclideanSpace ℂ (I × Fin k)) :
    (D ^ 2 - ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ^ 2) * ‖sitePart i v‖ ^ 2 ≤
      (D ^ 2 - ‖b w - a i‖ ^ 2) * ‖sitePart w (Matrix.toEuclideanCLM (𝕜 := ℂ) W.val (sitePart i v))‖ ^ 2 := by
  let F := Matrix.toEuclideanCLM (𝕜 := ℂ) W.val
  let fiber (x : EuclideanSpace ℂ (I × Fin k)) (j : I) : EuclideanSpace ℂ (Fin k) :=
    toLp 2 fun l ↦ x (j, l)
  have norm_fiber (x : EuclideanSpace ℂ (I × Fin k)) (j : I) : ‖fiber x j‖ = ‖sitePart j x‖ := by
    simp [fiber, sitePart, EuclideanSpace.norm_eq, Fintype.sum_prod_type, apply_ite]
    conv_rhs => rw [Finset.sum_comm]
    simp
  have block : fiber (F (sitePart i v)) w =
      toLp 2 ((W.val.submatrix (Prod.mk w) (Prod.mk i)) *ᵥ (fiber v i).ofLp) := by
    ext l
    simp [F, fiber, sitePart, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite]
    rw [Finset.sum_comm]
    simp
  have bound := transition_energy_le a b W i w D (fun j hj ↦
    pow_le_pow_left₀ hD ((far j hj).trans_eq (norm_sub_rev _ _)) 2) (fiber v i)
  rw [← block, norm_fiber, norm_fiber] at bound
  dsimp only [F] at bound
  linarith only [bound]

/-- Two input fibers admit a joint unit vector which avoids the specified output
fiber. Its signed input difference controls the deficit in squared residual norm. -/
theorem exists_two_fiber_variance_line (k : ℕ) [NeZero k] (a b : I → ℂ)
    (W : unitaryGroup (I × Fin k) ℂ) (s t w : I) (hst : s ≠ t) {D : ℝ} (hD : 0 ≤ D)
    (far : ∀ j ≠ w, D ≤ ‖a s - b j‖ ∧ D ≤ ‖a t - b j‖) :
    ∃ v : EuclideanSpace ℂ (I × Fin k), ‖v‖ = 1 ∧
      (∀ p : I × Fin k, p.1 ≠ s → p.1 ≠ t → v p = 0) ∧
      (∀ l, (Matrix.toEuclideanCLM (𝕜 := ℂ) W.val v) (w, l) = 0) ∧
      4 * (D ^ 2 - ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ^ 2) ≤
        (2 * D ^ 2 - ‖b w - a s‖ ^ 2 - ‖b w - a t‖ ^ 2) *
          ‖sitePart w (Matrix.toEuclideanCLM (𝕜 := ℂ) W.val (sitePart s v - sitePart t v))‖ ^ 2 := by
  classical
  have : Nonempty I := ⟨s⟩
  have hsize : Fintype.card I < ({s, t} : Finset I).card + ({w}ᶜ : Finset I).card := by
    have hn := Fintype.card_pos (α := I)
    simp [hst, Finset.card_compl]
    omega
  obtain ⟨z, hz, hin, hout⟩ := Matrix.exists_vector_on_fibers W.val {s, t} {w}ᶜ hsize
  let x : EuclideanSpace ℂ (I × Fin k) := toLp 2 z
  have hne : x ≠ 0 := fun h ↦ hz (congrArg ofLp h)
  let v := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hunit : ‖v‖ = 1 := by simp [v, norm_smul, hne]
  have hsupp (p : I × Fin k) (hs : p.1 ≠ s) (ht : p.1 ≠ t) : v p = 0 := by
    simp [v, x, hin p.1 (by simp [hs, ht]) p.2]
  let G := Matrix.toEuclideanCLM (𝕜 := ℂ) W.val
  have hzero (l) : (G v) (w, l) = 0 := by
    have hw : (G x) (w, l) = 0 := hout w (by simp) l
    simp [v, hw]
  refine ⟨v, hunit, hsupp, hzero, ?_⟩
  have hsplit : sitePart s v + sitePart t v = v := by
    ext p
    by_cases hs : p.1 = s
    · simp [sitePart, hs, hst]
    by_cases ht : p.1 = t
    · simp [sitePart, ht, hst.symm]
    · simp [sitePart, hs, ht, hsupp p hs ht]
  have horth : ⟪sitePart s v, sitePart t v⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro p _
    by_cases h : p.1 = s <;> simp [sitePart, h, hst]
  have hmass : ‖sitePart s v‖ ^ 2 + ‖sitePart t v‖ ^ 2 = 1 := by
    simp only [sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
      hsplit, hunit, mul_one]
  let P : EuclideanSpace ℂ (I × Fin k) →ₗ[ℂ] EuclideanSpace ℂ (I × Fin k) :=
    { toFun := sitePart w
      map_add' := by
        intro x y
        ext p
        by_cases h : p.1 = w <;> simp [sitePart, h]
      map_smul' := by
        intro c x
        ext p
        by_cases h : p.1 = w <;> simp [sitePart, h] }
  let F := P.comp G.toLinearMap
  have hFzero : F v = 0 := by
    ext ⟨i, l⟩
    by_cases h : i = w
    · subst i
      simp [F, P, sitePart, hzero]
    · simp [F, P, sitePart, h]
  have hcancel : F (sitePart t v) = - F (sitePart s v) := by
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_add, hsplit, hFzero]
  have hdiff : F (sitePart s v - sitePart t v) = (2 : ℂ) • F (sitePart s v) := by
    rw [map_sub, hcancel, sub_neg_eq_add, two_smul]
  have hdiff_norm : ‖F (sitePart s v - sitePart t v)‖ ^ 2 = 4 * ‖F (sitePart s v)‖ ^ 2 := by
    rw [hdiff, norm_smul, mul_pow]
    norm_num
  have hs := single_site_variance k a b W s w hD (fun j hj ↦ (far j hj).1) v
  have ht := single_site_variance k a b W t w hD (fun j hj ↦ (far j hj).2) v
  change _ ≤ _ * ‖F (sitePart s v)‖ ^ 2 at hs
  change _ ≤ _ * ‖F (sitePart t v)‖ ^ 2 at ht
  rw [hcancel, norm_neg] at ht
  have bound := add_le_add hs ht
  rw [← mul_add, hmass, mul_one] at bound
  change _ ≤ _ * ‖F (sitePart s v - sitePart t v)‖ ^ 2
  rw [hdiff_norm]
  linarith only [bound]

end UnitaryOrbitAmplification
