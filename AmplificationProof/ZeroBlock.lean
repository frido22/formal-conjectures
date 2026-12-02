/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Overlap

/-! # Descent for a triple with a vanishing transition block -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ

private theorem other_two : ∀ z : Fin 3, ∃ s t : Fin 3, s ≠ z ∧ t ≠ z ∧ t ≠ s := by decide

private theorem all_three : ∀ z s t : Fin 3, s ≠ z → t ≠ z → t ≠ s →
    ∀ i, i = z ∨ i = s ∨ i = t := by decide

private theorem sum_three {M : Type*} [AddCommMonoid M] (f : Fin 3 → M)
    {z s t : Fin 3} (hs : s ≠ z) (ht : t ≠ z) (hts : t ≠ s) :
    ∑ i, f i = f z + f s + f t := by
  have hu : (Finset.univ : Finset (Fin 3)) = {z,s,t} := by
    ext i
    simpa only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
      using all_three z s t hs ht hts i
  rw [hu]
  simp [hs.symm, ht.symm, hts.symm, add_assoc]

private theorem off_diagonal_rows {I K : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] (W : unitaryGroup (I × K) ℂ) {j q : I} (hj : j ≠ q) :
    ∑ i, W.val.submatrix (Prod.mk j) (Prod.mk i) *
      (W.val.submatrix (Prod.mk q) (Prod.mk i))ᴴ = 0 := by
  ext l m
  have he := congrArg (fun M : Mat (I × K) ↦ M (j,l) (q,m)) W.property.2
  simpa [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, one_apply, hj] using he

private theorem aligned_nonneg {K : Type*} [Fintype K] (v : K → ℂ) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ (⟪(toLp 2 (s • v) : EuclideanSpace ℂ K), toLp 2 (t • v)⟫_ℂ).re := by
  let u : EuclideanSpace ℂ K := toLp 2 v
  change 0 ≤ (⟪(s : ℂ) • u, (t : ℂ) • u⟫_ℂ).re
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((t : ℂ) * ((s : ℂ) * (‖u‖ : ℂ) ^ 2)).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

private theorem zero_center_overlap (k : ℕ) [NeZero k] (W : unitaryGroup (Fin 3 × Fin k) ℂ)
    (z q : Fin 3) (hzero : W.val.submatrix (Prod.mk q) (Prod.mk z) = 0)
    (harms : ∀ i ≠ z, IsUnit (W.val.submatrix (Prod.mk q) (Prod.mk i))) :
    ∃ x : EuclideanSpace ℂ (Fin 3 × Fin k), x ≠ 0 ∧
      (∀ i j, i = z ∨ j = q → spectralOverlap W x i j = 0) ∧
      ∀ i j, 0 ≤ spectralOverlap W x i j := by
  obtain ⟨s, t, hs, ht, hts⟩ := other_two z
  let block (j i : Fin 3) := W.val.submatrix (Prod.mk j) (Prod.mk i)
  obtain ⟨B, hB⟩ := harms t ht
  let X : Mat (Fin k) := (↑B⁻¹ : Mat (Fin k)) * block q s
  have hBX : block q t * X = block q s := by
    change W.val.submatrix (Prod.mk q) (Prod.mk t) * _ = _
    rw [← hB]
    simp [X, ← mul_assoc]
  have hD (j : Fin 3) (hj : j ≠ q) : block j t = -(block j s * Xᴴ) := by
    have ho := off_diagonal_rows W hj
    change ∑ i, block j i * (block q i)ᴴ = 0 at ho
    rw [sum_three _ hs ht hts, show block q z = 0 from hzero] at ho
    simp only [conjTranspose_zero, mul_zero, zero_add] at ho
    apply eq_neg_of_add_eq_zero_right
    apply ((Matrix.isUnit_conjTranspose _).mpr (harms t ht)).mul_left_eq_zero.mp
    rw [add_mul, mul_assoc, ← Matrix.conjTranspose_mul, hBX]
    exact ho
  let H := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  let ev := H.eigenvalues (0 : Fin k)
  let v : Fin k → ℂ := ⇑(H.eigenvectorBasis (0 : Fin k))
  let w := -(X *ᵥ v)
  have hv : v ≠ 0 := (ofLp_eq_zero 2).ne.mpr (H.eigenvectorBasis.orthonormal.ne_zero 0)
  have hev : 0 ≤ ev := (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg 0
  have heig : (Xᴴ * X) *ᵥ v = ev • v := H.mulVec_eigenvectorBasis 0
  have hwq : block q t *ᵥ w = -(block q s *ᵥ v) := by
    rw [show w = -(X *ᵥ v) from rfl, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hBX]
  have hw (j : Fin 3) (hj : j ≠ q) : block j t *ᵥ w = ev • (block j s *ᵥ v) := by
    rw [hD j hj, show w = -(X *ᵥ v) from rfl, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg,
      ← Matrix.mulVec_mulVec, show Xᴴ *ᵥ (X *ᵥ v) = ev • v from (Matrix.mulVec_mulVec ..).trans heig, Matrix.mulVec_smul]
  let x : EuclideanSpace ℂ (Fin 3 × Fin k) := toLp 2 fun p ↦
    (if p.1 = s then v p.2 else 0) + (if p.1 = t then w p.2 else 0)
  have xs : (fun l ↦ x (s,l)) = v := by ext l; simp [x, hts.symm]
  have xt : (fun l ↦ x (t,l)) = w := by ext l; simp [x, hts]
  have xz : (fun l ↦ x (z,l)) = 0 := by ext l; simp [x, hs.symm, ht.symm]
  have hy (j : Fin 3) : (fun l ↦ (W.val *ᵥ x.ofLp) (j,l)) =
      block j s *ᵥ v + block j t *ᵥ w := by
    ext l
    simp [x, block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_add, mul_ite,
      Finset.sum_add_distrib]
  have yq : (fun l ↦ (W.val *ᵥ x.ofLp) (q,l)) = 0 := by rw [hy, hwq, add_neg_cancel]
  have yj (j : Fin 3) (hj : j ≠ q) : (fun l ↦ (W.val *ᵥ x.ofLp) (j,l)) =
      (1 + ev) • (block j s *ᵥ v) := by rw [hy, hw j hj, add_smul, one_smul]
  have hz (i j : Fin 3) (h : i = z ∨ j = q) : spectralOverlap W x i j = 0 := by
    rw [spectralOverlap_eq_block]
    rcases h with rfl | rfl
    · rw [xz]; simp
    · rw [yq]; simp
  refine ⟨x, ?_, hz, fun i j ↦ ?_⟩
  · intro hx
    apply hv
    rw [← xs, hx]; rfl
  by_cases hj : j = q
  · exact (hz i j (.inr hj)).ge
  rcases all_three z s t hs ht hts i with h | h | h <;> subst i
  · exact (hz z j (.inl rfl)).ge
  · rw [spectralOverlap_eq_block, xs, yj j hj]
    simpa only [one_smul] using aligned_nonneg (block j s *ᵥ v) 1 (1 + ev)
      zero_le_one (by positivity)
  · rw [spectralOverlap_eq_block, xt, show W.val.submatrix (Prod.mk j) (Prod.mk t) *ᵥ w = _
      from hw j hj, yj j hj]
    exact aligned_nonneg _ _ _ hev (by positivity)

/-- In order three, a single zero transition block suffices for descent to one copy. -/
theorem order_three_descent_of_zero_block (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) (i j : Fin 3)
    (hz : W.val.submatrix (Prod.mk j) (Prod.mk i) = 0) :
    ∃ U : unitaryGroup (Fin 3) ℂ, ‖spectralResidual a b U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  obtain ⟨U, hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
  refine ⟨U, ?_⟩
  rw [spectralResidual_eq a b U.val, norm_intertwiner, ← hU]
  by_contra! hgap
  obtain ⟨r, hfit, hbase⟩ := exists_between hgap
  obtain ⟨z, q, hfar, hb⟩ := order_three_eight_invertible_blocks k a b W hfit hbase
  have hc (h : i ≠ z ∨ j ≠ q) : False := by
    have hunit := hb i j h
    simp [hz] at hunit
  obtain rfl : i = z := by_contra fun h ↦ hc (.inl h)
  obtain rfl : j = q := by_contra fun h ↦ hc (.inr h)
  obtain ⟨x, hx, hzero, hnonneg⟩ := zero_center_overlap k W i j hz (fun l hl ↦ hb l j (.inl hl))
  obtain ⟨s, t, hneg⟩ := exists_negative_spectralOverlap a b W x hx hfit (fun s t hst ↦ by
    apply hzero
    by_contra! h
    exact hst.not_ge (hfar s h.1 t h.2))
  exact hneg.not_ge (hnonneg s t)

end UnitaryOrbitAmplification
