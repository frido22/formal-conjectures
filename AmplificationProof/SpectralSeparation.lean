/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

/-! # Spectral counts for a unitary comparison of two diagonal matrices -/

@[expose] public section

namespace Matrix

open WithLp
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "op" => toEuclideanCLM (n := ι) (𝕜 := ℂ)

private theorem diagonal_norm_le (a : ι → ℂ) (x : EuclideanSpace ℂ ι) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, x i ≠ 0 → ‖a i‖ ≤ R) :
    ‖op (diagonal a) x‖ ≤ R * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, mulVec_diagonal, norm_mul,
    mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i hi) _) (sq_nonneg _)

/-- Lower bound on the diagonal action when all occupied coordinates lie outside a disk. -/
theorem le_diagonal_norm_on_support (a : ι → ℂ) (x : EuclideanSpace ℂ ι) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, x i ≠ 0 → R ≤ ‖a i‖) :
    R * ‖x‖ ≤ ‖op (diagonal a) x‖ := by
  apply (sq_le_sq₀ (mul_nonneg hR (norm_nonneg _)) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, mulVec_diagonal, norm_mul,
    mul_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR (h i hi) _) (sq_nonneg _)

/-- A strict unitary fit excludes a nonzero vector supported inside the inner disk whose image lies outside the outer disk. -/
theorem zero_of_disk_separation (a b : ι → ℂ) (U : unitaryGroup ι ℂ)
    (z : ℂ) {R r : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℂ ι)
    (ha : ∀ i, x i ≠ 0 → ‖a i - z‖ ≤ R)
    (hb : ∀ j, (U.val *ᵥ x.ofLp) j ≠ 0 → R + r ≤ ‖b j - z‖)
    (hfit : ‖diagonal b * U.val - U.val * diagonal a‖ < r) : x = 0 := by
  let y := op (U : Matrix ι ι ℂ) x
  have hu (v : EuclideanSpace ℂ ι) : ‖op (U : Matrix ι ι ℂ) v‖ = ‖v‖ :=
    (op (U : Matrix ι ι ℂ)).norm_map_of_mem_unitary
      (Unitary.map_mem op U.property) v
  have hy : ‖y‖ = ‖x‖ := hu x
  have ha' := diagonal_norm_le (fun i ↦ a i - z) x hR ha
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hfit
  have hb' := le_diagonal_norm_on_support (fun i ↦ b i - z) y (add_nonneg hR hr.le) hb
  let D := diagonal b * (U : Matrix ι ι ℂ) - U * diagonal a
  have hid : diagonal (fun i ↦ b i - z) * (U : Matrix ι ι ℂ) -
      U * diagonal (fun i ↦ a i - z) = D := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, D]
    ring
  have hz : op (diagonal (fun i ↦ b i - z)) y -
      op (U : Matrix ι ι ℂ) (op (diagonal (fun i ↦ a i - z)) x) =
      op D x := by
    rw [← hid, map_sub, map_mul, map_mul]
    rfl
  have hD := (op D).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at hD
  have htri := norm_sub_norm_le (op (diagonal (fun i ↦ b i - z)) y)
      (op (U : Matrix ι ι ℂ) (op (diagonal (fun i ↦ a i - z)) x))
  rw [hu, hz] at htri
  rw [hy] at hb'
  by_contra hx
  have hstrict := mul_lt_mul_of_pos_right hfit (norm_pos_iff.mpr hx)
  change ‖D‖ * ‖x‖ < r * ‖x‖ at hstrict
  nlinarith only [ha', hb', htri, hD, hstrict]

private def extendCoordinates (s : Finset ι) : (s → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x i := if h : i ∈ s then x ⟨i, h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' c x := by ext i; by_cases h : i ∈ s <;> simp [h]

/-- If the input sites in `s` lie inside a disk of radius `R`, and the output sites
outside `t` are at distance at least `R + r` from the same center, an error below `r`
forces at least as many output coordinates in `t` as input coordinates in `s`. -/
theorem card_le_of_disk_separation (a b : ι → ℂ) (U : unitaryGroup ι ℂ) (s t : Finset ι)
    (z : ℂ) {R r : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i ∈ s, ‖a i - z‖ ≤ R) (hb : ∀ i ∉ t, R + r ≤ ‖b i - z‖)
    (hfit : ‖diagonal b * (U : Matrix ι ι ℂ) - U * diagonal a‖ < r) :
    s.card ≤ t.card := by
  classical
  let F := ((LinearMap.funLeft ℂ ℂ (Subtype.val : t → ι)).comp
    (U.val.mulVecLin.comp (extendCoordinates s)))
  suffices hF : Function.Injective F by
    simpa using LinearMap.finrank_le_finrank_of_injective hF
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  let x : EuclideanSpace ℂ ι := toLp 2 (extendCoordinates s v)
  have hx : x = 0 := zero_of_disk_separation a b U z hR x
    (fun i hi ↦ ha i (by by_contra h; exact hi (by simp [x, extendCoordinates, h])))
    (fun i hi ↦ hb i (fun hit ↦ hi (congrFun hv ⟨i, hit⟩))) hfit
  funext i
  simpa [x, extendCoordinates, i.property] using congrArg (fun w : EuclideanSpace ℂ ι ↦ w i.val) hx

end Matrix
