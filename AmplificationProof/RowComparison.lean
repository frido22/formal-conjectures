/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Entrywise comparison with one unrestricted row -/

@[expose] public section

namespace Matrix

open WithLp
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem align_phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z * u = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  · refine ⟨(‖z‖ : ℂ) / z, ?_, ?_⟩
    · simp [norm_ne_zero_iff.mpr h]
    · field_simp

/-- If every row of `D` except possibly one has at most one nonzero entry, pointwise
domination of the entry magnitudes implies domination of the operator norm. -/
theorem opNorm_le_of_one_unrestricted_row (C D : Matrix ι ι ℂ) (i₀ : ι)
    (hrow : ∀ i ≠ i₀, ∃ j₀, ∀ j ≠ j₀, D i j = 0)
    (hentry : ∀ i j, ‖C i j‖ ≤ ‖D i j‖) : ‖C‖ ≤ ‖D‖ := by
  choose u hu hphase using fun j ↦ align_phase (D i₀ j)
  rw [← l2_opNorm_toEuclideanCLM (A := C)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ ι := toLp 2 fun j ↦ u j * (‖x j‖ : ℂ)
  have hyj (j) : ‖y j‖ = ‖x j‖ := by simp [y, hu]
  have hy : ‖y‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, hyj]
  have habs (i : ι) : ‖(D *ᵥ y.ofLp) i‖ = ∑ j, ‖D i j‖ * ‖x j‖ := by
    by_cases hi : i = i₀
    · subst i
      have heq : (D *ᵥ y.ofLp) i₀ = ((∑ j, ‖D i₀ j‖ * ‖x j‖ : ℝ) : ℂ) := by
        simp only [mulVec, dotProduct, y, ← mul_assoc, hphase, Complex.ofReal_sum,
          Complex.ofReal_mul]
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg (D i₀ j)) (norm_nonneg (x j)))]
    · obtain ⟨j, hj⟩ := hrow i hi
      have h₁ : (D *ᵥ y.ofLp) i = D i j * y j :=
        Finset.sum_eq_single j (fun l _ hl ↦ by simp [hj l hl]) (by simp)
      have h₂ : ∑ l, ‖D i l‖ * ‖x l‖ = ‖D i j‖ * ‖x j‖ :=
        Finset.sum_eq_single j (fun l _ hl ↦ by simp [hj l hl]) (by simp)
      rw [h₁, h₂, norm_mul, hyj]
  have hpoint (i) : ‖(C *ᵥ x.ofLp) i‖ ≤ ‖(D *ᵥ y.ofLp) i‖ := by
    rw [habs]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hentry i j) (norm_nonneg _))
  have hvec : ‖toEuclideanCLM (𝕜 := ℂ) C x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) D y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM]
    exact Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpoint i) 2)
  exact hvec.trans (by simpa only [l2_opNorm_toEuclideanCLM, hy] using (toEuclideanCLM (𝕜 := ℂ) D).le_opNorm y)


end Matrix
