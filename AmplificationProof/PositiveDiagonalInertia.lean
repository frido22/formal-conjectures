/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.StationaryPencilCalibration

/-! # Strict and weak inertia under positive diagonal congruence -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Strict and weak inertia are constant on a continuous path of Hermitian matrices
whose rank is constant. -/
theorem inertia_constant_rank_path (M : ℝ → Mat I) (hm : ∀ t, (M t).IsHermitian)
    (hc : Continuous M) (hr : ∀ t, (M t).rank = (M 0).rank) (s t : ℝ) :
    negativeCount (M s) = negativeCount (M t) ∧ nonpositiveCount (M s) = nonpositiveCount (M t) := by
  let f (v : ℝ) := (negativeCount (M v), nonpositiveCount (M v))
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro v
    have he : ∀ᶠ w in 𝓝 v, ∀ i, (hm v).eigenvalues i ≠ 0 → ‖M w-M v‖ < |(hm v).eigenvalues i| := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases h : (hm v).eigenvalues i = 0
      · exact Eventually.of_forall (by simp [h])
      have hnorm : Continuous (fun w ↦ ‖M w-M v‖) := (hc.sub continuous_const).norm
      exact (hnorm.continuousAt.eventually_lt continuousAt_const
        (by simpa using (abs_pos.mpr h))).mono (fun _ hw _ ↦ hw)
    filter_upwards [he] with w hw
    exact Prod.ext_iff.mpr (inertia_eq_of_nonzero_gap_of_rank_le (M v) (M w) (hm v) (hm w)
      (by rw [hr w, hr v]) hw)
  exact Prod.ext_iff.mp (hl.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ s) (Set.mem_univ t))

/-- Multiplying the rows and columns by the same strictly positive weights preserves
the two inertia counts, including when the Hermitian matrix is singular. -/
theorem inertia_positive_diagonal_congruence (H : Mat I) (hH : H.IsHermitian) (d : I → ℝ)
    (hd : ∀ i, 0 < d i) :
    let D := diagonal fun i ↦ (d i : ℂ)
    negativeCount (D*H*D) = negativeCount H ∧ nonpositiveCount (D*H*D) = nonpositiveCount H := by
  let G (v : ℝ) : Mat I := diagonal fun i ↦ ((d i ^ v : ℝ) : ℂ)
  have herm (v : ℝ) : (G v).IsHermitian := isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]
  have nz (v : ℝ) : (G v).det ≠ 0 := by
    change (diagonal (fun i ↦ ((d i ^ v : ℝ) : ℂ))).det ≠ 0
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hd i) v).ne'
  have cont : Continuous G := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simpa only [G, diagonal_apply_eq, Function.comp_def] using
        Complex.continuous_ofReal.comp (Real.continuous_const_rpow (hd i).ne')
    · simpa only [G, diagonal_apply_ne _ hij] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
  let F (v : ℝ) := G v * H * G v
  have hf (v : ℝ) : (F v).IsHermitian := by
    simpa only [F, (herm v).eq] using isHermitian_conjTranspose_mul_mul (G v) hH
  have rank (v : ℝ) : (F v).rank = H.rank := by
    change (G v * H * G v).rank = H.rank
    rw [rank_mul_eq_left_of_det_ne_zero _ _ (nz v), rank_mul_eq_right_of_det_ne_zero _ _ (nz v)]
  have h := inertia_constant_rank_path F hf ((cont.mul continuous_const).mul cont)
    (fun v ↦ (rank v).trans (rank 0).symm) 1 0
  simpa [F, G] using h

end UnitaryOrbitAmplification
