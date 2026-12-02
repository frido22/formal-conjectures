/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia
public import AmplificationProof.Separation

/-! # Inertia of differences between shifted spin sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

private def spinPart (m : ℕ) (z : ℂ) : Mat (Fin m ⊕ Fin m) :=
  z • spinUpper m + (z • spinUpper m)ᴴ

private theorem spinPart_roots (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (spinPart m z).charpoly.roots =
      m • ({(‖z‖ : ℂ)} : Multiset ℂ) + m • ({-(‖z‖ : ℂ)} : Multiset ℂ) := by
  let C := scalar (Fin m) (α := ℂ)
  let r : ℂ := ‖z‖
  let c := r/z
  have hc : c*z = r := div_mul_cancel₀ _ hz
  have hs : r*r = star z*z := by
    change (‖z‖ : ℂ) * (‖z‖ : ℂ) = (starRingEnd ℂ) z*z
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two]
  have hc' : r*c = star z := by
    apply mul_right_cancel₀ hz
    rw [mul_assoc, hc, hs]
  let U : Mat (Fin m ⊕ Fin m) := fromBlocks 1 0 (C c) 1
  let V : Mat (Fin m ⊕ Fin m) := fromBlocks 0 (C z) (C (star z)) (C (-r))
  have he : spinPart m z = fromBlocks (0 : Mat (Fin m)) (C z) (C (star z)) 0 := by
    ext (i | i) (j | j) <;> simp [spinPart, spinUpper, C, scalar_apply, diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have h₁ : U*V = spinPart m z := by
    rw [he]
    simp only [U, V, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero, ← map_mul, hc, map_neg, add_neg_cancel]
  have h₂ : V*U = fromBlocks (C r) (C z) 0 (C (-r)) := by
    simp only [U, V, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add,
      ← map_mul, mul_comm z c, hc, neg_mul, hc',
      map_neg, add_neg_cancel]
  rw [← h₁, charpoly_mul_comm, h₂, charpoly_fromBlocks_zero₂₁,
    Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)]
  simp [C, scalar_apply, charpoly_diagonal, Polynomial.roots_pow, r]

private theorem spinPart_stable {m : ℕ} [NeZero m] (z : ℂ) (A : Mat (Fin m ⊕ Fin m))
    (hA : A.IsHermitian) (h : ‖A - spinPart m z‖ < ‖z‖) :
    A.charpoly.roots.countP (fun w ↦ w.re < 0) = m := by
  let H := spinPart m z
  have hH : H.IsHermitian := isHermitian_add_transpose_self _
  have hz : 0 < ‖z‖ := (norm_nonneg _).trans_lt h
  have hr := spinPart_roots m z (norm_pos_iff.mp hz)
  change H.charpoly.roots = _ at hr
  have hs (i : Fin (Fintype.card (Fin m ⊕ Fin m))) :
      hH.eigenvalues₀ i = ‖z‖ ∨ hH.eigenvalues₀ i = -‖z‖ := by
    have he : ((hH.eigenvalues₀ i : ℝ) : ℂ) ∈ H.charpoly.roots := by
      rw [hH.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rw [hr, Multiset.mem_add] at he
    rcases he with he | he
    · exact Or.inl (Complex.ofReal_injective (Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul he)))
    · exact Or.inr (Complex.ofReal_injective (by
        simpa only [Complex.ofReal_neg] using Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul he)))
  have he : A.charpoly.roots.countP (fun w ↦ w.re < 0) = H.charpoly.roots.countP (fun w ↦ w.re < 0) := by
    rw [hA.roots_charpoly_eq_eigenvalues₀, hH.roots_charpoly_eq_eigenvalues₀,
      Multiset.countP_map, Multiset.countP_map]
    change (Finset.univ.filter fun i ↦ hA.eigenvalues₀ i < 0).card = (Finset.univ.filter fun i ↦ hH.eigenvalues₀ i < 0).card
    congr 1
    apply Finset.filter_congr
    intro i _
    have hdist : orbitDist A H ≤ ‖A-H‖ := by simpa using orbitDist_le A H 1
    have hi := abs_lt.mp (((abs_eigenvalue_sub_le_orbitDist A H hA hH i).trans hdist).trans_lt h)
    rcases hs i with hi' | hi' <;> rw [hi'] <;> constructor <;> intro _ <;> linarith
  rw [he, hr, Multiset.countP_add, Multiset.countP_nsmul, Multiset.countP_nsmul]
  simp [← Multiset.cons_zero, hz, hz.not_gt]

/-- The difference of two perturbed spin sites has exactly one negative eigenvalue per
auxiliary copy when their separation exceeds the cutoff difference and both errors.
The common auxiliary matrix is arbitrary. -/
theorem perturbed_shiftedSite_negativeCount {m : ℕ} [NeZero m] (S E F : Mat (Fin m ⊕ Fin m))
    (z w : ℂ) (t u : ℝ) (hE : E.IsHermitian) (hF : F.IsHermitian)
    (hgap : |t-u| + ‖E‖ + ‖F‖ < ‖z-w‖) :
    negativeCount ((shiftedSite S z t + E) - (shiftedSite S w u + F)) = m := by
  let H := spinPart m (z-w)
  let R := scalar (Fin m ⊕ Fin m) ((t-u : ℝ) : ℂ)
  have he : (shiftedSite S z t + E) - (shiftedSite S w u + F) = H-R+(E-F) := by
    simp only [shiftedSite, H, spinPart, R, Complex.ofReal_sub, map_sub, sub_smul, conjTranspose_sub]
    abel
  have hH : H.IsHermitian := isHermitian_add_transpose_self _
  have hR : R.IsHermitian := by
    dsimp only [R]
    rw [scalar_apply, isHermitian_diagonal_iff]
    simp [IsSelfAdjoint]
  have hnorm : ‖R‖ = |t-u| := by
    have hR' : R = ((t-u : ℝ) : ℂ) • (1 : Mat (Fin m ⊕ Fin m)) := by
      ext i j
      by_cases h : i=j <;> simp [R, scalar_apply, h]
    rw [hR', norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [he]
  apply spinPart_stable (z-w) _ ((hH.sub hR).add (hE.sub hF))
  change ‖H-R+(E-F)-H‖ < _
  rw [show H-R+(E-F)-H = -R+(E-F) by abel]
  exact (norm_add_le _ _).trans_lt (by rw [norm_neg, hnorm]; linarith only [norm_sub_le E F, hgap])

/-- Both orientations have negative index `m`, so the two strictly signed
eigenspaces each have dimension `m`. -/
theorem shiftedSite_balanced_inertia {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (z w : ℂ) (t u : ℝ) (hgap : |t-u| < ‖z-w‖) :
    negativeCount (shiftedSite S z t - shiftedSite S w u) = m ∧
    negativeCount (shiftedSite S w u - shiftedSite S z t) = m := by
  constructor
  · simpa using perturbed_shiftedSite_negativeCount S 0 0 z w t u isHermitian_zero isHermitian_zero
      (by simpa using hgap)
  · simpa using perturbed_shiftedSite_negativeCount S 0 0 w z u t isHermitian_zero isHermitian_zero
      (by simpa only [norm_zero, add_zero, abs_sub_comm u t, norm_sub_rev w z] using hgap)

/-- A single positive perturbation radius works for every same-family pair of
distinct sites and every cross pair in the given rectangle. -/
theorem exists_uniform_spin_margin {I : Type*} [Fintype I] (a b : I → ℂ) (s t : Finset I)
    (lo hi : ℝ) (ha : Function.Injective a) (hb : Function.Injective b)
    (hfar : ∀ i ∈ s, ∀ j ∈ t, |hi-lo| < ‖a i-b j‖) :
    ∃ η : ℝ, 0 < η ∧ (∀ i j, i ≠ j → 2*η < ‖a i-a j‖) ∧
      (∀ i j, i ≠ j → 2*η < ‖b i-b j‖) ∧
      ∀ i ∈ s, ∀ j ∈ t, |hi-lo|+2*η < ‖a i-b j‖ := by
  classical
  have small (d : ℝ) (hd : 0 < d) : ∀ᶠ x in nhds (0 : ℝ), 2*x < d := by
    exact (show Continuous (fun x : ℝ ↦ 2*x) by fun_prop).continuousAt.eventually_lt continuousAt_const
      (by simpa using hd)
  have one (f : I → ℂ) (hf : Function.Injective f) :
      ∀ᶠ x in nhds (0 : ℝ), ∀ i j, i ≠ j → 2*x < ‖f i-f j‖ := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases h : i = j
    · simp [h]
    · filter_upwards [small _ (norm_pos_iff.mpr (sub_ne_zero.mpr (hf.ne h)))] with x hx
      exact fun _ ↦ hx
  have rect : ∀ᶠ x in nhds (0 : ℝ), ∀ i j, i ∈ s ∧ j ∈ t → |hi-lo|+2*x < ‖a i-b j‖ := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    by_cases h : i ∈ s ∧ j ∈ t
    · filter_upwards [small _ (sub_pos.mpr (hfar i h.1 j h.2))] with x hx
      exact fun _ ↦ by linarith
    · simp [h]
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (((one a ha).and (one b hb)).and rect)
  have hx : dist (δ/2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨⟨HA, HB⟩, HC⟩ := H hx
  exact ⟨δ/2, by positivity, HA, HB, fun i hi' j hj ↦ HC i j ⟨hi', hj⟩⟩

end UnitaryOrbitAmplification
