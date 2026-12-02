/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Interpolation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Rank-one changes to a Hermitian pencil at a fixed cutoff -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J I : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A Hermitian rank-one change perpendicular to the frame preserves every contact equation. -/
theorem rankOne_update_preserves_frame (S : Mat J) (hS : S.IsHermitian)
    (T : Matrix J I ℂ) (u : Matrix J Unit ℂ) (hu : uᴴ*T = 0) (t : ℝ) :
    (S + t • (u*uᴴ)).IsHermitian ∧ (S+t • (u*uᴴ))*T = S*T := by
  constructor
  · exact hS.add ((isHermitian_mul_conjTranspose_self u).smul (isSelfAdjoint_iff.mpr (star_trivial t)))
  · simp [Matrix.add_mul, Matrix.mul_assoc, hu]

/-- Along a rank-one change, the determinant at a fixed spectral cutoff is affine
in the parameter. This formula includes singular starting matrices. -/
theorem det_rankOne_affine (A : Mat J) (u : Matrix J Unit ℂ) (t : ℂ) :
    (A+t • (u*uᴴ)).det = A.det + t*((A+u*uᴴ).det-A.det) := by
  let F (s : ℂ) := fromBlocks (1 : Mat Unit) (-(s • uᴴ)) u A
  let i : Unit ⊕ J := .inl ()
  have hdet (s : ℂ) : (F s).det = (A+s • (u*uᴴ)).det := by
    simp [F, det_fromBlocks_one₁₁, Matrix.mul_neg, Matrix.mul_smul]
  have hrow : F t = (F 0).updateRow i ((1-t) • (F 0 i) + t • (F 1 i)) := by
    ext (⟨⟩ | j) (⟨⟩ | k) <;> simp [F, i, Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply]
  have hone : (F 0).updateRow i (F 1 i) = F 1 := by
    ext (⟨⟩ | j) (⟨⟩ | k) <;> simp [F, i, Matrix.updateRow_apply]
  rw [← hdet, hrow, det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    updateRow_eq_self, hone, hdet, hdet]
  simp only [zero_smul, one_smul, add_zero]
  ring

/-- A site which starts away from the cutoff can meet it at most once during
one rank-one change. -/
theorem rankOne_cutoff_unique (A : Mat J) (u : Matrix J Unit ℂ) (hA : A.det ≠ 0)
    {s t : ℂ} (hs : (A+s • (u*uᴴ)).det = 0) (ht : (A+t • (u*uᴴ)).det = 0) : s = t := by
  rw [det_rankOne_affine] at hs ht
  have hc : (s-t)*((A+u*uᴴ).det-A.det) = 0 := by linear_combination hs-ht
  rcases mul_eq_zero.mp hc with h | h
  · exact sub_eq_zero.mp h
  · exact (hA (by simpa [h] using hs)).elim

/-- For a finite list of shifted sites away from their cutoffs, two determinants
per site give a finite list containing every crossing parameter for this update. -/
theorem rankOne_cutoff_candidates [Fintype I] (A : I → Mat J) (u : Matrix J Unit ℂ)
    (hA : ∀ i, (A i).det ≠ 0) :
    ∃ E : Finset ℂ, E.card ≤ Fintype.card I ∧
      ∀ (t : ℂ) (i : I), (A i+t • (u*uᴴ)).det = 0 → t ∈ E := by
  classical
  let b (i : I) := (A i+u*uᴴ).det - (A i).det
  let x (i : I) := -(A i).det / b i
  refine ⟨Finset.univ.image x, (Finset.card_image_le.trans (by simp)), ?_⟩
  intro t i ht
  rw [det_rankOne_affine] at ht
  change (A i).det + t * b i = 0 at ht
  have hb : b i ≠ 0 := fun h ↦ hA i (by simpa only [h, mul_zero, add_zero] using ht)
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_univ _, (div_eq_iff hb).mpr ?_⟩
  linear_combination -ht

/-- Each ordered eigenvalue is continuous along a continuous Hermitian path. -/
theorem continuous_ordered_eigenvalue [Nonempty J] (M : ℝ → Mat J)
    (hM : ∀ s, (M s).IsHermitian) (hc : Continuous M) (i : Fin (Fintype.card J)) :
    Continuous (fun s ↦ (hM s).eigenvalues₀ i) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.continuousAt_iff.mpr
  intro e he
  obtain ⟨d, hd, hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := s)) e he
  refine ⟨d, hd, fun {t} ht ↦ ?_⟩
  have hx := abs_eigenvalue_sub_le_orbitDist _ _ (hM t) (hM s) i
  have hy : orbitDist (M t) (M s) ≤ ‖M t-M s‖ := by simpa using orbitDist_le (M t) (M s) 1
  rw [Real.dist_eq]
  exact (hx.trans hy).trans_lt ((dist_eq_norm (M t) (M s)) ▸ hδ ht)

private theorem det_zero_of_ordered_zero {M : Mat J} (hM : M.IsHermitian)
    (i : Fin (Fintype.card J)) (h : hM.eigenvalues₀ i = 0) : M.det = 0 := by
  let e : Fin (Fintype.card J) ≃ J := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : hM.eigenvalues (e i) = 0 := by
    simpa only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] using h
  rw [hM.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ (e i)) (by simp [he])

/-- Between successive singular parameters the strict negative eigenvalue count
of a continuous Hermitian path is constant. Shift the matrix by the desired
cutoff before applying this lemma. -/
theorem count_constant_between_crossings [Nonempty J] (M : ℝ → Mat J)
    (hM : ∀ s, (M s).IsHermitian) (hc : Continuous M) {s t : ℝ} (hst : s ≤ t)
    (hreg : ∀ w ∈ Set.Icc s t, (M w).det ≠ 0) :
    (Finset.univ.filter fun i ↦ (hM s).eigenvalues₀ i < 0).card =
      (Finset.univ.filter fun i ↦ (hM t).eigenvalues₀ i < 0).card := by
  congr 1
  apply Finset.filter_congr
  intro i _
  let f (w : ℝ) := (hM w).eigenvalues₀ i
  have hcont := (continuous_ordered_eigenvalue M hM hc i).continuousOn (s := Set.Icc s t)
  have hne (w) (hw : w ∈ Set.Icc s t) : f w ≠ 0 :=
    fun hz ↦ hreg w hw (det_zero_of_ordered_zero (hM w) i hz)
  change f s < 0 ↔ f t < 0
  constructor
  · intro hs
    by_contra! ht
    obtain ⟨w, hw, hz⟩ := intermediate_value_Icc hst hcont (show 0 ∈ Set.Icc (f s) (f t) from ⟨hs.le, ht⟩)
    exact hne w hw hz
  · intro ht
    by_contra! hs
    obtain ⟨w, hw, hz⟩ := intermediate_value_Icc' hst hcont (show 0 ∈ Set.Icc (f t) (f s) from ⟨ht.le, hs⟩)
    exact hne w hw hz

end UnitaryOrbitAmplification
