/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Comparing strict and weak inertia at a common cutoff -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

private noncomputable def spectralCoordinates {A : Mat J} (hA : A.IsHermitian) :=
  hA.eigenvectorUnitary.valᴴ.mulVecLin

private noncomputable def quadraticValue (A : Mat J) (x : J → ℂ) : ℝ :=
  (star x ⬝ᵥ (A *ᵥ x)).re

private theorem quadraticValue_eq {A : Mat J} (hA : A.IsHermitian) (x : J → ℂ) :
    quadraticValue A x = ∑ i, hA.eigenvalues i * ‖spectralCoordinates hA x i‖^2 := by
  let U := hA.eigenvectorUnitary.val
  let D := diagonal (fun i ↦ (hA.eigenvalues i : ℂ))
  have ha : A = U*D*Uᴴ := hA.spectral_theorem
  have hterm (t : ℝ) (z : ℂ) : (star z * ((t : ℂ)*z)).re = t * ‖z‖^2 := by
    rw [show star z * ((t : ℂ)*z) = (t:ℂ)*(star z*z) by ring, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]
  change (star x ⬝ᵥ (A *ᵥ x)).re = _
  calc
    _ = (star x ⬝ᵥ ((U*D*Uᴴ) *ᵥ x)).re := by rw [← ha]
    _ = (star (Uᴴ *ᵥ x) ⬝ᵥ (D *ᵥ (Uᴴ *ᵥ x))).re := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
    _ = _ := by
      simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply, Complex.re_sum, hterm]
      rfl

private theorem spectralCoordinates_ne_zero {A : Mat J} (hA : A.IsHermitian) {x : J → ℂ} (hx : x ≠ 0) :
    spectralCoordinates hA x ≠ 0 := by
  intro h
  have he := congrArg (hA.eigenvectorUnitary.val *ᵥ ·) h
  change hA.eigenvectorUnitary.val *ᵥ (hA.eigenvectorUnitary.valᴴ *ᵥ x) = _ at he
  exact hx (by simpa only [mulVec_mulVec, show hA.eigenvectorUnitary.val*hA.eigenvectorUnitary.valᴴ = 1
    from hA.eigenvectorUnitary.property.2, one_mulVec, mulVec_zero] using he)

private theorem negativeCount_card {A : Mat J} (hA : A.IsHermitian) :
    negativeCount A = Fintype.card {i // hA.eigenvalues i < 0} := by
  rw [negativeCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Fintype.card_subtype]
  rfl

private theorem nonpositiveCount_card {A : Mat J} (hA : A.IsHermitian) :
    nonpositiveCount A = Fintype.card {i // hA.eigenvalues i ≤ 0} := by
  rw [nonpositiveCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Fintype.card_subtype]
  rfl

/-- The weak negative count of `M` exceeds the strict count of `N` by at
most the number of nonnegative eigenvalues of their difference `N-M`. -/
theorem nonpositiveCount_le_negativeCount_add (M N : Mat J) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    nonpositiveCount M ≤ negativeCount N + (Fintype.card J - negativeCount (N-M)) := by
  classical
  let D := N-M
  have hD : D.IsHermitian := hN.sub hM
  let restrict (s : J → Prop) := LinearMap.funLeft ℂ ℂ (Subtype.val : Subtype s → J)
  let F := ((restrict (fun i ↦ ¬hM.eigenvalues i ≤ 0)).comp (spectralCoordinates hM)).prod
    (((restrict (fun i ↦ hN.eigenvalues i < 0)).comp (spectralCoordinates hN)).prod
      ((restrict (fun i ↦ ¬hD.eigenvalues i < 0)).comp (spectralCoordinates hD)))
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    by_contra hn
    have hm (i) (hi : ¬hM.eigenvalues i ≤ 0) : spectralCoordinates hM x i = 0 :=
      congrFun (congrArg Prod.fst hx) ⟨i, hi⟩
    have hneg (i) (hi : hN.eigenvalues i < 0) : spectralCoordinates hN x i = 0 :=
      congrFun (congrArg Prod.fst (congrArg Prod.snd hx)) ⟨i, hi⟩
    have hnon (i) (hi : ¬hD.eigenvalues i < 0) : spectralCoordinates hD x i = 0 :=
      congrFun (congrArg Prod.snd (congrArg Prod.snd hx)) ⟨i, hi⟩
    have hqM : quadraticValue M x ≤ 0 := by
      rw [quadraticValue_eq hM]
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : hM.eigenvalues i ≤ 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
      · simp [hm i hi]
    have hqN : 0 ≤ quadraticValue N x := by
      rw [quadraticValue_eq hN]
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : hN.eigenvalues i < 0
      · simp [hneg i hi]
      · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
    have hqD : quadraticValue D x < 0 := by
      rw [quadraticValue_eq hD]
      apply Finset.sum_neg'
      · intro i _
        by_cases hi : hD.eigenvalues i < 0
        · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
        · simp [hnon i hi]
      · obtain ⟨i, hi⟩ : ∃ i, spectralCoordinates hD x i ≠ 0 := by
          by_contra! he
          exact spectralCoordinates_ne_zero hD hn (funext he)
        have he : hD.eigenvalues i < 0 := by by_contra h; exact hi (hnon i h)
        exact ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos he (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
    have he : quadraticValue D x = quadraticValue N x - quadraticValue M x := by
      simp only [quadraticValue, D, sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_subtype_compl,
    ← nonpositiveCount_card hM, ← negativeCount_card hN, ← negativeCount_card hD] at hdim
  have hmle := Fintype.card_subtype_le (fun i ↦ hM.eigenvalues i ≤ 0)
  rw [← nonpositiveCount_card hM] at hmle
  dsimp only [D] at hdim
  omega

/-- A negative subspace for `N-M` fits inside the combined number of negative
eigenvalues of `N` and positive eigenvalues of `M`. -/
theorem negativeCount_sub_le (M N : Mat J) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    negativeCount (N-M) ≤ negativeCount N + Fintype.card {i // 0 < hM.eigenvalues i} := by
  have hd := Fintype.card_subtype_le (fun i ↦ (hN.sub hM).eigenvalues i < 0)
  rw [← negativeCount_card (hN.sub hM)] at hd
  have hp := Fintype.card_subtype_compl (fun i ↦ hM.eigenvalues i ≤ 0)
  simp only [not_le, ← nonpositiveCount_card hM] at hp
  have h := nonpositiveCount_le_negativeCount_add M N hM hN
  omega

/-- On a four-dimensional link with two negative difference eigenvalues,
the weak count at the first site exceeds the strict count at the second by at most two. -/
theorem nonpositiveCount_le_negativeCount_add_two (M N : Mat J) (hM : M.IsHermitian) (hN : N.IsHermitian)
    (hd : Fintype.card J = 4) (hneg : negativeCount (N-M) = 2) :
    nonpositiveCount M ≤ negativeCount N + 2 := by
  simpa only [hd, hneg] using nonpositiveCount_le_negativeCount_add M N hM hN

end UnitaryOrbitAmplification
