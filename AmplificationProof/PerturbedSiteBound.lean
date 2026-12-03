/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia
public import AmplificationProof.Separation

/-! # An amplified lower bound from independently perturbed spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem count_le_of_eigenvalue_perturbation (A B : Mat I) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (ε : ℝ) (hε : ‖A-B‖ ≤ ε) (p q : ℝ → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x y, |x-y| ≤ ε → p x → q y) :
    A.charpoly.roots.countP (fun z ↦ p z.re) ≤ B.charpoly.roots.countP (fun z ↦ q z.re) := by
  rw [hA.roots_charpoly_eq_eigenvalues₀, hB.roots_charpoly_eq_eigenvalues₀,
    Multiset.countP_map, Multiset.countP_map]
  change (Finset.univ.filter fun i ↦ p (hA.eigenvalues₀ i)).card ≤
    (Finset.univ.filter fun i ↦ q (hB.eigenvalues₀ i)).card
  apply Finset.card_le_card
  intro i hi
  have hnorm : orbitDist A B ≤ ‖A-B‖ := by simpa using orbitDist_le A B 1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq _ _
    ((abs_eigenvalue_sub_le_orbitDist A B hA hB i).trans (hnorm.trans hε)) (Finset.mem_filter.mp hi).2⟩

private theorem count_shifted_site {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (z : ℂ) (t : ℝ)
    (p : ℝ → Prop) [DecidablePred p] :
    (shiftedSite S z t).charpoly.roots.countP (fun w ↦ p w.re) = siteCount S z (fun x ↦ p (x-t)) := by
  rw [shiftedSite, charpoly_sub_scalar]
  have h (f : Polynomial ℂ) := Polynomial.roots_comp_C_mul_X_add_C f 1 (t : ℂ) isUnit_one
  simp only [map_one, one_mul, Ring.inverse_one] at h
  rw [h, Multiset.countP_map]
  simp [siteCount, Complex.sub_re, Multiset.countP_eq_card_filter]

/-- Independent site errors of operator norm at most `ε` cost at most `2*ε` in the
certified cutoff gap. The auxiliary matrix and each perturbation may depend on `ε`. -/
theorem amplified_lower_bound_of_perturbed_site_counts {m : ℕ} [NeZero m]
    (S : Mat (Fin m ⊕ Fin m)) (hS : S.IsHermitian) (a b : I → ℂ) (lo hi ε : ℝ)
    (X Y : I → Mat (Fin m ⊕ Fin m)) (hX : ∀ i, (X i).IsHermitian) (hY : ∀ j, (Y j).IsHermitian)
    (hdistX : ∀ i, ‖X i - shiftedSite S (a i) hi‖ ≤ ε)
    (hdistY : ∀ j, ‖Y j - shiftedSite S (b j) lo‖ ≤ ε)
    (hsurplus : (∑ i, negativeCount (X i)) < ∑ j, nonpositiveCount (Y j))
    (k : ℕ) [NeZero k] :
    hi-lo-2*ε ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  have hleft i := count_le_of_eigenvalue_perturbation _ (X i) (shiftedSite_hermitian hS (a i) hi)
    (hX i) ε (by rw [norm_sub_rev]; exact hdistX i) (· < -ε) (· < 0)
    (fun x y h hx ↦ by have := (abs_le.mp h).1; linarith)
  have hright j := count_le_of_eigenvalue_perturbation (Y j) _ (hY j) (shiftedSite_hermitian hS (b j) lo)
    ε (hdistY j) (· ≤ 0) (· ≤ ε)
    (fun x y h hx ↦ by have := (abs_le.mp h).1; linarith)
  have hl i : siteCount S (a i) (· < hi-ε) ≤ negativeCount (X i) := by
    have hcut (x : ℝ) : x-hi < -ε ↔ x < hi-ε := by constructor <;> intro h <;> linarith
    simpa only [count_shifted_site S (a i) hi (· < -ε), hcut, negativeCount] using hleft i
  have hr j : nonpositiveCount (Y j) ≤ siteCount S (b j) (· ≤ lo+ε) := by
    simpa only [count_shifted_site S (b j) lo (· ≤ ε), sub_le_iff_le_add,
      add_comm ε, nonpositiveCount] using hright j
  have hc := ((Finset.sum_le_sum fun i _ ↦ hl i).trans_lt hsurplus).trans_le
    (Finset.sum_le_sum fun j _ ↦ hr j)
  rw [← pencil_site_counts S hS a, ← pencil_site_counts S hS b] at hc
  convert pencil_inertia_lower_bound S hS k (diagonal a) (diagonal b) (lo+ε) (hi-ε) hc using 1
  ring

/-- Surpluses with arbitrarily small site errors certify the full cutoff width.
The auxiliary matrix and its dimension may vary with the error tolerance. -/
theorem amplified_lower_bound_of_vanishing_site_errors (a b : I → ℂ) (lo hi : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (_ : NeZero m) (S : Mat (Fin m ⊕ Fin m))
      (X Y : I → Mat (Fin m ⊕ Fin m)), S.IsHermitian ∧ (∀ i, (X i).IsHermitian) ∧
        (∀ j, (Y j).IsHermitian) ∧ (∀ i, ‖X i - shiftedSite S (a i) hi‖ ≤ ε) ∧
        (∀ j, ‖Y j - shiftedSite S (b j) lo‖ ≤ ε) ∧
        (∑ i, negativeCount (X i)) < ∑ j, nonpositiveCount (Y j))
    (k : ℕ) [NeZero k] :
    hi-lo ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  by_contra! hgap
  let d := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  let ε := (hi-lo-d)/4
  have hε : 0 < ε := by dsimp [ε, d]; linarith
  obtain ⟨m, hm, S, X, Y, hS, hX, hY, hx, hy, hc⟩ := h ε hε
  let _ := hm
  have hb := amplified_lower_bound_of_perturbed_site_counts S hS a b lo hi ε X Y hX hY hx hy hc k
  dsimp only [ε, d] at hb
  linarith

end UnitaryOrbitAmplification
