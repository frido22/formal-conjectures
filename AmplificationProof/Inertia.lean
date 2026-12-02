/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil
public import Mathlib.Algebra.Polynomial.RuleOfSigns

/-! # Exact polynomial certificates for the two eigenvalue counts -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator Polynomial

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem eval_charpoly_ordered (A : Mat I) (hA : A.IsHermitian) (z : ℂ) :
    A.charpoly.eval z = ∏ i, (z - (hA.eigenvalues₀ i : ℂ)) := by
  rw [hA.charpoly_eq, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  exact (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card I) ≃ I).symm.prod_comp
    (fun i ↦ z - (hA.eigenvalues₀ i : ℂ))

private theorem count_pos_le {J : Type*} [Fintype J] (f : J → ℝ) (P : ℝ[X])
    (he : ∀ x : ℝ, P.eval x = ∏ i, (x - f i)) :
    (Finset.univ.filter fun i ↦ 0 < f i).card ≤ P.signVariations := by
  have hp : P = ∏ i, (X - C (f i)) := Polynomial.funext fun x ↦ by simpa [eval_prod] using he x
  have hr : P.roots = Finset.univ.val.map f := by
    rw [hp, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have h := P.roots_countP_pos_le_signVariations
  rw [hr, Multiset.countP_map] at h
  exact h

/-- Descartes' rule bounds the two strict eigenvalue counts by coefficient sign changes
in shifted characteristic polynomials, yielding a lower bound on the pencil distance. -/
theorem pencil_distance_lower_bound_of_signs [Nonempty I] {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : IsSelfAdjoint S) (A B : Mat I) (lo hi : ℝ) (P Q : ℝ[X])
    (hP : ∀ x : ℝ, ((P.eval x : ℝ) : ℂ) =
      (-1 : ℂ) ^ Fintype.card ((Fin m ⊕ Fin m) × I) *
        (hermitianPencil S A).charpoly.eval ((hi - x : ℝ) : ℂ))
    (hQ : ∀ x : ℝ, ((Q.eval x : ℝ) : ℂ) = (hermitianPencil S B).charpoly.eval ((lo + x : ℝ) : ℂ))
    (hsign : P.signVariations + Q.signVariations < Fintype.card ((Fin m ⊕ Fin m) × I)) :
    hi - lo ≤ orbitDist (hermitianPencil S A) (hermitianPencil S B) := by
  let a := Matrix.IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS A)
  let b := Matrix.IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS B)
  have h₁ := count_pos_le (fun i ↦ hi - a i) P (fun x ↦ by
    apply Complex.ofReal_injective
    rw [hP, eval_charpoly_ordered _ (hermitianPencil_selfAdjoint S hS A),
      Complex.ofReal_prod]
    have hn : (-1 : ℂ) ^ Fintype.card ((Fin m ⊕ Fin m) × I) =
        ∏ _ : Fin (Fintype.card ((Fin m ⊕ Fin m) × I)), (-1 : ℂ) := by simp
    rw [hn, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Complex.ofReal_sub, a]
    ring)
  have h₂ := count_pos_le (fun i ↦ b i - lo) Q (fun x ↦ by
    apply Complex.ofReal_injective
    rw [hQ, eval_charpoly_ordered _ (hermitianPencil_selfAdjoint S hS B),
      Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Complex.ofReal_add, Complex.ofReal_sub, b]
    ring)
  simp only [sub_pos] at h₁ h₂
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ b i ≤ lo)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hn
  have hc : (Finset.univ.filter fun i ↦ a i < hi).card < (Finset.univ.filter fun i ↦ b i ≤ lo).card := by omega
  by_contra! h
  apply hc.not_ge (Finset.card_le_card ?_)
  intro i hi'
  have he := (le_abs_self (a i-b i)).trans_lt ((abs_eigenvalue_sub_le_orbitDist _ _
    (hermitianPencil_selfAdjoint S hS A) (hermitianPencil_selfAdjoint S hS B) i).trans_lt h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(Finset.mem_filter.mp hi').2]⟩

/-- Descartes' rule bounds the two strict eigenvalue counts by coefficient sign changes
in shifted characteristic polynomials, yielding a lower bound at every copy count. -/
theorem pencil_lower_bound_of_signs [Nonempty I] {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : IsSelfAdjoint S) (A B : Mat I) (lo hi : ℝ) (P Q : ℝ[X])
    (hP : ∀ x : ℝ, ((P.eval x : ℝ) : ℂ) =
      (-1 : ℂ) ^ Fintype.card ((Fin m ⊕ Fin m) × I) *
        (hermitianPencil S A).charpoly.eval ((hi - x : ℝ) : ℂ))
    (hQ : ∀ x : ℝ, ((Q.eval x : ℝ) : ℂ) = (hermitianPencil S B).charpoly.eval ((lo + x : ℝ) : ℂ))
    (hsign : P.signVariations + Q.signVariations < Fintype.card ((Fin m ⊕ Fin m) × I))
    (k : ℕ) [NeZero k] : hi - lo ≤ orbitDist (amplify k A) (amplify k B) :=
  (pencil_distance_lower_bound_of_signs S hS A B lo hi P Q hP hQ hsign).trans
    (hermitianPencil_lower_bound S hS k A B)

end UnitaryOrbitAmplification
