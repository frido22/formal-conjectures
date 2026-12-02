/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent

/-! # Reduction to prime amplification multiplicities -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

private theorem orbitDist_map_le {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (φ : Mat I ≃⋆ₐ[ℂ] Mat J) (A B : Mat I) : orbitDist (φ A) (φ B) ≤ orbitDist A B := by
  refine le_ciInf fun U ↦ ?_
  let V : unitaryGroup J ℂ := ⟨φ U.val, Unitary.map_mem φ U.property⟩
  calc
    _ ≤ ‖φ A - star V.val * φ B * V.val‖ := orbitDist_le _ _ V
    _ = ‖φ (A - star U.val * B * U.val)‖ := by simp only [map_sub, map_mul, map_star, V]
    _ = _ := StarAlgEquiv.norm_map φ _

/-- Simultaneous reindexing preserves the matrix star algebra and its operator norm. -/
def reindexStarAlgEquiv {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) : Mat I ≃⋆ₐ[ℂ] Mat J :=
  { reindexAlgEquiv ℂ ℂ e with
    map_smul' := fun _ _ ↦ rfl
    map_star' := fun _ ↦ rfl }

/-- The orbit distance is invariant under a star-algebra equivalence. -/
theorem orbitDist_map {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (φ : Mat I ≃⋆ₐ[ℂ] Mat J) (A B : Mat I) : orbitDist (φ A) (φ B) = orbitDist A B :=
  le_antisymm (orbitDist_map_le φ A B) (by
    simpa only [StarAlgEquiv.symm_apply_apply] using orbitDist_map_le φ.symm (φ A) (φ B))

/-- Relabeling the entries of both spectra preserves their orbit distance. -/
theorem diagonal_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (a b : J → ℂ) :
    orbitDist (diagonal (a ∘ e)) (diagonal (b ∘ e)) = orbitDist (diagonal a) (diagonal b) := by
  let φ := reindexStarAlgEquiv e.symm
  have hd (v : J → ℂ) : φ (diagonal v) = diagonal (v ∘ e) := submatrix_diagonal_equiv v e
  rw [← hd, ← hd]
  exact orbitDist_map φ _ _

private def DiagonalAt (k : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I], 3 ≤ Fintype.card I → ∀ a b : I → ℂ,
    orbitDist (diagonal (fun i : I × Fin k ↦ a i.1)) (diagonal (fun i : I × Fin k ↦ b i.1)) =
      orbitDist (diagonal a) (diagonal b)

private theorem diagonalAt_mul {m l : ℕ} (hm : DiagonalAt m) (hl : DiagonalAt l) (hpos : 0 < m) :
    DiagonalAt (m * l) := by
  intro I _ _ hI a b
  let e : (I × Fin m) × Fin l ≃ I × Fin (m * l) :=
    (Equiv.prodAssoc I (Fin m) (Fin l)).trans ((Equiv.refl I).prodCongr finProdFinEquiv)
  have hcard : 3 ≤ Fintype.card (I × Fin m) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hI.trans (Nat.le_mul_of_pos_right _ hpos)
  exact (diagonal_reindex e (a ∘ Prod.fst) (b ∘ Prod.fst)).symm.trans
    ((hl hcard (a ∘ Prod.fst) (b ∘ Prod.fst)).trans (hm hI a b))

/-- A strict gain at any finite copy count implies a strict gain at a prime copy count,
potentially with a larger base dimension obtained by earlier repetitions. -/
theorem question_iff_prime_multiplicity : (type_of% unitary_orbit_amplification) ↔
    ∀ n ≥ 3, ∀ k, Nat.Prime k → ∀ A B : Mat (Fin n), IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  constructor
  · exact fun h n hn k hk ↦ h n hn k hk.two_le
  · intro h
    have prime (p : ℕ) (hp : Nat.Prime p) : DiagonalAt p := by
      intro I _ _ hI a b
      let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
      have normal (v : Fin (Fintype.card I) → ℂ) : IsStarNormal (diagonal v) := by
        constructor
        change (diagonal v)ᴴ * diagonal v = diagonal v * (diagonal v)ᴴ
        simp [Matrix.diagonal_mul_diagonal, mul_comm]
      have hh := h _ hI p hp _ _ (normal (a ∘ e)) (normal (b ∘ e))
      simp only [amplify_diagonal] at hh
      exact (diagonal_reindex (e.prodCongr (Equiv.refl (Fin p))) (a ∘ Prod.fst) (b ∘ Prod.fst)).symm.trans
        (hh.trans (diagonal_reindex e a b))
    have all (k : ℕ) : 0 < k → DiagonalAt k := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        by_cases h₁ : k = 1
        · subst k
          exact fun _ a b ↦ diagonal_reindex (Equiv.prodUnique _ (Fin 1)) a b
        · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h₁
          have hm := Nat.pos_of_mul_pos_left hk
          have hlt : m < p * m := by nlinarith [hp.two_le, hm]
          exact diagonalAt_mul (prime p hp) (ih m hlt hm) hp.pos
    intro n hn k hk A B hA hB
    obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
    obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
    change A = Unitary.conjStarAlgAut ℂ _ P (diagonal a) at hP
    change B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b) at hQ
    rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj, amplify_diagonal, amplify_diagonal]
    exact all k (by omega) (by simpa using hn) a b

/-- The full conjecture is exactly the Gaussian integer Gram descent problem at prime
copy counts. The two integer spectra may be restricted to pairwise distinct real
coordinates across both lists, in every base dimension at least three. -/
theorem question_iff_prime_integer_gram : (type_of% unitary_orbit_amplification) ↔
    ∀ n ≥ 3, ∀ k, Nat.Prime k → ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let a := gaussianSite ∘ p
      let b := gaussianSite ∘ q
      (∃ W : unitaryGroup (Fin n × Fin k) ℂ, gramFit (a ∘ Prod.fst) (b ∘ Prod.fst) r W.val) →
        ∃ U : unitaryGroup (Fin n) ℂ, gramFit a b r U.val := by
  rw [question_iff_prime_multiplicity]
  constructor <;> intro h n hn k hk
  · let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨hk.ne_zero⟩
    exact normal_amplification_iff_integer_gram.mp (h n hn k hk)
  · let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨hk.ne_zero⟩
    exact normal_amplification_iff_integer_gram.mpr (h n hn k hk)


end UnitaryOrbitAmplification
