/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieDescent
public import AmplificationProof.SharedTieReduction

/-! # Finite amplification of normal matrices of order three -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem diagonal_normal_three (a : Fin 3 → ℂ) : IsStarNormal (diagonal a) := by
  constructor
  change (diagonal a)ᴴ * diagonal a = diagonal a * (diagonal a)ᴴ
  simp [Matrix.diagonal_mul_diagonal, mul_comm]

/-- On a Hall square with a shared tight row, a strict amplified fit yields
a strict one-copy fit at the same radius. -/
theorem shared_row_strict_fit_descends (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (d : ℝ)
    (htie : SharedRowHallTie a b d)
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < d) :
    orbitDist (diagonal a) (diagonal b) < d := by
  obtain ⟨p,q,h₀,h₁,hs₀,hs₁,hb⟩ := sharedRowHallTie_permutations htie
  by_cases heq : b (q 1) = b (q 2)
  · have hs : spectrum ℂ (diagonal b) ⊆ {b (q 0), b (q 1)} := by
      rw [spectrum_diagonal]
      rintro _ ⟨j,rfl⟩
      obtain ⟨i,rfl⟩ := q.surjective j
      fin_cases i <;> simp [heq]
    have h := orbitDist_amplify_of_two_spectral_values (k := k) (diagonal b) (diagonal a)
      (diagonal_normal_three b) (diagonal_normal_three a) _ _ hs
    rw [orbitDist_comm (amplify k (diagonal b)), orbitDist_comm (diagonal b)] at h
    rwa [← h]
  obtain ⟨hd,e₀,e₁,he₀,he₁,hne,hb₀,hb₁⟩ := exists_sharedTie_phases _ _ _ d h₀ h₁ heq
  obtain ⟨W,hw⟩ := (sharedTie_amplified_lt_iff k a b p q d e₀ e₁ hb₀ hb₁ d).mp hfit
  have far (j : Fin 3) (e : ℂ) (he : b j-a (p 0)=(d : ℂ)*e)
      (h : d ≤ ‖a (p 1)-b j‖) : d ≤ ‖(d : ℂ)*e-(a (p 1)-a (p 0))‖ := by
    rwa [← he, sub_sub_sub_cancel_right, norm_sub_rev]
  obtain ⟨V,hV⟩ := shared_tie_block_descent d (b (q 0)-a (p 0)) e₀ e₁
    (a (p 1)-a (p 0)) (a (p 2)-a (p 0)) hd (by rwa [norm_sub_rev]) he₀ he₁ hne
    (far _ _ hb₀ hs₀) (far _ _ hb₁ hs₁) W hw
  exact strict_orbitDist_of_scalar_shared_block a b p q d e₀ e₁ hb₀ hb₁ d V hV

/-- Question 5.4 of Marcoux and Zhang in order three, at every positive finite
copy count. The input spectra and their multiplicities are arbitrary. -/
theorem orbitDist_amplify_normal_order_three (k : ℕ) [NeZero k]
    (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  apply (order_three_amplification_iff_no_shared_row_tie_gain k).mpr _ A B hA hB
  rintro ⟨a,b,d,_,hbase,hfit,htie⟩
  exact hbase.ge.not_gt (shared_row_strict_fit_descends k a b d htie hfit)

/-- After the order-three theorem and prime-copy reduction, the remaining
question begins at order four and only prime copy counts need be checked. -/
theorem question_iff_order_four_and_above_prime : (type_of% unitary_orbit_amplification) ↔
    ∀ n ≥ 4, ∀ k, Nat.Prime k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      IsStarNormal A → IsStarNormal B → orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  constructor
  · intro h n hn k hk
    exact h n (by omega) k hk.two_le
  · intro h
    apply question_iff_prime_multiplicity.mpr
    intro n hn k hk A B hA hB
    by_cases h₄ : 4 ≤ n
    · exact h n h₄ k hk A B hA hB
    have he : n = 3 := by omega
    subst n
    let _ : NeZero k := ⟨hk.ne_zero⟩
    exact orbitDist_amplify_normal_order_three k A B hA hB

end UnitaryOrbitAmplification
