/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import Mathlib.Data.Set.Card

/-! # Counting distinct spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Enumerate a complex set with at most two distinct elements. -/
theorem subset_pair_of_ncard_le_two (s : Set ℂ) (hs : s.Finite) (h : s.ncard ≤ 2) :
    ∃ z w : ℂ, s ⊆ {z,w} := by
  rcases h.eq_or_lt with h | h
  · obtain ⟨z,w,_,rfl⟩ := Set.ncard_eq_two.mp h
    exact ⟨z,w,Set.Subset.rfl⟩
  obtain ⟨z,hz⟩ := (Set.ncard_le_one_iff_subset_singleton hs).mp (by omega)
  exact ⟨z,z,fun i hi ↦ Set.mem_insert_of_mem _ (hz hi)⟩

/-- The two-site distance theorem in terms of the spectral cardinality. -/
theorem orbitDist_amplify_normal_of_spectrum_ncard_le_two {n : ℕ} [NeZero n]
    (k : ℕ) [NeZero k] (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A)
    (hB : IsStarNormal B) (hs : (spectrum ℂ A).ncard ≤ 2) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  obtain ⟨z,w,h⟩ := subset_pair_of_ncard_le_two _ A.finite_spectrum hs
  exact orbitDist_amplify_of_two_spectral_values A B hA hB z w h

end UnitaryOrbitAmplification
