/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.EndpointContact

/-! # Nonpositive inertia as negative inertia plus nullity -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
local notation "Mat" I:arg => Matrix I I ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The weak index adds the dimension of the kernel to the strict index. -/
theorem weak_count_add_nullity (H : Mat J) (hH : H.IsHermitian) :
    nonpositiveCount H = negativeCount H + Module.finrank ℂ H.mulVecLin.ker := by
  classical
  let ev := hH.eigenvalues
  let s := Finset.univ.filter fun i ↦ ev i≤0
  have hs : nonpositiveCount H=s.card := by
    rw [nonpositiveCount,hH.roots_charpoly_eq_eigenvalues,Multiset.countP_map]
    rfl
  have hn : negativeCount H=(Finset.univ.filter fun i ↦ ev i<0).card := by
    rw [negativeCount,hH.roots_charpoly_eq_eigenvalues,Multiset.countP_map]
    rfl
  have hs₁ : s.filter (fun i ↦ ev i<0) = Finset.univ.filter (fun i ↦ ev i<0) := by
    ext i
    simp [s, and_iff_right_of_imp (show ev i<0 → ev i≤0 from le_of_lt)]
  have hs₂ : s.filter (fun i ↦ ¬ev i<0) = Finset.univ.filter (fun i ↦ ev i=0) := by
    ext i
    simp [s, le_antisymm_iff]
  have hp := Finset.card_filter_add_card_filter_not (s := s) (fun i ↦ ev i<0)
  rw [hs₁,hs₂] at hp
  have hr := hH.rank_eq_card_non_zero_eigs
  rw [Fintype.card_subtype] at hr
  have hz := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ ev i=0)
  rw [Finset.card_univ] at hz
  have hk := H.mulVecLin.finrank_range_add_finrank_ker
  change H.rank + _ = _ at hk
  rw [Module.finrank_pi] at hk
  change H.rank = (Finset.univ.filter fun i ↦ ev i≠0).card at hr
  have hz' : (Finset.univ.filter fun i ↦ ev i=0).card + H.rank = Fintype.card J := by
    rw [hr]
    exact hz
  omega

end UnitaryOrbitAmplification
