/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent

/-! # Hall rectangles at a closed matching threshold -/

@[expose] public section

namespace UnitaryOrbitAmplification

variable {I : Type*} [Fintype I]

/-- Without a permutation of cost at most the threshold, a deficient rectangle has
every cross distance strictly above it. -/
theorem exists_strictly_far_rectangle (a b : I → ℂ) (d : ℝ)
    (hn : ¬ ∃ σ : Equiv.Perm I, ∀ i, ‖a i - b (σ i)‖ ≤ d) :
    ∃ s t : Finset I, Fintype.card I < s.card + t.card ∧
      ∀ i ∈ s, ∀ j ∈ t, d < ‖a i - b j‖ := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖a i - b j‖ ≤ d
  have deficient : ∃ s : Finset I, (s.biUnion N).card < s.card := by
    by_contra! hall
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
    exact hn ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),
      fun i ↦ (Finset.mem_filter.mp (hm i)).2⟩
  obtain ⟨s, hs⟩ := deficient
  refine ⟨s, (s.biUnion N)ᶜ, ?_, ?_⟩
  · have := (s.biUnion N).card_add_card_compl
    omega
  · intro i hi j hj
    exact lt_of_not_ge fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

end UnitaryOrbitAmplification
