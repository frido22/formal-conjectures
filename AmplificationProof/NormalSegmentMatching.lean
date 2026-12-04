/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.RCLike.Extend
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.Order.IntermediateValue

/-! # Spectral matching along a straight segment of normal matrices -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Set
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
/-- A matching of equally repeated spectra gives a matching of the original
spectra at the same radius. -/
theorem spectral_matching_cancel_copies {K : Type*} [Fintype K] [Nonempty K]
    (a b : I → ℂ) (r : ℝ) (τ : Equiv.Perm (I × K))
    (hτ : ∀ p, ‖a p.1-b (τ p).1‖ ≤ r) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤ r := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖a i-b j‖ ≤ r
  obtain ⟨f,hf,hN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro s
    let K₀ := (Finset.univ : Finset K)
    have hs : (s ×ˢ K₀).map τ.toEmbedding ⊆ s.biUnion N ×ˢ K₀ := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨q.1, (Finset.mem_product.mp hq).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ q⟩⟩, Finset.mem_univ _⟩
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
    simpa only [Finset.card_map, Finset.card_product, K₀, Finset.card_univ] using Finset.card_le_card hs)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i ↦ (Finset.mem_filter.mp (hN i)).2⟩

end UnitaryOrbitAmplification
