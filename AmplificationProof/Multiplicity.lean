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

end UnitaryOrbitAmplification
