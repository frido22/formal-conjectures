/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Isolation of two matrix clusters under a common translation -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def clusterAlg : (Mat I × Mat J) →⋆ₐ[ℂ] Mat (I ⊕ J) where
  toFun M := fromBlocks M.1 0 0 M.2
  map_one' := fromBlocks_one
  map_zero' := fromBlocks_zero
  map_add' X Y := by simp [fromBlocks_add]
  map_mul' X Y := by simp [fromBlocks_multiply]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [fromBlocks_smul, smul_zero] using congrArg (c • ·) (fromBlocks_one (l := I) (m := J) (α := ℂ))
  map_star' M := by
    change _ = (fromBlocks M.1 0 0 M.2)ᴴ
    simp [fromBlocks_conjTranspose, star_eq_conjTranspose]

/-- The operator norm of a block direct sum, including unequal block sizes. -/
theorem norm_cluster_blocks (A : Mat I) (C : Mat J) :
    ‖fromBlocks A 0 0 C‖ = max ‖A‖ ‖C‖ := by
  have h : Function.Injective (clusterAlg (I := I) (J := J)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ H
    exact Prod.ext (congrArg toBlocks₁₁ H) (congrArg toBlocks₂₂ H)
  exact NonUnitalStarAlgHom.norm_map clusterAlg h (A,C)

/-- Independent optimizing unitaries give an upper bound for the joined pair. -/
theorem orbitDist_cluster_blocks_le [Nonempty I] [Nonempty J] (A B : Mat I) (C D : Mat J) :
    orbitDist (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) ≤ max (orbitDist A B) (orbitDist C D) := by
  obtain ⟨U,hU⟩ := exists_orbitDist_eq A B
  obtain ⟨V,hV⟩ := exists_orbitDist_eq C D
  let W : unitaryGroup (I ⊕ J) ℂ := ⟨clusterAlg (U.val,V.val),
    Unitary.map_mem clusterAlg (show (U.val,V.val) ∈ unitary (Mat I × Mat J) from
      ⟨Prod.ext U.property.1 V.property.1, Prod.ext U.property.2 V.property.2⟩)⟩
  have hw := orbitDist_le (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) W
  rw [← norm_intertwiner] at hw
  rw [hU, hV, ← norm_intertwiner, ← norm_intertwiner]
  have he : fromBlocks B 0 0 D * W.val - W.val * fromBlocks A 0 0 C =
      fromBlocks (B*U.val-U.val*A) 0 0 (D*V.val-V.val*C) := by
    change clusterAlg (B,D) * clusterAlg (U.val,V.val) - clusterAlg (U.val,V.val) * clusterAlg (A,C) = _
    rw [← map_mul, ← map_mul, ← map_sub]
    rfl
  rwa [he, norm_cluster_blocks] at hw

end UnitaryOrbitAmplification
