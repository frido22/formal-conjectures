/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Multiplicity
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

end UnitaryOrbitAmplification
