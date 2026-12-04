/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import AmplificationProof.Separation
public import AmplificationProof.ClusterIsolation
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Restrictions to a Hall rectangle and descent through reducing summands -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- A unitary witness with one zero square-partition corner splits into independent
unitaries, so its residual dominates both separate orbit distances. -/
theorem orbitDist_blocks_le_of_zero_corner {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J] (A B : Matrix I I ℂ) (C D : Matrix J J ℂ)
    (W : unitaryGroup (I ⊕ J) ℂ) (hz : W.val.toBlocks₁₂ = 0) :
    max (orbitDist A B) (orbitDist C D) ≤
      ‖fromBlocks B 0 0 D * W.val - W.val * fromBlocks A 0 0 C‖ := by
  let X := W.val.toBlocks₁₁
  let Y := W.val.toBlocks₂₂
  let Z := W.val.toBlocks₂₁
  have he : W.val = fromBlocks X 0 Z Y := by
    simpa only [hz] using (fromBlocks_toBlocks W.val).symm
  have hw : W.val*W.valᴴ = 1 := W.property.2
  rw [he, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at hw
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] at hw
  have hX : X*Xᴴ=1 := congrArg toBlocks₁₁ hw
  have hxz : X*Zᴴ=0 := congrArg toBlocks₁₂ hw
  have hXunit : X ∈ unitaryGroup I ℂ := mem_unitaryGroup_iff.mpr hX
  have hZ : Zᴴ=0 := calc
    Zᴴ = Xᴴ*X*Zᴴ := by rw [show Xᴴ*X=1 from hXunit.1, Matrix.one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, hxz, Matrix.mul_zero]
  have hz' : Z=0 := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using congrArg Matrix.conjTranspose hZ
  rw [hz'] at he
  have hw' : W.valᴴ*W.val = 1 := W.property.1
  rw [he, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one] at hw'
  simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at hw'
  have hY : Yᴴ*Y=1 := congrArg toBlocks₂₂ hw'
  let U : unitaryGroup I ℂ := ⟨X,hXunit⟩
  let T : unitaryGroup J ℂ := ⟨Y,mem_unitaryGroup_iff'.mpr hY⟩
  have hu := orbitDist_le A B U
  have ht := orbitDist_le C D T
  rw [← norm_intertwiner] at hu ht
  rw [he]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    sub_eq_add_neg, fromBlocks_neg, neg_zero, fromBlocks_add, norm_cluster_blocks]
  simpa only [sub_eq_add_neg] using max_le_max hu ht

end UnitaryOrbitAmplification
