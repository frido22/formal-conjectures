/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Overlap
public import AmplificationProof.Multiplicity
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Descent along invariant fibers and irreducible three-site witnesses -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq K] in
/-- A finite-dimensional subspace has an orthonormal frame spanning exactly that subspace. -/
theorem exists_subspace_frame (S : Submodule ℂ (EuclideanSpace ℂ K)) (m : ℕ)
    (hdim : Module.finrank ℂ S = m) :
    ∃ E : Matrix K (Fin m) ℂ, Eᴴ * E = 1 ∧
      (∀ q, toLp 2 (E.col q) ∈ S) ∧
      ∀ x ∈ S, ∃ y : Fin m → ℂ, E *ᵥ y = x.ofLp := by
  let v := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim)
  let E : Matrix K (Fin m) ℂ := Matrix.of fun i q ↦ (v q).val.ofLp i
  refine ⟨E, ?_, fun q ↦ (v q).property, ?_⟩
  · ext i j
    have hh : ⟪(v i).val, (v j).val⟫_ℂ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp v.orthonormal i j
    simpa [E, mul_apply, conjTranspose_apply, one_apply, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm] using hh
  · intro x hx
    let z : S := ⟨x,hx⟩
    refine ⟨(v.repr z).ofLp, funext fun t ↦ ?_⟩
    have hc := congrArg (fun u : S ↦ u.val.ofLp t) (v.sum_repr z)
    simpa [E, z, mulVec, dotProduct, mul_comm] using hc

end UnitaryOrbitAmplification
