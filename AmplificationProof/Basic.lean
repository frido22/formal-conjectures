/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Algebra.Star.Unitary

/-! # Unitary-orbit distance and finite block repetition -/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator-norm distance from $A$ to the unitary similarity orbit of $B$. -/
noncomputable def orbitDist (A B : Mat ι) : ℝ :=
  ⨅ U : Matrix.unitaryGroup ι ℂ, ‖A - star (U : Mat ι) * B * (U : Mat ι)‖

theorem orbitDist_le (A B : Mat ι) (U : Matrix.unitaryGroup ι ℂ) :
    orbitDist A B ≤ ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ U

/-- Conjugating both matrices independently gives the same distance between unitary orbits. -/

theorem orbitDist_eq_iInf_orbits (A B : Mat ι) :
    orbitDist A B = ⨅ P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
      ‖star (P.1 : Mat ι) * A * P.1 - star (P.2 : Mat ι) * B * P.2‖ := by
  let conj := Unitary.conjStarAlgAut ℂ (Mat ι)
  change orbitDist A B = ⨅ P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ,
    ‖(conj P.1).symm A - (conj P.2).symm B‖
  apply le_antisymm
  · refine le_ciInf fun ⟨U, V⟩ ↦ ?_
    calc
      orbitDist A B ≤ ‖A - (conj (V * star U)).symm B‖ := orbitDist_le _ _ _
      _ = ‖conj U ((conj U).symm A - (conj V).symm B)‖ := by
        rw [map_sub, StarAlgEquiv.apply_symm_apply]
        simp only [conj, Unitary.conjStarAlgAut_symm, star_mul, star_star,
          Unitary.conjStarAlgAut_mul_apply]
      _ = _ := StarAlgEquiv.norm_map _ _
  · refine le_ciInf fun V ↦ ?_
    have h := ciInf_le (f := fun P : Matrix.unitaryGroup ι ℂ × Matrix.unitaryGroup ι ℂ ↦
      ‖(conj P.1).symm A - (conj P.2).symm B‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (1, V)
    simpa only [conj, Unitary.conjStarAlgAut_symm_apply, OneMemClass.coe_one,
      star_one, one_mul, mul_one] using h

/-- In finite dimensions a unitary actually attains the orbit distance. -/

theorem exists_orbitDist_eq [Nonempty ι] (A B : Mat ι) :
    ∃ U : Matrix.unitaryGroup ι ℂ, orbitDist A B = ‖A - star (U : Mat ι) * B * (U : Mat ι)‖ := by
  have hc : IsCompact (unitary (Mat ι) : Set (Mat ι)) := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
    apply (Metric.isBounded_closedBall (x := (0 : Mat ι)) (r := (1 : ℝ))).subset
    intro U hU
    simpa only [Metric.mem_closedBall, dist_zero_right] using (CStarRing.norm_of_mem_unitary hU).le
  obtain ⟨U, hU, hmin⟩ := hc.exists_isMinOn ⟨1, (unitary _).one_mem⟩
    (f := fun V : Mat ι ↦ ‖A - star V * B * V‖) (by fun_prop)
  refine ⟨⟨U, hU⟩, le_antisymm (orbitDist_le _ _ ⟨U, hU⟩) ?_⟩
  exact le_ciInf fun V ↦ isMinOn_iff.mp hmin _ V.property

/-- Repeating a matrix in $k$ diagonal blocks as a unital star-algebra homomorphism. -/
def amplify (k : ℕ) : Mat ι →⋆ₐ[ℂ] Mat (ι × Fin k) where
  toRingHom := (Matrix.blockDiagonalRingHom ι (Fin k) ℂ).comp (Pi.constRingHom (Fin k) (Mat ι))
  commutes' z := by
    change Matrix.blockDiagonal (fun _ : Fin k ↦ algebraMap ℂ (Mat ι) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.blockDiagonal_smul z (1 : Fin k → Mat ι)).trans (by rw [Matrix.blockDiagonal_one])
  map_star' A := (Matrix.blockDiagonal_conjTranspose (fun _ : Fin k ↦ A)).symm

theorem amplify_injective (k : ℕ) [NeZero k] : Function.Injective (amplify (ι := ι) k) := by
  intro A B h
  change Matrix.blockDiagonal (fun _ : Fin k ↦ A) = Matrix.blockDiagonal (fun _ : Fin k ↦ B) at h
  exact congrFun (Matrix.blockDiagonal_injective h) 0

/-- Finite nonempty block repetition preserves the spectral norm. -/

theorem norm_amplify (k : ℕ) [NeZero k] (A : Mat ι) : ‖amplify k A‖ = ‖A‖ :=
  NonUnitalStarAlgHom.norm_map (amplify k) (amplify_injective k) A

/-- Repeating the same conjugating unitary gives an upper bound for the enlarged orbit distance. -/

theorem orbitDist_amplify_le (k : ℕ) [NeZero k] (A B : Mat ι) :
    orbitDist (amplify k A) (amplify k B) ≤ orbitDist A B := by
  refine le_ciInf fun U ↦ ?_
  let φ := amplify (ι := ι) k
  have hu : φ (U : Mat ι) ∈ Matrix.unitaryGroup (ι × Fin k) ℂ :=
    ⟨by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.1,
      by simpa only [map_mul, map_star, map_one] using congrArg φ U.property.2⟩
  calc
    _ ≤ ‖φ A - star (φ (U : Mat ι)) * φ B * φ (U : Mat ι)‖ := orbitDist_le _ _ ⟨_, hu⟩
    _ = ‖φ (A - star (U : Mat ι) * B * (U : Mat ι))‖ := by rw [map_sub, map_mul, map_mul, map_star]
    _ = _ := norm_amplify k _

end UnitaryOrbitAmplification
