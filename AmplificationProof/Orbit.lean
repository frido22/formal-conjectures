/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import FormalConjectures.Paper.UnitaryOrbitAmplification
public import AmplificationProof.NormalSpectral
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Exact amplification cases and the diagonal form of Question 5.4 -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Sylvester and unitary-orbit residuals have the same operator norm. -/
theorem norm_intertwiner (A B : Mat ι) (U : unitaryGroup ι ℂ) :
    ‖B * (U : Mat ι) - U * A‖ = ‖A - star (U : Mat ι) * B * U‖ := by
  calc
    _ = ‖(U : Mat ι) * (star (U : Mat ι) * B * U - A)‖ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, U.property.2, one_mul]
    _ = _ := (CStarRing.norm_coe_unitary_mul _ _).trans (norm_sub_rev _ _)

/-- Each matrix can be conjugated by an independent unitary. -/
theorem orbitDist_conj (A B : Mat ι) (P Q : unitaryGroup ι ℂ) :
    orbitDist (Unitary.conjStarAlgAut ℂ _ P A) (Unitary.conjStarAlgAut ℂ _ Q B) = orbitDist A B := by
  let c := Unitary.conjStarAlgAut ℂ (Mat ι)
  have lower (X Y : Mat ι) (S T : unitaryGroup ι ℂ) : orbitDist X Y ≤ ‖c S X - c T Y‖ := by
    rw [orbitDist_eq_iInf_orbits]
    exact ciInf_le_of_le (f := fun p : unitaryGroup ι ℂ × unitaryGroup ι ℂ ↦
      ‖star (p.1 : Mat ι) * X * p.1 - star (p.2 : Mat ι) * Y * p.2‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (star S, star T)
      (by simp [c, Unitary.conjStarAlgAut_apply])
  have le (X Y : Mat ι) (S T : unitaryGroup ι ℂ) : orbitDist X Y ≤ orbitDist (c S X) (c T Y) := by
    apply le_ciInf
    intro U
    simpa only [c, Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_star_apply]
      using lower X Y S (star U * T)
  apply le_antisymm _ (le A B P Q)
  simpa only [c, ← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self, map_one,
    StarAlgEquiv.one_apply] using le (c P A) (c Q B) (star P) (star Q)

/-- Independent unitary conjugations also preserve the amplified distance. -/
theorem orbitDist_amplify_conj (k : ℕ) (A B : Mat ι) (P Q : unitaryGroup ι ℂ) :
    orbitDist (amplify k (Unitary.conjStarAlgAut ℂ _ P A))
      (amplify k (Unitary.conjStarAlgAut ℂ _ Q B)) =
      orbitDist (amplify k A) (amplify k B) := by
  let lift (U : unitaryGroup ι ℂ) : unitaryGroup (ι × Fin k) ℂ :=
    ⟨amplify k U.val, Unitary.map_mem (amplify k) U.property⟩
  simpa only [Unitary.conjStarAlgAut_apply, map_mul, map_star, lift] using
    orbitDist_conj (amplify k A) (amplify k B) (lift P) (lift Q)

/-- Block repetition repeats each entry of a diagonal matrix. -/
theorem amplify_diagonal (k : ℕ) (a : ι → ℂ) :
    amplify k (diagonal a) = diagonal (fun i : ι × Fin k ↦ a i.1) :=
  Matrix.blockDiagonal_diagonal (fun _ : Fin k ↦ a)

/-- A permutation matching bounds the unitary-orbit distance from above. -/
theorem orbitDist_diagonal_match (a b : ι → ℂ) (σ : Equiv.Perm ι) :
    orbitDist (diagonal a) (diagonal b) ≤ ‖fun i ↦ a i - b (σ i)‖ := by
  let P := (σ⁻¹).permMatrix ℂ
  have hP : P ∈ unitaryGroup ι ℂ := by
    change ((σ⁻¹).permMatrix ℂ)ᴴ * (σ⁻¹).permMatrix ℂ = 1 ∧
      (σ⁻¹).permMatrix ℂ * ((σ⁻¹).permMatrix ℂ)ᴴ = 1
    simp [← Matrix.permMatrix_mul]
  have he : star P * diagonal b * P = diagonal (b ∘ σ) := by
    change ((σ⁻¹).permMatrix ℂ)ᴴ * diagonal b * (σ⁻¹).permMatrix ℂ = _
    rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]
  have h := orbitDist_le (diagonal a) (diagonal b) ⟨P, hP⟩
  change orbitDist _ _ ≤ ‖diagonal a - star P * diagonal b * P‖ at h
  simpa only [he, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, Function.comp_apply] using h

/-- The entries of the Sylvester residual in the separate eigenbases. -/
def spectralResidual (a b : ι → ℂ) (U : Mat ι) : Mat ι :=
  Matrix.of fun i j ↦ (b i - a j) * U i j

/-- The entries of the Sylvester residual are products of spectral gaps and unitary entries. -/
theorem spectralResidual_eq (a b : ι → ℂ) (U : Mat ι) :
    spectralResidual a b U = diagonal b * U - U * diagonal a := by
  ext i j
  simp only [spectralResidual, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  ring

namespace Verified

end Verified

namespace Verified

end Verified

end UnitaryOrbitAmplification
