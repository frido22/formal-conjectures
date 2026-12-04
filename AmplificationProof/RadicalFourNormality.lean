/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AmplificationProof.RadicalFourUpper

/-! # Normality of a weighted complex symmetric completion -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private theorem weighted_expansion (A B J N P G : M)
    (hA : Commute A J) (hB : Commute B J) (weight : J * J = G) :
    (A - J * N * J) * (B - J * P * J) =
      A * B + J * (N * G * P - A * P - N * B) * J := by
  have left : A * (J * P * J) = J * (A * P) * J := by
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, hA.eq]
    simp only [Matrix.mul_assoc]
  have right : J * N * J * B = J * (N * B) * J := by
    simp only [Matrix.mul_assoc, hB.eq.symm]
  have mid : (J * N * J) * (J * P * J) = J * (N * G * P) * J := by
    rw [← weight]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, left, right, mid]
  noncomm_ring

/-- Normality reduces to a calculation over the original coefficient field.
Only the diagonal weight is needed there, even when its square root enters the
physical matrix. -/
theorem normal_of_weighted_completion (A J G N : M) (hA : IsStarNormal A)
    (hJ : Jᴴ = J) (weight : J * J = G) (hAJ : Commute A J) (hSJ : Commute Aᴴ J)
    (balanced : Nᴴ * G * N - Aᴴ * N - Nᴴ * A = N * G * Nᴴ - A * Nᴴ - N * Aᴴ) :
    IsStarNormal (A - J * N * J) := by
  constructor
  change (A - J * N * J)ᴴ * (A - J * N * J) = (A - J * N * J) * (A - J * N * J)ᴴ
  have adj : (A - J * N * J)ᴴ = Aᴴ - J * Nᴴ * J := by
    simp only [conjTranspose_sub, conjTranspose_mul, hJ, Matrix.mul_assoc]
  have commute : Aᴴ * A = A * Aᴴ := hA.star_comm_self.eq
  rw [adj, weighted_expansion _ _ _ _ _ _ hSJ hAJ weight,
    weighted_expansion _ _ _ _ _ _ hAJ hSJ weight, balanced, commute]

private theorem evaluated_sub (S T : Matrix Four Four Cq) :
    evaluated (S - T) = evaluated S - evaluated T :=
  Matrix.map_sub _ (map_sub _) S T

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32000 in
private theorem coefficients_balance :
    rawNᴴ * rawG * rawN - rawAᴴ * rawN - rawNᴴ * rawA =
      rawN * rawG * rawNᴴ - rawA * rawNᴴ - rawN * rawAᴴ := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem A_diagonal :
    A = diagonal (fun i ↦ RadicalFourArithmetic.catSqrt radicand (rawSites i)) := by
  ext i j
  by_cases h : i = j <;> simp [A, evaluated, rawA, diagonal, h]

theorem A_normal : IsStarNormal A := by
  rw [A_diagonal]
  constructor
  simp [Matrix.star_eq_conjTranspose, Commute, SemiconjBy, diagonal_conjTranspose,
    diagonal_mul_diagonal, mul_comm]

/-- The second physical matrix in the unit-radius example is normal. -/
theorem B_normal : IsStarNormal B := by
  have commute (v : Four → ℂ) : Commute (diagonal v) J := by
    change diagonal v * diagonal _ = diagonal _ * diagonal v
    simp [diagonal_mul_diagonal, mul_comm]
  apply normal_of_weighted_completion A J G N A_normal J_conjTranspose J_mul_J
  · rw [A_diagonal]; apply commute
  · rw [A_diagonal, diagonal_conjTranspose]; apply commute
  · simpa only [evaluated_sub, evaluated_mul, evaluated_conjTranspose, A, G, N] using
      congrArg evaluated coefficients_balance

end UnitaryOrbitAmplification.RadicalFourExample
