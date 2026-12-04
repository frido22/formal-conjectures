/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourData
public import AmplificationProof.RadicalFourUpperCore

/-! # Exact unit-radius upper bound for the quadratic four-site pair -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic
open scoped Matrix.Norms.L2Operator

theorem J_conjTranspose : Jᴴ = J := by
  ext i j
  by_cases h : i=j <;> simp [J, h, Ne.symm]

theorem J_transpose : Jᵀ = J := diagonal_transpose _

private theorem eval_weight (x : ℚ) : catSqrt radicand (rat x 0) = (x : ℂ) := by
  apply Complex.ext <;> simp [rat]

theorem J_mul_J : J*J=G := by
  have nonneg (i : Four) : 0 ≤ (weights i : ℝ) := by
    exact_mod_cast (by fin_cases i <;> decide +kernel : (0 : ℚ) ≤ weights i)
  rw [J, diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = j
  · subst j
    simp [G, evaluated, rawG, eval_weight, ← Complex.ofReal_mul, Real.mul_self_sqrt (nonneg i)]
  · simp [G, evaluated, rawG, hi]

private def smallGram : Matrix Two Two Cq := rawWᴴ*rawG*rawW
private def smallCost : Cq := (smallGram*rawE*smallGramᵀ*rawEᴴ).trace

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private theorem inactive_check : Positive radicand (1-smallCost.re) := by decide +kernel

private theorem inactive : ((Wᴴ*G*W)*E*(Wᴴ*G*W)ᵀ*Eᴴ).trace.re ≤ 1 := by
  have proj : (Wᴴ*G*W)*E*(Wᴴ*G*W)ᵀ*Eᴴ = evaluated (smallGram*rawE*smallGramᵀ*rawEᴴ) := by
    simp only [W, G, E, smallGram, evaluated_mul, evaluated_transpose, evaluated_conjTranspose]
  rw [proj]
  have he : (evaluated (smallGram*rawE*smallGramᵀ*rawEᴴ)).trace = catSqrt radicand smallCost := by
    exact (AddMonoidHom.map_trace (catSqrt radicand) _).symm
  rw [he, catSqrt_re]
  have h := (atSqrt_pos_iff _ _).mpr inactive_check
  rw [map_sub, map_one, sub_pos] at h
  exact h.le

private theorem contact_data :
    Hinvᴴ=Hinv ∧ Hinv*H=1 ∧ Hᵀ=H ∧ Zᴴ*G*Z=H ∧ Zᴴ*G*W=0 := by
  have a : rawHinvᴴ=rawHinv := by ext i j : 1; fin_cases i <;> fin_cases j <;> decide +kernel
  have b : rawHinv*rawH=1 := by ext i j : 1; fin_cases i <;> fin_cases j <;> decide +kernel
  have c : rawHᵀ=rawH := by ext i j : 1; fin_cases i <;> fin_cases j <;> decide +kernel
  have d : rawZᴴ*rawG*rawZ=rawH := by ext i j : 1; fin_cases i <;> fin_cases j <;> decide +kernel
  have e : rawZᴴ*rawG*rawW=0 := by ext i j : 1; fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [Hinv, evaluated_conjTranspose] using congrArg evaluated a
  · rw [Hinv, H, ← evaluated_mul, b]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · simpa only [H, evaluated_transpose] using congrArg evaluated c
  · simpa only [Z, G, H, evaluated_mul, evaluated_conjTranspose] using congrArg evaluated d
  · rw [Z, G, W, ← evaluated_conjTranspose, ← evaluated_mul, ← evaluated_mul, e]
    exact Matrix.map_zero _ (map_zero _)

private theorem weighted_gram (X Y : Matrix Four Two ℂ) : (J*X)ᴴ*(J*Y)=Xᴴ*G*Y := by
  rw [conjTranspose_mul, J_conjTranspose, ← J_mul_J]
  simp only [Matrix.mul_assoc]

private theorem residual_decomposition :
    A-B=(J*Z)*Hinv*(J*Z)ᵀ+(J*W)*E*(J*W)ᵀ := by
  have hc : C=Z*Hinv*Zᵀ := by simp only [C, Z, Hinv, rawC, evaluated_mul, evaluated_transpose]
  rw [B, sub_sub_cancel, N_eq, hc, Matrix.mul_add, Matrix.add_mul]
  simp only [transpose_mul, J_transpose, Matrix.mul_assoc]

/-- The prescribed alignment has operator-norm error at most one. -/
theorem physical_upper : ‖A-B‖ ≤ 1 := by
  obtain ⟨herm, inv, realGram, gramZ, perp⟩ := contact_data
  rw [residual_decomposition]
  exact double_contact_norm_le_one (J*Z) (J*W) Hinv E herm
    (by rw [weighted_gram, gramZ, inv]) (by rw [weighted_gram, gramZ, realGram])
    (by rw [weighted_gram, perp]) (by rw [weighted_gram]; exact inactive)

/-- The same upper bound holds on every positive finite amplification. -/
theorem stable_upper (k : ℕ) [NeZero k] : orbitDist (amplify k A) (amplify k B) ≤ 1 := by
  apply (orbitDist_amplify_le ..).trans
  exact (orbitDist_le A B 1).trans (by simpa using physical_upper)

end UnitaryOrbitAmplification.RadicalFourExample
