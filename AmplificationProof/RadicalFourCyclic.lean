/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourNormality

/-! # A cyclic vector for the radical four-site output -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic

def radicalRawF : Matrix Four Four Cq := fun i j ↦ rawA i j - rawN i j * rat (weights j) 0
private def firstColumn (i : Four) : Cq := radicalRawF i 2
private def secondColumn : Four → Cq := radicalRawF *ᵥ firstColumn
private def thirdColumn : Four → Cq := radicalRawF *ᵥ secondColumn

private def minor : Cq :=
  firstColumn 0 * (secondColumn 1 * thirdColumn 3 - secondColumn 3 * thirdColumn 1) -
  secondColumn 0 * (firstColumn 1 * thirdColumn 3 - firstColumn 3 * thirdColumn 1) +
  thirdColumn 0 * (firstColumn 1 * secondColumn 3 - firstColumn 3 * secondColumn 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem minor_negative : Positive radicand (-minor.re) := by decide +kernel

private def columns {R : Type*} [CommRing R] (x y z : Four → R) : Matrix Four Four R :=
  Matrix.of fun i ↦ ![if i = 2 then 1 else 0, x i, y i, z i]

private theorem columns_det {R : Type*} [CommRing R] (x y z : Four → R) :
    (columns x y z).det = x 0*(y 1*z 3-y 3*z 1) - y 0*(x 1*z 3-x 3*z 1) + z 0*(x 1*y 3-x 3*y 1) := by
  rw [det_succ_column_zero, Fin.sum_univ_four]
  simp [columns, det_fin_three, Fin.succAbove, Fin.succ, submatrix_apply]
  ring

noncomputable def radicalKrylov (F : Mat) (v : Four → ℂ) : Mat :=
  Matrix.of fun i j ↦ ((F ^ (j : ℕ)) *ᵥ v) i

private theorem cyclic_simple (F P : Mat) (v : Four → ℂ) (b : Four → ℂ)
    (frame : (radicalKrylov F v).det ≠ 0) (invertible : P.det ≠ 0) (eq : P*F=diagonal b*P) :
    Function.Injective b := by
  have power (m : ℕ) : P*F^m=(diagonal b)^m*P := (show SemiconjBy P F (diagonal b) from eq).pow_right m
  have he : P*radicalKrylov F v = diagonal (P*ᵥv) * vandermonde b := by
    ext i j
    change (P *ᵥ ((F ^ (j : ℕ)) *ᵥ v)) i = _
    rw [mulVec_mulVec, power, ← mulVec_mulVec, diagonal_pow, mulVec_diagonal, diagonal_mul, vandermonde_apply]
    exact mul_comm ..
  apply det_vandermonde_ne_zero_iff.mp
  intro vanish
  have h := congrArg Matrix.det he
  rw [det_mul, det_mul, vanish, mul_zero] at h
  exact (mul_ne_zero invertible frame) h

noncomputable def radicalWeightedF : Mat := evaluated radicalRawF
private noncomputable def v : Four → ℂ := Pi.single 2 1

private theorem frame_det : (radicalKrylov radicalWeightedF v).det ≠ 0 := by
  let e := catSqrt radicand
  have c₁ : radicalWeightedF*ᵥv = e ∘ firstColumn := by
    ext i
    simp [radicalWeightedF,v,e,evaluated,firstColumn]
  have c₂ : radicalWeightedF*ᵥ(e ∘ firstColumn) = e ∘ secondColumn :=
    funext fun i ↦ (e.map_mulVec radicalRawF firstColumn i).symm
  have c₃ : radicalWeightedF*ᵥ(e ∘ secondColumn) = e ∘ thirdColumn :=
    funext fun i ↦ (e.map_mulVec radicalRawF secondColumn i).symm
  have data : radicalKrylov radicalWeightedF v = columns (e ∘ firstColumn) (e ∘ secondColumn) (e ∘ thirdColumn) := by
    ext i j
    fin_cases j
    · change (radicalWeightedF^0 *ᵥ v) i = if i = 2 then 1 else 0
      simp [v,Matrix.one_apply]
    · change (radicalWeightedF^1 *ᵥ v) i = (e ∘ firstColumn) i
      rw [pow_one,c₁]
    · change (radicalWeightedF^2 *ᵥ v) i = (e ∘ secondColumn) i
      rw [pow_two,← mulVec_mulVec,c₁,c₂]
    · change (radicalWeightedF^3 *ᵥ v) i = (e ∘ thirdColumn) i
      rw [pow_succ' radicalWeightedF 2,pow_two,← mulVec_mulVec,← mulVec_mulVec,c₁,c₂,c₃]
  have hm : (radicalKrylov radicalWeightedF v).det = e minor := by
    rw [data, columns_det]
    simp only [minor,Function.comp_apply,map_add,map_mul,map_sub]
  have sign := (atSqrt_pos_iff radicand (-minor.re)).mpr minor_negative
  rw [map_neg] at sign
  rw [hm]
  intro zero
  have real : atSqrt radicand minor.re = 0 := by
    simpa only [e,catSqrt_re,Complex.zero_re] using congrArg Complex.re zero
  simp only [real,neg_zero,lt_self_iff_false] at sign

theorem radical_weighted_intertwines : J*radicalWeightedF = B*J := by
  have form : radicalWeightedF = A-N*G := by
    have r : radicalRawF = rawA - rawN*rawG := Matrix.ext fun i j ↦ by simp [radicalRawF,rawG,mul_diagonal]
    rw [radicalWeightedF,evaluated,r,Matrix.map_sub _ (map_sub _),Matrix.map_mul]
    rfl
  have aj : J*A=A*J := by
    ext i j
    by_cases hij : i=j <;> simp [A,evaluated,rawA,J,hij,mul_comm]
  rw [form,B,Matrix.mul_sub,Matrix.sub_mul,aj]
  simp only [Matrix.mul_assoc,J_mul_J]

/-- Every unitary diagonalization of the radical output has four distinct sites. -/
theorem output_sites_injective (b : Four → ℂ) (U : unitaryGroup Four ℂ)
    (hu : B = U.val * diagonal b * U.valᴴ) : Function.Injective b := by
  have weights_pos (i : Four) : 0 < (weights i : ℝ) := by
    exact_mod_cast (show (0 : ℚ) < weights i by fin_cases i <;> decide +kernel)
  have dj : J.det ≠ 0 := by
    rw [J, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weights_pos i)).ne'
  have du : U.valᴴ.det ≠ 0 := by
    rw [det_conjTranspose]
    exact star_ne_zero.mpr (Matrix.UnitaryGroup.det_isUnit U).ne_zero
  apply cyclic_simple radicalWeightedF (U.valᴴ*J) v b frame_det
  · rw [det_mul]
    exact mul_ne_zero du dj
  · have hb : U.valᴴ*B=diagonal b*U.valᴴ := by
      rw [hu]
      simp only [← Matrix.mul_assoc,show U.valᴴ*U.val=1 from U.property.1,Matrix.one_mul]
    rw [Matrix.mul_assoc, radical_weighted_intertwines, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

/-- The radical output matrix has precisely four distinct complex eigenvalues. -/
theorem output_spectrum_card : (spectrum ℂ B).ncard = 4 := by
  obtain ⟨b,U,hb⟩ := Matrix.exists_unitary_diagonal_of_normal B B_normal
  have hi := output_sites_injective b U hb
  change B = Unitary.conjStarAlgAut ℂ _ U (diagonal b) at hb
  rw [hb, AlgEquiv.spectrum_eq, spectrum_diagonal, Set.ncard_range_of_injective hi]
  simp

end UnitaryOrbitAmplification.RadicalFourExample
