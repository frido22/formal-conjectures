/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourPencilEntries
public import AmplificationProof.PhysicalSpinInertia
public import AmplificationProof.PositiveDiagonalInertia

/-! # Positive diagonal congruence for the exact four-site output pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic
open scoped Kronecker

private theorem wt_pos (i : Four) : 0 < (weights i : ℝ) := by
  exact_mod_cast (by fin_cases i <;> decide +kernel : 0 < weights i)

private noncomputable def inverseRoot (i : Four) : ℝ := (Real.sqrt (weights i : ℝ))⁻¹

/-- The inverse root of the weight in a physical coordinate, for either spin. -/
noncomputable def pencilInverseRoot (p : Four × Four) : ℝ := (Real.sqrt (weights p.2 : ℝ))⁻¹

theorem pencilInverseRoot_pos (p : Four × Four) : 0 < pencilInverseRoot p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (wt_pos _))

private noncomputable def L : Mat := diagonal fun i ↦ (inverseRoot i : ℂ)

private theorem LJ : L*J=1 := by
  rw [L,J,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  simp [inverseRoot, (Real.sqrt_pos.mpr (wt_pos i)).ne']

private theorem JL : J*L=1 := mul_eq_one_comm.mp LJ

private theorem Jinv : J⁻¹=L := Matrix.inv_eq_left_inv LJ

private theorem square (i : Four) : (inverseRoot i:ℂ)*(inverseRoot i:ℂ)=((weights i)⁻¹:ℚ) := by
  have he : inverseRoot i * inverseRoot i=(weights i:ℝ)⁻¹ := by
    rw [inverseRoot,← _root_.mul_inv_rev,Real.mul_self_sqrt (wt_pos i).le]
  rw [← Complex.ofReal_mul,he]
  norm_cast

/-- The tensor factor of the congruence is a positive real diagonal matrix. -/
theorem spin_inverse_eq_diagonal :
    (1 : Mat) ⊗ₖ J⁻¹ = diagonal fun p ↦ (pencilInverseRoot p : ℂ) := by
  rw [Jinv,L,← diagonal_one,diagonal_kronecker_diagonal]
  simp [pencilInverseRoot,inverseRoot]

private theorem sym_N : rawNᵀ = rawN := by
  have h : rawHinvᵀ = rawHinv := by ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  have e : rawEᵀ = rawE := by ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  simp only [rawN,rawC,Matrix.transpose_add,Matrix.transpose_mul,transpose_transpose,h,e,Matrix.mul_assoc]

private theorem sym_scaled (i j : Four) : rawScaledOutput j i = rawScaledOutput i j := by
  have hn : rawN j i = rawN i j := congrArg (fun M : Matrix Four Four Cq ↦ M i j) sym_N
  by_cases h : i=j
  · subst j; rfl
  · simp [rawScaledOutput,rawA,h,Ne.symm h,hn]

private theorem rat_eval (x : ℚ) : catSqrt radicand (rat x 0) = (x : ℂ) := by
  apply Complex.ext <;> simp [rat]

private theorem scaled_eq : evaluated rawScaledOutput=L*B*L := by
  have eq : L*(J*N*J)*L=N := by
    rw [← Matrix.mul_assoc L (J*N),← Matrix.mul_assoc L J N,LJ,Matrix.one_mul,
      Matrix.mul_assoc N J L,JL,Matrix.mul_one]
  rw [B,Matrix.mul_sub,Matrix.sub_mul,eq]
  ext i j : 1
  change catSqrt radicand (rawA i j * rat ((weights j)⁻¹) 0 - rawN i j) = _
  simp only [map_sub,map_mul,rat_eval,Matrix.sub_apply,L,diagonal_mul,mul_diagonal]
  change _ - N i j=(inverseRoot i:ℂ)*A i j*(inverseRoot j:ℂ)-N i j
  congr 1
  by_cases hij : i=j
  · subst j
    change A i i * _=_
    rw [← square]
    ring
  · simp [A,evaluated,rawA,hij]

private theorem real_K (p q : Four) : (atSqrt radicand (rawK p q).re : ℂ) = K p q := by
  have h : (rawK p q).im=0 := by fin_cases p <;> fin_cases q <;> rfl
  change _ = catSqrt radicand (rawK p q)
  apply Complex.ext <;> simp [h]

private theorem spin_eval (p q : Four) (z : Cq) :
    (atSqrt radicand (rawRealSpinEntry p q z) : ℂ) =
      RealFourSpin.upper p q * catSqrt radicand z +
        star (RealFourSpin.upper q p * catSqrt radicand z) := by
  fin_cases p <;> fin_cases q <;> apply Complex.ext <;>
    norm_num [rawRealSpinEntry,RealFourSpin.upper,Matrix.smul_apply,cons_val_two,cons_val_three,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring

private theorem first_term (p q i j : Four) :
    (atSqrt radicand (if i=j then ((rawK p q).re+(if p=q then 1 else 0)) *
      ⟨(weights i)⁻¹,0⟩ else 0) : ℂ) =
      ((K+1) ⊗ₖ (L*L)) (p,i) (q,j) := by
  rw [L,diagonal_mul_diagonal,kronecker_apply,Matrix.add_apply,Matrix.one_apply]
  by_cases hi : i=j
  · subst j
    rw [ite_eq_left rfl,diagonal_apply_eq,map_mul,map_add,Complex.ofReal_mul,Complex.ofReal_add,
      real_K,square]
    split <;> simp
  · simp [hi]

private theorem form_eq :
    shiftedOutputForm=(K+1) ⊗ₖ (L*L) +
      (RealFourSpin.upper ⊗ₖ (L*B*L) + (RealFourSpin.upper ⊗ₖ (L*B*L))ᴴ) := by
  ext ⟨p,i⟩ ⟨q,j⟩ : 1
  change (atSqrt radicand (rawShiftedOutput (p,i) (q,j)) : ℂ)=_
  simp only [rawShiftedOutput,map_add,Complex.ofReal_add,first_term,spin_eval,Matrix.add_apply,
    conjTranspose_apply,kronecker_apply,← scaled_eq]
  change _+(_+star (_*catSqrt radicand (rawScaledOutput i j))) =
    _+(_+star (_*catSqrt radicand (rawScaledOutput j i)))
  rw [sym_scaled i j]
  rfl

/-- The real quadratic output form is an exact congruence of the shifted
physical pencil by the inverse of the contact weights' square roots. -/
theorem shiftedOutputForm_eq_congruence :
    shiftedOutputForm = ((1 : Mat) ⊗ₖ J⁻¹)ᴴ * (RealFourSpin.pencil K B + 1) *
      ((1 : Mat) ⊗ₖ J⁻¹) := by
  let D := (1 : Mat) ⊗ₖ L
  have self : Dᴴ=D := by
    change ((1 : Mat) ⊗ₖ L)ᴴ=_
    rw [conjTranspose_kronecker,conjTranspose_one]
    congr 1
    exact (isHermitian_diagonal_iff.mpr (fun i ↦ by simp [IsSelfAdjoint]) :
      (diagonal fun i : Four ↦ (inverseRoot i:ℂ)).IsHermitian).eq
  have sandwich (T M : Mat) : D*(T ⊗ₖ M)*D = T ⊗ₖ (L*M*L) := by
    rw [show D=(1 : Mat) ⊗ₖ L from rfl,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one]
  have hs (V : Matrix (Four×Four) (Four×Four) ℂ) : D*Vᴴ*D=(D*V*D)ᴴ := by
    simp only [conjTranspose_mul,self,Matrix.mul_assoc]
  have pen : RealFourSpin.pencil K B+1 =
      (K+1) ⊗ₖ (1 : Mat) + (RealFourSpin.upper ⊗ₖ B + (RealFourSpin.upper ⊗ₖ B)ᴴ) := by
    rw [RealFourSpin.pencil,add_kronecker,one_kronecker_one]
    abel
  rw [Jinv,pen]
  change shiftedOutputForm=Dᴴ*_*D
  rw [self,Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.add_mul,hs,
    sandwich (K+1) 1,sandwich RealFourSpin.upper B,Matrix.mul_one]
  exact form_eq

/-- Entrywise positive scaling in the form required by inertia invariance. -/
theorem shiftedOutputForm_eq_weighted :
    shiftedOutputForm = diagonal (fun p ↦ (pencilInverseRoot p : ℂ)) *
      (RealFourSpin.pencil K B+1) * diagonal (fun p ↦ (pencilInverseRoot p : ℂ)) := by
  rw [shiftedOutputForm_eq_congruence,spin_inverse_eq_diagonal]
  rw [(isHermitian_diagonal_iff.mpr (fun p ↦ by simp [IsSelfAdjoint]) :
    (diagonal fun p ↦ (pencilInverseRoot p : ℂ)).IsHermitian).eq]

private theorem physical_hermitian (hK : K.IsHermitian) : (RealFourSpin.pencil K B+1).IsHermitian := by
  apply IsHermitian.add _ isHermitian_one
  unfold RealFourSpin.pencil
  apply IsHermitian.add
  · unfold IsHermitian
    rw [conjTranspose_kronecker,hK.eq,conjTranspose_one]
  · simp [IsHermitian,add_comm]

theorem shiftedOutputForm_isHermitian (hK : K.IsHermitian) : shiftedOutputForm.IsHermitian := by
  rw [shiftedOutputForm_eq_congruence]
  exact isHermitian_conjTranspose_mul_mul _ (physical_hermitian hK)

/-- Both physical cutoff counts can be read from the real quadratic entries. -/
theorem shiftedOutputForm_inertia (hK : K.IsHermitian) :
    negativeCount shiftedOutputForm = negativeCount (RealFourSpin.pencil K B+1) ∧
    nonpositiveCount shiftedOutputForm = nonpositiveCount (RealFourSpin.pencil K B+1) := by
  rw [shiftedOutputForm_eq_weighted]
  exact inertia_positive_diagonal_congruence _ (physical_hermitian hK)
    pencilInverseRoot pencilInverseRoot_pos

end UnitaryOrbitAmplification.RadicalFourExample
