/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.StrictGram

/-! # A rank-one unitary rotation at a scalar site -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Rotate the scalar coordinate toward a given spectator column. -/
noncomputable def openingRotation (z : Matrix J Unit ℂ) (δ σ c : ℝ) : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ :=
  fromBlocks (c • 1) ((-σ) • zᴴ) (σ • z) (1-δ • (z*zᴴ))

/-- The rank-one rotation is unitary whenever its real parameters obey the
two scalar rotation identities. -/
theorem openingRotation_mem_unitary (z : Matrix J Unit ℂ) (h δ σ c : ℝ) (hz : zᴴ*z = h • 1)
    (hc : c=1-δ*h) (hσ : σ^2=δ*(2-δ*h)) : openingRotation z δ σ c ∈ unitaryGroup (Unit ⊕ J) ℂ := by
  let P := z*zᴴ
  have hP : Pᴴ = P := (isHermitian_mul_conjTranspose_self z).eq
  have hleft : zᴴ*P = h • zᴴ := by rw [show zᴴ*P=(zᴴ*z)*zᴴ from (Matrix.mul_assoc ..).symm,hz,Matrix.smul_mul,Matrix.one_mul]
  have hright : P*z = h • z := by rw [show P*z=z*(zᴴ*z) from Matrix.mul_assoc ..,hz,Matrix.mul_smul,Matrix.mul_one]
  have hsq : P*P = h • P := by
    change P*(z*zᴴ) = _
    rw [← Matrix.mul_assoc,hright,Matrix.smul_mul]
  have htot : c*c+(σ*σ)*h=1 := by rw [hc,← sq σ,hσ]; ring
  have hoff : -c*σ+σ-σ*δ*h=0 := by rw [hc]; ring
  have hbot : σ*σ-2*δ+δ*δ*h=0 := by rw [← sq σ,hσ]; ring
  apply mem_unitaryGroup_iff'.mpr
  change (fromBlocks (c • (1 : Matrix Unit Unit ℂ)) ((-σ) • zᴴ) (σ • z) (1-δ • P))ᴴ *
    fromBlocks (c • (1 : Matrix Unit Unit ℂ)) ((-σ) • zᴴ) (σ • z) (1-δ • P) = 1
  rw [fromBlocks_conjTranspose,fromBlocks_multiply,← fromBlocks_one]
  simp only [conjTranspose_smul,star_trivial,conjTranspose_one,conjTranspose_conjTranspose,conjTranspose_sub,hP]
  congr 1
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,hz,smul_smul]
    rw [← add_smul,← mul_assoc σ σ h,htot,one_smul]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hleft,smul_smul]
    calc _ = (-c*σ+σ-σ*δ*h) • zᴴ := by module
         _ = 0 := by rw [hoff,zero_smul]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,hright,smul_sub,smul_smul]
    calc _ = (-c*σ+σ-σ*δ*h) • z := by module
         _ = 0 := by rw [hoff,zero_smul]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,hsq,smul_sub,smul_smul]
    change ((-σ)*(-σ)) • P + _ = _
    calc _ = (1 : Matrix J J ℂ) + (σ*σ-2*δ+δ*δ*h) • P := by module
         _ = _ := by rw [hbot,zero_smul,add_zero]

omit [DecidableEq J] in
/-- The Gram matrix of a single column is its nonnegative squared norm. -/
theorem exists_opening_gram_scalar (z : Matrix J Unit ℂ) :
    ∃ a : ℝ, 0 ≤ a ∧ zᴴ*z = (a : ℂ) • 1 := by
  let a := ∑ i, Complex.normSq (z i ())
  refine ⟨a, Finset.sum_nonneg (fun i _ ↦ Complex.normSq_nonneg _), ?_⟩
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,a,Complex.normSq_eq_conj_mul_self]

/-- A positive small opening gives the prescribed spectator columns of a unitary. -/
theorem exists_opening_rotation (z : Matrix J Unit ℂ) (a : ℝ) (hz : zᴴ*z = (a : ℂ) • 1)
    (δ : ℝ) (hδ : 0 < δ) (hd : δ*a < 1) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∃ U : unitaryGroup (Unit ⊕ J) ℂ,
      U.val.toCols₂=fromRows ((-(σ : ℂ)) • zᴴ) (1-(δ : ℂ) • (z*zᴴ)) := by
  let σ := Real.sqrt (δ*(2-δ*a))
  have hp : 0 < δ*(2-δ*a) := mul_pos hδ (by linarith)
  have hzc : zᴴ*z = a • 1 := by simpa only [← Complex.coe_smul] using hz
  have hu := openingRotation_mem_unitary z a δ σ (1-δ*a) hzc rfl (Real.sq_sqrt hp.le)
  refine ⟨σ,(Real.sqrt_pos.mpr hp).ne',⟨_,hu⟩,?_⟩
  ext (i|i) j <;> simp [openingRotation, Complex.real_smul]

omit [Fintype J] in
/-- The square-root rotation path is continuous through its identity value
at zero, for any fixed spectator vector and squared length. -/
theorem openingRotation_sqrt_continuous (z : Matrix J Unit ℂ) (h : ℝ) :
    Continuous (fun δ : ℝ ↦ openingRotation z δ (Real.sqrt (δ*(2-δ*h))) (1-δ*h)) := by
  apply continuous_matrix
  rintro (i|i) (j|j) <;> simp only [openingRotation,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.sub_apply] <;> fun_prop

omit [Fintype J] in
theorem openingRotation_tendsto_one (z : Matrix J Unit ℂ) (h : ℝ) :
    Tendsto (fun δ : ℝ ↦ openingRotation z δ (Real.sqrt (δ*(2-δ*h))) (1-δ*h)) (𝓝 0) (𝓝 1) := by
  have he : openingRotation z 0 (Real.sqrt (0*(2-0*h))) (1-0*h) = 1 := by simp [openingRotation,fromBlocks_one]
  rw [← he]
  exact (openingRotation_sqrt_continuous z h).continuousAt

end UnitaryOrbitAmplification
