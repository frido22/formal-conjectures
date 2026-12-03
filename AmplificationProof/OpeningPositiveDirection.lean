/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.UnitaryComplement
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Extending a positive compression by a transverse direction -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped MatrixOrder ComplexOrder

local notation "Mat" I:arg => Matrix I I ℂ
variable {Ω J L : Type*} [Fintype Ω] [Fintype J] [Fintype L]

/-- A positive compression of dimension greater than the number of columns of
`K` supplies a positive direction orthogonal to `K` for the given form. -/
theorem positive_column_orthogonal_to_frame (D : Mat Ω) (K : Matrix Ω J ℂ) (T : Matrix Ω L ℂ)
    (hdim : Fintype.card J < Fintype.card L) (hT : (Tᴴ*D*T).PosDef) :
    ∃ w : Matrix Ω Unit ℂ, Kᴴ*D*w=0 ∧ (wᴴ*D*w).PosDef := by
  let F := mulLeftLinearMap Unit ℂ (Kᴴ*D*T)
  have hd : Module.finrank ℂ (Matrix J Unit ℂ) < Module.finrank ℂ (Matrix L Unit ℂ) := by
    simpa [Module.finrank_matrix] using hdim
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hd (f := F))
  have hzero : (Kᴴ*D*T)*z=0 := hz
  obtain ⟨j,hj⟩ : ∃ j, z j () ≠ 0 := by
    by_contra! hall
    exact hn (by ext i u; exact hall i)
  have hi : Function.Injective z.mulVec := by
    intro x y h
    funext u
    apply mul_left_cancel₀ hj
    simpa [Matrix.mulVec,dotProduct] using congrFun h j
  refine ⟨T*z, by simpa only [Matrix.mul_assoc] using hzero, ?_⟩
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using hT.conjTranspose_mul_mul_same hi

private theorem positive_orthogonal_columns [DecidableEq J] (D : Mat Ω) (hD : D.IsHermitian)
    (K : Matrix Ω J ℂ) (w : Matrix Ω Unit ℂ) (hK : (Kᴴ*D*K).PosDef) (hw : (wᴴ*D*w).PosDef)
    (ho : Kᴴ*D*w=0) : ((fromCols w K)ᴴ*D*fromCols w K).PosDef := by
  have hwo : wᴴ*D*K=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,hD.eq,conjTranspose_zero,Matrix.mul_assoc]
      using congrArg conjTranspose ho
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul,fromRows_mul_fromCols,ho,hwo]
  let _ := hw.isUnit.invertible
  have hs := (PosDef.fromBlocks₁₁ (0 : Matrix Unit J ℂ) (Kᴴ*D*K) hw).mpr (by simpa using hK.posSemidef)
  have hp : (fromBlocks (wᴴ*D*w) 0 0 (Kᴴ*D*K)).PosSemidef := by simpa using hs
  exact hp.posDef_iff_isUnit.mpr (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hw.isUnit,hK.isUnit⟩)

/-- For a frame stacked from two invertible matrices, the extra positive
column has different coordinates in the two blocks. -/
theorem exists_opening_positive_direction [DecidableEq J] (M N : Mat J) (hM : IsUnit M) (hN : IsUnit N)
    (D : Mat (J ⊕ J)) (hD : D.IsHermitian) (T : Matrix (J ⊕ J) L ℂ)
    (hdim : Fintype.card J < Fintype.card L) (hK : ((fromRows M N)ᴴ*D*fromRows M N).PosDef)
    (hT : (Tᴴ*D*T).PosDef) :
    ∃ w : Matrix (J ⊕ J) Unit ℂ, (fromRows M N)ᴴ*D*w=0 ∧ (wᴴ*D*w).PosDef ∧
      M⁻¹*w.toRows₁-N⁻¹*w.toRows₂ ≠ 0 ∧ ((fromCols w (fromRows M N))ᴴ*D*fromCols w (fromRows M N)).PosDef := by
  let K := fromRows M N
  obtain ⟨w,ho,hp⟩ := positive_column_orthogonal_to_frame D K T hdim hT
  refine ⟨w,ho,hp,?_,positive_orthogonal_columns D hD K w hK hp ho⟩
  intro hz
  let x := M⁻¹*w.toRows₁
  have hx : x=N⁻¹*w.toRows₂ := sub_eq_zero.mp hz
  have h₁ : M*x=w.toRows₁ := by
    rw [show M*x = M*(M⁻¹*w.toRows₁) from rfl, ← Matrix.mul_assoc, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mul]
  have h₂ : N*x=w.toRows₂ := by
    rw [hx,← Matrix.mul_assoc,mul_nonsing_inv N (N.isUnit_iff_isUnit_det.mp hN),Matrix.one_mul]
  have he : K*x=w := by rw [show K=fromRows M N from rfl,fromRows_mul,h₁,h₂,fromRows_toRows]
  have hzero : wᴴ*D*w=0 := calc
    _ = (K*x)ᴴ*D*w := by rw [he]
    _ = xᴴ*(Kᴴ*D*w) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = 0 := by rw [ho,Matrix.mul_zero]
  exact (ne_of_gt hp.det_pos) (by rw [hzero]; exact det_zero)

end UnitaryOrbitAmplification
