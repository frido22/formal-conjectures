/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Complex.BigOperators

/-! # The norm of a completion on orthogonal contact spaces -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {I K : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype K] [DecidableEq K]

omit [DecidableEq I] [Nonempty I] [Fintype K] [DecidableEq K] in
private theorem transposed_cross (P V : Matrix I K ℂ) : Pᵀ*Vᵀᴴ=(Vᴴ*P)ᵀ := by
  rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]

private theorem gram_norm_le_trace (Y : Matrix I I ℂ) : ‖Y*Yᴴ‖ ≤ (Y*Yᴴ).trace.re := by
  have hs := posSemidef_self_mul_conjTranspose Y
  have hm := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hs.nonneg
  rw [hs.isHermitian.spectrum_real_eq_range_eigenvalues] at hm
  obtain ⟨m,hm⟩ := hm
  rw [← hm, hs.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.single_le_sum (fun j _ ↦ hs.eigenvalues_nonneg j) (Finset.mem_univ m)

/-- A unit singular subspace and an orthogonal symmetric completion with Frobenius norm at most
one together give a contraction. The trace condition only uses matrices of the column dimension. -/
theorem double_contact_norm_le_one (P V : Matrix I K ℂ) (L E : Matrix K K ℂ)
    (herm : Lᴴ=L) (inv : L*(Pᴴ*P)=1) (realGram : (Pᴴ*P)ᵀ=Pᴴ*P) (perp : Pᴴ*V=0)
    (cost : ((Vᴴ*V)*E*(Vᴴ*V)ᵀ*Eᴴ).trace.re ≤ 1) :
    ‖P*L*Pᵀ+V*E*Vᵀ‖ ≤ 1 := by
  let X := P*L*Pᵀ
  let Y := V*E*Vᵀ
  let Q := P*L*Pᴴ
  have pstar : Pᵀ*Pᵀᴴ=Pᴴ*P := (transposed_cross P P).trans realGram
  have xx : X*Xᴴ=Q := by
    calc
      _ = P*(L*(Pᵀ*Pᵀᴴ))*Lᴴ*Pᴴ := by simp only [X, conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [pstar, inv, Matrix.mul_one, herm]
  have idp : Q*Q=Q := by
    calc
      _ = P*(L*(Pᴴ*P))*L*Pᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = _ := by rw [inv, Matrix.mul_one]
  have qherm : Q.IsHermitian := by
    change (P*L*Pᴴ)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, herm, Matrix.mul_assoc, Q]
  have qnorm : ‖Q‖ ≤ 1 := IsStarProjection.norm_le Q ⟨idp, qherm.isSelfAdjoint⟩
  have cross : Pᵀ*Vᵀᴴ=0 := by
    rw [transposed_cross, show Vᴴ*P=0 by simpa using congrArg Matrix.conjTranspose perp, transpose_zero]
  have xy : X*Yᴴ=0 := by
    calc
      _ = P*L*(Pᵀ*Vᵀᴴ)*Eᴴ*Vᴴ := by simp only [X,Y,conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by simp [cross]
  have yx : Y*Xᴴ=0 := by simpa using congrArg Matrix.conjTranspose xy
  have qy : Q*(Y*Yᴴ)=0 := by
    calc
      _ = (P*L*(Pᴴ*V)*E*Vᵀ)*Yᴴ := by simp only [Q,Y,Matrix.mul_assoc]
      _ = _ := by simp [perp]
  have yy : Y*Yᴴ=V*(E*(Vᴴ*V)ᵀ*Eᴴ)*Vᴴ := by
    calc
      _ = V*(E*(Vᵀ*Vᵀᴴ)*Eᴴ)*Vᴴ := by simp only [Y,conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [transposed_cross]
  have tr : (Y*Yᴴ).trace=((Vᴴ*V)*E*(Vᴴ*V)ᵀ*Eᴴ).trace := by
    rw [yy, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have small := (gram_norm_le_trace Y).trans (tr ▸ cost)
  have total : (X+Y)*(X+Y)ᴴ=Q+Y*Yᴴ := by
    simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, xx, xy, yx, add_zero, zero_add]
  have bound : ‖(X+Y)*(X+Y)ᴴ‖ ≤ 1 := by
    rw [total, qherm.isSelfAdjoint.norm_add_eq_max
      (isHermitian_mul_conjTranspose_self Y).isSelfAdjoint qy]
    exact max_le qnorm small
  change ‖X+Y‖ ≤ 1
  rw [← star_eq_conjTranspose, CStarRing.norm_self_mul_star] at bound
  nlinarith only [bound, norm_nonneg (X+Y)]

end UnitaryOrbitAmplification
