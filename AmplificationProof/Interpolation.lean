/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Contact
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Hermitian interpolation from the singular vectors at a minimizer -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq I] in
private theorem trace_blocks (P Q S T : Mat I) :
    (fromBlocks P Q S T).trace = P.trace + T.trace := by simp [trace, Fintype.sum_sum_type]

omit [DecidableEq I] [DecidableEq J] in
private theorem trace_dilation (X Y : Matrix I J ℂ) (M : Mat I) :
    ((fromRows X Y * (fromRows X Y)ᴴ) * hermitianDilation M).trace =
      ((Y*Xᴴ)*M).trace + ((Y*Xᴴ)ᴴ*Mᴴ).trace := by
  change (_ * fromBlocks 0 M Mᴴ 0).trace = _
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
    fromBlocks_multiply, trace_blocks, mul_zero, add_zero, conjTranspose_mul,
    conjTranspose_conjTranspose, add_comm]

omit [DecidableEq I] in
private theorem trace_commutator (C A G : Mat I) :
    (C*(G*A-A*G)).trace = ((A*C-C*A)*G).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc]

private theorem hermitian_of_stationary (C A : Mat I)
    (h : ∀ G : Mat I, Gᴴ = -G →
      (C*(G*A-A*G)).trace + (Cᴴ*(G*A-A*G)ᴴ).trace = 0) :
    (C*A + Cᴴ*Aᴴ).IsHermitian := by
  let K := C*A + Cᴴ*Aᴴ
  let G := K-Kᴴ
  have hg : Gᴴ = -G := by simp [G, neg_sub]
  have hstar : (G*A-A*G)ᴴ = G*Aᴴ-Aᴴ*G := by
    simp only [conjTranspose_sub, conjTranspose_mul, hg, mul_neg, neg_mul]
    abel
  have ht := h G hg
  rw [hstar, trace_commutator, trace_commutator, ← trace_add, ← add_mul] at ht
  have hid : (A*C-C*A) + (Aᴴ*Cᴴ-Cᴴ*Aᴴ) = Gᴴ := by
    simp only [G, K, conjTranspose_add, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose]
    abel
  rw [hid, trace_conjTranspose_mul_self_eq_zero_iff] at ht
  exact (sub_eq_zero.mp ht).symm

/-- The two halves of a factor of the density give singular vectors, with total
squared length one, and the Hermitian compatibility equation for interpolation. -/
theorem orbit_minimizer_frames [Nonempty I] (A B : Mat I) (hmin : orbitDist A B = ‖A-B‖) :
    ∃ X Y : Matrix I (I ⊕ I) ℂ,
      (X*Xᴴ).trace + (Y*Yᴴ).trace = 1 ∧
      (A-B)*Y = ‖A-B‖ • X ∧ (A-B)ᴴ*X = ‖A-B‖ • Y ∧
      ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian := by
  obtain ⟨R, hR, htr, htop, hstat⟩ := orbit_minimizer_density A B hmin
  obtain ⟨V, hv⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hR.nonneg
  change R = V*Vᴴ at hv
  let D := hermitianDilation (A-B)
  let gap := D - ‖A-B‖ • (1 : Mat (I ⊕ I))
  have hgap : gap * R = 0 := by
    simp only [gap, sub_mul, Matrix.smul_mul, one_mul, D, htop, sub_self]
  rw [hv] at hgap
  have hV := (mul_self_mul_conjTranspose_eq_zero V gap).mp hgap
  have he : D*V = ‖A-B‖ • V := by
    simpa only [gap, sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] using hV
  let X := V.toRows₁
  let Y := V.toRows₂
  have hrows : fromRows X Y = V := fromRows_toRows V
  have he' : fromRows ((A-B)*Y) ((A-B)ᴴ*X) = fromRows (‖A-B‖ • X) (‖A-B‖ • Y) := by
    rw [← hrows] at he
    change fromBlocks 0 (A-B) (A-B)ᴴ 0 * _ = _ at he
    simp only [fromBlocks_mul_fromRows, Matrix.zero_mul, zero_add, add_zero] at he
    rw [he]
    ext (i | i) j <;> rfl
  have hnorm : (X*Xᴴ).trace + (Y*Yᴴ).trace = 1 := by
    simpa only [hv, ← hrows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromRows_mul_fromCols, trace_blocks] using htr
  refine ⟨X, Y, hnorm, (fromRows_inj he').1, (fromRows_inj he').2,
    hermitian_of_stationary _ _ (fun G hg ↦ ?_)⟩
  have ht := hstat G 0 hg (by simp)
  simp only [zero_mul, mul_zero, sub_zero, hv, ← hrows, trace_dilation] at ht
  exact ht

omit [DecidableEq J] in
/-- Realize compatible interpolation data by a Hermitian matrix when a left inverse
of the input frame is available. -/
theorem exists_hermitian_interpolant (T F : Matrix J I ℂ) (L : Matrix I J ℂ)
    (hL : L*T = 1) (hTF : (Tᴴ*F).IsHermitian) :
    ∃ K : Mat J, K.IsHermitian ∧ K*T = F := by
  let Q := Tᴴ*F
  let K := F*L + (F*L)ᴴ - Lᴴ*Q*L
  refine ⟨K, ?_, ?_⟩
  · change Kᴴ = K
    simp only [K, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, show Qᴴ = Q from hTF, Matrix.mul_assoc]
    abel
  · have he : Fᴴ*T = Q := by simpa [Q] using hTF.eq
    simp only [K, Matrix.sub_mul, Matrix.add_mul, conjTranspose_mul, Matrix.mul_assoc, hL,
      Matrix.mul_one, he, add_sub_cancel_right]


omit [DecidableEq I] in
/-- A right inverse gives the Hermitian interpolant directly as the product of the data and that inverse. -/
theorem hermitian_interpolant_of_right_inverse (T F : Matrix J I ℂ) (R : Matrix I J ℂ)
    (hR : T*R = 1) (hTF : (Tᴴ*F).IsHermitian) :
    (F*R).IsHermitian ∧ (F*R)*T = F := by
  have hs : Tᴴ*F = Fᴴ*T := by simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using hTF.eq.symm
  have hrt : Rᴴ*Tᴴ = 1 := by rw [← conjTranspose_mul, hR, conjTranspose_one]
  have h : F = (F*R)ᴴ*T := by
    simpa only [← Matrix.mul_assoc, hrt, Matrix.one_mul, conjTranspose_mul] using congrArg (Rᴴ * ·) hs
  have hh : (F*R).IsHermitian := by
    change (F*R)ᴴ = F*R
    simpa only [Matrix.mul_assoc, hR, Matrix.mul_one] using (congrArg (· * R) h).symm
  exact ⟨hh, by simpa only [hh.eq] using h.symm⟩

/-- These are exactly the Hermitian changes to an interpolant that preserve its
action on the frame. The matrix in the middle is free to vary. -/
theorem hermitian_interpolants_iff (T : Matrix J I ℂ) (L : Matrix I J ℂ)
    (hL : L*T = 1) (K : Mat J) (hK : K.IsHermitian) (S : Mat J) :
    S.IsHermitian ∧ S*T = K*T ↔
      ∃ H : Mat J, H.IsHermitian ∧ S = K + (1-T*L)ᴴ * H * (1-T*L) := by
  let Q := 1-T*L
  have hQT : Q*T = 0 := by simp [Q, Matrix.sub_mul, Matrix.mul_assoc, hL]
  constructor
  · rintro ⟨hS, he⟩
    let H := S-K
    have hH : H.IsHermitian := hS.sub hK
    have hHT : H*T = 0 := by simp only [H, Matrix.sub_mul, he, sub_self]
    have hHQ : H*Q = H := by simp [Q, Matrix.mul_sub, ← Matrix.mul_assoc, hHT]
    have hQH : Qᴴ*H = H := by simpa only [conjTranspose_mul, hH.eq] using congrArg conjTranspose hHQ
    refine ⟨H, hH, ?_⟩
    change S = K + Qᴴ*H*Q
    rw [hQH, hHQ]
    dsimp only [H]
    abel
  · rintro ⟨H, hH, rfl⟩
    refine ⟨hK.add (isHermitian_conjTranspose_mul_mul _ hH), ?_⟩
    change (K + Qᴴ*H*Q)*T = _
    simp [Matrix.add_mul, Matrix.mul_assoc, hQT]

/-- Action of the two-by-two Hermitian dilation on all physical columns at once. -/
def frameAction (M : Mat I) (T : Matrix (J ⊕ J) I ℂ) : Matrix (J ⊕ J) I ℂ :=
  fromRows (T.toRows₂*M) (T.toRows₁*Mᴴ)

omit [DecidableEq I] in
/-- For a stationary frame with a right inverse, the singular-vector equations
give exact contacts at both cutoffs without a padding parameter. -/
theorem exact_contacts_of_right_inverse (A B : Mat I) (X Y : Matrix I J ℂ) (d : ℝ)
    (hx : (A-B)*Y = d • X) (hy : (A-B)ᴴ*X = d • Y)
    (hc : ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian)
    (R : Matrix I (J ⊕ J) ℂ) (hR : (fromRows Yᴴ Xᴴ)*R = 1) :
    let T := fromRows Yᴴ Xᴴ
    ∃ S : Mat (J ⊕ J), S.IsHermitian ∧ S*T+frameAction A T = 0 ∧ S*T+frameAction B T = (-d) • T := by
  let T := fromRows Yᴴ Xᴴ
  have hcomp : (Tᴴ*frameAction A T).IsHermitian := by
    simpa only [T, frameAction, toRows₁_fromRows, toRows₂_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc] using hc
  obtain ⟨hh, hT⟩ := hermitian_interpolant_of_right_inverse T (frameAction A T) R hR hcomp
  refine ⟨-(frameAction A T*R), hh.neg, by rw [Matrix.neg_mul, hT, neg_add_cancel], ?_⟩
  have h₁ := congrArg conjTranspose hy
  have h₂ := congrArg conjTranspose hx
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_smul,
    star_trivial, Matrix.mul_sub] at h₁ h₂
  rw [Matrix.neg_mul, hT]
  ext (i | i) j <;> simp only [T, frameAction, toRows₁_fromRows, toRows₂_fromRows, Matrix.add_apply,
    fromRows_apply_inl, fromRows_apply_inr, Matrix.neg_apply, Matrix.smul_apply, neg_smul]
  · have he := congrFun (congrFun h₁ i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at he
    linear_combination -he
  · have he := congrFun (congrFun h₂ i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at he
    linear_combination -he

/-- Add independent physical coordinates to one half of the frame. -/
noncomputable def paddedFrame (X Y : Matrix I J ℂ) (e : ℝ) : Matrix ((J ⊕ I) ⊕ (J ⊕ I)) I ℂ :=
  fromRows (fromRows Yᴴ (e • (1 : Mat I))) (fromRows Xᴴ 0)

/-- Right-hand error before multiplication by the padding parameter. -/
noncomputable def paddingResidual (D : Mat I) (t : ℝ) : Matrix ((J ⊕ I) ⊕ (J ⊕ I)) I ℂ :=
  fromRows (fromRows (0 : Matrix J I ℂ) (t • (1 : Mat I)))
    (fromRows (0 : Matrix J I ℂ) (-Dᴴ))

omit [Fintype J] [DecidableEq J] in
private theorem frameAction_padded (M : Mat I) (X Y : Matrix I J ℂ) (e : ℝ) :
    frameAction M (paddedFrame X Y e) =
      fromRows (fromRows (Xᴴ*M) 0) (fromRows (Yᴴ*Mᴴ) (e • Mᴴ)) := by
  simp [frameAction, paddedFrame]

/-- Padding the upper half of the frame yields a Hermitian pencil with an exact
left contact equation. The entire right residual is an explicit multiple of the
padding parameter, even when the original frame has deficient rank. -/
theorem orbit_minimizer_padded_contacts [Nonempty I] (A B : Mat I)
    (hmin : orbitDist A B = ‖A-B‖) :
    ∃ X Y : Matrix I (I ⊕ I) ℂ, (X*Xᴴ).trace + (Y*Yᴴ).trace = 1 ∧
      ∀ e : ℝ, e ≠ 0 →
        let T := paddedFrame X Y e
        ∃ S : Mat (((I ⊕ I) ⊕ I) ⊕ ((I ⊕ I) ⊕ I)), S.IsHermitian ∧
          S*T + frameAction A T = 0 ∧
          S*T + frameAction B T + ‖A-B‖ • T = e • paddingResidual (A-B) ‖A-B‖ := by
  obtain ⟨X, Y, hn, hx, hy, hc⟩ := orbit_minimizer_frames A B hmin
  refine ⟨X, Y, hn, fun e he ↦ ?_⟩
  let T := paddedFrame X Y e
  let L : Matrix I (((I ⊕ I) ⊕ I) ⊕ ((I ⊕ I) ⊕ I)) ℂ :=
    fromCols (fromCols 0 (e⁻¹ • (1 : Mat I))) 0
  have hL : L*T = 1 := by
    simp [L, T, paddedFrame, fromCols_mul_fromRows, smul_smul, he]
  have hcomp : (Tᴴ * frameAction A T).IsHermitian := by
    rw [show frameAction A T = _ from frameAction_padded A X Y e]
    simpa only [T, paddedFrame, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, conjTranspose_conjTranspose, Matrix.zero_mul, Matrix.mul_zero,
      conjTranspose_zero, add_zero, Matrix.mul_assoc, conjTranspose_mul] using hc
  obtain ⟨K, hK, hKT⟩ := exists_hermitian_interpolant T _ L hL hcomp
  refine ⟨-K, hK.neg, by rw [Matrix.neg_mul, hKT, neg_add_cancel], ?_⟩
  have hx' := congrArg conjTranspose hx
  have hy' := congrArg conjTranspose hy
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, star_trivial,
    conjTranspose_sub, Matrix.mul_sub] at hx' hy'
  rw [Matrix.neg_mul, hKT, frameAction_padded, frameAction_padded]
  ext ((i | i) | (i | i)) j <;>
    simp only [paddedFrame, paddingResidual, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, fromRows_apply_inl, fromRows_apply_inr, Matrix.zero_apply,
      smul_zero, neg_zero, add_zero, zero_add]
  · have h := congrFun (congrFun hy' i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at h
    linear_combination -h
  · exact smul_comm _ _ _
  · have h := congrFun (congrFun hx' i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at h
    linear_combination -h
  · simp [sub_eq_add_neg, add_comm]

omit [DecidableEq I] in
/-- On a joint eigenvector of a matrix and its adjoint, the frame action is the
ordinary auxiliary site matrix in the Hermitian pencil. -/
theorem frameAction_eigenvector (M : Mat I) (T : Matrix (J ⊕ J) I ℂ)
    {v : I → ℂ} {z : ℂ} (hv : M *ᵥ v = z • v) (hv' : Mᴴ *ᵥ v = star z • v) :
    frameAction M T *ᵥ v = hermitianDilation (z • (1 : Mat J)) *ᵥ (T *ᵥ v) := by
  change _ = fromBlocks 0 (z • (1 : Mat J)) (z • (1 : Mat J))ᴴ 0 *ᵥ _
  rw [← fromRows_toRows T]
  simp [frameAction, ← mulVec_mulVec, hv, hv', fromBlocks_mulVec, mulVec_smul, smul_mulVec]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem paddedFrame_mulVec_ne_zero (X Y : Matrix I J ℂ) {e : ℝ} (he : e ≠ 0)
    {v : I → ℂ} (hv : v ≠ 0) : paddedFrame X Y e *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have h₀ : e • v = 0 := by
    funext i
    simpa [paddedFrame, smul_mulVec] using congrFun h (Sum.inl (Sum.inr i))
  exact (smul_eq_zero.mp h₀).resolve_left he

end UnitaryOrbitAmplification
