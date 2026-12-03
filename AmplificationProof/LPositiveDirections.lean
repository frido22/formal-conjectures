/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.OpeningForm
public import AmplificationProof.LChainData
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Three positive directions at an L-shaped contact -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped MatrixOrder ComplexOrder

local notation "Mat" i:arg => Matrix i i ℂ
local notation "J" => Fin 2

/-- In the eigenbasis of the right spectator block, the kernel current cancels
the off-diagonal entry on the left. The other right current completes a square. -/
theorem l_three_positive_directions (K : Mat J) (hK : K.IsHermitian) (g k : ℝ)
    (hg : K 1 1 = (g : ℂ)) (hk : 0 < k) (hstrict : k⁻¹ < g) :
    ∃ T : Matrix (J ⊕ J) (Unit ⊕ J) ℂ,
      (Tᴴ * fromBlocks K (-1) (-1) (diagonal ![0,(k : ℂ)]) * T).PosDef := by
  classical
  let A : Matrix J (Unit ⊕ J) ℂ := fromCols (of fun i _ ↦ ![1,0] i) !![0,0;1,0]
  let B : Matrix J (Unit ⊕ J) ℂ := fromCols
    (of fun i _ ↦ ![(K 0 0 - 1) / 2,0] i) !![K 0 1,0;(k⁻¹ : ℝ),1]
  let T := fromRows A B
  refine ⟨T, ?_⟩
  have h00 : (starRingEnd ℂ) (K 0 0) = K 0 0 := hK.apply 0 0
  have h10 : (starRingEnd ℂ) (K 0 1) = K 1 0 := hK.apply 1 0
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have hdiag : Tᴴ * fromBlocks K (-1) (-1) (diagonal ![0,(k : ℂ)]) * T =
      diagonal (Sum.elim (fun _ : Unit ↦ (1 : ℂ)) ![((g - k⁻¹ : ℝ) : ℂ), k]) := by
    simp only [T, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [A,B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,h00,h10,hg,htwo,
        Complex.ofReal_ne_zero.mpr hk.ne'] <;> ring
  rw [hdiag, posDef_diagonal_iff]
  rintro (_ | i)
  · exact zero_lt_one
  · fin_cases i
    · change (0 : ℂ) < ((g - k⁻¹ : ℝ) : ℂ)
      exact_mod_cast sub_pos.mpr hstrict
    · change (0 : ℂ) < (k : ℂ)
      exact_mod_cast hk

theorem defect_inverse_scalar (w : ℂ) (hw : w ≠ 0) :
    -w⁻¹ - star (w⁻¹) - 1 = (((1 - ‖w+1‖^2) / ‖w‖^2 : ℝ) : ℂ) := by
  have hn : (starRingEnd ℂ) w ≠ 0 := by simpa using hw
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self]
  change -w⁻¹ - (starRingEnd ℂ) w⁻¹ - 1 = _
  simp only [map_add, map_one, map_inv₀]
  field_simp [hw, hn]
  ring

noncomputable def lCurrent (M : Mat J) : Mat J := -M⁻¹ - (M⁻¹)ᴴ - 1

theorem lCurrent_diagonal (v q : J → ℂ) (hv : ∀ i, v i ≠ 0)
    (hq : ∀ i, -(v i)⁻¹ - star ((v i)⁻¹) - 1 = q i) :
    lCurrent (diagonal v) = diagonal q := by
  have hinv : (diagonal v)⁻¹ = diagonal (fun i ↦ (v i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j; simp [hv]
    · simp [h]
  rw [lCurrent,hinv]
  ext i j
  by_cases h : i=j
  · subst j; simpa using hq i
  · simp [h]

theorem lCurrent_conjugate (U D : Mat J) (hU : Uᴴ * U = 1) :
    lCurrent (U*D*Uᴴ) = U*lCurrent D*Uᴴ := by
  have hUU : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  rw [lCurrent, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv hU, Matrix.inv_eq_right_inv hU]
  simp only [lCurrent, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,
    Matrix.mul_assoc, hUU]

theorem l_rotated_entry (U : Mat J) (hU : Uᴴ*U=1) (u a p : ℝ)
    (hu : ‖U 0 1‖^2=u) :
    (Uᴴ*diagonal ![(a : ℂ),(p : ℂ)]*U) 1 1 = ((p+u*(a-p) : ℝ) : ℂ) := by
  have hnorm : (starRingEnd ℂ) (U 0 1)*U 0 1 + (starRingEnd ℂ) (U 1 1)*U 1 1=1 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] using
      congrFun (congrFun hU 1) 1
  have hn₀ : (starRingEnd ℂ) (U 0 1)*U 0 1=(u:ℂ) := by
    rw [← hu,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have hn₁ : (starRingEnd ℂ) (U 1 1)*U 1 1=1-(u:ℂ) := by linear_combination hnorm-hn₀
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
  linear_combination (a:ℂ)*hn₀ + (p:ℂ)*hn₁

private theorem l_normalized_currents {s e t b : ℂ} (H : NormalizedLChain s e t b)
    (U : Mat J) (hU : Uᴴ*U=1) :
    let M := star (-e) • diagonal ![s,t]
    let N := star (-e) • (e • (1 : Mat J) - U*diagonal ![1,b]*Uᴴ)
    IsUnit M ∧ IsUnit N ∧
      lCurrent M=diagonal ![((-2*chainWA s e : ℝ):ℂ),((2*chainP t e : ℝ):ℂ)] ∧
      lCurrent N=U*diagonal ![0,(((2*chainS b e)⁻¹ : ℝ):ℂ)]*Uᴴ := by
  classical
  intro M N
  let m (z : ℂ) := star (-e)*z
  let n (z : ℂ) := star (-e)*(e-z)
  have hc : ‖star (-e)‖=1 := by simpa using H.he
  have hcz : star (-e)≠0 := fun h ↦ by simp [h] at hc
  have hunit : star e*e=1 := by
    change (starRingEnd ℂ) e*e=1
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,H.he]
    norm_num
  have hm (z : ℂ) (hz : z≠0) :
      -(m z)⁻¹-star ((m z)⁻¹)-1 = (((1-‖z-e‖^2)/‖z‖^2 : ℝ):ℂ) := by
    rw [defect_inverse_scalar _ (mul_ne_zero hcz hz)]
    have h : m z+1=star (-e)*(z-e) := by simp only [m,star_neg,mul_sub,neg_mul,hunit]; ring
    rw [h,norm_mul,hc,one_mul,show ‖m z‖=‖z‖ by simp only [m,norm_mul,hc,one_mul]]
  have hn (z : ℂ) (hz : e≠z) :
      -(n z)⁻¹-star ((n z)⁻¹)-1 = (((1-‖z‖^2)/‖e-z‖^2 : ℝ):ℂ) := by
    rw [defect_inverse_scalar _ (mul_ne_zero hcz (sub_ne_zero.mpr hz))]
    have h : n z+1=star e*z := by simp only [n,star_neg,mul_sub,neg_mul,hunit]; ring
    rw [h,norm_mul,norm_star,H.he,one_mul,show ‖n z‖=‖e-z‖ by simp only [n,norm_mul,hc,one_mul]]
  have hv : ∀ i, (![m s,m t] : J → ℂ) i ≠ 0 := by
    intro i; fin_cases i
    · exact mul_ne_zero hcz H.hs₀
    · exact mul_ne_zero hcz H.t_ne_zero
  have hw : ∀ i, (![n 1,n b] : J → ℂ) i ≠ 0 := by
    intro i; fin_cases i
    · exact mul_ne_zero hcz (sub_ne_zero.mpr H.he₁)
    · exact mul_ne_zero hcz (sub_ne_zero.mpr H.b_ne_e.symm)
  have hM : M=diagonal ![m s,m t] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M,m]
  have hUU : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  have hN : N=U*diagonal ![n 1,n b]*Uᴴ := by
    calc
      N = U*(star (-e) • (e • 1-diagonal ![1,b]))*Uᴴ := by
        simp only [N,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,
          Matrix.mul_one,hUU]
      _ = _ := by
        congr 2
        ext i j; fin_cases i <;> fin_cases j <;> simp [n]
  have Uunit : IsUnit U := (isUnit_iff_isUnit_det U).mpr (isUnit_det_of_left_inverse hU)
  have Ustar : IsUnit Uᴴ := (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_right_inverse hU)
  have hdiagUnit (v : J → ℂ) (h : ∀ i,v i≠0) : IsUnit (diagonal v) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i ↦ isUnit_iff_ne_zero.mpr (h i)))
  rw [hM,hN,lCurrent_conjugate U _ hU]
  refine ⟨hdiagUnit _ hv,(Uunit.mul (hdiagUnit _ hw)).mul Ustar,?_,?_⟩
  · apply lCurrent_diagonal _ _ hv
    intro i; fin_cases i
    · change -(m s)⁻¹-star ((m s)⁻¹)-1=_
      rw [hm s H.hs₀]
      change (((1-‖s-e‖^2)/‖s‖^2 : ℝ):ℂ)=((-2*chainWA s e : ℝ):ℂ)
      congr 1
      unfold chainWA
      field_simp
      ring
    · change -(m t)⁻¹-star ((m t)⁻¹)-1=_
      rw [hm t H.t_ne_zero]
      change (((1-‖t-e‖^2)/‖t‖^2 : ℝ):ℂ)=((2*chainP t e : ℝ):ℂ)
      congr 1
      unfold chainP
      field_simp
  · congr 2
    apply lCurrent_diagonal _ _ hw
    intro i; fin_cases i
    · change -(n 1)⁻¹-star ((n 1)⁻¹)-1=0
      rw [hn 1 H.he₁]
      simp
    · change -(n b)⁻¹-star ((n b)⁻¹)-1=_
      rw [hn b H.b_ne_e.symm]
      change (((1-‖b‖^2)/‖e-b‖^2 : ℝ):ℂ)=(((2*chainS b e)⁻¹ : ℝ):ℂ)
      congr 1
      rw [chainS,norm_sub_rev b e]
      field_simp

/-- A strict arm inequality gives three positive directions for the opening
form of the normalized physical spectator. Both spectator currents are invertible. -/
theorem l_spectator_positive_directions {s e t b : ℂ} {u : ℝ}
    (H : NormalizedLChain s e t b) (U : Mat J) (hU : Uᴴ*U=1) (hu : ‖U 0 1‖^2=u)
    (hstrict : chainS b e < chainP t e-u*(chainP t e+chainWA s e)) :
    let M := star (-e) • diagonal ![s,t]
    let N := star (-e) • (e • (1 : Mat J) - U*diagonal ![1,b]*Uᴴ)
    IsUnit M ∧ IsUnit N ∧ ∃ T : Matrix (J ⊕ J) (Unit ⊕ J) ℂ,
      (Tᴴ*openingForm M N*T).PosDef := by
  classical
  intro M N
  obtain ⟨hM,hN,hL,hR⟩ := l_normalized_currents H U hU
  let a : ℝ := -2*chainWA s e
  let p : ℝ := 2*chainP t e
  let k : ℝ := (2*chainS b e)⁻¹
  let L : Mat J := diagonal ![(a:ℂ),(p:ℂ)]
  let R : Mat J := diagonal ![0,(k:ℂ)]
  let K := Uᴴ*L*U
  have hHerm : L.IsHermitian := by
    apply IsHermitian.ext
    intro i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hg : K 1 1=((p+u*(a-p):ℝ):ℂ) := l_rotated_entry U hU u a p hu
  have hk : 0<k := inv_pos.mpr (mul_pos (by norm_num) H.coefficients.2.2.1)
  have hgap : k⁻¹<p+u*(a-p) := by
    rw [show k⁻¹=2*chainS b e from inv_inv _]
    dsimp only [a,p]
    linarith only [hstrict]
  obtain ⟨W,hW⟩ := l_three_positive_directions K
    (isHermitian_conjTranspose_mul_mul U hHerm) _ k hg hk hgap
  let V : Mat (J ⊕ J) := fromBlocks U 0 0 U
  have hR' : Uᴴ*(U*R*Uᴴ)*U=R := calc
    _ = (Uᴴ*U)*R*(Uᴴ*U) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hU,Matrix.one_mul,Matrix.mul_one]
  have hform : Vᴴ*openingForm M N*V = fromBlocks K (-1) (-1) R := by
    rw [openingForm_eq]
    change Vᴴ*fromBlocks (lCurrent M) (-1) (-1) (lCurrent N)*V=_
    rw [show lCurrent M=L from hL,show lCurrent N=U*R*Uᴴ from hR]
    simp only [V,fromBlocks_conjTranspose,fromBlocks_multiply,conjTranspose_zero,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_one,
      neg_zero,add_zero,zero_add,hU,hR',K]
  refine ⟨hM,hN,V*W,?_⟩
  have hh : (Wᴴ*(Vᴴ*openingForm M N*V)*W).PosDef := by rw [hform]; exact hW
  simpa only [conjTranspose_mul,Matrix.mul_assoc] using hh

end UnitaryOrbitAmplification
