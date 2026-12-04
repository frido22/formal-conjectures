/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourNormality
public import AmplificationProof.NormalSegmentMatching

/-! # A strict spectral matching gap for the radical four-site pair -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic
open scoped Matrix.Norms.L2Operator

noncomputable def inputSite (i : Four) : ℂ := catSqrt radicand (rawSites i)

theorem A_eq_diagonal_inputSite : A=diagonal inputSite := by
  ext i j
  by_cases h : i=j <;> simp [A,evaluated,rawA,inputSite,h]

/-- Numerators of the four Gaussian rational disk centers, with common denominator 10^48. -/
def approxNumerator : Four → ℤ × ℤ :=
  ![(-491396240429439872576493843898000936235430092470,-204082993531881217445443069843460334838222424140),
    (-517273354255621646309067399450167508398597955299,-152130617875166297940822068541380667749946099023),
    (2790806605553248819762167412950788271041219437,-275565237844176529040055024452333033548656517721),
    (-374747785755315433265113353932046191539652227556,369239028109207905628524514530608049527697666211)]

def approxRe (i : Four) : ℚ := (approxNumerator i).1/10^48
def approxIm (i : Four) : ℚ := (approxNumerator i).2/10^48

noncomputable def approxOutput (i : Four) : ℂ := ⟨approxRe i,approxIm i⟩

private def rawCenter (i : Four) : Cq := rat (approxRe i) (approxIm i)
private theorem center_eq (i : Four) : catSqrt radicand (rawCenter i)=approxOutput i := by
  apply Complex.ext <;> simp [approxOutput,rawCenter,rat]

private def radius : ℚ := 1/10^10
private def cutoff : ℚ := 10009/10000

private def shifted (i : Four) : Matrix Four Four Cq :=
  diagonal (fun j ↦ rawSites j-rawCenter i) - rawN*rawG

private def detThree (M : Matrix (Fin 3) (Fin 3) Cq) : Cq :=
  M 0 0*M 1 1*M 2 2 - M 0 0*M 1 2*M 2 1 - M 0 1*M 1 0*M 2 2 +
  M 0 1*M 1 2*M 2 0 + M 0 2*M 1 0*M 2 1 - M 0 2*M 1 1*M 2 0

private def detFour (M : Matrix Four Four Cq) : Cq :=
  ∑ j : Four, (-1)^(j:ℕ)*M 0 j*detThree (M.submatrix Fin.succ j.succAbove)

private theorem detFour_eq (M : Matrix Four Four Cq) : detFour M=M.det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three,detFour,detThree]

private def detGap (i : Four) : Qr :=
  let q := detFour (shifted i)
  (⟨radius^8,0⟩ : Qr) - (q.re^2+q.im^2)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
private theorem determinant_check (i : Four) : Positive radicand (detGap i) := by
  fin_cases i <;> decide +kernel

private theorem close_determinant (i : Four) :
    ‖catSqrt radicand (shifted i).det‖ < (radius:ℝ)^4 := by
  let q := detFour (shifted i)
  have h := (atSqrt_pos_iff _ _).mpr (determinant_check i)
  change 0<atSqrt radicand ((⟨radius^8,0⟩ : Qr)-(q.re^2+q.im^2)) at h
  have conv : atSqrt radicand (⟨radius^8,0⟩ : Qr)=((radius:ℝ)^4)^2 := by norm_num [radius]
  rw [map_sub,sub_pos,conv,map_add,map_pow,map_pow] at h
  rw [←detFour_eq]
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simpa only [pow_two,catSqrt_re,catSqrt_im,q] using h

private theorem diag_shift (s : Four → ℂ) (z : ℂ) :
    diagonal (fun j ↦ s j-z)=diagonal s-z • (1 : Mat) := by
  ext i j
  by_cases h : i=j <;> simp [diagonal,h]

private theorem shift_eval (i : Four) : evaluated (shifted i)=A-approxOutput i • (1:Mat)-N*G := by
  have ds (S T : Matrix Four Four Cq) : evaluated (S-T)=evaluated S-evaluated T :=
    Matrix.map_sub _ (map_sub _) _ _
  rw [shifted,ds,evaluated_mul,A_eq_diagonal_inputSite,←diag_shift]
  congr 1
  ext j k
  by_cases h : j=k <;> simp [evaluated,diagonal,inputSite,center_eq,h]

set_option maxHeartbeats 4000000 in
private theorem shift_det (i : Four) :
    (B-approxOutput i • (1 : Mat)).det=catSqrt radicand (shifted i).det := by
  let z := approxOutput i
  have commute : (A-z • (1 : Mat))*J=J*(A-z • (1 : Mat)) := by
    rw [A_eq_diagonal_inputSite,←diag_shift,J,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext j
    apply mul_comm
  have h : (B-z • (1 : Mat))*J=J*evaluated (shifted i) := by
    rw [B,show A-J*N*J-z • (1 : Mat)=A-z • (1 : Mat)-J*N*J by abel,
      Matrix.sub_mul,commute,shift_eval,Matrix.mul_sub,←J_mul_J]
    simp only [Matrix.mul_sub,Matrix.mul_assoc,z]
  have nz : J.det≠0 := by
    rw [J,det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr _).ne'
    exact_mod_cast (show (0:ℚ)<weights j by fin_cases j <;> decide +kernel)
  have eq := congrArg Matrix.det h
  rw [det_mul,det_mul,mul_comm J.det] at eq
  exact (mul_right_cancel₀ nz eq).trans ((catSqrt radicand).map_det (shifted i)).symm

private theorem close_output (b : Four → ℂ) (U : unitaryGroup Four ℂ)
    (hb : B=Unitary.conjStarAlgAut ℂ _ U (diagonal b)) (i : Four) :
    ∃ j, ‖b j-approxOutput i‖<(radius:ℝ) := by
  let z := approxOutput i
  have shiftedB : B-z • (1:Mat)=Unitary.conjStarAlgAut ℂ _ U (diagonal (fun j ↦ b j-z)) := by
    rw [diag_shift,map_sub,map_smul,map_one,hb]
  have prod_eq : (B-z • (1:Mat)).det=∏ j,(b j-z) := by
    rw [shiftedB,Unitary.conjStarAlgAut_apply,det_mul_comm,←Matrix.mul_assoc,
      show star U.val*U.val=1 from U.property.1,Matrix.one_mul,det_diagonal]
  by_contra! far
  have lower := Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun _ : Four ↦ (radius:ℝ))
    (g:=fun j ↦ ‖b j-z‖) (fun _ _ ↦ by norm_num [radius]) (fun j _ ↦ far j)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←norm_prod,←prod_eq] at lower
  exact (close_determinant i).not_ge (by rw [←shift_det]; exact lower)

private def sqDist (x y : Cq) : Qr := (x.re-y.re)^2+(x.im-y.im)^2

private theorem sqDist_eval (x y : Cq) :
    atSqrt radicand (sqDist x y)=‖catSqrt radicand x-catSqrt radicand y‖^2 := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [sqDist,pow_two]

private theorem input_far (i : Four) (hi : i≠2) (t : Four) (ht : t<2) :
    (cutoff:ℝ)+(radius:ℝ)<‖inputSite i-approxOutput t‖ := by
  have chk : ∀ (j l : Four), j=2 ∨ 2≤l ∨ Positive radicand
      (sqDist (rawSites j) (rawCenter l)-(⟨(cutoff+radius)^2,0⟩ : Qr)) := by decide +kernel
  have h := (atSqrt_pos_iff _ _).mpr (((chk i t).resolve_left hi).resolve_left ht.not_ge)
  rw [map_sub,sub_pos,sqDist_eval,atSqrt_mk] at h
  apply (sq_lt_sq₀ (by norm_num [cutoff,radius]) (norm_nonneg _)).mp
  simpa only [Rat.cast_zero,zero_mul,add_zero,Rat.cast_pow,Rat.cast_add,inputSite,center_eq] using h

private theorem centers_apart (i j : Four) (ij : i≠j) :
    2*(radius:ℝ) ≤ ‖approxOutput i-approxOutput j‖ := by
  have chk : ∀ (i j : Four), i=j ∨ Positive radicand
      (sqDist (rawCenter i) (rawCenter j)-(⟨(2*radius)^2,0⟩ : Qr)) := by decide +kernel
  have h := (atSqrt_pos_iff _ _).mpr ((chk i j).resolve_left ij)
  rw [map_sub,sub_pos,sqDist_eval,atSqrt_mk] at h
  apply (sq_le_sq₀ (by norm_num [radius]) (norm_nonneg _)).mp
  simpa only [Rat.cast_zero,zero_mul,add_zero,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat,center_eq] using h.le

private theorem triangle (a b c : ℂ) : ‖a-c‖≤‖a-b‖+‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

/-- Two distinct output eigenvalues are farther than 1.0009 from the same
three input sites. This holds for every ordering of the output spectrum. -/
theorem two_outputs_far (b : Four → ℂ) (U : unitaryGroup Four ℂ)
    (hb : B=Unitary.conjStarAlgAut ℂ _ U (diagonal b)) :
    ∃ j₀ j₁ : Four, j₀≠j₁ ∧ ∀ i : Four, i≠2 →
      (10009/10000:ℝ)<‖inputSite i-b j₀‖ ∧ (10009/10000:ℝ)<‖inputSite i-b j₁‖ := by
  obtain ⟨j,hj⟩ := close_output b U hb 0
  obtain ⟨k,hk⟩ := close_output b U hb 1
  have apart : j≠k := by
    rintro rfl
    have tri := triangle (approxOutput 0) (b j) (approxOutput 1)
    rw [norm_sub_rev (approxOutput 0) (b j)] at tri
    linarith only [tri,hj,hk,centers_apart 0 1 (by decide)]
  have far (p : Four) (hp : p≠2) (t : Four) (ht : t<2) (j : Four) (h : ‖b j-approxOutput t‖<(radius:ℝ)) :
      (10009/10000:ℝ)<‖inputSite p-b j‖ := by
    have tri := triangle (inputSite p) (b j) (approxOutput t)
    have edge := input_far p hp t ht
    norm_num only [cutoff,Rat.cast_div,Rat.cast_ofNat] at edge
    linarith only [tri,h,edge]
  exact ⟨j,k,apart,fun p hp ↦ ⟨far p hp 0 (by decide) j hj,far p hp 1 (by decide) k hk⟩⟩

/-- Every permutation of the amplified eigenvalue lists has a pair at
distance greater than 1.0009, at every positive finite multiplicity. -/
theorem every_spectral_matching_far (k : ℕ) [NeZero k] (b : Four → ℂ) (U : unitaryGroup Four ℂ)
    (hb : B=Unitary.conjStarAlgAut ℂ _ U (diagonal b)) (τ : Equiv.Perm (Four × Fin k)) :
    ∃ p, (10009/10000:ℝ)<‖inputSite p.1-b (τ p).1‖ := by
  by_contra! small
  obtain ⟨σ,hσ⟩ := spectral_matching_cancel_copies inputSite b _ τ small
  obtain ⟨j,l,ne,bad⟩ := two_outputs_far b U hb
  have only₀ : σ.symm j=2 := by
    by_contra h
    exact (bad _ h).1.not_ge (by simpa using hσ (σ.symm j))
  have only₁ : σ.symm l=2 := by
    by_contra h
    exact (bad _ h).2.not_ge (by simpa using hσ (σ.symm l))
  exact ne (σ.symm.injective (only₀.trans only₁.symm))

end UnitaryOrbitAmplification.RadicalFourExample
