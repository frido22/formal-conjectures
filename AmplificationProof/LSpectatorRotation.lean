/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LChainData
public import AmplificationProof.StrictGram

/-! # The exact strict-fit threshold for a two-site rotation -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The squared magnitude of each off-diagonal entry is the mixing parameter. -/
noncomputable def lSpectatorRotation (u : ℝ) : M₂ :=
  !![(Real.sqrt (1-u) : ℂ), -(Real.sqrt u : ℂ); (Real.sqrt u : ℂ), (Real.sqrt (1-u) : ℂ)]

theorem lSpectatorRotation_unitary {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    lSpectatorRotation u ∈ unitaryGroup (Fin 2) ℂ := by
  have hc : ((Real.sqrt (1-u) : ℝ) : ℂ)^2 = 1-(u : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hu.2)]
    push_cast; rfl
  have hs : ((Real.sqrt u : ℝ) : ℂ)^2 = (u : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hu.1]
  change (lSpectatorRotation u)ᴴ * lSpectatorRotation u = 1 ∧
    lSpectatorRotation u * (lSpectatorRotation u)ᴴ = 1
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [lSpectatorRotation, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring_nf <;> rw [hc,hs] <;> ring

/-- The output sites are 1 and b, in that order in the rotating basis. -/
noncomputable def lSpectatorResidual (s t b : ℂ) (u : ℝ) : M₂ :=
  diagonal ![s,t] - lSpectatorRotation u * diagonal ![1,b] * (lSpectatorRotation u)ᴴ

private theorem star_mul_norm (z : ℂ) : star z*z = ((‖z‖^2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

private theorem gramSlack_det (D : M₂) :
    (1-Dᴴ*D).det = ((1-(‖D 0 0‖^2+‖D 1 0‖^2+‖D 0 1‖^2+‖D 1 1‖^2)+‖D.det‖^2 : ℝ) : ℂ) := by
  have h (X : M₂) : (1-X).det = 1-X.trace+X.det := by
    simp [det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  rw [h, Matrix.det_mul, det_conjTranspose, star_mul_norm]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_mul_norm]
  push_cast
  ring

private theorem norm_sq_lerp (v w : ℂ) (u : ℝ) :
    ‖((1-u : ℝ) : ℂ)*v+(u : ℂ)*w‖^2 =
      (1-u)*‖v‖^2+u*‖w‖^2-u*(1-u)*‖v-w‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private noncomputable def rotationIntertwiner (s t b : ℂ) (u : ℝ) : M₂ :=
  !![(Real.sqrt (1-u) : ℂ)*(s-1), -(Real.sqrt u : ℂ)*(s-b);
    (Real.sqrt u : ℂ)*(t-1), (Real.sqrt (1-u) : ℂ)*(t-b)]

private theorem intertwiner00 (s t b : ℂ) (u : ℝ) :
    rotationIntertwiner s t b u 0 0 = (Real.sqrt (1-u) : ℂ)*(s-1) := rfl

private theorem intertwiner10 (s t b : ℂ) (u : ℝ) :
    rotationIntertwiner s t b u 1 0 = (Real.sqrt u : ℂ)*(t-1) := rfl

private theorem intertwiner01 (s t b : ℂ) (u : ℝ) :
    rotationIntertwiner s t b u 0 1 = -(Real.sqrt u : ℂ)*(s-b) := rfl

private theorem intertwiner11 (s t b : ℂ) (u : ℝ) :
    rotationIntertwiner s t b u 1 1 = (Real.sqrt (1-u) : ℂ)*(t-b) := rfl

private theorem rotationIntertwiner_eq (s t b : ℂ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    rotationIntertwiner s t b u = lSpectatorResidual s t b u * lSpectatorRotation u := by
  have hG : (lSpectatorRotation u)ᴴ * lSpectatorRotation u = 1 :=
    (lSpectatorRotation_unitary hu).1
  rw [lSpectatorResidual, Matrix.sub_mul, Matrix.mul_assoc, hG, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [rotationIntertwiner, lSpectatorRotation] <;> ring

private theorem rotationIntertwiner_det (s t b : ℂ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    (rotationIntertwiner s t b u).det =
      ((1-u : ℝ) : ℂ)*((s-1)*(t-b))+(u : ℂ)*((s-b)*(t-1)) := by
  have hc : ((Real.sqrt (1-u) : ℝ) : ℂ)^2 = ((1-u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hu.2)]
  have hx : ((Real.sqrt u : ℝ) : ℂ)^2 = (u : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hu.1]
  simp only [Matrix.det_fin_two,intertwiner00,intertwiner01,intertwiner10,intertwiner11]
  linear_combination (s-1)*(t-b)*hc + (s-b)*(t-1)*hx

private theorem sqrt_weight_norm {x : ℝ} (hx : 0≤x) (z : ℂ) :
    ‖(Real.sqrt x : ℂ)*z‖^2 = x*‖z‖^2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hx]

private theorem rotationIntertwiner_slack (s t b : ℂ) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hs : ‖s-1‖=1) :
    (1-(rotationIntertwiner s t b u)ᴴ * rotationIntertwiner s t b u).det =
      ((u*((1-‖s-b‖^2)*(1-‖t-1‖^2)-(1-u)*‖s-t‖^2*‖1-b‖^2) : ℝ) : ℂ) := by
  have hdiff : (s-1)*(t-b)-(s-b)*(t-1) = (1-b)*(s-t) := by ring
  rw [gramSlack_det,rotationIntertwiner_det _ _ _ hu,norm_sq_lerp,hdiff]
  apply congrArg Complex.ofReal
  simp only [intertwiner00,intertwiner01,intertwiner10,intertwiner11,neg_mul,norm_neg]
  rw [sqrt_weight_norm hu.1,sqrt_weight_norm hu.1,
    sqrt_weight_norm (sub_nonneg.mpr hu.2),sqrt_weight_norm (sub_nonneg.mpr hu.2)]
  simp only [norm_mul, mul_pow, hs]
  ring

private theorem posDef_two_iff_det_re (H : M₂) (hH : H.IsHermitian) (h₀ : 0<(H 0 0).re) :
    H.PosDef ↔ 0<H.det.re := by
  constructor
  · intro hp
    exact (Complex.pos_iff.mp hp.det_pos).1
  intro hd
  have him : (H 0 0).im=0 := by
    have h := congrArg Complex.im (hH.apply 0 0)
    simp at h
    linarith
  have hdet : H.det.re = (H 0 0).re*(H 1 1).re-‖H 1 0‖^2 := by
    rw [Matrix.det_fin_two, ← hH.apply 0 1, star_mul_norm]
    simp only [Complex.sub_re, Complex.mul_re, him, zero_mul, sub_zero,Complex.ofReal_re]
  have h11 : 0<(H 1 1).re := by
    apply pos_of_mul_pos_right _ h₀.le
    nlinarith [sq_nonneg ‖H 1 0‖]
  have htr : 0<H.trace.re := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    linarith
  rw [hH.posDef_iff_eigenvalues_pos]
  rw [hH.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at htr
  rw [hH.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hd
  change 0<((hH.eigenvalues 0 : ℂ)+(hH.eigenvalues 1 : ℂ)).re at htr
  change 0<((hH.eigenvalues 0 : ℂ)*(hH.eigenvalues 1 : ℂ)).re at hd
  simp [Complex.mul_re] at htr hd
  rcases mul_pos_iff.mp hd with hp | hn
  · intro i
    fin_cases i
    · exact hp.1
    · exact hp.2
  · linarith [hn.1,hn.2]

private theorem rotationIntertwiner_top (s t b : ℂ) {u : ℝ} (hu : u ∈ Set.Ioc 0 1)
    (hs : ‖s-1‖=1) (ht : ‖t-1‖<1) :
    0 < ((1-(rotationIntertwiner s t b u)ᴴ*rotationIntertwiner s t b u) 0 0).re := by
  have hx : 0<1-‖t-1‖^2 := by nlinarith [norm_nonneg (t-1)]
  have hn := mul_pos hu.1 hx
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, star_mul_norm, intertwiner00, intertwiner10,
    sqrt_weight_norm hu.1.le,
    sqrt_weight_norm (sub_nonneg.mpr hu.2), hs, Complex.sub_re, Complex.add_re,
    Complex.ofReal_re, Complex.one_re]
  nlinarith

/-- The leading principal minor is positive for every positive mixing parameter.
The strict-fit interval therefore has the exact endpoint given by the determinant. -/
theorem lSpectator_residual_lt_one_iff (s t b : ℂ) {u : ℝ} (hu : u ∈ Set.Ioc 0 1)
    (hs : ‖s-1‖=1) (ht : ‖t-1‖<1) :
    ‖lSpectatorResidual s t b u‖<1 ↔
      (1-u)*‖s-t‖^2*‖1-b‖^2 < (1-‖s-b‖^2)*(1-‖t-1‖^2) := by
  let D := rotationIntertwiner s t b u
  have hunit := lSpectatorRotation_unitary ⟨hu.1.le, hu.2⟩
  have hnorm : ‖D‖=‖lSpectatorResidual s t b u‖ := by
    rw [show D = _ from rotationIntertwiner_eq s t b ⟨hu.1.le,hu.2⟩]
    exact CStarRing.norm_mul_mem_unitary _ hunit
  have hgram : ‖D‖<1 ↔ (1-Dᴴ*D).PosDef := by
    simpa using norm_lt_iff_posDef_complex_gram D 1 zero_lt_one
  have hh : (1-Dᴴ*D).IsHermitian := isHermitian_one.sub (isHermitian_conjTranspose_mul_self D)
  rw [←hnorm,hgram,posDef_two_iff_det_re _ hh (rotationIntertwiner_top _ _ _ hu hs ht)]
  rw [show (1-Dᴴ*D).det = _ from rotationIntertwiner_slack _ _ _ ⟨hu.1.le,hu.2⟩ hs,
    Complex.ofReal_re, mul_pos_iff_of_pos_left hu.1, sub_pos]

/-- The exact determinant of the Gram slack for the conjugated physical residual. -/
theorem lSpectator_slack_det (s t b : ℂ) {u : ℝ} (hu : u ∈ Set.Icc 0 1)
    (hs : ‖s-1‖=1) :
    (1-(lSpectatorResidual s t b u)ᴴ*lSpectatorResidual s t b u).det =
      ((u*((1-‖s-b‖^2)*(1-‖t-1‖^2)-(1-u)*‖s-t‖^2*‖1-b‖^2) : ℝ) : ℂ) := by
  let G := lSpectatorRotation u
  let R := lSpectatorResidual s t b u
  have hg : Gᴴ*G=1 := (lSpectatorRotation_unitary hu).1
  have hgd : Gᴴ.det*G.det=1 := by rw [←det_mul,hg,det_one]
  have hconj : 1-(R*G)ᴴ*(R*G)=Gᴴ*(1-Rᴴ*R)*G := by
    rw [conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,hg]
    noncomm_ring
  have h := rotationIntertwiner_slack s t b hu hs
  rw [rotationIntertwiner_eq _ _ _ hu] at h
  change (1-(R*G)ᴴ*(R*G)).det = _ at h
  rw [hconj,det_mul,det_mul,mul_right_comm,hgd,one_mul] at h
  exact h

private theorem chain_threshold_identity {s e t b : ℂ} (H : NormalizedLChain s e t b) :
    chainT s b / chainQ s t * (‖s-t‖^2*‖1-b‖^2) =
      (1-‖s-b‖^2)*(1-‖t-1‖^2) := by
  have hb : ‖1-b‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr H.b_ne_one.symm)
  have hs : ‖s-t‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr H.s_ne_t)
  have ht : 1-‖t-1‖^2≠0 := by nlinarith [norm_nonneg (t-1),H.ht1]
  rw [chainT,chainQ,norm_sub_rev b s,norm_sub_rev b 1]
  field_simp

/-- The physical residual is strictly inside the unit ball precisely above
the normalized spectator threshold. -/
theorem NormalizedLChain.spectator_rotation_lt_iff {s e t b : ℂ} (H : NormalizedLChain s e t b)
    {u : ℝ} (hu : u ∈ Set.Ioc 0 1) :
    ‖lSpectatorResidual s t b u‖<1 ↔ 1-chainT s b / chainQ s t<u := by
  have hc : 0<‖s-t‖^2*‖1-b‖^2 := mul_pos
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H.s_ne_t)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H.b_ne_one.symm)))
  rw [lSpectator_residual_lt_one_iff _ _ _ hu H.hs H.ht1,←chain_threshold_identity H,
    mul_assoc,mul_lt_mul_iff_left₀ hc]
  constructor <;> intro h <;> linarith

/-- The normalized polynomial whose sign gives the strict-fit interval. -/
theorem NormalizedLChain.spectator_slack_det {s e t b : ℂ} (H : NormalizedLChain s e t b)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    (1-(lSpectatorResidual s t b u)ᴴ*lSpectatorResidual s t b u).det =
      ((‖s-t‖^2*‖1-b‖^2*u*(u+chainT s b / chainQ s t-1) : ℝ) : ℂ) := by
  rw [lSpectator_slack_det _ _ _ hu H.hs,←chain_threshold_identity H]
  apply congrArg Complex.ofReal
  ring

end UnitaryOrbitAmplification
