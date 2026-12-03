/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit

/-! # Scalar parameters for three adjacent unit-length pairs -/

@[expose] public section

namespace UnitaryOrbitAmplification

/-- Input sites are 0,s,t and output sites are b,1,e. Three edges of the
retained square have length one. Both omitted sites lie within distance one
of each other and of both opposite retained sites. -/
structure NormalizedLChain (s e t b : ℂ) : Prop where
  hs : ‖s-1‖=1
  he : ‖e‖=1
  hse : 1≤‖s-e‖
  ht1 : ‖t-1‖<1
  hte : ‖t-e‖<1
  hb0 : ‖b‖<1
  hbs : ‖b-s‖<1
  htb : ‖t-b‖<1
  hs₀ : s≠0
  he₁ : e≠1

noncomputable def chainP (t e : ℂ) : ℝ := (1-‖t-e‖^2)/(2*‖t‖^2)
noncomputable def chainQ (s t : ℂ) : ℝ := ‖s-t‖^2/(2*(1-‖t-1‖^2))
noncomputable def chainS (b e : ℂ) : ℝ := ‖b-e‖^2/(2*(1-‖b‖^2))
noncomputable def chainT (s b : ℂ) : ℝ := (1-‖b-s‖^2)/(2*‖b-1‖^2)
noncomputable def chainWA (s e : ℂ) : ℝ := (‖s-e‖^2-1)/(2*‖s‖^2)
noncomputable def chainWB (s e : ℂ) : ℝ := (‖s-e‖^2-1)/(2*‖e-1‖^2)

namespace NormalizedLChain

variable {s e t b : ℂ} (H : NormalizedLChain s e t b)
include H

theorem t_ne_zero : t≠0 := by
  intro h
  have ht := H.ht1
  simp [h] at ht

theorem b_ne_one : b≠1 := by
  intro h
  have hb := H.hb0
  simp [h] at hb

theorem s_ne_t : s≠t := fun h ↦ H.hte.not_ge (h ▸ H.hse)
theorem b_ne_e : b≠e := by
  intro h
  exact H.hbs.not_ge ((h ▸ H.hse).trans_eq (norm_sub_rev _ _))

/-- The four arm coefficients are positive and the fourth-edge contributions
are nonnegative, including a fourth edge of length exactly one. -/
theorem coefficients :
    0<chainP t e ∧ 0<chainQ s t ∧ 0<chainS b e ∧ 0<chainT s b ∧
      0≤chainWA s e ∧ 0≤chainWB s e := by
  have subpos (z : ℂ) (hz : ‖z‖<1) : 0<1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have sqfar : 0≤‖s-e‖^2-1 := by nlinarith [H.hse]
  exact ⟨div_pos (subpos _ H.hte) (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr H.t_ne_zero))),
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H.s_ne_t))) (mul_pos (by norm_num) (subpos _ H.ht1)),
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H.b_ne_e))) (mul_pos (by norm_num) (subpos _ H.hb0)),
    div_pos (subpos _ H.hbs) (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr H.b_ne_one)))),
    div_nonneg sqfar (mul_nonneg (by norm_num) (sq_nonneg _)),
    div_nonneg sqfar (mul_nonneg (by norm_num) (sq_nonneg _))⟩

/-- Reflection about 1/2 and exchange of the input and output spectra
interchange the two arms of the chain. -/
theorem reflect : NormalizedLChain (1-e) (1-s) (1-b) (1-t) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,sub_ne_zero.mpr H.he₁.symm,?_⟩
  · simpa using H.he
  · simpa only [norm_sub_rev (1:ℂ) s] using H.hs
  · simpa only [sub_sub_sub_cancel_left] using H.hse
  · simpa using H.hb0
  · simpa only [sub_sub_sub_cancel_left,norm_sub_rev s b] using H.hbs
  · simpa only [norm_sub_rev (1:ℂ) t] using H.ht1
  · simpa only [sub_sub_sub_cancel_left,norm_sub_rev e t] using H.hte
  · simpa only [sub_sub_sub_cancel_left] using H.htb
  · intro h
    exact H.hs₀ (by linear_combination -h)

end NormalizedLChain

/-- Reflection exchanges the coefficients used for the two choices of
spectator pair. -/
theorem chain_coefficients_reflect (s e t b : ℂ) :
    chainP (1-b) (1-s)=chainT s b ∧ chainQ (1-e) (1-b)=chainS b e ∧
    chainS (1-t) (1-s)=chainQ s t ∧ chainT (1-e) (1-t)=chainP t e ∧
    chainWA (1-e) (1-s)=chainWB s e ∧ chainWB (1-e) (1-s)=chainWA s e := by
  simp only [chainP,chainQ,chainS,chainT,chainWA,chainWB,sub_sub_sub_cancel_left,
    sub_sub_cancel_left, norm_neg, norm_sub_rev (1:ℂ) b, norm_sub_rev (1:ℂ) e,
    norm_sub_rev (1:ℂ) t, norm_sub_rev s b, norm_sub_rev e t, and_self]

end UnitaryOrbitAmplification
