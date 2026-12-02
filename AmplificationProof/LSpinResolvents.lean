/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LSpinSites
public import AmplificationProof.LChainData

/-! # Range resolvents of the four bordered spin sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

/-- A column in the range of a possibly singular Hermitian matrix, with its
directional inverse value. -/
def lSpinRangeValue {I : Type*} [Fintype I] (H : Matrix I I ℂ) (u : Matrix I Unit ℂ) (c : ℝ) : Prop :=
  ∃ v : Matrix I Unit ℂ, H*v=u ∧ uᴴ*v=(c : ℂ) • 1

private theorem unit_ray_product (a : ℂ) (ha : ‖a‖=1) : star a*a=1 := by
  have h : ((‖a‖^2 : ℝ) : ℂ) = star a*a := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  simpa [ha] using h.symm

private theorem regular_spin_value (h : ℝ) (z a : ℂ) (ha : ‖a‖=1)
    (hd : h^2-‖z‖^2≠0) :
    lSpinRangeValue ((h : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)+lSpin z) (lRay a)
      (2*(h-(z*star a).re)/(h^2-‖z‖^2)) := by
  let v : Matrix (Fin 2) Unit ℂ := fun i _ ↦ ![(h : ℂ)*a-z,(h : ℂ)-star z*a] i
  have hz : ((‖z‖^2 : ℝ) : ℂ) = star z*z := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  have prod := unit_ray_product a ha
  have hv : ((h : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)+lSpin z)*v =
      ((h^2-‖z‖^2 : ℝ) : ℂ) • lRay a := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> simp [v,lRay,lSpin,Complex.ofReal_sub,Complex.ofReal_pow,hz] <;> ring
  have har : z*star a+star z*a = ((2*(z*star a).re : ℝ) : ℂ) := by
    simpa [Complex.star_def] using Complex.add_conj (z*star a)
  have he : (lRay a)ᴴ*v = ((2*(h-(z*star a).re) : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext i j
    cases i
    cases j
    rw [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply]
    change star a*((h:ℂ)*a-z)+star (1:ℂ)*((h:ℂ)-star z*a) = _
    simp only [star_one,one_mul,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    push_cast at har ⊢
    linear_combination (norm := ring) (h : ℂ)*prod - har
  have hd' : ((h^2-‖z‖^2 : ℝ) : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  refine ⟨((h^2-‖z‖^2 : ℝ) : ℂ)⁻¹ • v, ?_, ?_⟩
  · rw [Matrix.mul_smul,hv,smul_smul,inv_mul_cancel₀ hd',one_smul]
  · rw [Matrix.mul_smul,he,smul_smul,Complex.ofReal_div,div_eq_inv_mul]

private theorem squared_unit_sub (z a : ℂ) (ha : ‖a‖=1) :
    ‖z-a‖^2=‖z‖^2+1-2*(z*star a).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,ha,one_pow]
  rfl

private theorem squared_unit_add (z a : ℂ) (ha : ‖a‖=1) :
    ‖z+a‖^2=‖z‖^2+1+2*(z*star a).re := by
  rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm,← Complex.sq_norm,ha,one_pow]
  rfl

private theorem zero_spin_values (z a : ℂ) (hz : z≠0) (ha : ‖a‖=1) :
    lSpinRangeValue (lSpin z) (lRay a) (1+(1-‖z-a‖^2)/‖z‖^2) ∧
    lSpinRangeValue (lSpin z) (lRay a) (-1-(1-‖z+a‖^2)/‖z‖^2) := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  have h : lSpinRangeValue (lSpin z) (lRay a) (2*(z*star a).re/‖z‖^2) := by
    simpa only [Complex.ofReal_zero,zero_smul,zero_add,zero_pow (by decide : 2≠0),zero_sub,
      mul_neg,neg_div_neg_eq] using regular_spin_value 0 z a ha (by simp [hn])
  constructor
  · convert h using 1
    rw [squared_unit_sub z a ha]
    field_simp [hn]
    ring
  · convert h using 1
    rw [squared_unit_add z a ha]
    field_simp [hn]
    ring

private theorem plus_spin_value (z a : ℂ) (hz : ‖z‖<1) (ha : ‖a‖=1) :
    lSpinRangeValue (1+lSpin z) (lRay a) (1+‖z-a‖^2/(1-‖z‖^2)) := by
  have hd : 1-‖z‖^2≠0 := by nlinarith [norm_nonneg z]
  have h := regular_spin_value 1 z a ha (by simpa using hd)
  simp only [Complex.ofReal_one,one_smul,one_pow] at h
  convert h using 1
  rw [squared_unit_sub z a ha]
  field_simp [hd]
  ring

private theorem minus_spin_value (z a : ℂ) (hz : ‖z‖<1) (ha : ‖a‖=1) :
    lSpinRangeValue (-1+lSpin z) (lRay a) (-1-‖z+a‖^2/(1-‖z‖^2)) := by
  have hd : 1-‖z‖^2≠0 := by nlinarith [norm_nonneg z]
  have h := regular_spin_value (-1) z a ha (by norm_num; exact hd)
  rw [show (-1 : ℝ)^2=1 by norm_num] at h
  simp only [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul] at h
  convert h using 1
  rw [squared_unit_add z a ha]
  field_simp [hd]
  ring

private theorem endpoint_plus_spin (a : ℂ) (ha : ‖a‖=1) :
    lSpinRangeValue (1+lSpin a) (lRay a) 1 := by
  have pa := unit_ray_product a ha
  change (starRingEnd ℂ) a*a=1 at pa
  refine ⟨(1/2 : ℂ) • lRay a, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> simp [lRay,lSpin] <;> first | ring1 | linear_combination (norm := ring) (1/2:ℂ)*pa
  · ext i j
    cases i
    cases j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [lRay,Matrix.conjTranspose_apply]
    linear_combination (norm := ring) (1/2:ℂ)*pa

private theorem endpoint_minus_spin (a : ℂ) (ha : ‖a‖=1) :
    lSpinRangeValue (-1+lSpin (-a)) (lRay a) (-1) := by
  obtain ⟨v,hv,he⟩ := endpoint_plus_spin a ha
  have h : -1+lSpin (-a) = -(1+lSpin a) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lSpin]
  exact ⟨-v,by rw [h,Matrix.neg_mul,Matrix.mul_neg,neg_neg,hv],by simp [Matrix.mul_neg,he]⟩

private theorem block_range_value {A B : Matrix (Fin 2) (Fin 2) ℂ} {u w : Matrix (Fin 2) Unit ℂ}
    {c d : ℝ} (ha : lSpinRangeValue A u c) (hb : lSpinRangeValue B w d) (ρ : ℝ) (hρ : 0≤ρ) :
    lSpinRangeValue (fromBlocks A 0 0 B) (fromRows u ((Real.sqrt ρ : ℂ) • w)) (c+ρ*d) := by
  obtain ⟨v,hv,he⟩ := ha
  obtain ⟨x,hx,hf⟩ := hb
  refine ⟨fromRows v ((Real.sqrt ρ : ℂ) • x), ?_, ?_⟩
  · simp [Matrix.fromBlocks_mul_fromRows,Matrix.mul_smul,hv,hx]
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,
      Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,he,hf,smul_smul,smul_smul,← add_smul]
    congr 1
    simp only [Complex.conj_ofReal,Complex.star_def,Complex.ofReal_add,Complex.ofReal_mul]
    rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt hρ]

/-- The input range value includes the singular endpoint at `x=s`. -/
theorem lSpinInput_solve (e s x : ℂ) (ρ : ℝ) (hρ : 0≤ρ) (he : ‖e‖=1) (hs : ‖s-1‖=1)
    (hx : x≠0) (hx' : x=s ∨ ‖x-1‖<1) :
    lSpinRangeValue (lSpinInput x) (lSpinBorderVector e s ρ)
      (1-ρ+(1-‖x-e‖^2)/‖x‖^2-ρ*(‖x-s‖^2/(1-‖x-1‖^2))) := by
  have hs' : ‖1-s‖=1 := (norm_sub_rev _ _).trans hs
  have hb : lSpinRangeValue (-1+lSpin (x-1)) (lRay (1-s)) (-1-‖x-s‖^2/(1-‖x-1‖^2)) := by
    rcases hx' with hx' | h
    · subst x
      simpa [neg_sub] using endpoint_minus_spin (1-s) hs'
    · simpa only [show x-1+(1-s)=x-s by ring] using minus_spin_value (x-1) (1-s) h hs'
  have h := block_range_value (zero_spin_values x e hx he).1 hb ρ hρ
  unfold lSpinInput lSpinBorderVector
  convert h using 1
  ring

/-- The output range value includes the singular endpoint at `y=e`. -/
theorem lSpinOutput_solve (e s y : ℂ) (ρ : ℝ) (hρ : 0≤ρ) (he : ‖e‖=1) (hs : ‖s-1‖=1)
    (hy : y≠1) (hy' : y=e ∨ ‖y‖<1) :
    lSpinRangeValue (lSpinOutput y) (lSpinBorderVector e s ρ)
      (1-ρ+‖y-e‖^2/(1-‖y‖^2)-ρ*((1-‖y-s‖^2)/‖y-1‖^2)) := by
  have hs' : ‖1-s‖=1 := (norm_sub_rev _ _).trans hs
  have ha : lSpinRangeValue (1+lSpin y) (lRay e) (1+‖y-e‖^2/(1-‖y‖^2)) := by
    rcases hy' with rfl | h
    · simpa using endpoint_plus_spin y he
    · exact plus_spin_value y e h he
  have hb := (zero_spin_values (y-1) (1-s) (sub_ne_zero.mpr hy) hs').2
  rw [show y-1+(1-s)=y-s by ring] at hb
  have h := block_range_value ha hb ρ hρ
  unfold lSpinOutput lSpinBorderVector
  convert h using 1
  ring

/-- Four exact range resolvents of the rank-one border at the normalized chain. -/
theorem lSpin_chain_resolvents {s e t b : ℂ} (H : NormalizedLChain s e t b) (ρ : ℝ) (hρ : 0<ρ) :
    let u := lSpinBorderVector e s ρ
    lSpinRangeValue (lSpinInput s) u (1-ρ-2*chainWA s e) ∧
    lSpinRangeValue (lSpinInput t) u (1-ρ+2*(chainP t e-chainQ s t*ρ)) ∧
    lSpinRangeValue (lSpinOutput e) u (1-ρ+2*chainWB s e*ρ) ∧
    lSpinRangeValue (lSpinOutput b) u (1-ρ+2*(chainS b e-chainT s b*ρ)) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · convert lSpinInput_solve e s s ρ hρ.le H.he H.hs H.hs₀ (.inl rfl) using 1
    simp only [chainWA,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · convert lSpinInput_solve e s t ρ hρ.le H.he H.hs H.t_ne_zero (.inr H.ht1) using 1
    rw [norm_sub_rev t s]
    simp only [chainP,chainQ,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · convert lSpinOutput_solve e s e ρ hρ.le H.he H.hs H.he₁ (.inl rfl) using 1
    simp only [chainWB,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      norm_sub_rev e s,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · convert lSpinOutput_solve e s b ρ hρ.le H.he H.hs H.b_ne_one (.inr H.hb0) using 1
    simp only [chainS,chainT,div_eq_mul_inv,_root_.mul_inv_rev]
    ring

end UnitaryOrbitAmplification
