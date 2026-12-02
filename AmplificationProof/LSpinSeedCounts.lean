/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LSpinSites
public import AmplificationProof.LChainData

/-! # Inertia of the six normalized spin sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Polynomial

private theorem scalar_spin_roots (r : ℝ) (z : ℂ) :
    (hallSpinSite r z).charpoly.roots =
      {((r+‖z‖ : ℝ) : ℂ)} + {((r-‖z‖ : ℝ) : ℂ)} := by
  have htr : (hallSpinSite r z).trace = (r:ℂ)+(r:ℂ) := by
    simp [hallSpinSite, trace, Fin.sum_univ_two]
  have hd : (hallSpinSite r z).det = (r:ℂ)^2-(‖z‖:ℂ)^2 := by
    simp [hallSpinSite, det_fin_two, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  have hpoly : (hallSpinSite r z).charpoly =
      (X-C ((r+‖z‖ : ℝ) : ℂ)) * (X-C ((r-‖z‖ : ℝ) : ℂ)) := by
    rw [charpoly_fin_two, htr, hd]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, map_add, map_sub, map_pow]
    ring
  rw [hpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]

private theorem block_roots {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (fromBlocks A 0 0 B).charpoly.roots = A.charpoly.roots+B.charpoly.roots := by
  rw [charpoly_fromBlocks_zero₂₁, roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]

private theorem lSpin_eq (x : ℂ) : lSpin x=hallSpinSite 0 x := by
  simp [lSpin, hallSpinSite]

private theorem neg_one_lSpin (x : ℂ) : -1+lSpin x=hallSpinSite (-1) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lSpin, hallSpinSite]

private theorem one_lSpin (x : ℂ) : 1+lSpin x=hallSpinSite 1 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lSpin, hallSpinSite]

private theorem spin_zero : lSpin 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lSpin]

private theorem lSpin_isHermitian (z : ℂ) : (lSpin z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lSpin]

theorem lSpinInput_isHermitian (x : ℂ) : (lSpinInput x).IsHermitian :=
  (lSpin_isHermitian x).fromBlocks (by simp) (isHermitian_one.neg.add (lSpin_isHermitian _))

theorem lSpinOutput_isHermitian (y : ℂ) : (lSpinOutput y).IsHermitian :=
  (isHermitian_one.add (lSpin_isHermitian y)).fromBlocks (by simp) (lSpin_isHermitian _)

/-- Strict inputs are ordered s,0,t. Weak outputs are ordered 1,e,b. -/
theorem lSpinSeedCounts {s e t b : ℂ} (H : NormalizedLChain s e t b) :
    negativeCount (lSpinInput s)=2 ∧ negativeCount (lSpinInput 0)=1 ∧
    negativeCount (lSpinInput t)=3 ∧ nonpositiveCount (lSpinOutput 1)=3 ∧
    nonpositiveCount (lSpinOutput e)=2 ∧ nonpositiveCount (lSpinOutput b)=1 := by
  have hsn := norm_pos_iff.mpr H.hs₀
  have htn := norm_pos_iff.mpr H.t_ne_zero
  have hen := norm_pos_iff.mpr (sub_ne_zero.mpr H.he₁)
  have hbn := norm_pos_iff.mpr (sub_ne_zero.mpr H.b_ne_one)
  have hbt := H.hb0
  have htt := H.ht1
  have hss := H.hs
  have hee := H.he
  simp only [negativeCount,nonpositiveCount,lSpinInput,lSpinOutput,block_roots,
    neg_one_lSpin,one_lSpin]
  simp only [lSpin_eq,scalar_spin_roots,Multiset.countP_add,
    ← Multiset.cons_zero,Multiset.countP_cons,Multiset.countP_zero,Complex.ofReal_re,zero_add,zero_sub,norm_zero,sub_self,norm_neg,norm_one,
    hss,hee]
  simp
  norm_num [H.hs₀,H.t_ne_zero,sub_ne_zero.mpr H.he₁,sub_ne_zero.mpr H.b_ne_one,
    hsn.not_gt,htn.not_gt,htt,hbt.not_ge,
    show -1 < ‖t-1‖ by linarith [norm_nonneg (t-1)],
    show ¬ 1+‖b‖ ≤ 0 by linarith [norm_nonneg b]]

/-- The input at zero has a kernel direction pairing to one with the border. -/
theorem lSpinInput_zero_kernel (e s : ℂ) (ρ : ℝ) :
    ∃ v : Matrix (Fin 2 ⊕ Fin 2) Unit ℂ, lSpinInput 0 * v=0 ∧ vᴴ*lSpinBorderVector e s ρ≠0 := by
  let v := fromRows (lRay 0) (0 : Matrix (Fin 2) Unit ℂ)
  refine ⟨v,?_,?_⟩
  · simp [v,lSpinInput,spin_zero,fromBlocks_mul_fromRows,fromRows_zero]
  · intro he
    have hh := congrFun (congrFun he ()) ()
    simp [v,lSpinBorderVector,conjTranspose_fromRows_eq_fromCols_conjTranspose,
      lRay,Matrix.mul_apply,Fin.sum_univ_two] at hh

/-- The output at one has a kernel direction pairing to the square root
of the positive border weight. -/
theorem lSpinOutput_one_kernel (e s : ℂ) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ v : Matrix (Fin 2 ⊕ Fin 2) Unit ℂ, lSpinOutput 1 * v=0 ∧ vᴴ*lSpinBorderVector e s ρ≠0 := by
  let v := fromRows (0 : Matrix (Fin 2) Unit ℂ) (lRay 0)
  refine ⟨v,?_,?_⟩
  · simp [v,lSpinOutput,spin_zero,fromBlocks_mul_fromRows,fromRows_zero]
  · intro he
    have hh := congrFun (congrFun he ()) ()
    apply (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne')
    simpa [v,lSpinBorderVector,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      lRay,Matrix.mul_apply,Fin.sum_univ_two] using hh

end UnitaryOrbitAmplification
