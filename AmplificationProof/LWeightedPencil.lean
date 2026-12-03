/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LChainData
public import AmplificationProof.LSpinSites
public import AmplificationProof.LSpinSeedCounts
public import AmplificationProof.LSpinResolvents
public import AmplificationProof.LBorderInertia
public import AmplificationProof.LPhysicalSites

/-! # A bordered pencil at three adjacent tight edges of a weighted Hall square -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem lChain_common_threshold {s e t b : ℂ} (H : NormalizedLChain s e t b)
    (ρ : ℝ) (hρ : 0<ρ)
    (h₁ : chainP t e ≤ (chainQ s t+chainWB s e)*ρ)
    (h₂ : chainT s b*ρ ≤ chainS b e+chainWA s e)
    (h₃ : chainP t e-chainS b e ≤ (chainQ s t-chainT s b)*ρ) :
    ∃ c : ℝ, 1-ρ-2*chainWA s e ≤ c ∧ 1-ρ+2*(chainP t e-chainQ s t*ρ) ≤ c ∧
      c ≤ 1-ρ+2*chainWB s e*ρ ∧ c ≤ 1-ρ+2*(chainS b e-chainT s b*ρ) := by
  refine ⟨max _ _, le_max_left _ _, le_max_right _ _, max_le ?_ ?_, max_le ?_ ?_⟩
  · obtain ⟨_,_,_,_,ha,hb⟩ := H.coefficients
    linarith [mul_nonneg hb hρ.le]
  · nlinarith only [h₁]
  · linarith only [h₂]
  · nlinarith only [h₃]

private theorem lChain_count_surplus {I : Type*} [Fintype I] (f g : I → Fin 3)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (x y : Fin 3 → ℕ)
    (hx : ∀ p, x p = 2 + if p=2 then 1 else 0)
    (hy : ∀ p, y p = 2 + if p≠0 then 1 else 0) :
    (∑ i, x (f i)) < ∑ i, y (g i) := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i ↦ g i=0)
  rw [Fintype.card_subtype, Fintype.card_subtype] at hdef
  rw [Finset.card_univ] at hsum
  have hs : (Finset.univ.filter fun i ↦ f i=2).card < (Finset.univ.filter fun i ↦ ¬g i=0).card := by
    omega
  simpa only [hx,hy,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Nat.add_lt_add_iff_left] using hs

private theorem lChain_amplified_count_surplus {I : Type*} [Fintype I] (k : ℕ) [NeZero k]
    (f g : I → Fin 3)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (x y : Fin 3 → ℕ)
    (hx : ∀ p, x p = 2 + if p=2 then 1 else 0)
    (hy : ∀ p, y p = 2 + if p≠0 then 1 else 0) :
    (∑ i : I × Fin k, x (f i.1)) < ∑ i : I × Fin k, y (g i.1) := by
  have h := Nat.mul_lt_mul_of_pos_left (lChain_count_surplus f g hdef x y hx hy) (NeZero.pos k)
  simpa [Fintype.sum_prod_type,← Finset.mul_sum] using h

private theorem lBorder_negative_of_solve {J : Type*} [Fintype J] [DecidableEq J]
    (H : Matrix J J ℂ) (hH : H.IsHermitian) (u : Matrix J Unit ℂ) (c r : ℝ)
    (hsolve : lSpinRangeValue H u r)
    (hr : r≤c) :
    negativeCount (lBorder H u c) = negativeCount H := by
  obtain ⟨v,hv,hrv⟩ := hsolve
  have he : ((uᴴ*v) () ()).re = r := by simp [hrv, Matrix.smul_apply, smul_eq_mul]
  simpa only [he,ite_eq_right (not_lt.mpr hr),Nat.add_zero] using
    (lBorder_counts_of_range H u v hH hv c).1

private theorem lBorder_nonpositive_of_solve {J : Type*} [Fintype J] [DecidableEq J]
    (H : Matrix J J ℂ) (hH : H.IsHermitian) (u : Matrix J Unit ℂ) (c r : ℝ)
    (hsolve : lSpinRangeValue H u r)
    (hr : c≤r) :
    nonpositiveCount (lBorder H u c) = nonpositiveCount H + 1 := by
  obtain ⟨v,hv,hrv⟩ := hsolve
  have he : ((uᴴ*v) () ()).re = r := by simp [hrv, Matrix.smul_apply, smul_eq_mul]
  simpa only [he,ite_eq_left hr] using (lBorder_counts_of_range H u v hH hv c).2

/-- A single bordered Hermitian pencil realizes the two inertia plateaux on
all six normalized sites, including equality in the three dual inequalities. -/
theorem lChain_dual_site_counts {s e t b : ℂ} (H : NormalizedLChain s e t b)
    (ρ : ℝ) (hρ : 0<ρ)
    (h₁ : chainP t e ≤ (chainQ s t+chainWB s e)*ρ)
    (h₂ : chainT s b*ρ ≤ chainS b e+chainWA s e)
    (h₃ : chainP t e-chainS b e ≤ (chainQ s t-chainT s b)*ρ) :
    ∃ c : ℝ, let u := lSpinBorderVector e s ρ
      (∀ i : Fin 3, negativeCount (lBorder (lSpinInput (![0,s,t] i)) u c) =
        2 + if i=2 then 1 else 0) ∧
      (∀ j : Fin 3, nonpositiveCount (lBorder (lSpinOutput (![b,1,e] j)) u c) =
        2 + if j≠0 then 1 else 0) := by
  let u := lSpinBorderVector e s ρ
  obtain ⟨c,cs,ct,ce,cb⟩ := lChain_common_threshold H ρ hρ h₁ h₂ h₃
  obtain ⟨ns,n₀,nt,n₁,ne,nb⟩ := lSpinSeedCounts H
  obtain ⟨rs,rt,re,rb⟩ := lSpin_chain_resolvents H ρ hρ
  obtain ⟨v₀,hv₀,hp₀⟩ := lSpinInput_zero_kernel e s ρ
  obtain ⟨v₁,hv₁,hp₁⟩ := lSpinOutput_one_kernel e s ρ hρ
  have z₀ := (lBorder_counts_of_kernel (lSpinInput 0) u v₀ (lSpinInput_isHermitian _) hv₀ hp₀ c).1
  have w₁ := (lBorder_counts_of_kernel (lSpinOutput 1) u v₁ (lSpinOutput_isHermitian _) hv₁ hp₁ c).2
  have zs := lBorder_negative_of_solve (lSpinInput s) (lSpinInput_isHermitian _) u c _ rs cs
  have zt := lBorder_negative_of_solve (lSpinInput t) (lSpinInput_isHermitian _) u c _ rt ct
  have we := lBorder_nonpositive_of_solve (lSpinOutput e) (lSpinOutput_isHermitian _) u c _ re ce
  have wb := lBorder_nonpositive_of_solve (lSpinOutput b) (lSpinOutput_isHermitian _) u c _ rb cb
  refine ⟨c,?_,?_⟩
  · intro i
    fin_cases i
    · exact z₀.trans (congrArg (·+1) n₀)
    · exact zs.trans ns
    · exact zt.trans nt
  · intro j
    fin_cases j
    · exact wb.trans (congrArg (·+1) nb)
    · exact w₁.trans n₁
    · exact we.trans (congrArg (·+1) ne)

/-- A deficient weighted square with three adjacent tight edges has no strict
fit at any copy count when its normalized coefficients satisfy the dual inequalities. -/
theorem lChain_dual_weighted_lower_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (k : ℕ) [NeZero k] {s e t b : ℂ} (H : NormalizedLChain s e t b) (f g : I → Fin 3)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (ρ : ℝ) (hρ : 0<ρ)
    (h₁ : chainP t e ≤ (chainQ s t+chainWB s e)*ρ)
    (h₂ : chainT s b*ρ ≤ chainS b e+chainWA s e)
    (h₃ : chainP t e-chainS b e ≤ (chainQ s t-chainT s b)*ρ) :
    1 ≤ orbitDist (amplify k (diagonal (![0,s,t] ∘ f))) (amplify k (diagonal (![b,1,e] ∘ g))) := by
  by_contra! hfit
  rw [amplify_diagonal,amplify_diagonal] at hfit
  obtain ⟨c,hx,hy⟩ := lChain_dual_site_counts H ρ hρ h₁ h₂ h₃
  let u := lSpinBorderVector e s ρ
  have hu : u≠0 := by
    obtain ⟨v,_,h⟩ := lSpinInput_zero_kernel e s ρ
    intro hz
    exact h (by change vᴴ*u=0; rw [hz,Matrix.mul_zero])
  have more := lChain_amplified_count_surplus k f g hdef _ _ hx hy
  exact more.not_ge (lSpin_weighted_counts_of_strict_fit _ _ u hu c hfit)

end UnitaryOrbitAmplification
