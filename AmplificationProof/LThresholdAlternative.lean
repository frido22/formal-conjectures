/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

/-! # Numeric alternatives for an L-shaped tight triple -/

@[expose] public section

namespace UnitaryOrbitAmplification

/-- A positive coefficient simultaneously satisfies both arm bounds and their linking inequality. -/
abbrev LThresholdDual (P Q S T wA wB : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ P ≤ (Q+wB)*ρ ∧ T*ρ ≤ S+wA ∧ P-S ≤ (Q-T)*ρ

/-- A strict parameter interval at one arm of the L. -/
abbrev LThresholdArm (P Q S T w : ℝ) : Prop :=
  S < P ∧ ∃ t ∈ Set.Ioo (0 : ℝ) 1, 1-T/Q < t ∧ S < P-t*(P+w)

private theorem dual_of_upper_link {P Q S T wA wB : ℝ}
    (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ wA) (hb : 0 ≤ wB)
    (hlink : P-S ≤ (Q-T)*((S+wA)/T)) : LThresholdDual P Q S T wA wB := by
  let ρ := (S+wA)/T
  have hρ : 0 < ρ := div_pos (by linarith) hT
  have he : ρ*T=S+wA := div_mul_cancel₀ _ hT.ne'
  change P-S ≤ (Q-T)*ρ at hlink
  refine ⟨ρ,hρ,?_,by simpa only [mul_comm T ρ] using he.le,hlink⟩
  nlinarith only [he,hlink,ha,mul_nonneg hb hρ.le]

private theorem arm_of_failed_dual {P Q S T wA wB : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ wA) (hb : 0 ≤ wB)
    (hPS : S < P) (hn : ¬ LThresholdDual P Q S T wA wB) : LThresholdArm P Q S T wA := by
  have hgap : (Q-T)*((S+wA)/T) < P-S :=
    lt_of_not_ge fun h ↦ hn (dual_of_upper_link hS hT ha hb h)
  have hmul : (Q-T)*(S+wA) < (P-S)*T := by
    calc
      (Q-T)*(S+wA) = ((Q-T)*((S+wA)/T))*T := by rw [mul_assoc,div_mul_cancel₀ _ hT.ne']
      _ < _ := mul_lt_mul_of_pos_right hgap hT
  have hden : 0 < P+wA := add_pos_of_pos_of_nonneg hP ha
  have hbounds : 1-T/Q < (P-S)/(P+wA) := by
    rw [show 1-T/Q = (Q-T)/Q by rw [sub_div,div_self hQ.ne']]
    apply (div_lt_div_iff₀ hQ hden).mpr
    nlinarith only [hmul]
  have hpos : 0 < (P-S)/(P+wA) := div_pos (sub_pos.mpr hPS) hden
  have hcap : (P-S)/(P+wA) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hpos hbounds)
  refine ⟨hPS,t,⟨(le_max_left ..).trans_lt ht,ht'.trans_le hcap⟩,(le_max_right ..).trans_lt ht,?_⟩
  linarith only [(lt_div_iff₀ hden).mp ht']

private theorem dual_of_swapped {P Q S T wA wB : ℝ}
    (h : LThresholdDual T S Q P wB wA) : LThresholdDual P Q S T wA wB := by
  obtain ⟨ρ,hρ,h₁,h₂,h₃⟩ := h
  refine ⟨ρ⁻¹,inv_pos.mpr hρ,?_,?_,?_⟩
  · rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hρ).mpr h₂
  · rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hρ).mpr h₁
  · rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hρ).mpr
    nlinarith only [h₃]

/-- If no positive dual coefficient works, a strict interpolation parameter exists on
at least one arm. Vanishing widths and equality in either arm comparison are allowed. -/
theorem l_threshold_alternative_of_no_dual {P Q S T wA wB : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ wA) (hb : 0 ≤ wB)
    (hn : ¬ LThresholdDual P Q S T wA wB) :
    LThresholdArm P Q S T wA ∨ LThresholdArm T S Q P wB := by
  by_cases hs : S < P
  · exact Or.inl (arm_of_failed_dual hP hQ hS hT ha hb hs hn)
  by_cases hq : Q < T
  · exact Or.inr (arm_of_failed_dual hT hS hQ hP hb ha hq (fun h ↦ hn (dual_of_swapped h)))
  apply False.elim (hn ?_)
  apply dual_of_upper_link hS hT ha hb
  exact (sub_nonpos.mpr (le_of_not_gt hs)).trans
    (mul_nonneg (sub_nonneg.mpr (le_of_not_gt hq)) (div_nonneg (by linarith) hT.le))

/-- The weak dual bounds or one of the two strict open parameter intervals always holds. -/
theorem l_threshold_numeric_alternative {P Q S T wA wB : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ wA) (hb : 0 ≤ wB) :
    LThresholdDual P Q S T wA wB ∨ LThresholdArm P Q S T wA ∨ LThresholdArm T S Q P wB :=
  or_iff_not_imp_left.mpr (l_threshold_alternative_of_no_dual hP hQ hS hT ha hb)

private theorem arm_excludes_dual {P Q S T wA wB : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hT : 0 < T) (ha : 0 ≤ wA) (arm : LThresholdArm P Q S T wA) :
    ¬ LThresholdDual P Q S T wA wB := by
  obtain ⟨hPS,t,_,hlo,hhi⟩ := arm
  rintro ⟨ρ,hρ,_,ht,hlink⟩
  have hQT : 0 ≤ Q-T := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h hρ
    linarith
  have hcap : ρ ≤ (S+wA)/T := (le_div_iff₀ hT).mpr (by simpa only [mul_comm ρ T] using ht)
  have hbound := mul_le_mul_of_nonneg_right
    (hlink.trans (mul_le_mul_of_nonneg_left hcap hQT)) hT.le
  rw [mul_assoc (Q-T),div_mul_cancel₀ _ hT.ne'] at hbound
  have hden : 0 < P+wA := add_pos_of_pos_of_nonneg hP ha
  have hinterval : (P-S)/(P+wA) ≤ 1-T/Q := by
    rw [show 1-T/Q = (Q-T)/Q by rw [sub_div,div_self hQ.ne']]
    apply (div_le_div_iff₀ hden hQ).mpr
    nlinarith only [hbound]
  have hup : t < (P-S)/(P+wA) := (lt_div_iff₀ hden).mpr (by linarith only [hhi])
  exact (hlo.trans hup).not_ge hinterval

/-- Failure of dual feasibility is equivalent to existence of a strict parameter on an arm.
Hence equality at the boundary belongs to the weak dual case. -/
theorem l_threshold_no_dual_iff {P Q S T wA wB : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hS : 0 < S) (hT : 0 < T) (ha : 0 ≤ wA) (hb : 0 ≤ wB) :
    ¬ LThresholdDual P Q S T wA wB ↔ LThresholdArm P Q S T wA ∨ LThresholdArm T S Q P wB := by
  refine ⟨l_threshold_alternative_of_no_dual hP hQ hS hT ha hb,?_⟩
  rintro (h|h) hdual
  · exact arm_excludes_dual hP hQ hT ha h hdual
  · exact arm_excludes_dual hT hS hP hb h (dual_of_swapped hdual)

end UnitaryOrbitAmplification
