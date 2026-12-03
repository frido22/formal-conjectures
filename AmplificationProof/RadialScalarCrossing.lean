/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedScalarBarrier

/-! # Moving tied sites radially until another retained cost meets them -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set

/-- Extend the two tied outputs along their original rays and fix the omitted output. -/
noncomputable def radialTiedOutputs (b : Fin 3 → ℂ) (d t : ℝ) (j : Fin 3) : ℂ :=
  if j = 0 then b j else ((d+t)/d) • b j

theorem radialTiedOutputs_continuous (b : Fin 3 → ℂ) (d : ℝ) :
    Continuous (radialTiedOutputs b d) := by
  apply continuous_pi
  intro j
  by_cases hj : j=0 <;> simp only [radialTiedOutputs,hj,ite_true,ite_false] <;> fun_prop

theorem radialTiedOutputs_zero (b : Fin 3 → ℂ) {d : ℝ} (hd : 0 < d) :
    radialTiedOutputs b d 0 = b := by
  funext j
  simp [radialTiedOutputs,hd.ne']

theorem radialTiedOutputs_at_omitted (b : Fin 3 → ℂ) (d t : ℝ) :
    radialTiedOutputs b d t 0 = b 0 := by simp [radialTiedOutputs]

theorem radialTiedOutputs_norm (b : Fin 3 → ℂ) {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    {j : Fin 3} (hj : j ≠ 0) (hn : ‖b j‖ = d) : ‖radialTiedOutputs b d t j‖ = d+t := by
  simp only [radialTiedOutputs,hj,ite_false,norm_smul,Real.norm_eq_abs,hn,
    abs_of_nonneg (div_nonneg (add_nonneg hd.le ht) hd.le),div_mul_cancel₀ _ hd.ne']

private theorem radial_displacement_eq (b : Fin 3 → ℂ) {d : ℝ} (hd : 0 < d)
    {j : Fin 3} (hj : j ≠ 0) (hn : ‖b j‖ = d) (u t : ℝ) :
    ‖radialTiedOutputs b d t j-radialTiedOutputs b d u j‖ = |t-u| := by
  simp only [radialTiedOutputs,hj,ite_false,← sub_smul,norm_smul,Real.norm_eq_abs,hn]
  rw [show (d+t)/d-(d+u)/d=(t-u)/d by ring,abs_div,abs_of_pos hd,div_mul_cancel₀ _ hd.ne']

theorem radialTiedOutputs_displacement (b : Fin 3 → ℂ) {d t : ℝ} (hd : 0 < d)
    (ht : 0 ≤ t) (hn : ∀ j ≠ 0, ‖b j‖ = d) (j : Fin 3) :
    ‖radialTiedOutputs b d t j-b j‖ ≤ t := by
  by_cases hj : j=0
  · simpa [hj,radialTiedOutputs] using ht
  · have h := radial_displacement_eq b hd hj (hn j hj) 0 t
    simpa only [radialTiedOutputs_zero b hd,sub_zero,abs_of_nonneg ht] using h.le

/-- The first meeting of the growing tied radius with either remaining retained cost
has both costs at or above that radius at every earlier time. -/
theorem exists_first_radial_crossing (b : Fin 3 → ℂ) (s : ℂ) {d T : ℝ} (hd : 0 < d)
    (hT : 0 ≤ T) (hn : ∀ j ≠ 0, ‖b j‖ = d) (hstart : ∀ j ≠ 0, d < ‖s-b j‖)
    (hend : ∃ j ≠ 0, ‖s-radialTiedOutputs b d T j‖ < d+T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ T ∧
      (∀ u ∈ Icc 0 t, ∀ j ≠ 0, d+u ≤ ‖s-radialTiedOutputs b d u j‖) ∧
      ∃ j ≠ 0, ‖s-radialTiedOutputs b d t j‖ = d+t := by
  let c (j : Fin 3) (t : ℝ) := ‖s-radialTiedOutputs b d t j‖
  let m (t : ℝ) := min (c 1 t) (c 2 t)
  have hc (j) : Continuous (c j) := continuous_const.sub
    ((continuous_apply j).comp (radialTiedOutputs_continuous b d)) |>.norm
  have hm : Continuous (fun t : ℝ ↦ d+t-m t) :=
    (continuous_const.add continuous_id).sub ((hc 1).min (hc 2))
  have h₀ : d < m 0 := by
    simpa only [m,c,radialTiedOutputs_zero b hd] using lt_min (hstart 1 (by decide)) (hstart 2 (by decide))
  have lower (j : Fin 3) (hj : j ≠ 0) (t : ℝ) : m t ≤ c j t := by
    rcases (by decide : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2) j hj with rfl|rfl
    · exact min_le_left ..
    · exact min_le_right ..
  obtain ⟨j,hj,hjT⟩ := hend
  have htop : m T < d+T := (lower j hj T).trans_lt hjT
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc hT hm.continuousOn
    (show (0 : ℝ) ∈ Icc (d+0-m 0) (d+T-m T) from ⟨by linarith,by linarith⟩)
  change d+t-m t=0 at h
  have he : m t = d+t := by linarith
  have hp : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  refine ⟨t,hp,ht.2,?_,?_⟩
  · intro u hu j hj
    have hh := norm_sub_le (s-radialTiedOutputs b d u j)
      (radialTiedOutputs b d t j-radialTiedOutputs b d u j)
    rw [sub_sub_sub_cancel_right,radial_displacement_eq b hd hj (hn j hj),abs_of_nonneg (sub_nonneg.mpr hu.2)] at hh
    have htj := lower j hj t
    change m t ≤ ‖s-radialTiedOutputs b d t j‖ at htj
    linarith
  · rcases le_total (c 1 t) (c 2 t) with h | h
    · exact ⟨1,by decide,by simpa only [m,min_eq_left h] using he⟩
    · exact ⟨2,by decide,by simpa only [m,min_eq_right h] using he⟩

end UnitaryOrbitAmplification
