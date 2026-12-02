/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Far-site geometry for a two-input variance bound -/

@[expose] public section

namespace UnitaryOrbitAmplification

/-- The projection of a far site on the line through the input pair is
controlled by its squared-distance excess. -/
theorem variance_far_site_geometry (h c : ℂ) {D : ℝ} (hD : 0 ≤ D) (hh : ‖h‖ ≤ D)
    (hm : D ≤ ‖c - h‖) (hp : D ≤ ‖c + h‖) :
    2 * ((star h * c).re) ^ 2 ≤ ‖h‖ * (D + ‖h‖) * (‖c‖ ^ 2 + ‖h‖ ^ 2 - D ^ 2) := by
  let p := (star h * c).re
  let Δ := ‖c‖ ^ 2 + ‖h‖ ^ 2 - D ^ 2
  have add : ‖c + h‖ ^ 2 = ‖c‖ ^ 2 + ‖h‖ ^ 2 + 2 * p := by
    simpa only [p, Complex.sq_norm, Complex.star_def, mul_comm c] using Complex.normSq_add c h
  have sub : ‖c - h‖ ^ 2 = ‖c‖ ^ 2 + ‖h‖ ^ 2 - 2 * p := by
    simpa only [p, Complex.sq_norm, Complex.star_def, mul_comm c] using Complex.normSq_sub c h
  have hpm : 2 * |p| ≤ Δ := by
    have hm' := pow_le_pow_left₀ hD hm 2
    have hp' := pow_le_pow_left₀ hD hp 2
    rw [sub] at hm'
    rw [add] at hp'
    dsimp only [Δ]
    rcases le_total 0 p with pos | neg
    · rw [abs_of_nonneg pos]
      linarith only [hm']
    · rw [abs_of_nonpos neg]
      linarith only [hp']
  have habs : |p| ≤ ‖h‖ * ‖c‖ := by
    simpa only [p, Complex.norm_mul, Complex.star_def, Complex.norm_conj] using
      Complex.abs_re_le_norm (star h * c)
  change 2 * p ^ 2 ≤ ‖h‖ * (D + ‖h‖) * Δ
  by_cases hc : ‖c‖ ≤ D + ‖h‖
  · have hcap := habs.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg h))
    calc
      _ = |p| * (2 * |p|) := by nlinarith only [sq_abs p]
      _ ≤ (‖h‖ * (D + ‖h‖)) * Δ := mul_le_mul hcap hpm (by positivity) (by positivity)
  · have hlarge : (D + ‖h‖) ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (by positivity) (le_of_not_ge hc) 2
    have hrem := mul_nonneg (mul_nonneg (norm_nonneg h) (sub_nonneg.mpr hh)) (sub_nonneg.mpr hlarge)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    dsimp only [Δ]
    nlinarith only [hsq, hrem]

/-- The homogeneous cubic arising from the short input segment has its
maximum at `H = D / sqrt 3`. -/
theorem variance_cubic_cap {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) :
    3 * Real.sqrt 3 * H * (D ^ 2 - H ^ 2) ≤ 2 * D ^ 3 := by
  have hroot := Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))
  have id : (Real.sqrt 3 * H - D) ^ 2 * (Real.sqrt 3 * H + 2 * D) =
      2 * D ^ 3 - 3 * Real.sqrt 3 * H * (D ^ 2 - H ^ 2) := by
    calc
      _ = (Real.sqrt 3) ^ 2 * Real.sqrt 3 * H ^ 3 - 3 * Real.sqrt 3 * H * D ^ 2 + 2 * D ^ 3 := by ring
      _ = _ := by rw [hroot]; ring
  have nonneg : 0 ≤ (Real.sqrt 3 * H - D) ^ 2 * (Real.sqrt 3 * H + 2 * D) := by positivity
  linarith only [id, nonneg]

end UnitaryOrbitAmplification
