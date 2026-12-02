/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SecondVariation

/-! # Small positive perturbations of a strict Hermitian form -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Topology ComplexOrder Matrix.Norms.L2Operator

/-- A strict Hermitian form permits a positive step in any Hermitian
direction below any prescribed positive step bound. -/
theorem exists_pos_small_posDef_perturb {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (D E : Matrix I I ℂ) (hD : D.PosDef) (hE : E.IsHermitian) (b : ℝ) (hb : 0<b) :
    ∃ δ : ℝ, 0<δ ∧ δ<b ∧ (D+(δ:ℂ) • E).PosDef := by
  let F (t : ℝ) := D+(t : ℂ) • E
  have hh (t : ℝ) : (F t).IsHermitian := by
    apply hD.isHermitian.add
    change ((t : ℂ) • E)ᴴ=_
    simp [hE.eq]
  have hp := eventually_posDef F hh (by dsimp [F]; fun_prop) (by simpa [F] using hD)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t ∧ t<b ∧ (F t).PosDef := by
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)),
      (gt_mem_nhds hb).filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds]
      with t ht hu hv using ⟨ht,hu,hv⟩
  exact he.exists

end UnitaryOrbitAmplification
