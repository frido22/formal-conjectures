/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourAmplifiedCommutant
public import AmplificationProof.RadicalFourRigidity

/-! # The joint commutant of every optimizer of the four-site pair -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-- An input symmetry identifies the entire joint commutant of any minimizer with
the matrix algebra acting on the copy coordinate. -/
theorem minimizer_commutant (k : ℕ) [NeZero k] (W : unitaryGroup (Four × Fin k) ℂ)
    (fit : ‖amplify k A-W.valᴴ*amplify k B*W.val‖ = orbitDist (amplify k A) (amplify k B)) :
    ∃ V : unitaryGroup (Four × Fin k) ℂ, Commute V.val (amplify k A) ∧
      ∀ X : Matrix (Four × Fin k) (Four × Fin k) ℂ,
        (Commute X (amplify k A) ∧ Commute X (W.valᴴ*amplify k B*W.val) ↔
          ∃ C : Matrix (Fin k) (Fin k) ℂ, X=V.valᴴ*((1 : Mat) ⊗ₖ C)*V.val) := by
  obtain ⟨U,V,hU,hV,rfl⟩ := (minimizer_iff_commuting_factors k W).mp fit
  exact ⟨V,hV,commutant_of_symmetry_product k U V hU hV⟩

/-- Every commuting matrix, in particular every common reducing projection of
a minimizing pair, has rank divisible by four. -/
theorem minimizer_commutant_rank (k : ℕ) [NeZero k] (W : unitaryGroup (Four × Fin k) ℂ)
    (fit : ‖amplify k A-W.valᴴ*amplify k B*W.val‖=orbitDist (amplify k A) (amplify k B))
    (X : Matrix (Four × Fin k) (Four × Fin k) ℂ) (ha : Commute X (amplify k A))
    (hb : Commute X (W.valᴴ*amplify k B*W.val)) : 4 ∣ X.rank := by
  obtain ⟨V,_,classify⟩ := minimizer_commutant k W fit
  obtain ⟨C,rfl⟩ := (classify X).mp ⟨ha,hb⟩
  refine ⟨C.rank,?_⟩
  have unit : IsUnit V.valᴴ.det := by
    simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.det_isUnit (star V)
  rw [rank_mul_eq_left_of_isUnit_det _ _ (Matrix.UnitaryGroup.det_isUnit V),
    rank_mul_eq_right_of_isUnit_det _ _ unit,rank_identity_kronecker,Fintype.card_fin]

end UnitaryOrbitAmplification.RadicalFourExample
