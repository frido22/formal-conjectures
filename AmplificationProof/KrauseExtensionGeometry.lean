/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.NonmatchingGadget

/-! # The three-point matching obstruction persists under separated extensions -/

@[expose] public section

namespace UnitaryOrbitAmplification.Krause

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem old_square_far (i j : Fin 3) (hi : i ∈ gadgetSquare) (hj : j ∈ gadgetSquare) :
    (36 : ℝ)<‖sites i-(-sites) j‖ := (by norm_num : (36:ℝ)<73/2).trans (square_cost i j hi hj)

omit [DecidableEq J] in
private theorem extended_hall_square_of_far (x y : J → ℂ)
    (hx : ∀ i j, j ∈ gadgetSquare → (36:ℝ)<‖x i-(-sites) j‖) :
    let p := gadgetSquare.disjSum (Finset.univ : Finset J)
    let q := gadgetSquare.disjSum (∅ : Finset J)
    p.card+q.card=Fintype.card (Fin 3 ⊕ J)+1 ∧
      ∀ i ∈ p, ∀ j ∈ q, (36 : ℝ)<‖Sum.elim sites x i-Sum.elim (-sites) y j‖ := by
  intro p q
  constructor
  · have hc : gadgetSquare.card=2 := by decide
    simp [p,q,hc,Fintype.card_sum]
    omega
  · rintro (i|i) hi (j|j) hj
    · exact old_square_far i j (Finset.inl_mem_disjSum.mp hi) (Finset.inl_mem_disjSum.mp hj)
    · exact (Finset.notMem_empty j (Finset.inr_mem_disjSum.mp hj)).elim
    · exact hx i j (Finset.inl_mem_disjSum.mp hj)
    · exact (Finset.notMem_empty j (Finset.inr_mem_disjSum.mp hj)).elim

omit [DecidableEq J] in
/-- New input sites outside both retained output disks preserve the obstruction
to every occurrence permutation. The appended output sites are arbitrary. -/
theorem extended_nonmatching_of_far (x y : J → ℂ)
    (hx : ∀ i j, j ∈ gadgetSquare → (36:ℝ)<‖x i-(-sites) j‖) (σ : Equiv.Perm (Fin 3 ⊕ J)) :
    ∃ i, (36 : ℝ)<‖Sum.elim sites x i-Sum.elim (-sites) y (σ i)‖ := by
  obtain ⟨hs,hfar⟩ := extended_hall_square_of_far x y hx
  exact exists_far_match_of_rectangle _ _ _ _ (by omega) hfar σ

end UnitaryOrbitAmplification.Krause
