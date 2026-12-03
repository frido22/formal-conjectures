/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedSharedTie
public import AmplificationProof.OrderThreeSolution

/-! # Reassembling a weighted Hall square from uniform triples -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I]

/-- Number of uniform triples required by a Hall square with omitted labels two and zero. -/
abbrev threeHallDeficiency (f g : I → Fin 3) : ℕ :=
  Fintype.card I - Fintype.card {i // f i = 2} - Fintype.card {i // g i = 0}

variable [DecidableEq I]

/-- Reattach the four strict arms to a fit of one uniform triple. The two labels on
each arm may occur with different multiplicities. -/
theorem weighted_four_arm_reassembly (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (q u v w z : ℕ) [NeZero q] {d : ℝ} (hd : 0 < d)
    (hf : ∀ j, Fintype.card {i // f i=j} = ![q+u,q+v,q+w+z] j)
    (hg : ∀ j, Fintype.card {i // g i=j} = ![q+u+v,q+w,q+z] j)
    (hfit : orbitDist (diagonal a) (diagonal b) < d)
    (h₀ : ‖b 0-a 0‖ < d) (h₁ : ‖b 0-a 1‖ < d)
    (h₂ : ‖b 1-a 2‖ < d) (h₃ : ‖b 2-a 2‖ < d) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < d := by
  let l : (Fin u ⊕ Fin v) ⊕ (Fin w ⊕ Fin z) → Fin 3 :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 2))
  let r : (Fin u ⊕ Fin v) ⊕ (Fin w ⊕ Fin z) → Fin 3 :=
    Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  refine weighted_three_reassembly_with_matches a b f g q l r hd ?_ ?_ hfit ?_
  · intro j
    refine (hf j).trans ?_
    fin_cases j <;> simp [l,weighted_fiber_count_sum,Nat.add_assoc]
  · intro j
    refine (hg j).trans ?_
    fin_cases j <;> simp [r,weighted_fiber_count_sum,Nat.add_assoc]
  · rintro (j|j) <;> rcases j with j|j <;> assumption

variable [Nonempty I]

/-- A deficient Hall square requires exactly its deficiency many uniform triples.
Every leftover site has a strict partner on one of the four arms. -/
theorem weighted_hall_reassembly_of_triple_fit (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g) {d : ℝ}
    (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (htr : orbitDist (diagonal a) (diagonal b) < d) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < d := by
  let α (i : Fin 3) := Fintype.card {p // f p = i}
  let β (i : Fin 3) := Fintype.card {p // g p = i}
  let q := threeHallDeficiency f g
  change α 2 + β 0 < Fintype.card I at hdef
  have hq : 0 < q := by change 0 < Fintype.card I - α 2 - β 0; omega
  let _ : NeZero q := ⟨hq.ne'⟩
  have he : q + α 2 + β 0 = Fintype.card I := by
    change (Fintype.card I - α 2 - β 0) + α 2 + β 0 = _
    omega
  have ha : α 0 + α 1 + α 2 = Fintype.card I := three_fiber_card_sum f
  have hb : β 0 + β 1 + β 2 = Fintype.card I := three_fiber_card_sum g
  have hle (j : Fin 3) : q ≤ α j ∧ q ≤ β j :=
    weighted_hall_deficiency_le k a b f g hf hg hfar hweighted j
  obtain ⟨hα₀,_⟩ := hle 0
  obtain ⟨hα₁,hβ₁⟩ := hle 1
  obtain ⟨_,hβ₂⟩ := hle 2
  obtain ⟨hL,hR⟩ := weighted_hall_arms k a b f g hf hg hfar hweighted
  have hd : 0 < d := (norm_nonneg _).trans_lt (hL 0 (by decide)).2
  refine weighted_four_arm_reassembly a b f g q (α 0-q) (α 1-q) (β 1-q) (β 2-q) hd
    ?_ ?_ htr ((norm_sub_rev _ _).trans_lt (hL 0 (by decide)).2)
    ((norm_sub_rev _ _).trans_lt (hL 1 (by decide)).2)
    ((norm_sub_rev _ _).trans_lt (hR 1 (by decide)).2)
    ((norm_sub_rev _ _).trans_lt (hR 2 (by decide)).2)
  · intro j
    change α j = _
    fin_cases j <;> simp <;> omega
  · intro j
    change β j = _
    fin_cases j <;> simp <;> omega

end UnitaryOrbitAmplification
