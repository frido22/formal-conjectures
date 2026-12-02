/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent

/-! # Fiber counts and scalar matches outside a forbidden two-by-two rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I]

/-- The three spectral multiplicities sum to the physical dimension. -/
theorem three_fiber_card_sum (f : I → Fin 3) :
    Fintype.card {i // f i = 0} + Fintype.card {i // f i = 1} +
      Fintype.card {i // f i = 2} = Fintype.card I := by
  simpa only [Fintype.card_sigma, Fin.sum_univ_three, add_assoc] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv f)

variable [DecidableEq I] [Nonempty I]

/-- A spectral type with only one possible neighbor must fit strictly there, and
its multiplicity cannot exceed that neighbor's capacity. -/
theorem unique_neighbor_capacity (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (i j : Fin 3) {d : ℝ} (hf : Function.Surjective f)
    (hfar : ∀ l, l ≠ j → d ≤ ‖a i-b l‖)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d) :
    Fintype.card {p // f p = i} ≤ Fintype.card {p // g p = j} ∧ ‖a i-b j‖ < d := by
  classical
  let s := Finset.univ.filter fun p ↦ f p = i
  let t := Finset.univ.filter fun p ↦ g p = j
  have hc := diagonal_disk_count k (a ∘ f) (b ∘ g) s t (a i) (R := 0) (by simp)
    (fun p hp ↦ by simp [Function.comp_apply, (Finset.mem_filter.mp hp).2])
    (fun p hp ↦ by
      have hn : g p ≠ j := fun h ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simpa only [zero_add, Function.comp_apply, norm_sub_rev (b (g p))] using hfar (g p) hn) hfit
  obtain ⟨p,hp⟩ := hf i
  obtain ⟨q,hq⟩ := exists_near_of_amplified_fit k (a ∘ f) (b ∘ g) hfit p
  simp only [Function.comp_apply, hp] at hq
  have hg : g q = j := by
    by_contra hn
    exact (hfar (g q) hn).not_gt hq
  exact ⟨by simpa only [Fintype.card_subtype, s, t] using hc, hg ▸ hq⟩

/-- For the rectangle of rows zero and one and columns one and two, each
represented row or column must fit into its unique available neighbor. -/
theorem weighted_hall_arms (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    {d : ℝ} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d) :
    (∀ i, i ≠ 2 → Fintype.card {p // f p = i} ≤ Fintype.card {p // g p = 0} ∧ ‖a i-b 0‖ < d) ∧
      (∀ j, j ≠ 0 → Fintype.card {p // g p = j} ≤ Fintype.card {p // f p = 2} ∧ ‖a 2-b j‖ < d) := by
  refine ⟨fun i hi ↦ unique_neighbor_capacity k a b f g i 0 hf (hfar i hi) hfit, ?_⟩
  rw [orbitDist_comm] at hfit
  intro j hj
  simpa only [norm_sub_rev (b j)] using
    unique_neighbor_capacity k b a g f j 2 hg
      (fun i hi ↦ by simpa only [norm_sub_rev (b j)] using hfar i hi j hj) hfit

/-- The deficiency of the weighted rectangle is no larger than any of the
six multiplicities. This permits reserving that many copies of each triple. -/
theorem weighted_hall_deficiency_le (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    {d : ℝ} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d) :
    let q := Fintype.card I - Fintype.card {p // f p = 2} - Fintype.card {p // g p = 0}
    ∀ l : Fin 3, q ≤ Fintype.card {p // f p = l} ∧ q ≤ Fintype.card {p // g p = l} := by
  dsimp only
  obtain ⟨hL,hR⟩ := weighted_hall_arms k a b f g hf hg hfar hfit
  have hL₀ := (hL 0 (by decide)).1
  have hL₁ := (hL 1 (by decide)).1
  have hR₁ := (hR 1 (by decide)).1
  have hR₂ := (hR 2 (by decide)).1
  have hs := three_fiber_card_sum f
  have ht := three_fiber_card_sum g
  intro l
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) l with rfl | rfl | rfl <;> omega

/-- When the first input and short output have the same multiplicity, the
other far input multiplicity is the number of triples that can be reserved. -/
theorem weighted_hall_counts_of_balanced_corner (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) {d : ℝ} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hbal : Fintype.card {p // f p = 0} = Fintype.card {p // g p = 0})
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d) :
    Fintype.card {p // f p = 1} ≤ Fintype.card {p // f p = 0} ∧
    Fintype.card {p // f p = 1} ≤ Fintype.card {p // g p = 1} ∧
    Fintype.card {p // f p = 1} ≤ Fintype.card {p // g p = 2} ∧
    ‖a 2-b 1‖ < d ∧ ‖a 2-b 2‖ < d := by
  have h := weighted_hall_deficiency_le k a b f g hf hg hfar hfit
  have hs := three_fiber_card_sum f
  have hq : Fintype.card I - Fintype.card {p // f p = 2} - Fintype.card {p // g p = 0} =
      Fintype.card {p // f p = 1} := by omega
  dsimp only at h
  rw [hq] at h
  have arms := (weighted_hall_arms k a b f g hf hg hfar hfit).2
  exact ⟨(h 0).1, (h 1).2, (h 2).2, (arms 1 (by decide)).2, (arms 2 (by decide)).2⟩

end UnitaryOrbitAmplification
