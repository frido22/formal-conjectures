/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.MatchingThreshold

/-! # A four-point matching from two-input Hall rectangles -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- A bound on the only nontrivial four-site Hall shape yields a matching
with the same constant. Both orientations of the rectangle are allowed. -/
theorem order_four_matching_of_two_fiber_bound (k : ℕ) [NeZero k] (C : ℝ) (hC₁ : 1 ≤ C)
    (bound : ∀ (a b : Fin 4 → ℂ) (s t w : Fin 4), s ≠ t → ∀ {D : ℝ}, 0 ≤ D →
      (∀ j ≠ w, D ≤ ‖a s - b j‖ ∧ D ≤ ‖a t - b j‖) →
      D ≤ C * orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)))
    (a b : Fin 4 → ℂ) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, ‖a i - b (σ i)‖ ≤ C *
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hg : 0 ≤ g := hW.trans_ge (norm_nonneg _)
  by_contra hn
  obtain ⟨S, T, hsize, hfar⟩ := exists_strictly_far_rectangle a b (C * g) hn
  change 4 < S.card + T.card at hsize
  have cs : S.card ≤ 4 := S.card_le_univ
  have ct : T.card ≤ 4 := T.card_le_univ
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z, hz, hmin⟩ := (S ×ˢ T).exists_min_image (fun z ↦ ‖a z.1 - b z.2‖) (hS.product hT)
  let D := ‖a z.1 - b z.2‖
  have hd : 0 ≤ D := norm_nonneg _
  have hCD : C * g < D := hfar z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
  have hfit : g < D := (le_mul_of_one_le_left hg hC₁).trans_lt hCD
  have far (i) (hi : i ∈ S) (j) (hj : j ∈ T) : D ≤ ‖a i - b j‖ := hmin (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
  obtain ⟨i, hi⟩ := hS
  obtain ⟨j, hj⟩ := hT
  have grev : orbitDist (amplify k (diagonal b)) (amplify k (diagonal a)) = g := orbitDist_comm ..
  obtain ⟨p, hp⟩ := exists_near_of_amplified_fit k a b hfit i
  obtain ⟨q, hq⟩ := exists_near_of_amplified_fit k b a (grev.trans_lt hfit) j
  rw [norm_sub_rev] at hq
  have st : S.card < 4 := Finset.card_lt_univ_of_notMem (fun h ↦ hq.not_ge (far q h j hj))
  have tt : T.card < 4 := Finset.card_lt_univ_of_notMem (fun h ↦ hp.not_ge (far i hi p h))
  let rect (U V : Finset (Fin 4)) := ∃ s ∈ U, ∃ t ∈ U, s ≠ t ∧ ∃ w : Fin 4, ∀ p ≠ w, p ∈ V
  have shape : ∀ U V : Finset (Fin 4), 4 < U.card + V.card → U.card < 4 → V.card < 4 →
      rect U V ∨ rect V U := by decide
  have hbound : D ≤ C * g := by
    rcases shape S T hsize st tt with ⟨s, hs, t, ht, hst, w, hw⟩ | ⟨s, hs, t, ht, hst, w, hw⟩
    · exact bound a b s t w hst hd
        (fun p hp ↦ ⟨far s hs p (hw p hp), far t ht p (hw p hp)⟩)
    · rw [← grev]
      apply bound b a s t w hst hd
      intro p hp
      simpa only [norm_sub_rev (b _)] using And.intro (far p (hw p hp) s hs) (far p (hw p hp) t ht)
  exact hCD.not_ge hbound

end UnitaryOrbitAmplification
