/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.FarCoreDescent
public import AmplificationProof.FarWeightedReduction
public import AmplificationProof.FiniteThreeHall

/-! # Descent across a deficient rectangle with a far omitted pair -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A weighted fit on a deficient rectangle with a far omitted pair contains a
uniform triple fit at the amplified deficiency. -/
theorem far_omitted_uniform_fit (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {d : ℝ} (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (homitted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < ‖a 2-b 0‖) :
    orbitDist (amplify (threeHallDeficiency f g*k) (diagonal a))
      (amplify (threeHallDeficiency f g*k) (diagonal b)) < d := by
  let F : I × Fin k → Fin 3 := f ∘ Prod.fst
  let G : I × Fin k → Fin 3 := g ∘ Prod.fst
  let h := threeHallDeficiency f g*k
  have hq : 0 < threeHallDeficiency f g := by unfold threeHallDeficiency; omega
  have hh : 0 < h := Nat.mul_pos hq (NeZero.pos k)
  let _ : NeZero h := ⟨hh.ne'⟩
  have hcap := weighted_hall_deficiency_le k a b f g hf hg hfar hweighted
  have capF (i : Fin 3) : h ≤ Fintype.card {p // F p=i} := by
    rw [show Fintype.card {p // F p=i} = _ from weighted_count_fiber_copies f k i]
    exact Nat.mul_le_mul_right k (hcap i).1
  have capG (i : Fin 3) : h ≤ Fintype.card {p // G p=i} := by
    rw [show Fintype.card {p // G p=i} = _ from weighted_count_fiber_copies g k i]
    exact Nat.mul_le_mul_right k (hcap i).2
  let _ : Nonempty {p // F p=0} := Fintype.card_pos_iff.mp (hh.trans_le (capF 0))
  have hsize : Fintype.card (I × Fin k)+h =
      Fintype.card ({p // F p=0} ⊕ {p // F p=1})+
        Fintype.card ({p // G p=1} ⊕ {p // G p=2}) := by
    have hF := three_fiber_card_sum f
    have hG := three_fiber_card_sum g
    have hs : Fintype.card I+threeHallDeficiency f g =
        Fintype.card {p // f p=0}+Fintype.card {p // f p=1}+
          (Fintype.card {p // g p=1}+Fintype.card {p // g p=2}) := by
      unfold threeHallDeficiency
      omega
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, F, G, h,
      weighted_count_fiber_copies, ← Nat.add_mul] using congrArg (·*k) hs
  obtain ⟨left, right⟩ := weighted_hall_arms k a b f g hf hg hfar hweighted
  have hA (i : Fin 3) (hi : i ≠ 2) : a i-a 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hw := hfar i hi 1 (by decide)
    rw [he] at hw
    exact hw.not_gt (right 1 (by decide)).2
  have hB (j : Fin 3) (hj : j ≠ 0) : b j-b 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hw := hfar 0 (by decide) j hj
    rw [he] at hw
    exact hw.not_gt (left 0 (by decide)).2
  obtain ⟨r, hfit, hr⟩ := exists_between (lt_min hweighted homitted)
  have hz : r < ‖b 0-a 2‖ := (hr.trans_le (min_le_right _ _)).trans_eq (norm_sub_rev _ _)
  have htrial : orbitDist (diagonal (a ∘ F)) (diagonal (b ∘ G)) < r := by
    simpa only [amplify_diagonal, F, G, Function.comp_def] using hfit
  obtain ⟨P, Q, hP, hQ, htrial⟩ := hall_core_retained_fit a b F G htrial
  obtain ⟨W, hW⟩ := far_core_strict_fit h r (b 0-a 2) (a 0-a 2) (a 1-a 2) (b 1-b 0) (b 2-b 0)
    P Q hP hQ hsize (capF 0) (capF 1) (capG 1) (capG 2) ((norm_nonneg _).trans_lt htrial) hz
    (hA 0 (by decide)) (hA 1 (by decide)) (hB 1 (by decide)) (hB 2 (by decide)) htrial
  obtain ⟨P', Q', hP', hQ', hcross, recover⟩ := hall_core_uniform_fit h a b r W
  exact (recover (hW P' Q' hP' hQ' hcross)).trans (hr.trans_le (min_le_left _ _))

/-- A far omitted pair transfers the weighted strict fit to one copy, even when
the omitted distance equals the stated radius. -/
theorem weighted_far_omitted_strict_fit_descends (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {d : ℝ} (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (homitted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < ‖a 2-b 0‖) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < d :=
  weighted_hall_reassembly_of_uniform_fit k a b f g hf hg hfar hdef hweighted
    (far_omitted_uniform_fit k a b f g hf hg hfar hdef hweighted homitted)

/-- The orbit distance is unchanged in every dimension when the amplified
optimum separates both the retained rectangle and its omitted pair. -/
theorem weighted_far_omitted_equality (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {d : ℝ} (hfar : ∀ i, i ≠ 2 → ∀ j, j ≠ 0 → d ≤ ‖a i-b j‖)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (homitted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < ‖a 2-b 0‖) :
    orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) =
      orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! gap
  have h := weighted_far_omitted_strict_fit_descends k a b f g hf hg
    (fun i hi j hj ↦ (min_le_left _ _).trans (hfar i hi j hj)) hdef (lt_min hweighted gap) homitted
  exact ((min_le_right _ _).trans_lt h).false

/-- In any chosen deficient rectangle separating the two orbit distances, the
omitted sites lie within the amplified distance. -/
theorem weighted_deficient_omitted_le_of_gap_at (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g) (u v : Fin 3)
    {d : ℝ} (hdef : Fintype.card {i // f i=u} + Fintype.card {i // g i=v} < Fintype.card I)
    (hfar : ∀ i, i ≠ u → ∀ j, j ≠ v → d ≤ ‖a i-b j‖)
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (hbase : d ≤ orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    ‖a u-b v‖ ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) := by
  let P := Equiv.swap (2 : Fin 3) u
  let Q := Equiv.swap (0 : Fin 3) v
  let A := a ∘ P
  let B := b ∘ Q
  let F := P.symm ∘ f
  let G := Q.symm ∘ g
  have hP : P 2=u := Equiv.swap_apply_left _ _
  have hQ : Q 0=v := Equiv.swap_apply_left _ _
  have hF : A ∘ F = a ∘ f := by funext i; simp [A, F]
  have hG : B ∘ G = b ∘ g := by funext i; simp [B, G]
  have hdef' : Fintype.card {i // F i=2} + Fintype.card {i // G i=0} < Fintype.card I := by
    simpa only [F, G, relabeled_fiber_card, hP, hQ] using hdef
  have far (i : Fin 3) (hi : i ≠ 2) (j : Fin 3) (hj : j ≠ 0) : d ≤ ‖A i-B j‖ :=
    hfar _ (hP ▸ P.injective.ne hi) _ (hQ ▸ Q.injective.ne hj)
  have ht : orbitDist (amplify k (diagonal (A ∘ F))) (amplify k (diagonal (B ∘ G))) < d := by
    rwa [hF, hG]
  by_contra! h
  have ho : orbitDist (amplify k (diagonal (A ∘ F))) (amplify k (diagonal (B ∘ G))) < ‖A 2-B 0‖ := by
    rw [hF, hG]
    simpa only [A, B, Function.comp_apply, hP, hQ] using h
  have hs := weighted_far_omitted_strict_fit_descends k A B F G
    (P.symm.surjective.comp hf) (Q.symm.surjective.comp hg) far hdef' ht ho
  rw [hF, hG] at hs
  exact hbase.not_gt hs

/-- In any strict three-type gain there are omitted labels at distance at most
the amplified optimum, opposite a deficient rectangle whose four distances
exceed any prescribed intermediate radius. -/
theorem weighted_three_near_omitted_of_gap_at (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g) {d : ℝ}
    (hweighted : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (hbase : d < orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    ∃ u v : Fin 3, Fintype.card {p // f p=u} + Fintype.card {p // g p=v} < Fintype.card I ∧
      ‖a u-b v‖ ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) ∧
      ∀ i, i ≠ u → ∀ j, j ≠ v → d < ‖a i-b j‖ := by
  obtain ⟨u, v, hdef, far⟩ := omitted_three_types k a b f g _ (hweighted.trans hbase) le_rfl
  refine ⟨u, v, hdef, ?_, fun i hi j hj ↦ hbase.trans_le (far i hi j hj)⟩
  exact weighted_deficient_omitted_le_of_gap_at k a b f g hf hg u v hdef far
    (hweighted.trans hbase) le_rfl

end UnitaryOrbitAmplification

