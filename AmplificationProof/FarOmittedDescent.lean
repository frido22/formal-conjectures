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

end UnitaryOrbitAmplification
