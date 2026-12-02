/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.FarWeightedReduction
public import AmplificationProof.FiniteThreeHall
public import AmplificationProof.OrderFourSpectra
public import AmplificationProof.StationaryRank
public import AmplificationProof.WeightedSingleContact
public import AmplificationProof.WeightedContactRectangle
public import AmplificationProof.NormalSegmentMatching

/-! # Unequal multiplicities when no permutation attains the triple distance -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Each edge of the two-by-two core extends uniquely to a permutation
using one edge from each of the two remaining arms. -/
theorem extend_core_edge : ∀ i j : Fin 3, i ≠ 2 → j ≠ 0 →
    ∃ σ : Equiv.Perm (Fin 3), σ i = j ∧
      ∀ l, l ≠ i → (l = 2 ∧ σ l ≠ 0) ∨ (l ≠ 2 ∧ σ l = 0) := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | exact ⟨Equiv.refl _, by decide⟩
    | exact ⟨Equiv.swap 0 1, by decide⟩
    | exact ⟨Equiv.swap 1 2, by decide⟩
    | exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide⟩

/-- Once all four arms are within a radius with no matching, every core
edge is strictly outside that radius. -/
theorem core_far_of_nonmatching_arms (a b : Fin 3 → ℂ) (d : ℝ)
    (hl : ∀ i : Fin 3, i ≠ 2 → ‖a i-b 0‖ ≤ d)
    (hr : ∀ j : Fin 3, j ≠ 0 → ‖a 2-b j‖ ≤ d)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ d) :
    ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin 3, j ≠ 0 → d < ‖a i-b j‖ := by
  intro i hi j hj
  by_contra! hc
  obtain ⟨σ, hσ, hother⟩ := extend_core_edge i j hi hj
  apply hn
  refine ⟨σ, fun l ↦ ?_⟩
  by_cases he : l = i
  · simpa [he, hσ] using hc
  rcases hother l he with ⟨rfl, h⟩ | ⟨h, h'⟩
  · exact hr _ h
  · simpa only [h'] using hl l h

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
private theorem weighted_core_size (f g : I → Fin 3)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I) :
    Fintype.card I < (Finset.univ.filter fun p ↦ f p ∈ ({2}ᶜ : Finset (Fin 3))).card +
      (Finset.univ.filter fun p ↦ g p ∈ ({0}ᶜ : Finset (Fin 3))).card := by
  have hf := Fintype.card_subtype_compl (fun p ↦ f p = 2)
  have hg := Fintype.card_subtype_compl (fun p ↦ g p = 0)
  simp only [Finset.mem_compl, Finset.mem_singleton, ← Fintype.card_subtype]
  omega

/-- The orbit distance of a nonmatching triple is a lower bound for every
amplification with deficient multiplicities, provided the four arms are
strictly shorter than that orbit distance. -/
theorem weighted_nonmatching_lower_bound (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (ha : Function.Injective a) (hb : Function.Injective b)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I) :
    let d := orbitDist (diagonal a) (diagonal b)
    (∀ i : Fin 3, i ≠ 2 → ‖a i-b 0‖ < d) → (∀ j : Fin 3, j ≠ 0 → ‖a 2-b j‖ < d) →
      (¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ d) →
      d ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) := by
  intro d hl hr hn
  let A := diagonal a
  obtain ⟨V, hV⟩ := exists_orbitDist_eq A (diagonal b)
  let U := star V
  let B := Unitary.conjStarAlgAut ℂ _ U (diagonal b)
  have hnorm : ‖A-B‖ = d := by simpa [B, U, A, Unitary.conjStarAlgAut_apply, d] using hV.symm
  have horb : orbitDist A B = d := by simpa [A, B, d] using orbitDist_conj A (diagonal b) 1 U
  have hd : 0 < d := (norm_nonneg _).trans_lt (hl 0 (by decide))
  have hfar := core_far_of_nonmatching_arms a b d (fun i hi ↦ (hl i hi).le) (fun j hj ↦ (hr j hj).le) hn
  obtain ⟨m,X,Y,hm,hframe,hXY⟩ := orbit_minimizer_order_three_nonredundant a B (horb.trans hnorm.symm)
  rw [hnorm] at hframe
  obtain ⟨htr,hx,hy,hc⟩ := hframe
  interval_cases m
  · have hz : X = 0 := Subsingleton.elim _ _
    have hw : Y = 0 := Subsingleton.elim _ _
    simp [hz,hw] at htr
  · have hY : ∃ q, Y q 0 ≠ 0 := by
      by_contra! hz
      have hw : Y=0 := by ext i j; fin_cases j; exact hz i
      have hv : X=0 := by
        rw [hw, Matrix.mul_zero] at hx
        exact (smul_eq_zero.mp hx.symm).resolve_left hd.ne'
      simp [hw,hv] at htr
    obtain ⟨q,hq⟩ := hY
    exact (no_stationary_pair_of_strict_square a b U X Y d hd q hq 2 0 hfar hl hr hnorm hx hy hc).elim
  · let T := fromRows Yᴴ Xᴴ
    have hdim : T.rank ≤ 3 := by simpa using T.rank_le_card_width
    by_cases hfull : T.rank = 3
    · exact rank_two_stationary_weighted_rectangle k a b f g U X Y d hd.le {2}ᶜ {0}ᶜ
        (weighted_core_size f g hdef) ha hb
        (fun i hi j hj ↦ hfar i (by simpa using hi) j (by simpa using hj)) hx hy hc hfull
    have hD := normal_of_degenerate_rank_two_frame (A-B) X Y d hd.ne' hx hy hXY (show T.rank ≤ 2 by omega)
    obtain ⟨σ,hσ⟩ := normal_sub_spectral_matching A B a b 1 U (by simp [A]) rfl hD
    exact (hn ⟨σ, fun i ↦ (hσ i).trans_eq hnorm⟩).elim

/-- A strict weighted amplified fit with four strict arms extracts a one-copy
fit of the uniform triple whenever a scalar permutation misses its optimum. -/
theorem weighted_nonmatching_triple_fit (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (ha : Function.Injective a) (hb : Function.Injective b) {r : ℝ}
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hl : ∀ i : Fin 3, i ≠ 2 → ‖a i-b 0‖ < r) (hr : ∀ j : Fin 3, j ≠ 0 → ‖a 2-b j‖ < r)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ orbitDist (diagonal a) (diagonal b)) :
    orbitDist (diagonal a) (diagonal b) < r := by
  by_contra! hrd
  exact (hfit.trans_le hrd).not_ge <| weighted_nonmatching_lower_bound k a b f g ha hb hdef
    (fun i hi ↦ (hl i hi).trans_le hrd) (fun j hj ↦ (hr j hj).trans_le hrd) hn

/-- Strict descent for every positive amplification and all multiplicities
of a nonmatching triple with a deficient Hall square. -/
theorem weighted_nonmatching_strict_fit_descends (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (ha : Function.Injective a) (hb : Function.Injective b) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {r : ℝ} (hfar : ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin 3, j ≠ 0 → r ≤ ‖a i-b j‖)
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ orbitDist (diagonal a) (diagonal b)) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r := by
  obtain ⟨hl,hr⟩ := weighted_hall_arms k a b f g hf hg hfar hfit
  exact weighted_hall_reassembly_of_triple_fit k a b f g hf hg hfar hdef hfit <|
    weighted_nonmatching_triple_fit k a b f g ha hb hdef (fun i hi ↦ (hl i hi).2)
      (fun j hj ↦ (hr j hj).2) hfit hn

/-- If the uniform triple has no optimal scalar permutation, every choice
of positive multiplicities preserves its own orbit distance under amplification. -/
theorem orbitDist_amplify_weighted_three_of_no_matching (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (ha : Function.Injective a) (hb : Function.Injective b)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ orbitDist (diagonal a) (diagonal b)) :
    orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) =
      orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) := by
  refine le_antisymm (orbitDist_amplify_le ..) ?_
  by_contra! hgap
  obtain ⟨r,hlow,hhigh⟩ := exists_between hgap
  obtain ⟨P,Q,hF,hG,hsF,hsG,hdef,hfar,_,_⟩ :=
    three_type_deficient_presentation_of_gap k a b f g hf hg r _ hhigh hlow le_rfl
  have hn' : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i,
      ‖(a ∘ P) i-(b ∘ Q) (σ i)‖ ≤ orbitDist (diagonal (a ∘ P)) (diagonal (b ∘ Q)) := by
    rintro ⟨σ,hσ⟩
    apply hn
    refine ⟨P.symm.trans (σ.trans Q), fun i ↦ ?_⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.trans_apply,
      orbitDist_diagonal_independent_reindex] using hσ (P.symm i)
  have hlow' : orbitDist (amplify k (diagonal ((a ∘ P) ∘ (P.symm ∘ f))))
      (amplify k (diagonal ((b ∘ Q) ∘ (Q.symm ∘ g)))) < r := by rwa [hF,hG]
  have h := weighted_nonmatching_strict_fit_descends k (a ∘ P) (b ∘ Q) (P.symm ∘ f) (Q.symm ∘ g)
    (ha.comp P.injective) (hb.comp Q.injective) hsF hsG (fun i hi j hj ↦ (hfar i hi j hj).le) hdef hlow' hn'
  rw [hF,hG] at h
  exact (lt_asymm hhigh h)

end UnitaryOrbitAmplification
