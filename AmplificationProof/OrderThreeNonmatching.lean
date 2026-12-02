/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.StationaryRank
public import AmplificationProof.PartialSupport
public import AmplificationProof.RankTwoContact
public import AmplificationProof.RankTwoResidual
public import AmplificationProof.NormalSegmentMatching
public import AmplificationProof.MatchingThreshold
public import AmplificationProof.GenericCrossDistances

/-! # Amplification of triples without a matching at the orbit distance -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

private theorem diagonal_normal (a : Fin 3 → ℂ) : IsStarNormal (diagonal a) := by
  constructor
  change (diagonal a)ᴴ * diagonal a = diagonal a * (diagonal a)ᴴ
  simp [Matrix.diagonal_mul_diagonal, mul_comm]

private theorem two_values_of_not_injective (a : Fin 3 → ℂ) (ha : ¬ Function.Injective a) :
    ∃ z w : ℂ, ∀ i, a i = z ∨ a i = w := by
  by_cases h : a 0 = a 1
  · exact ⟨a 0, a 2, fun i ↦ by fin_cases i <;> simp [h]⟩
  have h₂ : a 2 = a 0 ∨ a 2 = a 1 := by
    by_contra! H
    apply ha
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨a 0, a 1, fun i ↦ by fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl | exact h₂⟩

private theorem orbitDist_amplify_of_repeated_site (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (ha : ¬ Function.Injective a) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = orbitDist (diagonal a) (diagonal b) := by
  obtain ⟨z,w,h⟩ := two_values_of_not_injective a ha
  apply orbitDist_amplify_of_two_spectral_values _ _ (diagonal_normal a) (diagonal_normal b) z w
  rw [spectrum_diagonal]
  rintro _ ⟨i, rfl⟩
  exact h i

/-- If no permutation attains the one-copy orbit distance of two triples, that
distance persists at every finite positive amplification. -/
theorem orbitDist_amplify_order_three_of_no_matching (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ orbitDist (diagonal a) (diagonal b)) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = orbitDist (diagonal a) (diagonal b) := by
  classical
  by_cases ha : Function.Injective a
  swap
  · exact orbitDist_amplify_of_repeated_site k a b ha
  by_cases hb : Function.Injective b
  swap
  · rw [orbitDist_comm (amplify k (diagonal a)), orbitDist_comm (diagonal a)]
    exact orbitDist_amplify_of_repeated_site k b a hb
  let A := diagonal a
  let d := orbitDist A (diagonal b)
  obtain ⟨V, hV⟩ := exists_orbitDist_eq A (diagonal b)
  let U := star V
  let B := Unitary.conjStarAlgAut ℂ _ U (diagonal b)
  have hnorm : ‖A-B‖ = d := by
    simpa [B, U, Unitary.conjStarAlgAut_apply, d] using hV.symm
  have horb : orbitDist A B = d := by
    simpa [B, d] using orbitDist_conj A (diagonal b) 1 U
  have hmin := horb.trans hnorm.symm
  by_cases hd : d = 0
  · apply le_antisymm (orbitDist_amplify_le ..)
    change d ≤ _
    obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k A) (amplify k (diagonal b))
    rw [hd, hW]
    exact norm_nonneg _
  obtain ⟨s, t, hsz, hfar⟩ := exists_strictly_far_rectangle a b d hn
  obtain ⟨r,X,Y,hr,hf,hXY⟩ := orbit_minimizer_order_three_nonredundant a B hmin
  rw [hnorm] at hf
  obtain ⟨htr, hx, hy, hc⟩ := hf
  interval_cases r
  · have hX : X = 0 := Subsingleton.elim _ _
    have hY : Y = 0 := Subsingleton.elim _ _
    simp [hX,hY] at htr
  · have hY : ∃ q, Y q 0 ≠ 0 := by
      by_contra! hz
      have hY : Y = 0 := by ext i j; fin_cases j; exact hz i
      have hX : X = 0 := by
        rw [hY, Matrix.mul_zero] at hx
        exact (smul_eq_zero.mp hx.symm).resolve_left hd
      simp [hX,hY] at htr
    obtain ⟨q,hq⟩ := hY
    apply orbitDist_amplify_order_three_of_stationary_pair_matching_gap k a b U X Y q hq hnorm hx hy hc
    push Not at hn
    exact hn
  · let T := fromRows Yᴴ Xᴴ
    have hT : T.rank ≤ 3 := by simpa using T.rank_le_card_width
    by_cases hfull : T.rank = 3
    · exact orbitDist_amplify_of_rank_three_frame_rectangle k a b U X Y s t (by simpa using hsz)
        ha hb hx hy hc hfull hfar
    have hD := normal_of_degenerate_rank_two_frame (A-B) X Y d hd hx hy hXY (show T.rank ≤ 2 by omega)
    let := diagonal_normal b
    have hB : IsStarNormal B := IsStarNormal.map (Unitary.conjStarAlgAut ℂ _ U) (diagonal b)
    obtain ⟨σ,hσ⟩ := normal_segment_spectral_matching A B a b 1 U (by simp [A]) rfl
      (fun x _ ↦ by
        have hline := normal_segment_of_normal_sub A B (diagonal_normal a) hB hD x
        rwa [show A+x • (B-A) = (1-x) • A + x • B by rw [sub_smul, one_smul, smul_sub]; abel])
    exact (hn ⟨σ, fun i ↦ (hσ i).trans_eq hnorm⟩).elim


/-- The order-three problem reduces to Gaussian triples with all nine cross
distances distinct. A single matched edge realizes the one-copy orbit distance
and each of the other two matched edges is strictly shorter. -/
theorem order_three_amplification_iff_generic_matching (k : ℕ) [NeZero k] :
    (∀ A B : Mat (Fin 3), IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B) = orbitDist A B) ↔
    ∀ (p q : Fin 3 → ℤ × ℤ), Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let a := gaussianSite ∘ p
      let b := gaussianSite ∘ q
      let d := orbitDist (diagonal a) (diagonal b)
      Function.Injective (fun e : Fin 3 × Fin 3 ↦ ‖a e.1-b e.2‖) →
      ∀ (σ : Equiv.Perm (Fin 3)) (i : Fin 3), ‖a i-b (σ i)‖ = d →
        (∀ j ≠ i, ‖a j-b (σ j)‖ < d) →
        orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = d := by
  classical
  constructor
  · intro H p q _ a b d _ σ i _ _
    exact H _ _ (diagonal_normal a) (diagonal_normal b)
  · intro H
    apply normal_amplification_iff_generic_integer_gram.mpr
    intro p q r hcoord a b hdist _ hW
    let d := orbitDist (diagonal a) (diagonal b)
    have heq : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = d := by
      by_cases hm : ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i-b (σ i)‖ ≤ d
      swap
      · exact orbitDist_amplify_order_three_of_no_matching k a b hm
      obtain ⟨σ,hσ⟩ := hm
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
        (fun j ↦ ‖a j-b (σ j)‖) Finset.univ_nonempty
      have he : ‖a i-b (σ i)‖ = d := le_antisymm (hσ i) ((orbitDist_diagonal_match a b σ).trans
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ hi j (Finset.mem_univ j)))
      apply H p q hcoord hdist σ i he
      intro j hj
      apply (hσ j).lt_of_ne
      intro hh
      have hji : (j,σ j) = (i,σ i) := hdist (hh.trans he.symm)
      exact hj (congrArg Prod.fst hji)
    apply (diagonal_fit_iff ..).mp
    change d ≤ (r : ℝ)
    rw [← heq, amplify_diagonal, amplify_diagonal]
    exact (diagonal_fit_iff ..).mpr hW

end UnitaryOrbitAmplification
