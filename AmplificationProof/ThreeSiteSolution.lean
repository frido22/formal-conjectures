/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LPrimal
public import AmplificationProof.LWeightedPencil
public import AmplificationProof.WeightedThreeTies
public import AmplificationProof.OrderThreeSolution
public import AmplificationProof.SpectrumCard

/-! # Amplification for normal matrices with at most three spectral values on each side -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- No normalized L configuration has both a strict amplified fit and uniform scalar distance one. -/
theorem normalizedLChain_excludes_weighted_gap (k : ℕ) [NeZero k] {s e t b : ℂ}
    (H : NormalizedLChain s e t b) (f g : I → Fin 3)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (gap : WeightedScalarHallGap k ![0,s,t] ![b,1,e] f g 1) : False := by
  obtain ⟨hP,hQ,hS,hT,hwA,hwB⟩ := H.coefficients
  rcases l_threshold_numeric_alternative hP hQ hS hT hwA hwB with dual | arm | arm
  · obtain ⟨ρ,hρ,h₁,h₂,h₃⟩ := dual
    exact gap.weighted.not_ge (lChain_dual_weighted_lower_bound k H f g hdef ρ hρ h₁ h₂ h₃)
  · exact gap.scalar.ge.not_gt (l_primal_first H arm)
  · exact gap.scalar.ge.not_gt (l_primal_second H arm)

/-- Repeating two three-site spectral lists preserves the orbit distance for every choice
of multiplicities on either side. The two lists have the same total length. -/
theorem orbitDist_amplify_weighted_three (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) =
      orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! hgain
  obtain ⟨P,Q,x,y,d,hdef,gap,ties,homit⟩ :=
    weighted_three_gain_yields_three_scalar_ties k a b f g hf hg hgain
  obtain ⟨p,q,s,e,t,v,hp,hq,H,G⟩ :=
    weighted_lchain_normalize_ties k x y _ _ hdef gap (homit.trans_lt gap.weighted) ties
  refine normalizedLChain_excludes_weighted_gap k H _ _ ?_ G
  simpa only [relabeled_fiber_card,hp,hq] using hdef

/-- A diagonal version allowing fewer than three distinct values in either list. -/
theorem orbitDist_amplify_diagonal_three_values (k : ℕ) [NeZero k] (x y : I → ℂ)
    (hx : (Finset.univ.image x).card≤3) (hy : (Finset.univ.image y).card≤3) :
    orbitDist (amplify k (diagonal x)) (amplify k (diagonal y)) =
      orbitDist (diagonal x) (diagonal y) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! hgap
  have he := three_values_needed_for_gap k x y hgap
  have he' := three_values_needed_for_gap k y x
    (((orbitDist_comm _ _).trans_lt hgap).trans_eq (orbitDist_comm _ _))
  obtain ⟨a,f,haf,hf,_⟩ := three_labeling x (le_antisymm hx he)
  obtain ⟨b,g,hbg,hg,_⟩ := three_labeling y (le_antisymm hy he')
  have h := orbitDist_amplify_weighted_three k a b f g hf hg
  rw [haf,hbg] at h
  exact hgap.ne h

/-- Finite amplification preserves the unitary-orbit distance of two normal complex
matrices whenever each has at most three distinct eigenvalues, with arbitrary multiplicities. -/
theorem orbitDist_amplify_normal_three_values (k : ℕ) [NeZero k] (A B : Matrix I I ℂ)
    (hA : IsStarNormal A) (hB : IsStarNormal B)
    (ha : (spectrum ℂ A).ncard≤3) (hb : (spectrum ℂ B).ncard≤3) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  classical
  obtain ⟨x,P,hP⟩ := finite_normal_diagonalization A hA
  obtain ⟨y,Q,hQ⟩ := finite_normal_diagonalization B hB
  have hc (z : I → ℂ) : ((Finset.univ.image z : Finset ℂ) : Set ℂ) = Set.range z := by simp
  rw [hP,AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P),spectrum_diagonal,← hc,Set.ncard_coe_finset] at ha
  rw [hQ,AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ Q),spectrum_diagonal,← hc,Set.ncard_coe_finset] at hb
  rw [hP,hQ,orbitDist_amplify_conj,orbitDist_conj]
  exact orbitDist_amplify_diagonal_three_values k x y ha hb

/-- For the full conjecture it suffices to consider prime copy counts, at least
three distinct eigenvalues on each side, and at least four distinct eigenvalues on one side. -/
theorem question_iff_one_spectrum_at_least_four : (type_of% unitary_orbit_amplification) ↔
    ∀ n ≥ 4, ∀ k, Nat.Prime k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      IsStarNormal A → IsStarNormal B →
      3 ≤ (spectrum ℂ A).ncard → 3 ≤ (spectrum ℂ B).ncard →
      (4 ≤ (spectrum ℂ A).ncard ∨ 4 ≤ (spectrum ℂ B).ncard) →
      orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  constructor
  · intro h n hn k hk A B hA hB _ _ _
    exact question_iff_order_four_and_above_prime.mp h n hn k hk A B hA hB
  · intro h
    apply question_iff_order_four_and_above_prime.mpr
    intro n hn k hk A B hA hB
    let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨hk.ne_zero⟩
    by_cases ha : 3 ≤ (spectrum ℂ A).ncard
    · by_cases hb : 3 ≤ (spectrum ℂ B).ncard
      · by_cases H : 4 ≤ (spectrum ℂ A).ncard ∨ 4 ≤ (spectrum ℂ B).ncard
        · exact h n hn k hk A B hA hB ha hb H
        push Not at H
        exact orbitDist_amplify_normal_three_values k A B hA hB (by omega) (by omega)
      have he := orbitDist_amplify_normal_of_spectrum_ncard_le_two k B A hB hA (by omega)
      rwa [orbitDist_comm (amplify k B), orbitDist_comm B] at he
    exact orbitDist_amplify_normal_of_spectrum_ncard_le_two k A B hA hB (by omega)

end UnitaryOrbitAmplification
