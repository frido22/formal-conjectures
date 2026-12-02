/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PartialSupport

/-! # The single-pair branch for a forbidden square with short arms -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- At the scalar norm, a triple with four strictly far retained pairs and four
strictly near arms admits no stationary single pair. Its conclusion is independent
of the multiplicities subsequently assigned to the three spectral types. -/
theorem no_stationary_pair_of_strict_square (a b : Fin 3 → ℂ) (U : unitaryGroup (Fin 3) ℂ)
    (X Y : Matrix (Fin 3) (Fin 1) ℂ) (d : ℝ) (hd : 0 < d) (q : Fin 3) (hq : Y q 0 ≠ 0)
    (i₀ j₀ : Fin 3) (far : ∀ i ≠ i₀, ∀ j ≠ j₀, d < ‖a i-b j‖)
    (ha : ∀ i ≠ i₀, ‖a i-b j₀‖ < d) (hb : ∀ j ≠ j₀, ‖a i₀-b j‖ < d) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    ‖A-B‖ = d → (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y →
      ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian → False := by
  classical
  intro A B hn h₁ h₂ hc
  rcases right_inverse_or_proportional X Y q hq with ⟨R,hR⟩ | ⟨c,rfl⟩
  swap
  · exact proportional_order_three_no_corner a b U Y c d hd q hq i₀ j₀ far ha hb hn h₁ h₂ hc
  let T := fromRows Yᴴ Xᴴ
  change T*R = 1 at hR
  let s := Finset.univ.filter fun i ↦ T.col i ≠ 0
  let t := Finset.univ.filter fun j ↦ (T*U.val).col j ≠ 0
  have hs : 2 ≤ s.card := frame_support_card T R hR
  have hU : U.val*U.valᴴ = 1 := U.property.2
  have ht : 2 ≤ t.card := frame_support_card (T*U.val) (U.valᴴ*R) (by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.val, hU, Matrix.one_mul, hR])
  have other : ∀ (u : Finset (Fin 3)) (v : Fin 3), 2 ≤ u.card → ∃ p ∈ u, p ≠ v := by decide
  obtain ⟨i,hi,hi₀⟩ := other s i₀ hs
  obtain ⟨j,hj,hj₀⟩ := other t j₀ ht
  obtain ⟨S,hS,hl,hr⟩ := stationary_active_contacts a b U X Y R d h₁ h₂ hc hR
  have width : ∀ p ∈ s, ∀ m ∈ t, d ≤ ‖a p-b m‖ := by
    simpa only [zero_sub, neg_neg] using two_dimensional_contact_distances_of_one_far a b s t S hS (-d) 0
      (fun p hp ↦ hl p (Finset.mem_filter.mp hp).2) (fun m hm ↦ hr m (Finset.mem_filter.mp hm).2)
      ⟨i,hi,j,hj,by simpa only [zero_sub, neg_neg] using far i hi₀ j hj₀⟩
  have hleft : T.col i₀ = 0 := by
    by_contra h
    exact (hb j hj₀).not_ge (width i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) j hj)
  have hright : (T*U.val).col j₀ = 0 := by
    by_contra h
    exact (ha i hi₀).not_ge (width i hi j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  obtain ⟨z,hz⟩ := column_proportional_of_inactive_lines U T R hR i₀ j₀ hleft hright
  have hzero : U.val i j₀ = 0 := by
    simpa [hi₀, Pi.single_apply, Matrix.col] using (congrFun hz i).symm
  obtain ⟨m,hm,hclose⟩ := near_pair_in_unitary_row a b U i
  change ‖a i-b m‖ ≤ ‖A-B‖ at hclose
  rw [hn] at hclose
  by_cases he : m = j₀
  · exact hm (he ▸ hzero)
  · exact (far i hi₀ m he).not_ge hclose

end UnitaryOrbitAmplification
