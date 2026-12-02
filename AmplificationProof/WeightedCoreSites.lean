/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedNonmatching

/-! # Geometry of a deficient weighted three-site square -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem deficient_left_sites_injective (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (u v : Fin 3) {r : ℝ}
    (hdef : Fintype.card {i // f i=u} + Fintype.card {i // g i=v} < Fintype.card I)
    (hfar : ∀ i, i≠u → ∀ j, j≠v → r≤‖a i-b j‖)
    (hnear : ∀ j, j≠v → ‖a u-b j‖<r)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r) :
    Function.Injective a := by
  classical
  have separated (x) (hx : x≠u) : a x≠a u := by
    obtain ⟨j,hj⟩ := exists_ne v
    intro he
    exact (hnear j hj).not_ge (he ▸ hfar x hx j hj)
  intro x y he
  by_contra hxy
  have hx : x≠u := by
    rintro rfl
    exact separated y (Ne.symm hxy) he.symm
  have hy : y≠u := by
    rintro rfl
    exact separated x hxy he
  have hs (z : Fin 3) (hz : z≠u) : a z=a x := by
    have cases₃ : ∀ u x y z : Fin 3, x≠y → x≠u → y≠u → z≠u → z=x ∨ z=y := by decide
    obtain rfl | rfl := cases₃ u x y z hxy hx hy hz
    · rfl
    · exact he.symm
  have hc := diagonal_disk_count k (a ∘ f) (b ∘ g) (Finset.univ.filter fun p ↦ f p≠u)
    (Finset.univ.filter fun p ↦ g p=v) (a x) (R := 0) le_rfl
    (fun p hp ↦ by simp [Function.comp_apply, hs (f p) (Finset.mem_filter.mp hp).2])
    (fun p hp ↦ by
      have hp' : g p≠v := by simpa using hp
      simpa only [zero_add, Function.comp_apply, norm_sub_rev] using hfar x hx (g p) hp') hfit
  simp only [← Fintype.card_subtype] at hc
  rw [Fintype.card_subtype_compl] at hc
  omega

/-- A strict fit, four short arms and a deficient far square force the three
spectral sites on each side to be distinct. -/
theorem weighted_far_core_injective (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3) {r : ℝ}
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hfar : ∀ i : Fin 3, i≠2 → ∀ j : Fin 3, j≠0 → r≤‖a i-b j‖)
    (hl : ∀ i : Fin 3, i≠2 → ‖a i-b 0‖<r) (hr : ∀ j : Fin 3, j≠0 → ‖a 2-b j‖<r)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r) :
    Function.Injective a ∧ Function.Injective b := by
  refine ⟨deficient_left_sites_injective k a b f g 2 0 hdef hfar hr hfit, ?_⟩
  apply deficient_left_sites_injective k b a g f 0 2 (by simpa only [Nat.add_comm] using hdef)
  · intro j hj i hi
    simpa only [norm_sub_rev] using hfar i hi j hj
  · intro i hi
    simpa only [norm_sub_rev] using hl i hi
  · rwa [orbitDist_comm]

/-- For real sites, every strict amplified fit contains a strict scalar edge
in every deficient two-by-two square. -/
theorem weighted_real_core_edge (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (ha : ∀ i, (a i).im=0) (hb : ∀ j, (b j).im=0) {r : ℝ}
    (hdef : Fintype.card {i // f i=2} + Fintype.card {i // g i=0} < Fintype.card I)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r) :
    ∃ i : Fin 3, i ≠ 2 ∧ ∃ j : Fin 3, j ≠ 0 ∧ ‖a i-b j‖ < r := by
  classical
  let A := diagonal ((a ∘ f) ∘ (Prod.fst : I × Fin k → I))
  let D := diagonal ((b ∘ g) ∘ (Prod.fst : I × Fin k → I))
  obtain ⟨U,hU⟩ := exists_orbitDist_eq (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g)))
  let V := star U
  let B := Unitary.conjStarAlgAut ℂ _ V D
  have hnorm : ‖A-B‖<r := by
    rw [hU,amplify_diagonal,amplify_diagonal] at hfit
    simpa [A,B,D,V,Unitary.conjStarAlgAut_apply,Function.comp_def] using hfit
  have hA : A.IsHermitian := isHermitian_diagonal_iff.mpr fun p ↦ Complex.conj_eq_iff_im.mpr (ha (f p.1))
  have hD : D.IsHermitian := isHermitian_diagonal_iff.mpr fun p ↦ Complex.conj_eq_iff_im.mpr (hb (g p.1))
  have hB : B.IsHermitian := isHermitian_mul_mul_conjTranspose V.val hD
  obtain ⟨σ,hσ⟩ := amplified_normal_residual_spectral_matching (a ∘ f) (b ∘ g) A B 1 V (by simp [A]) rfl
    (hA.sub hB).isSelfAdjoint.isStarNormal
  by_contra! hfar
  have hoff (p : {i // f i≠2}) : g (σ p.val)=0 := by
    by_contra h
    exact ((hσ p.val).trans_lt hnorm).not_ge (hfar _ p.property _ h)
  let e (p : {i // f i≠2}) : {i // g i=0} := ⟨σ p.val, hoff p⟩
  have hc := Fintype.card_le_of_injective e fun p q h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h))
  rw [Fintype.card_subtype_compl] at hc
  omega

end UnitaryOrbitAmplification
