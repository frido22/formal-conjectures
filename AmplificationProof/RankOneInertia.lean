/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PencilUpdate
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Hermitian inertia at a cutoff and under a Schur complement -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- Strict negative eigenvalue count, including multiplicities. -/
noncomputable def negativeCount (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ z.re < 0)

/-- Nonpositive eigenvalue count, including multiplicities at zero. -/
noncomputable def nonpositiveCount (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ z.re ≤ 0)

private noncomputable def cutoffCount (closed : Bool) (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ if closed then z.re ≤ 0 else z.re < 0)

private theorem cutoffCount_eq (closed : Bool) {A : Mat J} (hA : A.IsHermitian) :
    cutoffCount closed A =
      (Finset.univ.filter fun i ↦ if closed then hA.eigenvalues i ≤ 0 else hA.eigenvalues i < 0).card := by
  rw [cutoffCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
  cases closed <;> rfl

private theorem cutoffCount_constant_of_rank [Nonempty J] (closed : Bool) (F : ℝ → Mat J)
    (hF : ∀ t, (F t).IsHermitian) (hc : Continuous F) (hr : ∀ t, (F t).rank = (F 0).rank)
    (s t : ℝ) : cutoffCount closed (F s) = cutoffCount closed (F t) := by
  classical
  let f t i := (hF t).eigenvalues i
  let support t := Finset.univ.filter fun i ↦ f t i ≠ 0
  have hcard t : (support t).card = (F t).rank := by
    rw [(hF t).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hl : IsLocallyConstant (fun w ↦ cutoffCount closed (F w)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    have hs : ∀ᶠ v in nhds w, ∀ i, (f w i < 0 → f v i < 0) ∧ (0 < f w i → 0 < f v i) := by
      apply Filter.eventually_all.mpr
      intro i
      have hci : Continuous (fun v ↦ f v i) := continuous_ordered_eigenvalue F hF hc _
      rcases lt_trichotomy (f w i) 0 with h | h | h
      · filter_upwards [hci.continuousAt.eventually_lt continuousAt_const h] with v hv
        exact ⟨fun _ ↦ hv, fun hp ↦ (h.asymm hp).elim⟩
      · simp [h]
      · filter_upwards [continuousAt_const.eventually_lt hci.continuousAt h] with v hv
        exact ⟨fun hn ↦ (h.asymm hn).elim, fun _ ↦ hv⟩
    filter_upwards [hs] with v hv
    have hsub : support w ⊆ support v := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.lt_or_gt.elim
        (fun hn ↦ ((hv i).1 hn).ne) (fun hp ↦ ((hv i).2 hp).ne'))⟩
    have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard, hr w, hr v])
    rw [cutoffCount_eq closed (hF v), cutoffCount_eq closed (hF w)]
    congr 1
    apply Finset.filter_congr
    intro i _
    change (if closed then f v i ≤ 0 else f v i < 0) ↔ (if closed then f w i ≤ 0 else f w i < 0)
    rcases lt_trichotomy (f w i) 0 with hn | hz | hp
    · cases closed <;> simp [hn, hn.le, (hv i).1 hn, ((hv i).1 hn).le]
    · have hi : i ∉ support w := by simp [support, hz]
      rw [he] at hi
      have hvz : f v i = 0 := by simpa [support] using hi
      simp [hvz, hz]
    · cases closed <;> simp [hp.not_ge, hp.not_gt, ((hv i).2 hp).not_ge, ((hv i).2 hp).not_gt]
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ s) (Set.mem_univ t)

private theorem cutoffCount_square [Nonempty K] (closed : Bool) (A : Mat J) (L : Matrix J K ℂ) (E : Mat K)
    (hA : A.IsHermitian) (hE : E.IsHermitian) :
    cutoffCount closed (fromBlocks A (A*L) (Lᴴ*A) (E + Lᴴ*A*L)) = cutoffCount closed A + cutoffCount closed E := by
  classical
  let V (t : ℝ) := t • L
  let F (t : ℝ) := fromBlocks A (A*V t) ((V t)ᴴ*A) (E + (V t)ᴴ*A*V t)
  have hv (t) : (F t).IsHermitian := hA.fromBlocks (by rw [conjTranspose_mul, hA.eq])
    (hE.add (isHermitian_conjTranspose_mul_mul (V t) hA))
  have hc : Continuous F := by
    apply continuous_matrix
    rintro (i | i) (j | j) <;> simp only [F, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, V] <;> fun_prop
  have h₀ : F 0 = fromBlocks A 0 0 E := by simp [F, V]
  have hr (t : ℝ) : (F t).rank = (F 0).rank := by
    have he : F t = fromBlocks (1 : Mat J) 0 (V t)ᴴ (1 : Mat K) * fromBlocks A 0 0 E *
        fromBlocks (1 : Mat J) (V t) 0 (1 : Mat K) := by
      simp [F, fromBlocks_multiply, add_comm]
    rw [he, h₀, rank_mul_eq_left_of_det_ne_zero _ _ (by simp),
      rank_mul_eq_right_of_det_ne_zero _ _ (by simp)]
  have h₁ : F 1 = fromBlocks A (A*L) (Lᴴ*A) (E+Lᴴ*A*L) := by simp [F, V]
  rw [← h₁, cutoffCount_constant_of_rank closed F hv hc hr 1 0, h₀, cutoffCount,
    charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero E.charpoly_monic.ne_zero),
    Multiset.countP_add]
  rfl

private theorem cutoffCount_schur [Nonempty K] (closed : Bool) (A : Mat J) (B : Matrix J K ℂ) (D : Mat K)
    (hA : A.IsHermitian) (hD : D.IsHermitian) (ha : A.det ≠ 0) :
    cutoffCount closed (fromBlocks A B Bᴴ D) =
      cutoffCount closed A + cutoffCount closed (D - Bᴴ * A⁻¹ * B) := by
  let L := A⁻¹*B
  have hL : A*L = B := by rw [show A*L = (A*A⁻¹)*B from (Matrix.mul_assoc ..).symm,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), Matrix.one_mul]
  have hstar : Lᴴ*A = Bᴴ := by simpa only [conjTranspose_mul, hA.eq] using congrArg conjTranspose hL
  have h := cutoffCount_square closed A L (D - Bᴴ*A⁻¹*B) hA
    (hD.sub (isHermitian_conjTranspose_mul_mul B hA.inv))
  simpa only [hL, hstar, L, ← Matrix.mul_assoc, sub_add_cancel] using h

/-- Negative inertia adds under Schur complementation at an invertible Hermitian
pivot, including when the Schur complement is singular. -/
theorem negativeCount_schur [Nonempty K] (A : Mat J) (B : Matrix J K ℂ) (D : Mat K)
    (hA : A.IsHermitian) (hD : D.IsHermitian) (ha : A.det ≠ 0) :
    negativeCount (fromBlocks A B Bᴴ D) = negativeCount A + negativeCount (D - Bᴴ * A⁻¹ * B) :=
  cutoffCount_schur false A B D hA hD ha

end UnitaryOrbitAmplification
