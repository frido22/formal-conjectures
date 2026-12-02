/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.KrauseOutputZone
public import AmplificationProof.KrauseExtensionGeometry
public import AmplificationProof.PencilExtension

/-! # An exact nonmatching family with arbitrarily many right spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification.Krause

open Matrix Filter
open scoped Matrix.Norms.L2Operator

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The sharp Krause lower bound survives arbitrary added outputs if every added
input repeats either of the first two left eigenvalues. -/
theorem extended_lower_bound (k : ℕ) [NeZero k] (x y : J → ℂ)
    (hx : ∀ i, x i=sites 0 ∨ x i=sites 1) :
    36 ≤ orbitDist (amplify k (diagonal (Sum.elim sites x)))
      (amplify k (diagonal (Sum.elim (-sites) y))) := by
  obtain ⟨hL,hR⟩ := base_site_counts
  have hbase : (∑ i, siteCount S (sites i) (· < (0:ℝ))) <
      ∑ j, siteCount S ((-sites) j) (· ≤ (-36:ℝ)) :=
    (hL.trans_lt (by decide : 4<5)).trans_le hR
  have hext : (∑ i, siteCount S (x i) (· < (0:ℝ))) ≤
      ∑ j, siteCount S (y j) (· ≤ (-36:ℝ)) := by
    apply Finset.sum_le_sum
    intro i _
    rcases hx i with h|h
    · exact h ▸ (input_site_count_le_one 0 (by decide)).trans (output_site_count_one_le (y i))
    · exact h ▸ (input_site_count_le_one 1 (by decide)).trans (output_site_count_one_le (y i))
  have hc := Nat.add_lt_add_of_lt_of_le hbase hext
  have lower := site_cutoff_gap_le_pencil_distance S hS (Sum.elim sites x) (Sum.elim (-sites) y)
    (-36) 0 (by simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Rat.cast_neg,
      Rat.cast_zero,Rat.cast_ofNat] using hc)
  simpa using lower.trans (hermitianPencil_lower_bound S hS k _ _)

/-- Adding scalar pairs at cost at most 36 produces normal matrices of the same
exact orbit distance at every amplification. Every spectral permutation still costs more. -/
theorem extended_distance_and_nonmatching (k : ℕ) [NeZero k] (x y : J → ℂ)
    (hx : ∀ i, x i=sites 0 ∨ x i=sites 1) (hxy : ∀ i, ‖x i-y i‖≤36) :
    orbitDist (amplify k (diagonal (Sum.elim sites x)))
      (amplify k (diagonal (Sum.elim (-sites) y))) = 36 ∧
    ∀ σ : Equiv.Perm (Fin 3 ⊕ J), ∃ i, 36 < ‖Sum.elim sites x i-Sum.elim (-sites) y (σ i)‖ :=
  ⟨le_antisymm ((orbitDist_amplify_le ..).trans (extended_one_copy_le x y hxy))
    (extended_lower_bound k x y hx), extended_nonmatching x y hx⟩

/-- The smallest member outside the three-site theorem has exactly three distinct
input and four distinct output eigenvalues, and a strict gap to every permutation. -/
theorem four_three_vs_four (k : ℕ) [NeZero k] :
    let a := Sum.elim sites (fun _ : Unit ↦ sites 0)
    let b := Sum.elim (-sites) (fun _ : Unit ↦ (0:ℂ))
    (Finset.univ.image a).card=3 ∧ (Finset.univ.image b).card=4 ∧
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))=36 ∧
      ∀ σ : Equiv.Perm (Fin 3 ⊕ Unit), ∃ i, 36<‖a i-b (σ i)‖ := by
  obtain ⟨ha,hb⟩ := extended_zero_site_counts
  exact ⟨ha,hb,extended_distance_and_nonmatching k _ _ (fun _ ↦ Or.inl rfl) (fun _ ↦ site_zero_cost_le)⟩

private theorem distance_of_far_sites (k : ℕ) [NeZero k] (x y : J → ℂ)
    (hfit : orbitDist (diagonal x) (diagonal y) ≤ 36)
    (hx : ∀ j, ‖S‖ < ‖x j‖) (hy : ∀ j, ‖S‖ + 36 < ‖y j‖) :
    orbitDist (amplify k (diagonal (Sum.elim sites x)))
      (amplify k (diagonal (Sum.elim (-sites) y))) = 36 := by
  have hseed := (base_site_counts.1.trans_lt (by decide : 4 < 5)).trans_le base_site_counts.2
  simpa using pencil_extension_distance_far k S hS sites (-sites) x y (-36) 0
    (by simpa using hseed) (by simpa using upper_bound) (by simpa using hfit)
    (by simpa using hx) (by simpa using hy)

/-- For every sufficiently large real parameter the two four-point spectra below
are simple and disjoint. Their distance is 36 at every copy count, strictly
below every permutation cost. The appended scalar pair is at distance one. -/
theorem eventually_four_simple_exact :
    ∀ᶠ s : ℝ in atTop,
      let a := Sum.elim sites (fun _ : Unit ↦ (s:ℂ))
      let b := Sum.elim (-sites) (fun _ : Unit ↦ (s:ℂ)+1)
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i≠b j) ∧
        (∀ k : ℕ, 0<k → orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))=36) ∧
        ∀ σ : Equiv.Perm (Fin 3 ⊕ Unit), ∃ i, 36<‖a i-b (σ i)‖ := by
  filter_upwards [singleton_far_geometry,eventually_gt_atTop (‖S‖+37)] with s geo hs
  obtain ⟨ha,hb,hab,hm⟩ := geo
  refine ⟨ha,hb,hab,fun k hk ↦ ?_,hm⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  let x (_ : Unit) := (s:ℂ)
  let y (_ : Unit) := (s:ℂ)+1
  have hpos : 0<s := by linarith [norm_nonneg S]
  have hsmall : orbitDist (diagonal x) (diagonal y) ≤ (36:ℝ) := by
    apply (orbitDist_diagonal_match x y (Equiv.refl _)).trans
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤36)).mpr
    intro j
    change ‖(s:ℂ)-((s:ℂ)+1)‖≤36
    norm_num
  have hx : ∀ j, ‖S‖+|(0:ℝ)|<‖x j‖ := by
    intro j
    simp only [x,abs_zero,add_zero,Complex.norm_real,Real.norm_of_nonneg hpos.le]
    linarith
  have hy : ∀ j, ‖S‖+|(-36:ℝ)|<‖y j‖ := by
    intro j
    change ‖S‖+|(-36:ℝ)|<‖(s:ℂ)+1‖
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    norm_num
    linarith
  exact distance_of_far_sites k x y hsmall (by simpa using hx) (by simpa using hy)

/-- In every order at least three there are simple disjoint spectra for which
all positive amplifications have distance 36 and every permutation costs more. -/
theorem exists_simple_nonmatching_all_orders (n : ℕ) :
    ∃ a b : Fin (3 + n) → ℂ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j, a i ≠ b j) ∧
      (∀ k : ℕ, 0 < k → orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = 36) ∧
      ∀ σ : Equiv.Perm (Fin (3 + n)), ∃ i, 36 < ‖a i - b (σ i)‖ := by
  let s := ‖S‖ + ‖sites‖ + 37
  let x (j : Fin n) : ℂ := ⟨s, j.val⟩
  let y (j : Fin n) := x j + 1
  have hx (j : Fin n) : s ≤ ‖x j‖ := Complex.re_le_norm (x j)
  have hy (j : Fin n) : s ≤ ‖y j‖ :=
    (show s ≤ s + 1 by linarith).trans (Complex.re_le_norm (y j))
  have old (i : Fin 3) : ‖sites i‖ ≤ ‖sites‖ := norm_le_pi_norm sites i
  have oldNeg (i : Fin 3) : ‖(-sites) i‖ ≤ ‖sites‖ := by simpa using old i
  have sep (z w : ℂ) (hz : ‖z‖ ≤ ‖sites‖) (hw : s ≤ ‖w‖) : 36 < ‖w - z‖ := by
    dsimp [s] at hw
    linarith [norm_sub_norm_le w z, norm_nonneg S]
  have apart {z w : ℂ} (hz : ‖z‖ ≤ ‖sites‖) (hw : s ≤ ‖w‖) : z ≠ w := by
    intro h
    have hsep := sep z w hz hw
    norm_num [h] at hsep
  have hinj : Function.Injective sites := by
    simpa [gadgetSites] using gadgetSites_injective (t := 1) (by norm_num)
  have hneg : Function.Injective (-sites) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have ix : Function.Injective x := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (congrArg Complex.im h))
  have iy : Function.Injective y := fun _ _ h ↦ ix (add_right_cancel h)
  let a := Sum.elim sites x
  let b := Sum.elim (-sites) y
  let e : Fin (3 + n) ≃ (Fin 3 ⊕ Fin n) := finSumFinEquiv.symm
  refine ⟨a ∘ e, b ∘ e, (hinj.sumElim ix fun i j ↦ apart (old i) (hx j)).comp e.injective,
    (hneg.sumElim iy fun i j ↦ apart (oldNeg i) (hy j)).comp e.injective, ?_, ?_, ?_⟩
  · intro i j
    change a (e i) ≠ b (e j)
    rcases e i with p | p <;> rcases e j with q | q
    · simpa [a, b, gadgetSites] using gadgetSites_ne_neg (t := 1) (by norm_num) p q
    · exact apart (old p) (hy q)
    · exact (apart (oldNeg q) (hx p)).symm
    · intro h
      have h' := congrArg Complex.re h
      change s = s + 1 at h'
      linarith
  · intro k hk
    let _ : NeZero k := ⟨hk.ne'⟩
    have hfit := (orbitDist_diagonal_match x y (Equiv.refl _)).trans
      ((pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 36)).mpr fun j ↦ by simp [y])
    have d := distance_of_far_sites k x y hfit
      (fun j ↦ by dsimp [s] at hx; linarith [hx j, norm_nonneg sites])
      (fun j ↦ by dsimp [s] at hy; linarith [hy j, norm_nonneg sites])
    simp only [amplify_diagonal] at d ⊢
    exact (diagonal_reindex (e.prodCongr (Equiv.refl (Fin k)))
      (fun p ↦ a p.1) (fun p ↦ b p.1)).trans d
  · intro σ
    obtain ⟨i, hi⟩ := extended_nonmatching_of_far x y
      (fun p j _ ↦ sep _ _ (oldNeg j) (hx p)) (e.symm.trans (σ.trans e))
    exact ⟨e.symm i, by simpa [Function.comp_apply, a, b] using hi⟩

end UnitaryOrbitAmplification.Krause
