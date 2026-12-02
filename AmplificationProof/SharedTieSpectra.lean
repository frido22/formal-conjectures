/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Multiplicity

/-! # Block coordinates for a shared bottleneck input in order three -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- Relabel a unitary's output and input coordinates independently. -/
def reindexUnitaryTrial (r c : J ≃ I) (U : unitaryGroup I ℂ) : unitaryGroup J ℂ :=
  ⟨U.val.submatrix r c, by
    apply mem_unitaryGroup_iff'.mpr
    change (U.val.submatrix r c)ᴴ * U.val.submatrix r c = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, show U.valᴴ*U.val = 1 from U.property.1,
      submatrix_one_equiv]⟩

/-- Independent row and column relabelings are reversible on unitaries. -/
def reindexUnitaryTrialEquiv (r c : J ≃ I) : unitaryGroup I ℂ ≃ unitaryGroup J ℂ where
  toFun := reindexUnitaryTrial r c
  invFun := reindexUnitaryTrial r.symm c.symm
  left_inv U := by ext i j; simp [reindexUnitaryTrial]
  right_inv U := by ext i j; simp [reindexUnitaryTrial]

private theorem norm_independent_relabel (r c : J ≃ I) (M : Mat I) : ‖M.submatrix r c‖ = ‖M‖ := by
  have h := l2_opNorm_conjTranspose_mul_self (M.submatrix r c)
  rw [conjTranspose_submatrix, submatrix_mul_equiv] at h
  have hn : ‖(Mᴴ*M).submatrix c c‖ = ‖Mᴴ*M‖ := StarAlgEquiv.norm_map (reindexStarAlgEquiv c.symm) _
  rw [hn, l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg M, norm_nonneg (M.submatrix r c)]

/-- The two remaining fibers carry scalar operators on their own copy spaces. -/
def sharedTieDiagonal (s t : ℂ) : Mat (K ⊕ K) := fromBlocks (s • (1 : Mat K)) 0 0 (t • 1)

/-- The first input is zero, the first output is the short arm, and the final
two outputs are the scaled circle points. -/
def sharedTieResidual (d : ℝ) (b e₀ e₁ s t : ℂ) (W : Mat (K ⊕ (K ⊕ K))) : Mat (K ⊕ (K ⊕ K)) :=
  fromBlocks (b • (1 : Mat K)) 0 0 ((d : ℂ) • sharedTieDiagonal e₀ e₁) * W -
    W * fromBlocks (0 : Mat K) 0 0 (sharedTieDiagonal s t)

omit [Fintype K] [DecidableEq K] in
/-- The ordered three block fibers in the original spectral coordinates. -/
def sharedTieIndex (p : Equiv.Perm (Fin 3)) : K ⊕ (K ⊕ K) ≃ Fin 3 × K where
  toFun := Sum.elim (fun x ↦ (p 0,x)) (Sum.elim (fun x ↦ (p 1,x)) (fun x ↦ (p 2,x)))
  invFun := fun ⟨i,x⟩ ↦ ![Sum.inl x, Sum.inr (.inl x), Sum.inr (.inr x)] (p.symm i)
  left_inv := by rintro (x | (x | x)) <;> simp
  right_inv := by
    rintro ⟨i,x⟩
    obtain ⟨j,rfl⟩ := p.surjective i
    fin_cases j <;> simp

omit [Fintype K] in
private theorem triple_diagonal (v s t : ℂ) :
    diagonal (Sum.elim (fun _ : K ↦ v) (Sum.elim (fun _ : K ↦ s) (fun _ : K ↦ t))) =
      fromBlocks (v • (1 : Mat K)) 0 0 (sharedTieDiagonal s t) := by
  ext (i | (i | i)) (j | (j | j)) <;> by_cases h : i=j <;> simp [sharedTieDiagonal, one_apply, h]

omit [Fintype K] in
private theorem two_diagonal_scale (d x y : ℂ) :
    sharedTieDiagonal (K := K) (d*x) (d*y) = d • sharedTieDiagonal x y := by
  simp [sharedTieDiagonal, fromBlocks_smul, smul_smul]

/-- Change row and column coordinates independently on a trial, with the shared
input first and the two tied outputs last. This is reversible for every trial. -/
def sharedTieTrialEquiv (p q : Equiv.Perm (Fin 3)) :
    unitaryGroup (Fin 3 × K) ℂ ≃ unitaryGroup (K ⊕ (K ⊕ K)) ℂ :=
  reindexUnitaryTrialEquiv (sharedTieIndex q) (sharedTieIndex p)

/-- The block residual is the original Sylvester residual in the new coordinates.
Translating both spectra by the shared input leaves its entries unchanged. -/
theorem sharedTie_residual_norm (a b : Fin 3 → ℂ) (p q : Equiv.Perm (Fin 3))
    (d : ℝ) (e₀ e₁ : ℂ) (h₀ : b (q 1)-a (p 0) = (d : ℂ)*e₀)
    (h₁ : b (q 2)-a (p 0) = (d : ℂ)*e₁) (U : unitaryGroup (Fin 3 × K) ℂ) :
    ‖sharedTieResidual d (b (q 0)-a (p 0)) e₀ e₁ (a (p 1)-a (p 0)) (a (p 2)-a (p 0))
      (sharedTieTrialEquiv p q U).val‖ = ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ := by
  let W := (sharedTieTrialEquiv p q U).val
  let c := a (p 0)
  let A : K ⊕ (K ⊕ K) → ℂ := fun x ↦ a (sharedTieIndex p x).1-c
  let B : K ⊕ (K ⊕ K) → ℂ := fun x ↦ b (sharedTieIndex q x).1-c
  have ha : diagonal A = fromBlocks (0 : Mat K) 0 0 (sharedTieDiagonal (a (p 1)-c) (a (p 2)-c)) := by
    have h : A = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ a (p 1)-c) (fun _ ↦ a (p 2)-c)) := by
      funext x
      rcases x with i | (i | i) <;> simp [A,c,sharedTieIndex]
    rw [h, triple_diagonal, zero_smul]
  have hb : diagonal B = fromBlocks ((b (q 0)-c) • (1 : Mat K)) 0 0
      ((d : ℂ) • sharedTieDiagonal e₀ e₁) := by
    have h : B = Sum.elim (fun _ ↦ b (q 0)-c) (Sum.elim (fun _ ↦ (d : ℂ)*e₀) (fun _ ↦ (d : ℂ)*e₁)) := by
      funext x
      rcases x with i | (i | i) <;> simp [B,c,sharedTieIndex,h₀,h₁]
    rw [h, triple_diagonal, two_diagonal_scale]
  have hres : spectralResidual A B W =
      (spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val).submatrix (sharedTieIndex q) (sharedTieIndex p) := by
    ext i j
    simp only [spectralResidual, of_apply, A, B, sub_sub_sub_cancel_right, submatrix_apply, Function.comp_apply]
    rfl
  rw [spectralResidual_eq, ha, hb] at hres
  exact (congrArg norm hres).trans (norm_independent_relabel _ _ _)

/-- Feasibility at an arbitrary strict threshold is equivalent in the original
and block coordinates, with no assumptions on the positions of the five sites. -/
theorem sharedTie_strict_fit_iff (a b : Fin 3 → ℂ) (p q : Equiv.Perm (Fin 3))
    (d : ℝ) (e₀ e₁ : ℂ) (h₀ : b (q 1)-a (p 0) = (d : ℂ)*e₀)
    (h₁ : b (q 2)-a (p 0) = (d : ℂ)*e₁) (r : ℝ) :
    (∃ U : unitaryGroup (Fin 3 × K) ℂ, ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ < r) ↔
    ∃ W : unitaryGroup (K ⊕ (K ⊕ K)) ℂ,
      ‖sharedTieResidual d (b (q 0)-a (p 0)) e₀ e₁ (a (p 1)-a (p 0)) (a (p 2)-a (p 0)) W.val‖ < r := by
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨sharedTieTrialEquiv p q U, (sharedTie_residual_norm a b p q d e₀ e₁ h₀ h₁ U).trans_lt hU⟩
  · rintro ⟨W, hW⟩
    obtain ⟨U, rfl⟩ := (sharedTieTrialEquiv p q).surjective W
    exact ⟨U, (sharedTie_residual_norm a b p q d e₀ e₁ h₀ h₁ U).symm.trans_lt hW⟩

private theorem strict_trial_iff_orbitDist [Nonempty I] (a b : I → ℂ) (r : ℝ) :
    (∃ U : unitaryGroup I ℂ, ‖spectralResidual a b U.val‖ < r) ↔
      orbitDist (diagonal a) (diagonal b) < r := by
  constructor
  · rintro ⟨U,hU⟩
    rw [spectralResidual_eq, norm_intertwiner] at hU
    exact (orbitDist_le _ _ U).trans_lt hU
  · intro h
    obtain ⟨U, hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
    refine ⟨U, ?_⟩
    rwa [spectralResidual_eq, norm_intertwiner, ← hU]

/-- Strict amplified orbit distance is equivalent to a strict fit of the
normalized three-fiber block residual. -/
theorem sharedTie_amplified_lt_iff (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (p q : Equiv.Perm (Fin 3)) (d : ℝ) (e₀ e₁ : ℂ)
    (h₀ : b (q 1)-a (p 0) = (d : ℂ)*e₀) (h₁ : b (q 2)-a (p 0) = (d : ℂ)*e₁) (r : ℝ) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r ↔
      ∃ W : unitaryGroup (Fin k ⊕ (Fin k ⊕ Fin k)) ℂ,
        ‖sharedTieResidual d (b (q 0)-a (p 0)) e₀ e₁ (a (p 1)-a (p 0)) (a (p 2)-a (p 0)) W.val‖ < r := by
  rw [amplify_diagonal, amplify_diagonal]
  exact (strict_trial_iff_orbitDist (a ∘ Prod.fst) (b ∘ Prod.fst) r).symm.trans
    (sharedTie_strict_fit_iff (K := Fin k) a b p q d e₀ e₁ h₀ h₁ r)

private def scalarSiteIndex (p : Equiv.Perm (Fin 3)) : Unit ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ ↦ p 0) (fun j ↦ p j.succ)
  invFun := fun i ↦ Fin.cases (Sum.inl ()) Sum.inr (p.symm i)
  left_inv := by rintro (⟨⟩ | j) <;> simp
  right_inv := by
    intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    simp only [p.symm_apply_apply]
    refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

private theorem scalar_site_diagonal (f : Fin 3 → ℂ) (p : Equiv.Perm (Fin 3)) (z : ℂ) :
    diagonal (fun x : Unit ⊕ Fin 2 ↦ f (scalarSiteIndex p x)-z) =
      fromBlocks ((f (p 0)-z) • (1 : Mat Unit)) 0 0 (diagonal ![f (p 1)-z, f (p 2)-z]) := by
  ext (i | i) (j | j)
  · cases i; cases j; simp [scalarSiteIndex]
  · simp
  · simp
  · fin_cases i <;> fin_cases j <;> simp [scalarSiteIndex]

/-- A strict scalar witness in the one-plus-two block convention gives a
strict one-copy orbit bound for the original, independently labeled spectra. -/
theorem strict_orbitDist_of_scalar_shared_block (a b : Fin 3 → ℂ) (p q : Equiv.Perm (Fin 3))
    (d : ℝ) (e₀ e₁ : ℂ) (h₀ : b (q 1)-a (p 0) = (d : ℂ)*e₀)
    (h₁ : b (q 2)-a (p 0) = (d : ℂ)*e₁) (r : ℝ) (W : unitaryGroup (Unit ⊕ Fin 2) ℂ)
    (hW : ‖fromBlocks ((b (q 0)-a (p 0)) • (1 : Mat Unit)) 0 0 ((d : ℂ) • diagonal ![e₀,e₁]) * W.val -
      W.val * fromBlocks (0 : Mat Unit) 0 0 (diagonal ![a (p 1)-a (p 0), a (p 2)-a (p 0)])‖ < r) :
    orbitDist (diagonal a) (diagonal b) < r := by
  obtain ⟨U,rfl⟩ := (reindexUnitaryTrialEquiv (scalarSiteIndex q) (scalarSiteIndex p)).surjective W
  let W := (reindexUnitaryTrialEquiv (scalarSiteIndex q) (scalarSiteIndex p) U).val
  let A := fun j ↦ a (scalarSiteIndex p j)-a (p 0)
  let B := fun i ↦ b (scalarSiteIndex q i)-a (p 0)
  have hres : spectralResidual A B W = (spectralResidual a b U.val).submatrix (scalarSiteIndex q) (scalarSiteIndex p) := by
    ext i j
    simp only [spectralResidual, of_apply, A, B, sub_sub_sub_cancel_right, submatrix_apply]
    rfl
  have scale : diagonal ![(d : ℂ)*e₀, (d : ℂ)*e₁] = (d : ℂ) • diagonal ![e₀,e₁] := by
    rw [← diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hn := (congrArg norm hres).trans (norm_independent_relabel _ _ _)
  rw [spectralResidual_eq, scalar_site_diagonal a p, scalar_site_diagonal b q, sub_self,
    zero_smul, h₀, h₁, scale] at hn
  exact (strict_trial_iff_orbitDist a b r).mp ⟨U, hn.symm.trans_lt hW⟩

/-- Put the shared input first and the two distinct tied outputs last. -/
theorem exists_sharedTie_orderings (i j₀ j₁ : Fin 3) (h : j₀ ≠ j₁) :
    ∃ p q : Equiv.Perm (Fin 3), p 0 = i ∧ q 1 = j₀ ∧ q 2 = j₁ := by
  let π := Equiv.swap 1 j₀
  have hπ : π 1 = j₀ := Equiv.swap_apply_left _ _
  refine ⟨Equiv.swap 0 i, π.trans (Equiv.swap (π 2) j₁), Equiv.swap_apply_left _ _, ?_, ?_⟩
  · change Equiv.swap (π 2) j₁ (π 1) = j₀
    rw [Equiv.swap_apply_of_ne_of_ne (π.injective.ne (by decide : (1 : Fin 3) ≠ 2)) (fun he ↦ h (hπ.symm.trans he)), hπ]
  · exact Equiv.swap_apply_left _ _

/-- Distinct tied outputs determine distinct unit phases about the shared input.
Their radius is positive by the distance equalities. -/
theorem exists_sharedTie_phases (a b₀ b₁ : ℂ) (d : ℝ) (h₀ : ‖a-b₀‖ = d)
    (h₁ : ‖a-b₁‖ = d) (hne : b₀ ≠ b₁) :
    0 < d ∧ ∃ e₀ e₁ : ℂ, ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ e₀ ≠ e₁ ∧
      b₀-a = (d : ℂ)*e₀ ∧ b₁-a = (d : ℂ)*e₁ := by
  have hd : 0 < d := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans_eq h₀)
    intro hz
    have hb₀ := sub_eq_zero.mp (norm_eq_zero.mp (h₀.trans hz.symm))
    have hb₁ := sub_eq_zero.mp (norm_eq_zero.mp (h₁.trans hz.symm))
    exact hne (hb₀.symm.trans hb₁)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hphase (b : ℂ) (hb : ‖a-b‖ = d) : ‖(b-a)/(d : ℂ)‖ = 1 := by
    rw [norm_div, norm_sub_rev b a, hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_self hd.ne']
  have recover (b : ℂ) : b-a = (d : ℂ)*((b-a)/(d : ℂ)) := by field_simp [hdc]
  refine ⟨hd, (b₀-a)/d, (b₁-a)/d, hphase _ h₀, hphase _ h₁, ?_, recover _, recover _⟩
  intro he
  apply hne
  exact sub_left_inj.mp ((recover b₀).trans ((congrArg ((d : ℂ) * ·) he).trans (recover b₁).symm))

end UnitaryOrbitAmplification
