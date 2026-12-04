/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.HallCore
public import AmplificationProof.SharedTieSpectra
public import Mathlib.Data.Fintype.Sort
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # Reducing blocks for four simple spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Four" => Fin 4
local notation "Pairs" => Fin 2 ⊕ Fin 2

/-- A four-site unitary maps a coordinate line to a coordinate line or a coordinate plane
to a coordinate plane. These are all possible nontrivial balanced splittings. -/
def HasProperSiteBlock (U : unitaryGroup Four ℂ) : Prop :=
  (∃ i j, ∀ s ≠ j, U.val s i = 0) ∨
    ∃ p q : Pairs ≃ Four, ∀ i j, U.val (q (.inl i)) (p (.inr j)) = 0

private theorem norm_relabel {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (M : Matrix I I ℂ) (p q : J ≃ I) : ‖M.submatrix p q‖ = ‖M‖ := by
  have h := l2_opNorm_conjTranspose_mul_self (M.submatrix p q)
  rw [conjTranspose_submatrix, submatrix_mul_equiv] at h
  have hn : ‖(Mᴴ*M).submatrix q q‖ = ‖Mᴴ*M‖ :=
    StarAlgEquiv.norm_map (reindexStarAlgEquiv q.symm) _
  rw [hn, l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg M, norm_nonneg (M.submatrix p q)]

/-- Independent spectral coordinates allow both restricted orbit distances to be read
directly from a balanced zero corner of a trial. -/
theorem spectral_block_lower {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [Nonempty I] [Nonempty J]
    (a b : K → ℂ) (U : unitaryGroup K ℂ) (p q : I ⊕ J ≃ K)
    (hz : ∀ i j, U.val (q (.inl i)) (p (.inr j)) = 0) :
    max (orbitDist (diagonal (a ∘ p ∘ Sum.inl)) (diagonal (b ∘ q ∘ Sum.inl)))
        (orbitDist (diagonal (a ∘ p ∘ Sum.inr)) (diagonal (b ∘ q ∘ Sum.inr)))
      ≤ ‖spectralResidual a b U.val‖ := by
  let V := reindexUnitaryTrial q p U
  have zero : V.val.toBlocks₁₂ = 0 := Matrix.ext hz
  have bound := orbitDist_blocks_le_of_zero_corner
    (diagonal (a ∘ p ∘ Sum.inl)) (diagonal (b ∘ q ∘ Sum.inl))
    (diagonal (a ∘ p ∘ Sum.inr)) (diagonal (b ∘ q ∘ Sum.inr)) V zero
  rw [fromBlocks_diagonal, fromBlocks_diagonal, ← spectralResidual_eq] at bound
  have he : spectralResidual (Sum.elim (a ∘ p ∘ Sum.inl) (a ∘ p ∘ Sum.inr))
      (Sum.elim (b ∘ q ∘ Sum.inl) (b ∘ q ∘ Sum.inr)) V.val =
      (spectralResidual a b U.val).submatrix q p := by
    ext (i|i) (j|j) <;> rfl
  rwa [he, norm_relabel] at bound

private theorem nonzero_permutation {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitaryGroup I ℂ) : ∃ σ : Equiv.Perm I, ∀ i, U.val (σ i) i ≠ 0 := by
  classical
  by_contra! h
  apply (Matrix.UnitaryGroup.det_isUnit U).ne_zero
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := h σ
  rw [Finset.prod_eq_zero (f := fun j ↦ U.val (σ j) j) (Finset.mem_univ i) hi, mul_zero]

private theorem supported_coloring {X : Type*} (U : unitaryGroup Four ℂ) (p q : Four → X)
    (edge : ∀ i j, U.val i j ≠ 0 → p j = q i) (hu : ¬ HasProperSiteBlock U) :
    ∀ i, p i = p 0 := by
  classical
  obtain ⟨σ,hσ⟩ := nonzero_permutation U
  let S := Finset.univ.filter fun i ↦ p i = p 0
  have same (i j : Four) (h : U.val (σ i) j ≠ 0) : i ∈ S ↔ j ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(edge _ _ (hσ i)).trans (edge _ _ h).symm]
  intro k
  by_contra hk
  apply hu
  have single (T : Finset Four) (size : T.card = 1)
      (hs : ∀ i j, U.val (σ i) j ≠ 0 → (i ∈ T ↔ j ∈ T)) : HasProperSiteBlock U := by
    obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp size
    left
    refine ⟨u, σ u, ?_⟩
    intro y hn
    obtain ⟨i,rfl⟩ := σ.surjective y
    by_contra h
    exact hn (congrArg σ (by simpa using (hs i u h).2 (by simp)))
  have h0 : 0 < S.card := Finset.card_pos.mpr ⟨0, by simp [S]⟩
  have hk' : k ∉ S := by simpa [S] using hk
  have h4 : S.card < 4 := Finset.card_lt_univ_of_notMem hk'
  have total : S.card + Sᶜ.card = 4 := S.card_add_card_compl
  by_cases h1 : S.card = 1
  · exact single S h1 same
  by_cases h3 : S.card = 3
  · exact single Sᶜ (by omega) (fun i j hn ↦ by
      simpa only [Finset.mem_compl] using not_congr (same i j hn))
  have hs : S.card = 2 := by omega
  have hc : Sᶜ.card = 2 := by omega
  let e := finSumEquivOfFinset hs hc
  right
  refine ⟨e, e.trans σ, ?_⟩
  intro i j
  by_contra h
  have hin : e (.inl i) ∈ S := S.orderEmbOfFin_mem hs i
  have hout : e (.inr j) ∈ Sᶜ := Sᶜ.orderEmbOfFin_mem hc j
  exact (Finset.mem_compl.mp hout) ((same _ _ h).mp hin)

/-- The commutant of a diagonal matrix with distinct entries is diagonal. -/
theorem diagonal_of_commute_simple {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℂ) (ha : Function.Injective a) (M : Matrix I I ℂ)
    (hm : Commute M (diagonal a)) : diagonal M.diag = M := by
  apply Matrix.IsDiag.diagonal_diag
  intro i j hij
  have he := congrFun (congrFun hm.eq i) j
  simp only [mul_diagonal, diagonal_mul] at he
  exact (mul_eq_zero.mp (show M i j * (a j-a i) = 0 by linear_combination he)).resolve_right
    (sub_ne_zero.mpr (ha.ne hij.symm))

/-- For simple input and output spectra, absence of a balanced coordinate splitting
forces the full simultaneous commutant to consist of scalars. -/
theorem four_site_scalar_commutant (a b : Four → ℂ) (ha : Function.Injective a)
    (hb : Function.Injective b) (U : unitaryGroup Four ℂ) (hu : ¬ HasProperSiteBlock U)
    (M : Matrix Four Four ℂ) (hA : Commute M (diagonal a))
    (hB : Commute M (U.valᴴ * diagonal b * U.val)) :
    ∃ c : ℂ, M = c • 1 := by
  let N := U.val * M * U.valᴴ
  have left : U.valᴴ * U.val = 1 := U.property.1
  have right : U.val * U.valᴴ = 1 := U.property.2
  have commute : Commute N (diagonal b) := by
    have hh := congrArg (fun T ↦ U.val * T * U.valᴴ) hB.eq
    change N * diagonal b = diagonal b * N
    simpa only [N, Matrix.mul_assoc, ← Matrix.mul_assoc U.val U.valᴴ, right, Matrix.one_mul,
      Matrix.mul_one] using hh
  have eM := diagonal_of_commute_simple a ha M hA
  have eN := diagonal_of_commute_simple b hb N commute
  have intertwine : U.val * diagonal M.diag = diagonal N.diag * U.val := by
    rw [eM, eN]
    simp only [N, Matrix.mul_assoc, left, Matrix.mul_one]
  have edge (i j : Four) (hn : U.val i j ≠ 0) : M.diag j = N.diag i := by
    have he := congrFun (congrFun intertwine i) j
    simp only [mul_diagonal, diagonal_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show U.val i j * (M.diag j-N.diag i) = 0 by linear_combination he)).resolve_left hn)
  have h := supported_coloring U M.diag N.diag edge hu
  refine ⟨M.diag 0, ?_⟩
  rw [← eM]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using h i
  · simp [hij]

end UnitaryOrbitAmplification
