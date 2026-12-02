/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Basic
public import AmplificationProof.NormalSpectral
public import AmplificationProof.SpectralSeparation
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Unitary conjugation, diagonal matrices, and two-point matching -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Sylvester and unitary-orbit residuals have the same operator norm. -/
theorem norm_intertwiner (A B : Mat ι) (U : unitaryGroup ι ℂ) :
    ‖B * (U : Mat ι) - U * A‖ = ‖A - star (U : Mat ι) * B * U‖ := by
  calc
    _ = ‖(U : Mat ι) * (star (U : Mat ι) * B * U - A)‖ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, U.property.2, one_mul]
    _ = _ := (CStarRing.norm_coe_unitary_mul _ _).trans (norm_sub_rev _ _)

/-- Each matrix can be conjugated by an independent unitary. -/
theorem orbitDist_conj (A B : Mat ι) (P Q : unitaryGroup ι ℂ) :
    orbitDist (Unitary.conjStarAlgAut ℂ _ P A) (Unitary.conjStarAlgAut ℂ _ Q B) = orbitDist A B := by
  let c := Unitary.conjStarAlgAut ℂ (Mat ι)
  have lower (X Y : Mat ι) (S T : unitaryGroup ι ℂ) : orbitDist X Y ≤ ‖c S X - c T Y‖ := by
    rw [orbitDist_eq_iInf_orbits]
    exact ciInf_le_of_le (f := fun p : unitaryGroup ι ℂ × unitaryGroup ι ℂ ↦
      ‖star (p.1 : Mat ι) * X * p.1 - star (p.2 : Mat ι) * Y * p.2‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (star S, star T)
      (by simp [c, Unitary.conjStarAlgAut_apply])
  have le (X Y : Mat ι) (S T : unitaryGroup ι ℂ) : orbitDist X Y ≤ orbitDist (c S X) (c T Y) := by
    apply le_ciInf
    intro U
    simpa only [c, Unitary.conjStarAlgAut_mul_apply, Unitary.conjStarAlgAut_star_apply]
      using lower X Y S (star U * T)
  apply le_antisymm _ (le A B P Q)
  simpa only [c, ← Unitary.conjStarAlgAut_mul_apply, Unitary.star_mul_self, map_one,
    StarAlgEquiv.one_apply] using le (c P A) (c Q B) (star P) (star Q)

/-- Independent unitary conjugations also preserve the amplified distance. -/
theorem orbitDist_amplify_conj (k : ℕ) (A B : Mat ι) (P Q : unitaryGroup ι ℂ) :
    orbitDist (amplify k (Unitary.conjStarAlgAut ℂ _ P A))
      (amplify k (Unitary.conjStarAlgAut ℂ _ Q B)) =
      orbitDist (amplify k A) (amplify k B) := by
  let lift (U : unitaryGroup ι ℂ) : unitaryGroup (ι × Fin k) ℂ :=
    ⟨amplify k U.val, Unitary.map_mem (amplify k) U.property⟩
  simpa only [Unitary.conjStarAlgAut_apply, map_mul, map_star, lift] using
    orbitDist_conj (amplify k A) (amplify k B) (lift P) (lift Q)

/-- Block repetition repeats each entry of a diagonal matrix. -/
theorem amplify_diagonal (k : ℕ) (a : ι → ℂ) :
    amplify k (diagonal a) = diagonal (fun i : ι × Fin k ↦ a i.1) :=
  Matrix.blockDiagonal_diagonal (fun _ : Fin k ↦ a)

/-- An amplified fit bounds the number of spectral sites inside a separated disk. -/
theorem diagonal_disk_count [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ)
    (s t : Finset ι) (z : ℂ) {R r : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i ∈ s, ‖a i - z‖ ≤ R) (hb : ∀ j ∉ t, R + r ≤ ‖b j - z‖)
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r) :
    s.card ≤ t.card := by
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  rw [hW, ← norm_intertwiner, amplify_diagonal, amplify_diagonal] at hfit
  have hc := Matrix.card_le_of_disk_separation _ _ W (s ×ˢ (Finset.univ : Finset (Fin k)))
    (t ×ˢ (Finset.univ : Finset (Fin k))) z hR
    (fun i hi ↦ ha i.1 (Finset.mem_product.mp hi).1)
    (fun i hi ↦ hb i.1 (fun h ↦ hi (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩))) hfit
  exact Nat.le_of_mul_le_mul_right (by simpa using hc) (NeZero.pos k)

/-- The distance between two unitary orbits is symmetric. -/
theorem orbitDist_comm (A B : Mat ι) : orbitDist A B = orbitDist B A := by
  have le (X Y : Mat ι) : orbitDist X Y ≤ orbitDist Y X := by
    rw [orbitDist_eq_iInf_orbits X Y, orbitDist_eq_iInf_orbits Y X]
    refine le_ciInf fun ⟨P, Q⟩ ↦ ciInf_le_of_le
      (f := fun p : unitaryGroup ι ℂ × unitaryGroup ι ℂ ↦
        ‖star (p.1 : Mat ι) * X * p.1 - star (p.2 : Mat ι) * Y * p.2‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩ (Q, P) (norm_sub_rev _ _).le
  exact le_antisymm (le A B) (le B A)

/-- A permutation matching bounds the unitary-orbit distance from above. -/
theorem orbitDist_diagonal_match (a b : ι → ℂ) (σ : Equiv.Perm ι) :
    orbitDist (diagonal a) (diagonal b) ≤ ‖fun i ↦ a i - b (σ i)‖ := by
  let P := (σ⁻¹).permMatrix ℂ
  have hP : P ∈ unitaryGroup ι ℂ := by
    change ((σ⁻¹).permMatrix ℂ)ᴴ * (σ⁻¹).permMatrix ℂ = 1 ∧
      (σ⁻¹).permMatrix ℂ * ((σ⁻¹).permMatrix ℂ)ᴴ = 1
    simp [← Matrix.permMatrix_mul]
  have he : star P * diagonal b * P = diagonal (b ∘ σ) := by
    change ((σ⁻¹).permMatrix ℂ)ᴴ * diagonal b * (σ⁻¹).permMatrix ℂ = _
    rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]
  have h := orbitDist_le (diagonal a) (diagonal b) ⟨P, hP⟩
  change orbitDist _ _ ≤ ‖diagonal a - star P * diagonal b * P‖ at h
  simpa only [he, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, Function.comp_apply] using h

private theorem exists_match_of_two_values [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ)
    (z w : ℂ) (ha : ∀ i, a i = z ∨ a i = w) {r : ℝ}
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r) :
    ∃ σ : Equiv.Perm ι, ∀ i, ‖a i - b (σ i)‖ < r := by
  classical
  let N (i : ι) := Finset.univ.filter fun j ↦ ‖a i - b j‖ < r
  have cover (j : ι) : ∃ i, j ∈ N i := by
    by_contra! h
    have hrev := hfit
    rw [orbitDist_comm] at hrev
    have hc := diagonal_disk_count k b a {j} ∅ (b j) (R := 0) (by simp)
      (by intro i hi; simp [Finset.mem_singleton.mp hi])
      (fun i _ ↦ by simpa [N] using h i) hrev
    simp at hc
  obtain ⟨f, hf, hN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hs
      by_cases h : ∀ i ∈ s, a i = a i₀
      · apply diagonal_disk_count k a b s (s.biUnion N) (a i₀) (R := 0) (by simp) _ _ hfit
        · intro i hi
          simp [h i hi]
        · intro j hj
          have hn : j ∉ N i₀ := fun hj' ↦ hj (Finset.mem_biUnion.mpr ⟨i₀, hi₀, hj'⟩)
          simpa [N, norm_sub_rev (b j) (a i₀)] using hn
      · push Not at h
        obtain ⟨i₁, hi₁, hne⟩ := h
        have hall : s.biUnion N = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro j
          obtain ⟨i, hi⟩ := cover j
          obtain hsame | hsame : a i = a i₀ ∨ a i = a i₁ := by
            rcases ha i with h | h <;> rcases ha i₀ with h₀ | h₀ <;>
              rcases ha i₁ with h₁ | h₁ <;> grind
          · exact Finset.mem_biUnion.mpr ⟨i₀, hi₀, by simpa [N, hsame] using hi⟩
          · exact Finset.mem_biUnion.mpr ⟨i₁, hi₁, by simpa [N, hsame] using hi⟩
        rw [hall]
        exact Finset.card_le_univ _
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs])
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf), fun i ↦ by
    simpa [N] using hN i⟩

private theorem orbitDist_amplify_diagonal_two [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ)
    (z w : ℂ) (ha : ∀ i, a i = z ∨ a i = w) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) = orbitDist (diagonal a) (diagonal b) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨σ, hσ⟩ := exists_match_of_two_values k a b z w ha hr
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hσ (Classical.arbitrary ι)).le
  exact hr'.not_ge <| (orbitDist_diagonal_match a b σ).trans <|
    (pi_norm_le_iff_of_nonneg hr0).mpr (fun i ↦ (hσ i).le)

/-- For two normal matrices, amplification preserves distance if one spectrum has at most
two values. The multiplicities and the other spectrum are arbitrary. -/
theorem orbitDist_amplify_of_two_spectral_values {n k : ℕ} [NeZero n] [NeZero k]
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B) (z w : ℂ)
    (hs : spectrum ℂ A ⊆ {z, w}) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
  obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change A = Unitary.conjStarAlgAut ℂ _ P (diagonal a) at hP
  change B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b) at hQ
  rw [hP, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P), spectrum_diagonal] at hs
  rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
  exact orbitDist_amplify_diagonal_two k a b z w (fun i ↦ hs ⟨i, rfl⟩)

/-- The entries of the Sylvester residual in the separate eigenbases. -/
def spectralResidual (a b : ι → ℂ) (U : Mat ι) : Mat ι :=
  Matrix.of fun i j ↦ (b i - a j) * U i j

/-- The entries of the Sylvester residual are products of spectral gaps and unitary entries. -/
theorem spectralResidual_eq (a b : ι → ℂ) (U : Mat ι) :
    spectralResidual a b U = diagonal b * U - U * diagonal a := by
  ext i j
  simp only [spectralResidual, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  ring



end UnitaryOrbitAmplification
