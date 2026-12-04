/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import FormalConjectures.Paper.UnitaryOrbitAmplification
public import AmplificationProof.NormalSpectral
public import AmplificationProof.SpectralSeparation

/-! # Exact amplification cases and the diagonal form of Question 5.4 -/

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

private theorem ordered_real_bound {m : ℕ} [Nonempty ι] (k : ℕ) [NeZero k]
    (e : Fin m ≃ ι) (a b : ι → ℝ) (ha : Antitone (a ∘ e)) (hb : Antitone (b ∘ e))
    {r : ℝ} (hfit : orbitDist (amplify k (diagonal (fun i ↦ (a i : ℂ))))
      (amplify k (diagonal (fun i ↦ (b i : ℂ)))) < r) (i : Fin m) :
    a (e i) - b (e i) < r := by
  let C := max ‖a‖ ‖b‖
  have haC (j) : a j ≤ C := (le_abs_self _).trans ((norm_le_pi_norm a j).trans (le_max_left ..))
  have hbC (j) : b j ≤ C := (le_abs_self _).trans ((norm_le_pi_norm b j).trans (le_max_right ..))
  have dist (x : ℝ) (hx : x ≤ C) : ‖(x : ℂ) - (C : ℂ)‖ = C - x := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx)]
    ring
  by_contra! h
  have hc := diagonal_disk_count k (fun j ↦ (a j : ℂ)) (fun j ↦ (b j : ℂ))
    ((Finset.Iic i).map e.toEmbedding) ((Finset.Iio i).map e.toEmbedding) (C : ℂ)
    (R := C - a (e i)) (sub_nonneg.mpr (haC _)) (by
      intro j hj
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hj
      rw [dist _ (haC _)]
      exact sub_le_sub_left (ha (Finset.mem_Iic.mp hl)) _) (by
      intro j hj
      have hij : i ≤ e.symm j := by
        by_contra! hji
        exact hj (Finset.mem_map.mpr ⟨e.symm j, Finset.mem_Iio.mpr hji, e.apply_symm_apply _⟩)
      have hle : b j ≤ b (e i) := by simpa using hb hij
      rw [dist _ (hbC _)]
      linarith) hfit
  simp only [Finset.card_map, Fin.card_Iic, Fin.card_Iio] at hc
  omega

private theorem abs_ordered_real_bound {m : ℕ} [Nonempty ι] (k : ℕ) [NeZero k]
    (e : Fin m ≃ ι) (a b : ι → ℝ) (ha : Antitone (a ∘ e)) (hb : Antitone (b ∘ e))
    {r : ℝ} (hfit : orbitDist (amplify k (diagonal (fun i ↦ (a i : ℂ))))
      (amplify k (diagonal (fun i ↦ (b i : ℂ)))) < r) (i : Fin m) :
    |a (e i) - b (e i)| < r := by
  have h₁ := ordered_real_bound k e a b ha hb hfit i
  rw [orbitDist_comm] at hfit
  have h₂ := ordered_real_bound k e b a hb ha hfit i
  rw [abs_lt]
  constructor <;> linarith

/-- A difference between ordered eigenvalues of two Hermitian matrices is a lower
bound on their orbit distance. Eigenvalues are listed with multiplicity. -/
theorem abs_eigenvalue_sub_le_orbitDist [Nonempty ι] (A B : Mat ι) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i : Fin (Fintype.card ι)) :
    |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ orbitDist A B := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have ordered {X : Mat ι} (hX : X.IsHermitian) : Antitone (hX.eigenvalues ∘ e) := by
    simpa [IsHermitian.eigenvalues, Function.comp_def, e] using hX.eigenvalues₀_antitone
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  conv_lhs at hr => rw [hA.spectral_theorem, hB.spectral_theorem, orbitDist_conj]
  have hf := (orbitDist_amplify_le 1 _ _).trans_lt hr
  have hv := abs_ordered_real_bound 1 e _ _ (ordered hA) (ordered hB) hf i
  simp only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply] at hv
  exact hr'.not_ge hv.le

private theorem orbitDist_amplify_ordered_real {m : ℕ} [Nonempty ι] (k : ℕ) [NeZero k]
    (e : Fin m ≃ ι) (a b : ι → ℝ) (ha : Antitone (a ∘ e)) (hb : Antitone (b ∘ e)) :
    orbitDist (amplify k (diagonal (fun i ↦ (a i : ℂ))))
      (amplify k (diagonal (fun i ↦ (b i : ℂ)))) =
      orbitDist (diagonal (fun i ↦ (a i : ℂ))) (diagonal (fun i ↦ (b i : ℂ))) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have hab (j : ι) : ‖(a j : ℂ) - (b j : ℂ)‖ < r := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Equiv.apply_symm_apply]
      using abs_ordered_real_bound k e a b ha hb hr (e.symm j)
  have hr0 := (norm_nonneg _).trans (hab (Classical.arbitrary ι)).le
  apply hr'.not_ge
  apply (orbitDist_diagonal_match (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) (Equiv.refl ι)).trans
  exact (pi_norm_le_iff_of_nonneg hr0).mpr (fun i ↦ (hab i).le)

namespace Verified

end Verified

/-- Finite amplification preserves the orbit distance of self-adjoint matrices on any
nonempty finite index type. -/
theorem orbitDist_amplify_selfAdjoint [Nonempty ι] (k : ℕ) [NeZero k] (A B : Mat ι)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  have hAH : A.IsHermitian := hA
  have hBH : B.IsHermitian := hB
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have ordered {X : Mat ι} (hX : X.IsHermitian) : Antitone (hX.eigenvalues ∘ e) := by
    simpa [IsHermitian.eigenvalues, Function.comp_def, e] using hX.eigenvalues₀_antitone
  conv_lhs => rw [hAH.spectral_theorem, hBH.spectral_theorem, orbitDist_amplify_conj]
  conv_rhs => rw [hAH.spectral_theorem, hBH.spectral_theorem, orbitDist_conj]
  exact orbitDist_amplify_ordered_real k e _ _ (ordered hAH) (ordered hBH)

namespace Verified

end Verified

end UnitaryOrbitAmplification
