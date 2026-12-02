/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil
public import AmplificationProof.Krause
public import AmplificationProof.Multiplicity
public import AmplificationProof.OrderFourSymmetricVariance
public import AmplificationProof.TwoSiteSchurDisks

/-!
# Optimal spectral matching for normal matrices

Q. Tang, *A Truncated Singular-Value Bound for Spectral Variation of Normal Matrices*,
[§§1–3](https://arxiv.org/html/2609.09177v2). Section 3 asks for the sharp spectral variation
constants. The estimates here concern dimensions three and four.
-/

@[expose] public section

namespace Arxiv.«2609.09177»

open Finset
open scoped Matrix.Norms.L2Operator

local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℂ

/-- The smallest maximum distance between paired entries, over all permutations. -/
noncomputable def matchingDistance {n : ℕ} (a b : Fin n → ℂ) : ℝ :=
  univ.inf' univ_nonempty fun σ : Equiv.Perm (Fin n) ↦ ‖a - b ∘ σ‖

@[category API, AMS 15]
theorem matchingDistance_le_iff {n : ℕ} [NeZero n] {a b : Fin n → ℂ} {r : ℝ} :
    matchingDistance a b ≤ r ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖a i - b (σ i)‖ ≤ r := by
  simp [matchingDistance, inf'_le_iff, pi_norm_le_iff_of_nonempty]

/-- Tang's Hall duality (Lemma 2.1), in threshold form. A matching of radius $r$ exists
exactly when every index rectangle with $|I|+|J|=n+1$ contains a pair within distance $r$. -/
@[category API, AMS 5 15]
theorem matchingDistance_le_iff_rectangles {n : ℕ} [NeZero n] {a b : Fin n → ℂ} {r : ℝ} :
    matchingDistance a b ≤ r ↔
      ∀ I J : Finset (Fin n), #I + #J = n + 1 → ∃ i ∈ I, ∃ j ∈ J, ‖a i - b j‖ ≤ r := by
  classical
  rw [matchingDistance_le_iff]
  constructor
  · rintro ⟨σ, hσ⟩ I J hIJ
    have hsize : #(univ : Finset (Fin n)) < #(I.image σ) + #J := by
      rw [card_univ, Fintype.card_fin, card_image_of_injective _ σ.injective, hIJ]
      omega
    obtain ⟨j, hj⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ _) (subset_univ _) hsize
    obtain ⟨himg, hJ⟩ := mem_inter.mp hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp himg
    exact ⟨i, hi, _, hJ, hσ i⟩
  · intro h
    let adj (i : Fin n) := univ.filter (fun j ↦ ‖a i - b j‖ ≤ r)
    suffices hall : ∀ I : Finset (Fin n), #I ≤ #(I.biUnion adj) by
      obtain ⟨f, hf, hfadj⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
      exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
        fun i ↦ (mem_filter.mp (hfadj i)).2⟩
    intro I
    by_contra! hI
    have hIn : #I ≤ n := by simpa using I.card_le_univ
    have hc : n + 1 - #I ≤ #((I.biUnion adj)ᶜ) := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨J, hJ, hcard⟩ := exists_subset_card_eq hc
    obtain ⟨i, hi, j, hj, hij⟩ := h I J (by omega)
    exact (mem_compl.mp (hJ hj)) (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hij⟩⟩)

/-- Relabeling either eigenvalue list preserves its optimal matching distance. -/
@[category API, AMS 15]
theorem matchingDistance_reindex {n : ℕ} [NeZero n] (a b : Fin n → ℂ)
    (u v : Equiv.Perm (Fin n)) : matchingDistance (a ∘ u) (b ∘ v) = matchingDistance a b := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := matchingDistance_le_iff.mp (le_refl (matchingDistance a b))
    exact matchingDistance_le_iff.mpr ⟨u.trans (σ.trans v.symm), fun i ↦ by simpa using hσ (u i)⟩
  · obtain ⟨σ, hσ⟩ := matchingDistance_le_iff.mp (le_refl (matchingDistance (a ∘ u) (b ∘ v)))
    exact matchingDistance_le_iff.mpr ⟨u.symm.trans (σ.trans v), fun i ↦ by
      simpa using hσ (u.symm i)⟩

/-- An enumeration of all eigenvalues of $A$, with their algebraic multiplicities. -/
def ListsSpectrum {n : ℕ} (A : Mat n) (a : Fin n → ℂ) : Prop :=
  (List.ofFn a : Multiset ℂ) = A.charpoly.roots

@[category API, AMS 15]
theorem ListsSpectrum.reindex {n : ℕ} {A : Mat n} {a : Fin n → ℂ} (ha : ListsSpectrum A a)
    (σ : Equiv.Perm (Fin n)) : ListsSpectrum A (a ∘ σ) :=
  (Multiset.coe_eq_coe.mpr (σ.ofFn_comp_perm a)).trans ha

@[category API, AMS 15]
theorem exists_listsSpectrum {n : ℕ} (A : Mat n) : ∃ a, ListsSpectrum A a := by
  have enum (l : List ℂ) {m : ℕ} (h : l.length = m) : ∃ a : Fin m → ℂ, List.ofFn a = l := by
    subst m
    exact ⟨l.get, l.ofFn_get⟩
  have hlen : A.charpoly.roots.toList.length = n := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
    simp
  obtain ⟨a, ha⟩ := enum _ hlen
  exact ⟨a, by simp [ListsSpectrum, ha]⟩

@[category API, AMS 15]
theorem listsSpectrum_diagonal {n : ℕ} (a : Fin n → ℂ) : ListsSpectrum (Matrix.diagonal a) a := by
  unfold ListsSpectrum
  rw [Matrix.charpoly_diagonal, ← Fin.univ_val_map]
  simpa only [Finset.prod, Multiset.map_map, Function.comp_def] using
    (Polynomial.roots_multiset_prod_X_sub_C (univ.val.map a)).symm

/-- Diagonal matrices satisfy the perturbation inequality with constant one. -/
@[category API, AMS 15]
theorem matchingDistance_diagonal_le {n : ℕ} [NeZero n] (a b : Fin n → ℂ) :
    matchingDistance a b ≤ ‖Matrix.diagonal a - Matrix.diagonal b‖ := by
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, matchingDistance_le_iff]
  exact ⟨Equiv.refl _, fun i ↦ norm_le_pi_norm (a - b) i⟩

@[category API, AMS 15]
theorem matchingDistance_const {n : ℕ} [NeZero n] (z w : ℂ) :
    matchingDistance (fun _ : Fin n ↦ z) (fun _ ↦ w) = ‖z - w‖ := by
  simp [matchingDistance, Function.comp_def, Pi.sub_def]

/-- Ratios of optimal spectral matching distance to the operator norm of the difference,
over distinct pairs of normal complex matrices of order $n$. -/
def spectralRatios (n : ℕ) : Set ℝ :=
  {r | ∃ (A B : Mat n) (a b : Fin n → ℂ), IsStarNormal A ∧ IsStarNormal B ∧ A ≠ B ∧
    ListsSpectrum A a ∧ ListsSpectrum B b ∧ matchingDistance a b / ‖A - B‖ = r}

/-- The zero and identity matrices attain ratio one in every positive dimension. -/
@[category API, AMS 15]
theorem one_mem_spectralRatios (n : ℕ) [NeZero n] : 1 ∈ spectralRatios n := by
  refine ⟨0, 1, fun _ ↦ 0, fun _ ↦ 1, inferInstance, inferInstance, zero_ne_one, ?_, ?_, ?_⟩
  · simpa using listsSpectrum_diagonal (fun _ : Fin n ↦ 0)
  · simpa only [Matrix.diagonal_one] using listsSpectrum_diagonal (fun _ : Fin n ↦ 1)
  · simp [matchingDistance_const]

open Matrix UnitaryOrbitAmplification

private theorem listsSpectrum_conj {n : ℕ} (a : Fin n → ℂ) (U : unitaryGroup (Fin n) ℂ) :
    ListsSpectrum (Unitary.conjStarAlgAut ℂ _ U (diagonal a)) a := by
  unfold ListsSpectrum
  rw [Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
  simpa [ListsSpectrum] using listsSpectrum_diagonal a

private theorem krause_matchingDistance :
    matchingDistance Krause.originalSites (-Krause.originalSites) = Real.sqrt (28 / 13) := by
  let a := Krause.originalSites
  obtain ⟨σ, hσ⟩ := Krause.original_matching_sq.1
  apply le_antisymm
  · exact matchingDistance_le_iff.mpr ⟨σ, fun i ↦
      (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (hσ i)⟩
  · obtain ⟨τ, hτ⟩ := matchingDistance_le_iff.mp (le_refl (matchingDistance a (-a)))
    apply Real.sqrt_le_iff.mpr
    exact ⟨(norm_nonneg _).trans (hτ 0), Krause.original_matching_sq.2
      ⟨τ, fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hτ i) 2⟩⟩

/-- Krause's normal pair realizes the ratio $\sqrt{28/27}$. -/
theorem krause_mem_spectralRatios : Real.sqrt (28 / 27) ∈ spectralRatios 3 := by
  let a := Krause.originalSites
  have hd : orbitDist (diagonal a) (diagonal (-a)) = Real.sqrt (27 / 13) := by
    have h := Krause.original_orbitDist_eq 1
    rw [amplify_diagonal, amplify_diagonal] at h
    exact (diagonal_reindex (Equiv.prodUnique (Fin 3) (Fin 1)) a (-a)).symm.trans h
  obtain ⟨U, hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal (-a))
  let B := Unitary.conjStarAlgAut ℂ _ (star U) (diagonal (-a))
  have hnorm : ‖diagonal a - B‖ = Real.sqrt (27 / 13) := by
    simpa [B, Unitary.conjStarAlgAut_apply] using hU.symm.trans hd
  have normal (v : Fin 3 → ℂ) : IsStarNormal (diagonal v) := by
    constructor
    change (diagonal v)ᴴ * diagonal v = diagonal v * (diagonal v)ᴴ
    simp [diagonal_mul_diagonal, mul_comm]
  have := normal (-a)
  refine ⟨diagonal a, B, a, -a, normal a, IsStarNormal.map _ _, ?_,
    listsSpectrum_diagonal a, listsSpectrum_conj (-a) (star U), ?_⟩
  · apply sub_ne_zero.mp
    exact norm_pos_iff.mp (hnorm.trans_gt (Real.sqrt_pos.mpr (by norm_num)))
  · rw [hnorm, krause_matchingDistance, ← Real.sqrt_div (by norm_num)]
    norm_num

private theorem exists_reindex_of_listsSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {a b : Fin n → ℂ} (ha : ListsSpectrum A a) (hb : ListsSpectrum A b) :
    ∃ σ : Equiv.Perm (Fin n), a = b ∘ σ := by
  classical
  have h : Finset.univ.val.map a = Finset.univ.val.map b := by
    rw [Fin.univ_val_map, Fin.univ_val_map]
    exact ha.trans hb.symm
  have hc (z : ℂ) : Fintype.card {i // a i = z} = Fintype.card {i // b i = z} := by
    have he := congrArg (Multiset.count z) h
    simpa only [Multiset.count_map, Fintype.card_subtype, ← Finset.filter_val,
      Finset.card_val, eq_comm (a := z)] using he
  let e (z : ℂ) := Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, (funext (Equiv.ofFiberEquiv_map e)).symm⟩

private theorem mem_upperBounds_of_matching {n : ℕ} [NeZero n] {C : ℝ} (hC : 0 ≤ C)
    (hmatch : ∀ a b : Fin n → ℂ, ∃ σ : Equiv.Perm (Fin n), ∀ i,
      ‖a i - b (σ i)‖ ≤ C * orbitDist (amplify 1 (diagonal a)) (amplify 1 (diagonal b))) :
    C ∈ upperBounds (spectralRatios n) := by
  rintro r ⟨A, B, a, b, hA, hB, hne, ha, hb, rfl⟩
  obtain ⟨x, P, hP⟩ := finite_normal_diagonalization A hA
  obtain ⟨y, Q, hQ⟩ := finite_normal_diagonalization B hB
  obtain ⟨u, rfl⟩ := exists_reindex_of_listsSpectrum ha (hP ▸ listsSpectrum_conj x P)
  obtain ⟨v, rfl⟩ := exists_reindex_of_listsSpectrum hb (hQ ▸ listsSpectrum_conj y Q)
  rw [matchingDistance_reindex]
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
  have horbit : orbitDist (diagonal x) (diagonal y) ≤ ‖A - B‖ := by
    rw [← orbitDist_conj _ _ P Q, ← hP, ← hQ]
    simpa using orbitDist_le A B 1
  exact (matchingDistance_le_iff.mpr (hmatch x y)).trans
    (mul_le_mul_of_nonneg_left ((orbitDist_amplify_le 1 _ _).trans horbit) hC)

/-- Every pair of normal matrices of order three has spectral ratio at most $\sqrt{2}$. -/
theorem sqrt_two_mem_upperBounds_spectralRatios_three :
    Real.sqrt 2 ∈ upperBounds (spectralRatios 3) :=
  mem_upperBounds_of_matching (Real.sqrt_nonneg _) (order_three_matching_le_sqrt_two_amplified 1)

/-- Krause's example and Tang's Theorem 1.1 bound $c_3$ between $\sqrt{28/27}$ and $\sqrt{2}$. -/
@[category research solved, AMS 15]
theorem sharp_spectral_variation.variants.order_three_bounds :
    Real.sqrt (28 / 27) ≤ sSup (spectralRatios 3) ∧ sSup (spectralRatios 3) ≤ Real.sqrt 2 :=
  ⟨le_csSup ⟨_, sqrt_two_mem_upperBounds_spectralRatios_three⟩ krause_mem_spectralRatios,
    csSup_le ⟨_, krause_mem_spectralRatios⟩ sqrt_two_mem_upperBounds_spectralRatios_three⟩

/-- Through dimension four the same two-fiber estimate controls the spectral variation constant. -/
theorem spectral_variation_le_variance_factor {n : ℕ} [NeZero n] (hn : n ≤ 4) :
    sSup (spectralRatios n) ≤ fourPointVarianceFactor :=
  csSup_le ⟨1, one_mem_spectralRatios n⟩
    (mem_upperBounds_of_matching (Real.sqrt_nonneg _) (matching_le_symmetric_variance_of_le_four hn 1))

/-- Krause's lower bound and the two-fiber variance estimate bracket the order-three constant. -/
theorem order_three_spectral_variation_bounds :
    Real.sqrt (28 / 27) ≤ sSup (spectralRatios 3) ∧ sSup (spectralRatios 3) ≤ fourPointVarianceFactor :=
  ⟨sharp_spectral_variation.variants.order_three_bounds.1, spectral_variation_le_variance_factor (by decide)⟩

/-- The four-point matching bound strictly improves the coefficient in Tang's inequality (3)
for matrices of order four. -/
theorem order_four_spectral_variation_bounds :
    sSup (spectralRatios 4) ≤ fourPointVarianceFactor ∧ fourPointVarianceFactor < Real.sqrt 2 := by
  refine ⟨spectral_variation_le_variance_factor (by decide), ?_⟩
  have h : 1 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  apply (Real.sqrt_lt_sqrt_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mpr
  exact (div_lt_iff₀ (by linarith : 0 < 3 * Real.sqrt 3 - 1)).mpr (by linarith)

end Arxiv.«2609.09177»
