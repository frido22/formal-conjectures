/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil
public import Mathlib.Algebra.Order.Group.Multiset

/-! # A site-by-site criterion for a pencil to separate a radius -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem hermitian_orbitDist_le_iff [Nonempty I] {A B : Mat I}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    orbitDist A B ≤ r ↔ ∀ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ r := by
  refine ⟨fun h i ↦ (abs_eigenvalue_sub_le_orbitDist A B hA hB i).trans h, fun h ↦ ?_⟩
  conv_lhs => rw [hA.spectral_theorem, hB.spectral_theorem, orbitDist_conj]
  apply (orbitDist_diagonal_match _ _ (Equiv.refl _)).trans
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  change ‖(hA.eigenvalues i : ℂ) - (hB.eigenvalues i : ℂ)‖ ≤ r
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h _

private theorem count_gap_of_index {n : ℕ} (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b)
    {r : ℝ} (i : Fin n) (h : r < a i - b i) :
    ∃ lo hi : ℚ, r < (hi : ℝ) - lo ∧
      (Finset.univ.filter fun j ↦ a j < (hi : ℝ)).card <
      (Finset.univ.filter fun j ↦ b j ≤ (lo : ℝ)).card := by
  obtain ⟨lo, hlo, hlo'⟩ := exists_rat_btwn (show b i < a i-r by linarith)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rat_btwn (show r+(lo:ℝ) < a i by linarith)
  refine ⟨lo, hi, by linarith, ?_⟩
  have h₁ : (Finset.univ.filter fun j ↦ a j < (hi : ℝ)) ⊆ Finset.Ioi i := by
    intro j hj
    by_contra! hji
    exact (Finset.mem_filter.mp hj).2.not_ge (hhi'.le.trans (ha (by simpa using hji)))
  have h₂ : Finset.Ici i ⊆ (Finset.univ.filter fun j ↦ b j ≤ (lo : ℝ)) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb (Finset.mem_Ici.mp hj)).trans hlo.le⟩
  apply (Finset.card_le_card h₁).trans_lt (lt_of_lt_of_le ?_ (Finset.card_le_card h₂))
  rw [Fin.card_Ioi, Fin.card_Ici]
  omega

private theorem index_of_count_gap {n : ℕ} (a b : Fin n → ℝ) (lo hi : ℚ)
    (hc : (Finset.univ.filter fun j ↦ a j < (hi : ℝ)).card <
      (Finset.univ.filter fun j ↦ b j ≤ (lo : ℝ)).card) :
    ∃ i, (hi : ℝ) - lo ≤ a i - b i := by
  by_contra! h
  apply hc.not_ge (Finset.card_le_card ?_)
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [h j]⟩

/-- Count the eigenvalues of the small Hermitian matrix at a single spectral site,
with multiplicities. -/
noncomputable def siteCount {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (z : ℂ)
    (p : ℝ → Prop) [DecidablePred p] : ℕ :=
  (S + (z • spinUpper m + (z • spinUpper m)ᴴ)).charpoly.roots.countP (fun w ↦ p w.re)

/-- The site matrix shifted by the cutoff at which negative inertia is measured. -/
noncomputable def shiftedSite {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (z : ℂ) (t : ℝ) :=
  S + (z • spinUpper m + (z • spinUpper m)ᴴ) - scalar _ (t : ℂ)

/-- A real cutoff shift preserves Hermiticity of the site. -/
theorem shiftedSite_hermitian {m : ℕ} {S : Mat (Fin m ⊕ Fin m)} (hS : S.IsHermitian)
    (z : ℂ) (t : ℝ) : (shiftedSite S z t).IsHermitian := by
  apply (hS.add (isHermitian_add_transpose_self _)).sub
  rw [scalar_apply, isHermitian_diagonal_iff]
  simp [IsSelfAdjoint]

private theorem eigenvalue_count {A : Mat I} (hA : A.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i ↦ p (hA.eigenvalues₀ i)).card =
      A.charpoly.roots.countP (fun w ↦ p w.re) := by
  rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.countP_map]
  rfl

/-- A count on the entire diagonal-input pencil is the sum of its site counts. -/
theorem pencil_site_counts {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S)
    (a : I → ℂ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i ↦ p ((IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS (diagonal a))) i)).card =
      ∑ j, siteCount S (a j) p := by
  refine (eigenvalue_count (A := hermitianPencil S (diagonal a))
    (hermitianPencil_selfAdjoint S hS _) p).trans ?_
  rw [charpoly_hermitianPencil_diagonal, Polynomial.roots_prod]
  · exact map_sum (Multiset.countPAddMonoidHom (fun w : ℂ ↦ p w.re)) _ _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Matrix.charpoly_monic _ |>.ne_zero

/-- Two rational cutoffs witness a strict mismatch in the site counts. -/
def siteCountGap {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (a b : I → ℂ) (r : ℝ) : Prop :=
  ∃ lo hi : ℚ, r < (hi : ℝ) - lo ∧
    (∑ i, siteCount S (a i) (· < (hi : ℝ))) < ∑ j, siteCount S (b j) (· ≤ (lo : ℝ))

/-- For a fixed pencil, separation is equivalent to a rational site-count gap in
one of the two orientations. -/
theorem pencil_separates_iff_siteCountGap [Nonempty I] {m : ℕ} [NeZero m]
    (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S) (a b : I → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    r < orbitDist (hermitianPencil S (diagonal a)) (hermitianPencil S (diagonal b)) ↔
      siteCountGap S a b r ∨ siteCountGap S b a r := by
  let ea := (IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS (diagonal a)))
  let eb := (IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS (diagonal b)))
  have hiff := hermitian_orbitDist_le_iff (hermitianPencil_selfAdjoint S hS (diagonal a))
    (hermitianPencil_selfAdjoint S hS (diagonal b)) hr
  change _ ↔ ∀ i, |ea i - eb i| ≤ r at hiff
  rw [← not_le, hiff, not_forall]
  have convertCounts (x y : I → ℂ) : siteCountGap S x y r ↔ ∃ lo hi : ℚ, r < (hi : ℝ) - lo ∧
      (Finset.univ.filter fun i ↦ (IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS (diagonal x))) i < (hi:ℝ)).card <
      (Finset.univ.filter fun i ↦ (IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS (diagonal y))) i ≤ (lo:ℝ)).card := by
    unfold siteCountGap
    refine exists_congr fun lo ↦ exists_congr fun hi ↦ and_congr_right fun _ ↦ ?_
    rw [pencil_site_counts S hS x (· < (hi : ℝ)), pencil_site_counts S hS y (· ≤ (lo : ℝ))]
  rw [convertCounts, convertCounts]
  constructor
  · rintro ⟨i, hi⟩
    rcases lt_abs.mp (lt_of_not_ge hi) with h | h
    · exact Or.inl (count_gap_of_index ea eb (IsHermitian.eigenvalues₀_antitone _)
        (IsHermitian.eigenvalues₀_antitone _) i h)
    · exact Or.inr (count_gap_of_index eb ea (IsHermitian.eigenvalues₀_antitone _)
        (IsHermitian.eigenvalues₀_antitone _) i (by linarith))
  · rintro (⟨lo, hi, hr', hc⟩ | ⟨lo, hi, hr', hc⟩)
    · obtain ⟨i, hi'⟩ := index_of_count_gap ea eb lo hi hc
      exact ⟨i, (hr'.trans_le (hi'.trans (le_abs_self _))).not_ge⟩
    · obtain ⟨i, hi'⟩ := index_of_count_gap eb ea lo hi hc
      refine ⟨i, (hr'.trans_le (hi'.trans ?_)).not_ge⟩
      rw [abs_sub_comm]
      exact le_abs_self _


/-- A site-count mismatch gives the cutoff gap as a lower bound on the orbit
distance of this particular pencil. -/
theorem site_cutoff_gap_le_pencil_distance [Nonempty I] {m : ℕ} [NeZero m]
    (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S) (a b : I → ℂ) (lo hi : ℚ)
    (hc : (∑ i, siteCount S (a i) (· < (hi : ℝ))) < ∑ j, siteCount S (b j) (· ≤ (lo : ℝ))) :
    (hi : ℝ) - lo ≤ orbitDist (hermitianPencil S (diagonal a)) (hermitianPencil S (diagonal b)) := by
  rw [← pencil_site_counts S hS a (· < (hi : ℝ)), ← pencil_site_counts S hS b (· ≤ (lo : ℝ))] at hc
  obtain ⟨i, hi'⟩ := index_of_count_gap _ _ lo hi hc
  exact hi'.trans ((le_abs_self _).trans (abs_eigenvalue_sub_le_orbitDist _ _
    (hermitianPencil_selfAdjoint S hS _) (hermitianPencil_selfAdjoint S hS _) i))


/-- The complex number with the indicated rational real and imaginary coordinates. -/
noncomputable def gaussianRat (z : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm ((z.1 : ℝ), (z.2 : ℝ))

private theorem dense_gaussianRat : DenseRange gaussianRat := by
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
    Complex.equivRealProdCLM.symm.continuous

/-- Hermitian part of a square complex matrix. -/
noncomputable def hermitianPart {J : Type*} (T : Mat J) : Mat J :=
  (1/2 : ℝ) • (T+Tᴴ)

/-- Each Gaussian rational entry is specified by a pair of rational numbers.
Taking the Hermitian part imposes the symmetry and preserves rational coordinates. -/
noncomputable def rationalAuxiliary {J : Type*} (Q : Matrix J J (ℚ × ℚ)) : Mat J :=
  hermitianPart (Q.map gaussianRat)

theorem rationalAuxiliary_isHermitian {J : Type*} (Q : Matrix J J (ℚ × ℚ)) :
    (rationalAuxiliary Q).IsHermitian := by
  change (hermitianPart _)ᴴ = _
  simp [rationalAuxiliary, hermitianPart, add_comm]

private theorem exists_rationalAuxiliary_near (S : Mat I) (hS : IsSelfAdjoint S)
    {e : ℝ} (he : 0 < e) : ∃ Q : Matrix I I (ℚ × ℚ), ‖S - rationalAuxiliary Q‖ < e := by
  have hd : DenseRange (fun Q : Matrix I I (ℚ × ℚ) ↦ Q.map gaussianRat) :=
    DenseRange.piMap fun _ : I ↦ DenseRange.piMap fun _ : I ↦ dense_gaussianRat
  have hpart : hermitianPart S = S := by
    have hs : Sᴴ = S := hS
    simp only [hermitianPart, hs, ← two_smul ℝ S, smul_smul]
    norm_num
  have hc : Continuous (fun T : Mat I ↦ ‖S - hermitianPart T‖) := by
    unfold hermitianPart
    fun_prop
  have ho : IsOpen {T : Mat I | ‖S - hermitianPart T‖ < e} := isOpen_lt hc continuous_const
  exact hd.exists_mem_open ho ⟨S, by change ‖S - hermitianPart S‖ < e; simpa [hpart] using he⟩

private theorem norm_pencil_change {n m : ℕ} [NeZero n] (S T : Mat (Fin m ⊕ Fin m)) (A : Mat (Fin n)) :
    ‖hermitianPencil S A - hermitianPencil T A‖ = ‖S-T‖ := by
  simp only [hermitianPencil, add_sub_add_right_eq_sub, Matrix.kronecker_one]
  change ‖amplify n S - amplify n T‖ = ‖S-T‖
  rw [← map_sub, norm_amplify]

/-- With a strict gap and fixed auxiliary dimension, a separating Hermitian
pencil exists exactly when a Gaussian rational auxiliary matrix yields a site-count gap. -/
theorem separating_pencil_iff_rational_site_counts {n m : ℕ} [NeZero n] [NeZero m]
    (a b : Fin n → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∃ S : Mat (Fin m ⊕ Fin m), IsSelfAdjoint S ∧
      r < orbitDist (hermitianPencil S (diagonal a)) (hermitianPencil S (diagonal b))) ↔
    ∃ Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ℚ × ℚ),
      siteCountGap (rationalAuxiliary Q) a b r ∨ siteCountGap (rationalAuxiliary Q) b a r := by
  constructor
  · rintro ⟨S, hS, hs⟩
    let d := orbitDist (hermitianPencil S (diagonal a)) (hermitianPencil S (diagonal b))
    obtain ⟨Q, hQ⟩ := exists_rationalAuxiliary_near S hS (half_pos (sub_pos.mpr (show r < d from hs)))
    refine ⟨Q, (pencil_separates_iff_siteCountGap _ (rationalAuxiliary_isHermitian Q) a b r hr).mp ?_⟩
    have h := orbitDist_perturb_le (hermitianPencil S (diagonal a)) (hermitianPencil S (diagonal b))
      (hermitianPencil (rationalAuxiliary Q) (diagonal a)) (hermitianPencil (rationalAuxiliary Q) (diagonal b))
    rw [norm_pencil_change, norm_pencil_change] at h
    dsimp only [d] at hQ
    linarith
  · rintro ⟨Q, hQ⟩
    exact ⟨_, rationalAuxiliary_isHermitian Q,
      (pencil_separates_iff_siteCountGap _ (rationalAuxiliary_isHermitian Q) a b r hr).mpr hQ⟩

/-- A site-count certificate for every infeasible integer radius on the reduced
spectral data implies the full finite-amplification conjecture. -/
theorem question_of_gaussian_site_counts
    (h : ∀ n ≥ 3, ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      (r : ℝ) < orbitDist (diagonal (gaussianSite ∘ p)) (diagonal (gaussianSite ∘ q)) →
      ∃ (m : ℕ) (_ : NeZero m) (S : Mat (Fin m ⊕ Fin m)), IsSelfAdjoint S ∧
        (siteCountGap S (gaussianSite ∘ p) (gaussianSite ∘ q) r ∨
         siteCountGap S (gaussianSite ∘ q) (gaussianSite ∘ p) r)) :
    type_of% unitary_orbit_amplification := by
  apply question_of_gaussian_pencil_separation
  intro n hn p q r hdistinct
  dsimp only
  intro hgap
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, S, hS, hc⟩ := h n hn p q r hdistinct hgap
  let _ := hm
  exact ⟨m, hm, S, hS, (pencil_separates_iff_siteCountGap S hS _ _ r (by positivity)).mpr hc⟩

/-- The remaining existence statement for the pencil approach uses only finite
rational auxiliary data and rational cutoffs. -/
def RationalSiteSeparation : Prop :=
  ∀ n ≥ 3, ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ),
    Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
    (r : ℝ) < orbitDist (diagonal (gaussianSite ∘ p)) (diagonal (gaussianSite ∘ q)) →
    ∃ (m : ℕ) (_ : NeZero m) (Q : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ℚ × ℚ)),
      siteCountGap (rationalAuxiliary Q) (gaussianSite ∘ p) (gaussianSite ∘ q) r ∨
      siteCountGap (rationalAuxiliary Q) (gaussianSite ∘ q) (gaussianSite ∘ p) r

theorem question_of_rational_site_separation (h : RationalSiteSeparation) :
    type_of% unitary_orbit_amplification := by
  apply question_of_gaussian_site_counts
  intro n hn p q r hdistinct hgap
  obtain ⟨m, hm, Q, hQ⟩ := h n hn p q r hdistinct hgap
  exact ⟨m, hm, rationalAuxiliary Q, rationalAuxiliary_isHermitian Q, hQ⟩

end UnitaryOrbitAmplification
