/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import AmplificationProof.SpectralCompression

/-! # Finite certificates for a strict amplification gain -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Perturbing a pair changes the orbit distance by at most the sum of the perturbations. -/
theorem orbitDist_perturb_le [Nonempty ι] (A B X Y : Mat ι) :
    orbitDist A B ≤ orbitDist X Y + ‖A - X‖ + ‖B - Y‖ := by
  obtain ⟨U, hU⟩ := exists_orbitDist_eq X Y
  let c := (Unitary.conjStarAlgAut ℂ (Mat ι) U).symm
  have h : A - c B = (X - c Y) + (A - X) + c (Y - B) := by rw [map_sub]; abel
  apply (orbitDist_le A B U).trans
  change ‖A - c B‖ ≤ _
  rw [h, hU]
  change _ ≤ ‖X - c Y‖ + _ + _
  simpa only [StarAlgEquiv.norm_map, norm_sub_rev Y B] using
    (norm_add₃_le (a := X - c Y) (b := A - X) (c := c (Y - B)))

/-- The orbit distance is homogeneous under simultaneous complex scaling. -/
theorem orbitDist_smul (c : ℂ) (A B : Mat ι) :
    orbitDist (c • A) (c • B) = ‖c‖ * orbitDist A B := by
  simp only [orbitDist, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul,
    Real.mul_iInf_of_nonneg (norm_nonneg c)]

/-- The complex number with the given Gaussian integer coordinates. -/
def gaussianSite (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

private theorem round_spectrum (a : ι → ℂ) (L : ℕ) (hL : 0 < L) (tag : ι → Fin L) :
    ∃ p : ι → ℤ × ℤ, (∀ i, (p i).1 % (L : ℤ) = ((tag i).val : ℤ)) ∧
      ‖diagonal a - diagonal (gaussianSite ∘ p)‖ ≤ (L : ℝ) + 1 := by
  let p (i : ι) : ℤ × ℤ := ((tag i).val + (L : ℤ) * ⌊(a i).re / L⌋, ⌊(a i).im⌋)
  refine ⟨p, fun i ↦ (Int.add_mul_emod_self_left ..).trans (Int.emod_eq_of_lt (by positivity)
    (by exact_mod_cast (tag i).isLt)), ?_⟩
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlo := (le_div_iff₀ hL').mp (Int.floor_le ((a i).re / L))
  have hhi := (div_lt_iff₀ hL').mp (Int.lt_floor_add_one ((a i).re / L))
  have htag : ((tag i).val : ℝ) < L := by exact_mod_cast (tag i).isLt
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(a i).re - (((tag i).val : ℤ) + (L : ℤ) * ⌊(a i).re / L⌋ : ℤ)|
    + |(a i).im - (⌊(a i).im⌋ : ℝ)| ≤ (L : ℝ) + 1
  push_cast
  apply add_le_add
  · rw [abs_le]
    have ht0 : 0 ≤ ((tag i).val : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (a i).im]

/-- A strict amplification gain can be realized with Gaussian integer eigenvalues
and an integer threshold in exactly the same dimensions. The real coordinates may be
prescribed modulo any positive integer, with arbitrary relative accuracy after scaling. -/
theorem exists_gaussian_threshold_of_diagonal_gap_near [Nonempty ι] (k : ℕ) [NeZero k]
    (a b : ι → ℂ) (h : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) <
      orbitDist (diagonal a) (diagonal b)) (L : ℕ) (hL : 0 < L) (u v : ι → Fin L) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p q : ι → ℤ × ℤ) (r : ℕ),
      (∀ i, (p i).1 % (L : ℤ) = ((u i).val : ℤ)) ∧
      (∀ i, (q i).1 % (L : ℤ) = ((v i).val : ℤ)) ∧
      orbitDist (amplify k (diagonal (gaussianSite ∘ p)))
      (amplify k (diagonal (gaussianSite ∘ q))) ≤ r ∧ (r : ℝ) <
        orbitDist (diagonal (gaussianSite ∘ p)) (diagonal (gaussianSite ∘ q)) ∧
      ∃ m : ℕ, 0 < m ∧ ‖(m : ℂ) • diagonal a - diagonal (gaussianSite ∘ p)‖ +
        ‖(m : ℂ) • diagonal b - diagonal (gaussianSite ∘ q)‖ < (m : ℝ)*ε := by
  let d := orbitDist (diagonal a) (diagonal b)
  let D := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  have hpos : 0 < d - D := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((4 * ((L : ℝ) + 1) + 1) / (d - D)) (2*((L : ℝ)+1)/ε))
  have hscale := (div_lt_iff₀ hpos).mp ((le_max_left _ _).trans_lt hm)
  have hnear := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
  have hmpos : 0 < m := by
    exact_mod_cast ((div_pos (show 0 < 2*((L : ℝ)+1) by positivity) hε).trans ((le_max_right _ _).trans_lt hm))
  obtain ⟨p, hpmod, hp⟩ := round_spectrum (fun i ↦ (m : ℂ) * a i) L hL u
  obtain ⟨q, hqmod, hq⟩ := round_spectrum (fun i ↦ (m : ℂ) * b i) L hL v
  let A := diagonal (gaussianSite ∘ p)
  let B := diagonal (gaussianSite ∘ q)
  have hd (v : ι → ℂ) : diagonal (fun i ↦ (m : ℂ) * v i) = (m : ℂ) • diagonal v := by
    exact Matrix.diagonal_smul (m : ℂ) v
  rw [hd] at hp hq
  change ‖(m : ℂ) • diagonal a - A‖ ≤ (L : ℝ) + 1 at hp
  change ‖(m : ℂ) • diagonal b - B‖ ≤ (L : ℝ) + 1 at hq
  have hl := orbitDist_perturb_le ((m : ℂ) • diagonal a) ((m : ℂ) • diagonal b) A B
  rw [orbitDist_smul, Complex.norm_natCast] at hl
  have hu := orbitDist_perturb_le (amplify k A) (amplify k B)
    (amplify k ((m : ℂ) • diagonal a)) (amplify k ((m : ℂ) • diagonal b))
  rw [← map_sub, ← map_sub, norm_amplify, norm_amplify, norm_sub_rev A, norm_sub_rev B,
    map_smul, map_smul, orbitDist_smul, Complex.norm_natCast] at hu
  change _ ≤ (m : ℝ) * D + _ + _ at hu
  change (m : ℝ) * d ≤ _ at hl
  let d' := orbitDist (amplify k A) (amplify k B)
  have hnonneg : 0 ≤ d' := le_ciInf fun _ ↦ norm_nonneg _
  refine ⟨p, q, ⌈d'⌉₊, hpmod, hqmod, Nat.le_ceil _, (Nat.ceil_lt_add_one hnonneg).trans ?_, m, hmpos, by linarith only [hp,hq,hnear]⟩
  change orbitDist (amplify k A) (amplify k B) + 1 < orbitDist A B
  linarith only [hscale, hl, hu, hp, hq]

/-- A strict amplification gain can be realized with Gaussian integer eigenvalues
and an integer threshold in exactly the same dimensions. The real coordinates may be
prescribed modulo any positive integer. -/
theorem exists_gaussian_threshold_of_diagonal_gap [Nonempty ι] (k : ℕ) [NeZero k]
    (a b : ι → ℂ) (h : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) <
      orbitDist (diagonal a) (diagonal b)) (L : ℕ) (hL : 0 < L) (u v : ι → Fin L) :
    ∃ (p q : ι → ℤ × ℤ) (r : ℕ),
      (∀ i, (p i).1 % (L : ℤ) = ((u i).val : ℤ)) ∧
      (∀ i, (q i).1 % (L : ℤ) = ((v i).val : ℤ)) ∧
      orbitDist (amplify k (diagonal (gaussianSite ∘ p)))
      (amplify k (diagonal (gaussianSite ∘ q))) ≤ r ∧ (r : ℝ) <
        orbitDist (diagonal (gaussianSite ∘ p)) (diagonal (gaussianSite ∘ q)) := by
  obtain ⟨p,q,r,hp,hq,hl,hh,_⟩ := exists_gaussian_threshold_of_diagonal_gap_near k a b h L hL u v 1 (by norm_num)
  exact ⟨p,q,r,hp,hq,hl,hh⟩

open scoped ComplexOrder

/-- The finite Gram inequality for a candidate fit at radius `r`. -/
def gramFit (a b : ι → ℂ) (r : ℕ) (U : Mat ι) : Prop :=
  (algebraMap ℝ (Mat ι) ((r : ℝ) ^ 2) -
    (spectralResidual a b U)ᴴ * spectralResidual a b U).PosSemidef

private theorem gramFit_iff (a b : ι → ℂ) (r : ℕ) (U : Mat ι) :
    gramFit a b r U ↔ ‖spectralResidual a b U‖ ≤ (r : ℝ) := by
  open scoped MatrixOrder in
  rw [gramFit, ← Matrix.le_iff, ← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg,
    Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg r)]

/-- At an integer radius the diagonal orbit bound is equivalent to a unitary Gram certificate. -/
theorem diagonal_fit_iff [Nonempty ι] (a b : ι → ℂ) (r : ℕ) :
    orbitDist (diagonal a) (diagonal b) ≤ (r : ℝ) ↔
      ∃ U : unitaryGroup ι ℂ, gramFit a b r U := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
    exact ⟨U, (gramFit_iff ..).mpr (by rw [spectralResidual_eq, norm_intertwiner, ← hU]; exact h)⟩
  · rintro ⟨U, hU⟩
    have h := (gramFit_iff ..).mp hU
    rw [spectralResidual_eq, norm_intertwiner] at h
    exact (orbitDist_le _ _ U).trans h

private theorem labels_injective {n : ℕ} (p q : Fin n → ℤ × ℤ)
    (e : Fin n ⊕ Fin n ≃ Fin (n + n))
    (hp : ∀ i, (p i).1 % ((n + n : ℕ) : ℤ) = ((e (.inl i)).val : ℤ))
    (hq : ∀ i, (q i).1 % ((n + n : ℕ) : ℤ) = ((e (.inr i)).val : ℤ)) :
    Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) := by
  have tag (x : Fin n ⊕ Fin n) :
      Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q) x % ((n + n : ℕ) : ℤ) = ((e x).val : ℤ) := by
    cases x with
    | inl i => exact hp i
    | inr i => exact hq i
  intro x y h
  apply e.injective
  apply Fin.ext
  exact_mod_cast (tag x).symm.trans ((congrArg (fun z : ℤ ↦ z % ((n + n : ℕ) : ℤ)) h).trans (tag y))

/-- In each pair of dimensions the full normal-matrix statement is equivalent to
descent of a positive semidefinite Gram inequality on Gaussian integer spectra
with all real coordinates pairwise distinct across the two lists. -/
theorem normal_amplification_iff_integer_gram {n k : ℕ} [NeZero n] [NeZero k] :
    (∀ A B : Mat (Fin n), IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B) = orbitDist A B) ↔
    ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ), Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let a := gaussianSite ∘ p; let b := gaussianSite ∘ q
      (∃ W : unitaryGroup (Fin n × Fin k) ℂ, gramFit (a ∘ Prod.fst) (b ∘ Prod.fst) r (W : Mat (Fin n × Fin k))) →
        ∃ U : unitaryGroup (Fin n) ℂ, gramFit a b r U := by
  constructor
  · intro h p q r _
    dsimp only
    rintro ⟨W, hW⟩
    obtain ⟨U, hU⟩ := normal_amplification_iff_diagonal_descent.mp h
      (gaussianSite ∘ p) (gaussianSite ∘ q) W
    exact ⟨U, (gramFit_iff ..).mpr (hU.trans ((gramFit_iff ..).mp hW))⟩
  · intro h A B hA hB
    obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
    obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
    change A = Unitary.conjStarAlgAut ℂ _ P (diagonal a) at hP
    change B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b) at hQ
    rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
    refine le_antisymm (orbitDist_amplify_le ..) ?_
    by_contra! hgap
    let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
    have hn := NeZero.pos n
    obtain ⟨p, q, r, hp, hq, hl, hu⟩ := exists_gaussian_threshold_of_diagonal_gap k a b hgap
      (n + n) (by omega) (e ∘ Sum.inl) (e ∘ Sum.inr)
    rw [amplify_diagonal, amplify_diagonal] at hl
    exact hu.not_ge <| (diagonal_fit_iff ..).mpr (h p q r (labels_injective p q e hp hq) ((diagonal_fit_iff ..).mp hl))

/-- A strict amplified fit gives each input site a strict neighbor. -/
theorem exists_near_of_amplified_fit [Nonempty ι] (k : ℕ) [NeZero k]
    (a b : ι → ℂ) {r : ℝ} (hfit : orbitDist (amplify k (diagonal a))
      (amplify k (diagonal b)) < r) (i : ι) : ∃ j, ‖a i - b j‖ < r := by
  by_contra! h
  have hc := diagonal_disk_count k a b {i} ∅ (a i) (R := 0) (by simp)
    (by intro j hj; simp [Finset.mem_singleton.mp hj])
    (fun j _ ↦ by simpa [norm_sub_rev (b j) (a i)] using h j) hfit
  simp at hc

private theorem rectangle_support [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ)
    (s t : Finset ι) {r : ℝ} (hfit : orbitDist (amplify k (diagonal a))
      (amplify k (diagonal b)) < r) (hsz : Fintype.card ι < s.card + t.card)
    (hfar : ∀ i ∈ s, ∀ j ∈ t, r ≤ ‖a i - b j‖) :
    1 < (s.image a).card ∧ t.card < Fintype.card ι := by
  classical
  have ht := Finset.card_le_univ t
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hdiff : ∃ i ∈ s, a i ≠ a i₀ := by
    by_contra! heq
    have hc := diagonal_disk_count k a b s tᶜ (a i₀) (R := 0) (by simp)
      (fun i hi ↦ by simp [heq i hi])
      (fun j hj ↦ by
        have hjt : j ∈ t := by simpa using hj
        simpa only [zero_add, norm_sub_rev (b j) (a i₀)] using hfar i₀ hi₀ j hjt) hfit
    have := t.card_add_card_compl
    omega
  obtain ⟨i, hi, hne⟩ := hdiff
  obtain ⟨j, hj⟩ := exists_near_of_amplified_fit k a b hfit i₀
  exact ⟨Finset.one_lt_card.mpr ⟨a i, Finset.mem_image_of_mem _ hi, a i₀,
      Finset.mem_image_of_mem _ hi₀, hne⟩,
    Finset.card_lt_univ_of_notMem (fun hjt ↦ hj.not_ge (hfar i₀ hi₀ j hjt))⟩

/-- Every strict gain forces a deficient Hall rectangle. Each side of the rectangle
contains at least two distinct eigenvalues and omits at least one index. -/
theorem hall_rectangle_of_strict_fit [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ) {r : ℝ}
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r)
    (hunfit : r ≤ orbitDist (diagonal a) (diagonal b)) :
    ∃ s t : Finset ι, Fintype.card ι < s.card + t.card ∧
      (∀ i ∈ s, ∀ j ∈ t, r ≤ ‖a i - b j‖) ∧
      1 < (s.image a).card ∧ 1 < (t.image b).card ∧
      s.card < Fintype.card ι ∧ t.card < Fintype.card ι := by
  classical
  let N (i : ι) := Finset.univ.filter fun j ↦ ‖a i - b j‖ < r
  have deficient : ∃ s : Finset ι, (s.biUnion N).card < s.card := by
    by_contra! hall
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
    let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
    have hσ (i : ι) : ‖a i - b (σ i)‖ < r := (Finset.mem_filter.mp (hm i)).2
    have hr := (norm_nonneg _).trans_lt (hσ (Classical.arbitrary ι))
    exact hunfit.not_gt ((orbitDist_diagonal_match a b σ).trans_lt ((pi_norm_lt_iff hr).mpr hσ))
  obtain ⟨s, hs⟩ := deficient
  let t := (s.biUnion N)ᶜ
  have hsz : Fintype.card ι < s.card + t.card := by
    have := (s.biUnion N).card_add_card_compl
    dsimp [t]
    omega
  have hfar (i) (hi : i ∈ s) (j) (hj : j ∈ t) : r ≤ ‖a i - b j‖ := by
    apply le_of_not_gt
    exact fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  have hx := rectangle_support k a b s t hfit hsz hfar
  rw [orbitDist_comm] at hfit
  have hy := rectangle_support k b a t s hfit (by omega)
    (fun j hj i hi ↦ by simpa [norm_sub_rev (b j) (a i)] using hfar i hi j hj)
  exact ⟨s, t, hsz, hfar, hx.1, hy.1, hy.2, hx.2⟩

/-- The Hall obstruction at any threshold strictly between the two distances. -/
theorem hall_rectangle_of_gap [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ) {r : ℝ}
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ s t : Finset ι, Fintype.card ι < s.card + t.card ∧
      (∀ i ∈ s, ∀ j ∈ t, r ≤ ‖a i - b j‖) ∧
      1 < (s.image a).card ∧ 1 < (t.image b).card ∧
      s.card < Fintype.card ι ∧ t.card < Fintype.card ι :=
  hall_rectangle_of_strict_fit k a b hfit hunfit.le

/-- In order three a strict amplified fit yields a forbidden two-by-two square
and four strict cross matches, up to and including the one-copy distance. -/
theorem order_three_hall_shape_at (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) {r : ℝ}
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r)
    (hunfit : r ≤ orbitDist (diagonal a) (diagonal b)) :
    ∃ i₀ j₀ : Fin 3, (∀ i ≠ i₀, ∀ j ≠ j₀, r ≤ ‖a i - b j‖) ∧
      (∀ i ≠ i₀, ‖a i - b j₀‖ < r) ∧ (∀ j ≠ j₀, ‖a i₀ - b j‖ < r) := by
  classical
  obtain ⟨s, t, hsz, hfar, _, _, hs, ht⟩ := hall_rectangle_of_strict_fit k a b hfit hunfit
  simp only [Fintype.card_fin] at hsz hs ht
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (show sᶜ.card = 1 by rw [Finset.card_compl]; simp; omega)
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (show tᶜ.card = 1 by rw [Finset.card_compl]; simp; omega)
  have hsm (i) : i ∈ s ↔ i ≠ i₀ := by
    have := Finset.ext_iff.mp hi₀ i
    simpa using not_congr this
  have htm (j) : j ∈ t ↔ j ≠ j₀ := by
    have := Finset.ext_iff.mp hj₀ j
    simpa using not_congr this
  refine ⟨i₀, j₀, fun i hi j hj ↦ hfar i ((hsm i).mpr hi) j ((htm j).mpr hj), ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj⟩ := exists_near_of_amplified_fit k a b hfit i
    have heq : j = j₀ := by
      by_contra hne
      exact hj.not_ge (hfar i ((hsm i).mpr hi) j ((htm j).mpr hne))
    rwa [← heq]
  · intro j hj
    rw [orbitDist_comm] at hfit
    obtain ⟨i, hi⟩ := exists_near_of_amplified_fit k b a hfit j
    rw [norm_sub_rev] at hi
    have heq : i = i₀ := by
      by_contra hne
      exact hi.not_ge (hfar i ((hsm i).mpr hne) j ((htm j).mpr hj))
    rwa [← heq]

/-- In order three a putative gain forces four forbidden entries in a
two-by-two rectangle, and the four cross entries must be strict matches. -/
theorem order_three_hall_shape (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) {r : ℝ}
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ i₀ j₀ : Fin 3, (∀ i ≠ i₀, ∀ j ≠ j₀, r ≤ ‖a i - b j‖) ∧
      (∀ i ≠ i₀, ‖a i - b j₀‖ < r) ∧ (∀ j ≠ j₀, ‖a i₀ - b j‖ < r) :=
  order_three_hall_shape_at k a b hfit hunfit.le

/-- The integral Gram criterion for the exact quantified statement of Question 5.4. -/
theorem question_iff_integer_gram : (type_of% unitary_orbit_amplification) ↔
    ∀ n ≥ 3, ∀ k ≥ 2, ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let a := gaussianSite ∘ p
      let b := gaussianSite ∘ q
      (∃ W : unitaryGroup (Fin n × Fin k) ℂ, gramFit (a ∘ Prod.fst) (b ∘ Prod.fst) r W.val) →
        ∃ U : unitaryGroup (Fin n) ℂ, gramFit a b r U.val := by
  constructor <;> intro h n hn k hk
  · let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨by omega⟩
    exact normal_amplification_iff_integer_gram.mp (h n hn k hk)
  · let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨by omega⟩
    exact normal_amplification_iff_integer_gram.mpr (h n hn k hk)

/-- A strict gain supplies a scalar contraction of norm one on a deficient Hall
rectangle. Every one of its permitted positions has spectral gap at least `r`,
while its full residual has norm strictly below `r`. -/
theorem rectangle_contraction_of_gap [Nonempty ι] (k : ℕ) [NeZero k] (a b : ι → ℂ) {r : ℝ}
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ (s t : Finset ι) (Z : Mat ι), Fintype.card ι < s.card + t.card ∧
      (∀ i ∈ s, ∀ j ∈ t, r ≤ ‖a i - b j‖) ∧ ‖Z‖ = 1 ∧
      (∀ i j, i ∉ t ∨ j ∉ s → Z i j = 0) ∧ ‖spectralResidual a b Z‖ < r := by
  obtain ⟨s, t, hsz, hfar, _⟩ := hall_rectangle_of_gap k a b hfit hunfit
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  rw [hW, ← norm_intertwiner, amplify_diagonal, amplify_diagonal] at hfit
  obtain ⟨Z, hZ, hz, hres⟩ := Matrix.exists_rectangle_compression a b W s t hsz
  exact ⟨s, t, Z, hsz, hfar, hZ, hz, (spectralResidual_eq a b Z) ▸ (hres.trans_lt hfit)⟩

private theorem residual_swap (A B : Mat ι) (W : unitaryGroup ι ℂ) :
    ‖A * (star W).val - (star W).val * B‖ = ‖B * W.val - W.val * A‖ := by
  have h₁ : (star W).val * W.val = 1 := W.property.1
  have h₂ : W.val * (star W).val = 1 := W.property.2
  calc
    _ = ‖W.val * (A * (star W).val - (star W).val * B) * W.val‖ := by
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    _ = ‖W.val * A - B * W.val‖ := by
      rw [mul_sub, sub_mul, ← mul_assoc W.val (star W).val B, h₂, one_mul,
        mul_assoc, mul_assoc A, h₁, mul_one]
    _ = _ := norm_sub_rev _ _

/-- For an order-three unitary beating the one-copy distance, every transition block
crossing the forbidden two-by-two rectangle is invertible, for arbitrary copy count. -/
theorem order_three_invertible_arms (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) {r : ℝ}
    (hw : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ i₀ j₀ : Fin 3, (∀ i ≠ i₀, ∀ j ≠ j₀, r ≤ ‖a i - b j‖) ∧
      (∀ i ≠ i₀, IsUnit (W.val.submatrix (Prod.mk j₀) (Prod.mk i))) ∧
      (∀ j ≠ j₀, IsUnit (W.val.submatrix (Prod.mk j) (Prod.mk i₀))) := by
  rw [spectralResidual_eq] at hw
  have hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < r := by
    apply (orbitDist_le _ _ W).trans_lt
    rwa [← norm_intertwiner, amplify_diagonal, amplify_diagonal]
  obtain ⟨i₀, j₀, hfar, _, _⟩ := order_three_hall_shape k a b hfit hunfit
  refine ⟨i₀, j₀, hfar, ?_, ?_⟩
  · exact fun i hi ↦ Matrix.isUnit_block_of_unique_neighbor a b W i j₀
      (fun j hj ↦ by simpa only [norm_sub_rev (b j) (a i)] using hfar i hi j hj) hw
  · intro j hj
    have hrev := (residual_swap (diagonal (a ∘ Prod.fst)) (diagonal (b ∘ Prod.fst)) W).trans_lt hw
    have hU := Matrix.isUnit_block_of_unique_neighbor b a (star W) j i₀
      (fun i hi ↦ hfar i hi j hj) hrev
    exact (Matrix.isUnit_conjTranspose _).mp hU


end UnitaryOrbitAmplification
