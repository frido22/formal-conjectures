/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent

/-! # Gaussian counterexamples with distinct cross distances -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

private def tagSite (L t : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((L : ℤ)*p.1+t, (L : ℤ)*p.2)

private def gapTag {n : ℕ} (u : Fin n × Fin n) : ℤ :=
  (n : ℤ) * (u.2.val+1) - u.1.val

private theorem gapTag_bounds {n : ℕ} (u : Fin n × Fin n) :
    0 < gapTag u ∧ gapTag u ≤ (n : ℤ)^2 := by
  have hx : (u.1.val : ℤ) < n := by exact_mod_cast u.1.isLt
  have hy : (u.2.val : ℤ)+1 ≤ n := by exact_mod_cast u.2.isLt
  have h₁ := mul_le_mul_of_nonneg_left hy (show (0 : ℤ) ≤ n by positivity)
  have h₂ : (0 : ℤ) ≤ n*u.2.val := by positivity
  dsimp [gapTag]
  constructor <;> nlinarith

private theorem gapTag_injective {n : ℕ} : Function.Injective (gapTag (n := n)) := by
  suffices hs : ∀ (x y : Fin n × Fin n), x.2 < y.2 → gapTag x < gapTag y by
    intro x y h
    have hj : x.2 = y.2 := le_antisymm (le_of_not_gt fun h' ↦ (hs y x h').ne h.symm)
      (le_of_not_gt fun h' ↦ (hs x y h').ne h)
    refine Prod.ext (Fin.ext ?_) hj
    simpa only [gapTag, hj, sub_right_inj, Nat.cast_inj] using h
  intro x y h
  have hj : (x.2.val : ℤ)+1 ≤ (y.2.val : ℤ) := by exact_mod_cast h
  have hy : (y.1.val : ℤ) < n := by exact_mod_cast y.1.isLt
  have H := mul_le_mul_of_nonneg_left hj (show (0:ℤ) ≤ n by positivity)
  dsimp [gapTag]
  nlinarith

private theorem tag_coordinate (L t : ℕ) (p : ℤ × ℤ) (ht : t < L) :
    (tagSite L t p).1 % L = t := by
  change ((L : ℤ)*p.1 + t) % L = t
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]

private def squaredDistance (p q : ℤ × ℤ) := (p.1-q.1)^2+(p.2-q.2)^2

private theorem squaredDistance_tag (L s t : ℕ) (p q : ℤ × ℤ) :
    squaredDistance (tagSite L s p) (tagSite L t q) % L = (((t : ℤ)-s)^2) % L := by
  have h : squaredDistance (tagSite L s p) (tagSite L t q) =
      ((t : ℤ)-s)^2 + (L : ℤ) *
        ((L : ℤ)*((p.1-q.1)^2+(p.2-q.2)^2) + 2*(p.1-q.1)*(s-t : ℤ)) := by
    dsimp [squaredDistance, tagSite]
    ring
  rw [h, Int.add_mul_emod_self_left]

private theorem square_tag_mod (L s t : ℕ) (ht : t ^ 2 < L) :
    ((L * s + t : ℕ) : ℤ) ^ 2 % L = (t : ℤ) ^ 2 := by
  push_cast
  have h : ((L : ℤ) * s + t) ^ 2 = (t : ℤ) ^ 2 + L * (((L : ℤ) * s + 2 * t) * s) := by ring
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (sq_nonneg _) (by exact_mod_cast ht)]

private theorem squaredDistance_norm (p q : ℤ × ℤ) :
    (squaredDistance p q : ℝ) = ‖gaussianSite p-gaussianSite q‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [squaredDistance, gaussianSite, pow_two]

private theorem tag_norm {n L E : ℕ} (p : Fin n → ℤ × ℤ) (s : Fin n → ℕ) (he : ∀ i, s i ≤ E) :
    ‖diagonal (fun i ↦ gaussianSite (tagSite L (s i) (p i))) -
      (L : ℂ) • diagonal (gaussianSite ∘ p)‖ ≤ (E : ℝ) := by
  have h (i) : gaussianSite (tagSite L (s i) (p i)) = (L : ℂ)*gaussianSite (p i) + s i := by
    apply Complex.ext <;> simp [gaussianSite, tagSite, Complex.mul_re, Complex.mul_im]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖gaussianSite (tagSite L (s i) (p i)) - (L : ℂ)*gaussianSite (p i)‖ ≤ E
  rw [h, add_sub_cancel_left, Complex.norm_natCast]
  exact_mod_cast he i

/-- Every strict gain persists in the same dimensions for Gaussian integers
with globally distinct real coordinates, pairwise distinct cross distances and
an integer threshold strictly between the amplified and one-copy distances
that avoids all scalar cross distances. The relative perturbation of the original spectra may be arbitrarily small. -/
theorem exists_generic_gaussian_threshold_near {n : ℕ} [NeZero n] (k : ℕ) [NeZero k]
    (a b : Fin n → ℂ) (hgap : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) <
      orbitDist (diagonal a) (diagonal b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P Q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ P) (Prod.fst ∘ Q)) ∧
      Function.Injective (fun h : Fin n × Fin n ↦ ‖gaussianSite (P h.1)-gaussianSite (Q h.2)‖) ∧
      orbitDist (amplify k (diagonal (gaussianSite ∘ P))) (amplify k (diagonal (gaussianSite ∘ Q))) < r ∧
      (r : ℝ) < orbitDist (diagonal (gaussianSite ∘ P)) (diagonal (gaussianSite ∘ Q)) ∧
      (∀ i j, ‖gaussianSite (P i) - gaussianSite (Q j)‖ ≠ r) ∧
      ∃ m : ℕ, 0 < m ∧ ‖(m : ℂ) • diagonal a - diagonal (gaussianSite ∘ P)‖ +
        ‖(m : ℂ) • diagonal b - diagonal (gaussianSite ∘ Q)‖ < (m : ℝ)*ε := by
  obtain ⟨p,q,s,_,_,hlow,hhigh,m,hm,hnear⟩ := exists_gaussian_threshold_of_diagonal_gap_near k a b hgap
    1 (by decide) (fun _ ↦ 0) (fun _ ↦ 0) (ε/2) (by positivity)
  let A := diagonal (gaussianSite ∘ p)
  let B := diagonal (gaussianSite ∘ q)
  let d := orbitDist A B
  let E := n*n+1
  have hpos : 0 < d-s := sub_pos.mpr hhigh
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max ((2*(E : ℝ)+1)^2) ((4*E+1)/(d-s))) ((4*E+1)/((m : ℝ)*ε)))
  have hbase := (le_max_left _ _).trans_lt hL
  have hwidth := (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hbase)
  have hthreshold : (2*E+1)^2 < L := by exact_mod_cast (le_max_left _ _).trans_lt hbase
  have hlarge : E^2 < L := (Nat.pow_le_pow_left (by omega) 2).trans_lt hthreshold
  have hE : E < L := (Nat.le_self_pow (by decide : 2 ≠ 0) E).trans_lt hlarge
  let u (i : Fin n) := i.val
  let v (j : Fin n) := n*(j.val+1)
  have hu (i) : u i ≤ E := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) n
    dsimp only [u, E]
    rw [pow_two] at this
    omega
  have hv (j) : v j ≤ E :=
    (Nat.mul_le_mul_left n j.isLt).trans (Nat.le_succ _)
  let P (i) := tagSite L (u i) (p i)
  let Q (j) := tagSite L (v j) (q j)
  let A' := diagonal (gaussianSite ∘ P)
  let B' := diagonal (gaussianSite ∘ Q)
  have hA : ‖A' - (L : ℂ) • A‖ ≤ E := tag_norm p u hu
  have hB : ‖B' - (L : ℂ) • B‖ ≤ E := tag_norm q v hv
  have h₁ := orbitDist_perturb_le ((L : ℂ) • A) ((L : ℂ) • B) A' B'
  rw [orbitDist_smul, Complex.norm_natCast, norm_sub_rev _ A', norm_sub_rev _ B'] at h₁
  have h₂ := orbitDist_perturb_le (amplify k A') (amplify k B')
    (amplify k ((L : ℂ) • A)) (amplify k ((L : ℂ) • B))
  rw [← map_sub, ← map_sub, norm_amplify, norm_amplify, map_smul, map_smul,
    orbitDist_smul, Complex.norm_natCast] at h₂
  change orbitDist (amplify k A) (amplify k B) ≤ s at hlow
  have hscale := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ L by positivity)
  change (L : ℝ)*d ≤ _ at h₁
  have he (x : Fin n × Fin n) : squaredDistance (P x.1) (Q x.2) % L = (gapTag x)^2 := by
    rw [show squaredDistance (P x.1) (Q x.2) % (L : ℤ) =
      (((v x.2 : ℤ) - u x.1)^2) % L from squaredDistance_tag ..]
    have htag : ((v x.2 : ℤ)-u x.1) = gapTag x := by simp [gapTag, u, v]
    rw [htag]
    apply Int.emod_eq_of_lt (sq_nonneg _)
    have hE' : (gapTag x) ≤ E := by
      exact (gapTag_bounds x).2.trans (by dsimp [E]; nlinarith)
    exact (pow_le_pow_left₀ (gapTag_bounds x).1.le hE' 2).trans_lt (by exact_mod_cast hlarge)
  refine ⟨P, Q, L*s+(2*E+1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh (i : Fin n ⊕ Fin n) :
        Sum.elim (Prod.fst ∘ P) (Prod.fst ∘ Q) i % (L : ℤ) = (Sum.elim u v i : ℕ) := by
      cases i with
      | inl i => exact tag_coordinate L _ _ ((hu i).trans_lt hE)
      | inr j => exact tag_coordinate L _ _ ((hv j).trans_lt hE)
    intro x y h
    have ht : Sum.elim u v x = Sum.elim u v y := by
      exact_mod_cast (hh x).symm.trans ((congrArg (· % (L : ℤ)) h).trans (hh y))
    have hnv (j) : n ≤ v j := by
      change n ≤ n*(j.val+1)
      exact Nat.le_mul_of_pos_right _ (by positivity)
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (Fin.ext ht)
    · exact ((i.isLt.trans_le (hnv j')).ne ht).elim
    · exact ((i'.isLt.trans_le (hnv j)).ne ht.symm).elim
    · apply congrArg Sum.inr
      apply Fin.ext
      change n*(j.val+1) = n*(j'.val+1) at ht
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (NeZero.pos n) ht)
  · intro x y h
    have hsq : squaredDistance (P x.1) (Q x.2) = squaredDistance (P y.1) (Q y.2) := by
      apply Int.cast_injective (α := ℝ)
      rw [squaredDistance_norm, squaredDistance_norm]
      exact congrArg (· ^ 2) h
    apply gapTag_injective
    apply (sq_eq_sq₀ (gapTag_bounds x).1.le (gapTag_bounds y).1.le).mp
    exact (he x).symm.trans ((congrArg (· % (L : ℤ)) hsq).trans (he y))
  · change orbitDist (amplify k A') (amplify k B') < _
    push_cast
    linarith only [h₂, hscale, hA, hB]
  · change _ < orbitDist A' B'
    push_cast
    linarith only [h₁, hwidth, hA, hB]
  · intro i j h
    have hsq : squaredDistance (P i) (Q j) = ((L*s+(2*E+1) : ℕ) : ℤ)^2 := by
      apply Int.cast_injective (α := ℝ)
      rw [squaredDistance_norm, h, Int.cast_pow, Int.cast_natCast]
    have heq := (he (i, j)).symm.trans <|
      (congrArg (· % (L : ℤ)) hsq).trans (square_tag_mod L s _ hthreshold)
    have htag := (sq_eq_sq₀ (gapTag_bounds (i, j)).1.le (by positivity)).mp heq
    have hbound := (gapTag_bounds (i, j)).2
    dsimp [E] at htag
    nlinarith
  · have hpert (V T V' : Matrix (Fin n) (Fin n) ℂ) (hV : ‖V' - (L : ℂ) • T‖ ≤ E) :
        ‖((L*m : ℕ) : ℂ) • V - V'‖ ≤ (L : ℝ) * ‖(m : ℂ) • V - T‖ + E := by
      rw [Nat.cast_mul, ← smul_smul]
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((L : ℂ) • T) _).trans ?_
      rw [← smul_sub, norm_smul, Complex.norm_natCast, norm_sub_rev _ V']
      exact add_le_add le_rfl hV
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le E).trans_lt hE
    have hbudget := (div_lt_iff₀ (mul_pos (by exact_mod_cast hm : (0 : ℝ) < m) hε)).mp ((le_max_right _ _).trans_lt hL)
    have hsmall := mul_lt_mul_of_pos_left hnear hLpos
    refine ⟨L*m, Nat.mul_pos (by exact_mod_cast hLpos) hm, ?_⟩
    have hpa := hpert (diagonal a) A A' hA
    have hpb := hpert (diagonal b) B B' hB
    change (L : ℝ) * (‖(m : ℂ) • diagonal a - A‖ + ‖(m : ℂ) • diagonal b - B‖) < _ at hsmall
    change ‖_ - A'‖ + ‖_ - B'‖ < _
    push_cast at hpa hpb ⊢
    nlinarith only [hpa, hpb, hsmall, hbudget]

/-- Every strict gain persists in the same dimensions for Gaussian integers
with globally distinct real coordinates, pairwise distinct cross distances and
an integer threshold strictly between the amplified and one-copy distances
that avoids all scalar cross distances. -/
theorem exists_generic_gaussian_threshold {n : ℕ} [NeZero n] (k : ℕ) [NeZero k]
    (a b : Fin n → ℂ) (hgap : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) <
      orbitDist (diagonal a) (diagonal b)) :
    ∃ (P Q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ P) (Prod.fst ∘ Q)) ∧
      Function.Injective (fun h : Fin n × Fin n ↦ ‖gaussianSite (P h.1)-gaussianSite (Q h.2)‖) ∧
      orbitDist (amplify k (diagonal (gaussianSite ∘ P))) (amplify k (diagonal (gaussianSite ∘ Q))) < r ∧
      (r : ℝ) < orbitDist (diagonal (gaussianSite ∘ P)) (diagonal (gaussianSite ∘ Q)) ∧
      ∀ i j, ‖gaussianSite (P i) - gaussianSite (Q j)‖ ≠ r := by
  obtain ⟨p,q,r,hp,hd,hl,hh,hs,_⟩ := exists_generic_gaussian_threshold_near k a b hgap 1 (by norm_num)
  exact ⟨p,q,r,hp,hd,hl,hh,hs⟩

/-- With distinct cross distances, every optimal matching uses the same unique
edge at its bottleneck cost. -/
theorem exists_common_bottleneck_edge {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℂ) (hinj : Function.Injective (fun e : I × I ↦ ‖a e.1 - b e.2‖)) :
    ∃ u : I × I,
      (∃ σ : Equiv.Perm I, ∀ i, ‖a i - b (σ i)‖ ≤ ‖a u.1 - b u.2‖) ∧
      (∀ σ : Equiv.Perm I, ∃ i, ‖a u.1 - b u.2‖ ≤ ‖a i - b (σ i)‖) ∧
      (∀ σ : Equiv.Perm I, (∀ i, ‖a i - b (σ i)‖ ≤ ‖a u.1 - b u.2‖) → σ u.1 = u.2) ∧
      ∀ e : I × I, ‖a e.1 - b e.2‖ = ‖a u.1 - b u.2‖ → e = u := by
  classical
  let c (σ : Equiv.Perm I) := ‖fun i ↦ a i - b (σ i)‖
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  have hmax (τ : Equiv.Perm I) : ∃ i, c τ = ‖a i - b (τ i)‖ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun j ↦ ‖a j - b (τ j)‖) Finset.univ_nonempty
    refine ⟨i, le_antisymm ?_ (norm_le_pi_norm (fun j ↦ a j - b (τ j)) i)⟩
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j ↦ hi j (Finset.mem_univ j))
  obtain ⟨i, hi⟩ := hmax σ
  let u : I × I := (i, σ i)
  have hmin (τ : Equiv.Perm I) : ∃ j, ‖a u.1 - b u.2‖ ≤ ‖a j - b (τ j)‖ := by
    obtain ⟨j, hj⟩ := hmax τ
    exact ⟨j, hi.symm.le.trans ((hσ τ (Finset.mem_univ τ)).trans hj.le)⟩
  refine ⟨u, ⟨σ, fun j ↦ (norm_le_pi_norm (fun m ↦ a m - b (σ m)) j).trans hi.le⟩,
    hmin, ?_, fun e he ↦ hinj he⟩
  intro τ hτ
  obtain ⟨j, hj⟩ := hmin τ
  have he : (j, τ j) = u := hinj (le_antisymm (hτ j) hj)
  exact (congrArg τ (congrArg Prod.fst he).symm).trans (congrArg Prod.snd he)

/-- The normal amplification question in fixed dimensions is equivalent to
Gram descent for generic Gaussian inputs at integer thresholds away from every
cross distance. -/
theorem normal_amplification_iff_generic_integer_gram {n k : ℕ} [NeZero n] [NeZero k] :
    (∀ A B : Matrix (Fin n) (Fin n) ℂ, IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B) = orbitDist A B) ↔
    ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ), Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let a := gaussianSite ∘ p
      let b := gaussianSite ∘ q
      Function.Injective (fun e : Fin n × Fin n ↦ ‖a e.1 - b e.2‖) →
      (∀ i j, ‖a i - b j‖ ≠ r) →
      (∃ W : unitaryGroup (Fin n × Fin k) ℂ, gramFit (a ∘ Prod.fst) (b ∘ Prod.fst) r W.val) →
        ∃ U : unitaryGroup (Fin n) ℂ, gramFit a b r U.val := by
  constructor
  · intro h p q r hcoord
    dsimp only
    intro _ _
    exact normal_amplification_iff_integer_gram.mp h p q r hcoord
  · intro h A B hA hB
    obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
    obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
    change A = Unitary.conjStarAlgAut ℂ _ P (diagonal a) at hP
    change B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b) at hQ
    rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
    refine le_antisymm (orbitDist_amplify_le ..) ?_
    by_contra! hgap
    obtain ⟨p, q, r, hcoord, hinj, hlo, hhi, hsep⟩ := exists_generic_gaussian_threshold k a b hgap
    rw [amplify_diagonal, amplify_diagonal] at hlo
    exact hhi.not_ge <| (diagonal_fit_iff ..).mpr <|
      h p q r hcoord hinj hsep ((diagonal_fit_iff ..).mp hlo.le)

/-- The generic integer Gram criterion for the full quantified conjecture. -/
theorem question_iff_generic_integer_gram : (type_of% unitary_orbit_amplification) ↔
    ∀ n ≥ 3, ∀ k ≥ 2, ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let a := gaussianSite ∘ p
      let b := gaussianSite ∘ q
      Function.Injective (fun e : Fin n × Fin n ↦ ‖a e.1 - b e.2‖) →
      (∀ i j, ‖a i - b j‖ ≠ r) →
      (∃ W : unitaryGroup (Fin n × Fin k) ℂ, gramFit (a ∘ Prod.fst) (b ∘ Prod.fst) r W.val) →
        ∃ U : unitaryGroup (Fin n) ℂ, gramFit a b r U.val := by
  constructor <;> intro h n hn k hk
  · let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨by omega⟩
    exact normal_amplification_iff_generic_integer_gram.mp (h n hn k hk)
  · let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero k := ⟨by omega⟩
    exact normal_amplification_iff_generic_integer_gram.mpr (h n hn k hk)

end UnitaryOrbitAmplification
