/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Multiplicity
public import AmplificationProof.RankTwoResidual
public import Mathlib.Topology.Order.IntermediateValue

/-! # Spectral matching along a straight segment of normal matrices -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Set
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem match_separated_disks (a b : I → ℂ) {r : ℝ}
    (hfit : orbitDist (diagonal a) (diagonal b) < r)
    (hsep : ∀ i j, a i ≠ a j → 2*r ≤ ‖a i-a j‖) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i - b (σ i)‖ < r := by
  classical
  have emb (z : ℂ) : Nonempty ({i // a i = z} ↪ {j // ‖b j-z‖ < r}) := by
    apply Function.Embedding.nonempty_iff_card_le.mpr
    simp only [Fintype.card_subtype]
    exact diagonal_disk_count 1 a b _ _ z (R := 0) (by simp)
      (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
      (fun j hj ↦ by simpa using hj)
      ((orbitDist_amplify_le 1 _ _).trans_lt hfit)
  let E (z : ℂ) := (emb z).some
  let f (i : I) := (E (a i) ⟨i, rfl⟩).val
  have hf (i) : ‖b (f i)-a i‖ < r := (E (a i) ⟨i,rfl⟩).property
  have hij : Function.Injective f := by
    intro i j h
    have hab : a i = a j := by
      by_contra hne
      have ht := norm_sub_le_norm_sub_add_norm_sub (a i) (b (f i)) (a j)
      rw [norm_sub_rev (a i) (b (f i)), h] at ht
      linarith [hf j, h ▸ hf i, hsep i j hne]
    have align (k : I) (z : ℂ) (hz : a k = z) : f k = (E z ⟨k,hz⟩).val := by subst z; rfl
    rw [align j (a i) hab.symm] at h
    exact congrArg Subtype.val ((E (a i)).injective (Subtype.ext h))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hij),
    fun i ↦ by simpa only [Equiv.ofBijective_apply, norm_sub_rev (a i)] using hf i⟩

private noncomputable def bestMatch (a b : I → ℂ) : Equiv.Perm I :=
  (Finite.exists_min fun σ : Equiv.Perm I ↦ ‖fun i ↦ a i-b (σ i)‖).choose

private noncomputable def matchDist (a b : I → ℂ) : ℝ := ‖fun i ↦ a i-b (bestMatch a b i)‖

omit [DecidableEq I] [Nonempty I] in
private theorem matchDist_le (a b : I → ℂ) (σ : Equiv.Perm I) :
    matchDist a b ≤ ‖fun i ↦ a i-b (σ i)‖ :=
  (Finite.exists_min fun τ : Equiv.Perm I ↦ ‖fun i ↦ a i-b (τ i)‖).choose_spec σ

omit [DecidableEq I] [Nonempty I] in
private theorem le_matchDist (a b : I → ℂ) (i : I) : ‖a i-b (bestMatch a b i)‖ ≤ matchDist a b :=
  norm_le_pi_norm (fun j ↦ a j-b (bestMatch a b j)) i

omit [DecidableEq I] [Nonempty I] in
private theorem matchDist_change (a b c : I → ℂ) : |matchDist a b-matchDist a c| ≤ matchDist b c := by
  let σ := bestMatch a b
  let τ := bestMatch b c
  let ρ := bestMatch a c
  have hn (x y : I → ℂ) : 0 ≤ matchDist x y := norm_nonneg _
  have h₁ := matchDist_le a c (σ.trans τ)
  have h₂ := matchDist_le a b (ρ.trans τ.symm)
  have hc : matchDist a c ≤ matchDist a b + matchDist b c := h₁.trans
    ((pi_norm_le_iff_of_nonneg (add_nonneg (hn _ _) (hn _ _))).mpr fun i ↦
      (norm_sub_le_norm_sub_add_norm_sub _ (b (σ i)) _).trans (add_le_add (le_matchDist a b i) (le_matchDist b c (σ i))))
  have hb : matchDist a b ≤ matchDist a c + matchDist b c := by
    apply h₂.trans ((pi_norm_le_iff_of_nonneg (add_nonneg (hn _ _) (hn _ _))).mpr ?_)
    intro i
    have he : ‖c (ρ i)-b (τ.symm (ρ i))‖ ≤ matchDist b c := by
      simpa only [← norm_sub_rev (b _), τ, Equiv.apply_symm_apply] using le_matchDist b c (τ.symm (ρ i))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (c (ρ i)) _).trans (add_le_add (le_matchDist a c i) he)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem local_matchDist (a : I → ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : I → ℂ) (r : ℝ), 0 ≤ r → r < δ →
      orbitDist (diagonal a) (diagonal b) ≤ r → matchDist a b ≤ r := by
  classical
  let gap (p : I × I) : ℝ := if a p.1 = a p.2 then 1 else ‖a p.1-a p.2‖/2
  obtain ⟨p, hp⟩ := Finite.exists_min gap
  have hpos : 0 < gap p := by
    dsimp [gap]; split_ifs with h
    · norm_num
    · exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by norm_num)
  refine ⟨gap p, hpos, ?_⟩
  intro b r hr hrδ hfit
  apply le_of_forall_gt_imp_ge_of_dense
  intro k hk
  obtain ⟨s, hrs, hsk⟩ := exists_between (lt_min hrδ hk)
  obtain ⟨σ, hσ⟩ := match_separated_disks a b (hfit.trans_lt hrs) (by
    intro i j h
    have hsep := hp (i,j)
    simp only [gap, h, ↓reduceIte] at hsep
    linarith [(lt_min_iff.mp hsk).1])
  exact (matchDist_le a b σ).trans (((pi_norm_le_iff_of_nonneg (hr.trans hrs.le)).mpr fun i ↦ (hσ i).le).trans
    (lt_min_iff.mp hsk).2.le)

/-- A Lipschitz path in the unitary-orbit metric on normal spectra matches its
endpoint eigenvalues within the path's Lipschitz constant. The labels along
the path can be chosen arbitrarily, including at repeated eigenvalues. -/
theorem spectral_matching_of_orbit_path (a : ℝ → I → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      orbitDist (diagonal (a s)) (diagonal (a t)) ≤ C*|t-s|) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a 0 i-a 1 (σ i)‖ ≤ C := by
  let f (t : ℝ) := matchDist (a 0) (a t)
  have hC' : 0 < C+1 := by linarith
  have bound {s t δ : ℝ} (hz : |s-t| < δ/(C+1)) : C*|s-t| < δ := by
    have hb := (lt_div_iff₀ hC').mp hz
    nlinarith [abs_nonneg (s-t)]
  have hloc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc (0 : ℝ) 1, |s-t| < η → |f s-f t| ≤ C*|s-t| := by
    obtain ⟨δ, hδ, hm⟩ := local_matchDist (a t)
    refine ⟨δ/(C+1), div_pos hδ hC', ?_⟩
    intro s hs hst
    rw [abs_sub_comm]
    exact (matchDist_change (a 0) (a t) (a s)).trans
      (hm (a s) _ (mul_nonneg hC (abs_nonneg _)) (bound hst) (h t ht s hs))
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨η, hη, H⟩ := hloc t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    refine ⟨min η (ε/(C+1)), lt_min hη (div_pos hε hC'), ?_⟩
    intro s hs hst
    rw [Real.dist_eq] at hst ⊢
    exact (H s hs (lt_min_iff.mp hst).1).trans_lt (bound (lt_min_iff.mp hst).2)
  let S := {t : ℝ | f t ≤ C*t}
  have hcl : IsClosed (S ∩ Icc 0 1) := by
    rw [Set.inter_comm]
    exact isClosed_Icc.isClosed_le hcont (by fun_prop)
  have h₀ : 0 ∈ S := by
    change matchDist (a 0) (a 0) ≤ C*0
    rw [mul_zero]
    have h₀' : (fun i ↦ a 0 i-a 0 ((Equiv.refl I) i)) = 0 := funext fun i ↦ sub_self _
    simpa only [h₀', norm_zero] using matchDist_le (a 0) (a 0) (Equiv.refl I)
  have reach := hcl.Icc_subset_of_forall_exists_gt h₀ (by
    intro t ht y hy
    obtain ⟨η, hη, H⟩ := hloc t ⟨ht.2.1, ht.2.2.le⟩
    let s := min (min y 1) (t+η/2)
    have hts : t < s := lt_min (lt_min hy ht.2.2) (by linarith)
    have hsy : s ≤ y := (min_le_left ..).trans (min_le_left ..)
    have hs1 : s ≤ 1 := (min_le_left ..).trans (min_le_right ..)
    have heta : s ≤ t+η/2 := min_le_right ..
    have hdist : |s-t| < η := by rw [abs_of_pos (sub_pos.mpr hts)]; linarith
    have hbound := (abs_le.mp (H s ⟨ht.2.1.trans hts.le, hs1⟩ hdist)).2
    rw [abs_of_pos (sub_pos.mpr hts)] at hbound
    exact ⟨s, (show f s ≤ C*s by linarith only [hbound, (show f t ≤ C*t from ht.1)]), hts, hsy⟩)
  have h₁ : f 1 ≤ C := by simpa only [S, Set.mem_ofPred_eq, mul_one] using reach (show 1 ∈ Icc (0 : ℝ) 1 by simp)
  exact ⟨bestMatch (a 0) (a 1), fun i ↦ (le_matchDist _ _ i).trans h₁⟩

omit [Nonempty I] in
private theorem normal_diagonalization (M : Mat I) [IsStarNormal M] :
    ∃ (e : I → ℂ) (U : unitaryGroup I ℂ), M = Unitary.conjStarAlgAut ℂ _ U (diagonal e) := by
  let eqv := Fintype.equivFin I
  let φ := reindexStarAlgEquiv eqv.symm
  obtain ⟨e,V,hV⟩ := Matrix.exists_unitary_diagonal_of_normal (φ.symm M) (IsStarNormal.map φ.symm M)
  let U : unitaryGroup I ℂ := ⟨φ V.val, Unitary.map_mem φ V.property⟩
  have he : φ (diagonal e) = diagonal (e ∘ eqv) := submatrix_diagonal_equiv e eqv
  refine ⟨e ∘ eqv, U, ?_⟩
  change M = φ V.val * diagonal (e ∘ eqv) * star (φ V.val)
  simpa only [StarAlgEquiv.apply_symm_apply, map_mul, map_star, he] using congrArg φ hV

/-- If the entire segment from two normal matrices is normal, a permutation
of their spectra attains at most the norm of their difference. -/
theorem normal_segment_spectral_matching
    (A B : Mat I) (a b : I → ℂ) (P Q : unitaryGroup I ℂ)
    (hA : A = Unitary.conjStarAlgAut ℂ _ P (diagonal a))
    (hB : B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, IsStarNormal (A+t • (B-A))) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤ ‖A-B‖ := by
  classical
  let M (t : ℝ) := A+t • (B-A)
  have h₀ : M 0 = A := by simp [M]
  have h₁ : M 1 = B := by dsimp [M]; simp
  have hd (t : ℝ) : ∃ (e : I → ℂ) (V : unitaryGroup I ℂ),
      (t ∈ Icc (0 : ℝ) 1 → M t = Unitary.conjStarAlgAut ℂ _ V (diagonal e)) ∧
      (t = 0 → e = a) ∧ (t = 1 → e = b) := by
    by_cases ht₀ : t = 0
    · subst t
      exact ⟨a, P, fun _ ↦ h₀.trans hA, fun _ ↦ rfl, by norm_num⟩
    by_cases ht₁ : t = 1
    · subst t
      exact ⟨b, Q, fun _ ↦ h₁.trans hB, fun H ↦ (ht₀ H).elim, fun _ ↦ rfl⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have : IsStarNormal (M t) := hn t ht
      obtain ⟨e,V,he⟩ := normal_diagonalization (M t)
      exact ⟨e, V, fun _ ↦ he, fun H ↦ (ht₀ H).elim, fun H ↦ (ht₁ H).elim⟩
    · exact ⟨a, P, fun H ↦ (ht H).elim, fun _ ↦ rfl, fun H ↦ (ht₁ H).elim⟩
  choose e V he hza hob using hd
  have hpath (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      orbitDist (diagonal (e s)) (diagonal (e t)) ≤ ‖A-B‖*|t-s| := by
    rw [← orbitDist_conj _ _ (V s) (V t), ← he s hs, ← he t ht]
    have H : orbitDist (M s) (M t) ≤ ‖M s-M t‖ := by simpa using orbitDist_le (M s) (M t) 1
    have hM : M s-M t = (s-t) • (B-A) := by simp [M, sub_smul]
    rw [hM, norm_smul, Real.norm_eq_abs, abs_sub_comm s t, norm_sub_rev B A, mul_comm] at H
    exact H
  obtain ⟨σ, hσ⟩ := spectral_matching_of_orbit_path e _ (norm_nonneg _) hpath
  exact ⟨σ, by simpa only [hza 0 rfl, hob 1 rfl] using hσ⟩

/-- Normal endpoints whose difference is normal admit a spectral permutation
at their operator-norm distance. -/
theorem normal_sub_spectral_matching (A B : Mat I) (a b : I → ℂ) (P Q : unitaryGroup I ℂ)
    (hA : A = Unitary.conjStarAlgAut ℂ _ P (diagonal a))
    (hB : B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b)) (hD : IsStarNormal (A-B)) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤ ‖A-B‖ := by
  have normal (z : I → ℂ) (U : unitaryGroup I ℂ) :
      IsStarNormal (Unitary.conjStarAlgAut ℂ _ U (diagonal z)) := by
    have : IsStarNormal (diagonal z) := by
      constructor
      change (diagonal z)ᴴ * diagonal z = diagonal z * (diagonal z)ᴴ
      simp [Matrix.diagonal_mul_diagonal, mul_comm]
    exact IsStarNormal.map _ _
  apply normal_segment_spectral_matching A B a b P Q hA hB
  intro t _
  have ht := normal_segment_of_normal_sub A B (hA ▸ normal a P) (hB ▸ normal b Q) hD t
  rwa [show A+t • (B-A) = (1-t) • A+t • B by simp only [sub_smul, one_smul, smul_sub]; abel]

omit [Nonempty I] in
/-- A matching of equally repeated spectra gives a matching of the original
spectra at the same radius. -/
theorem spectral_matching_cancel_copies {K : Type*} [Fintype K] [Nonempty K]
    (a b : I → ℂ) (r : ℝ) (τ : Equiv.Perm (I × K))
    (hτ : ∀ p, ‖a p.1-b (τ p).1‖ ≤ r) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤ r := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖a i-b j‖ ≤ r
  obtain ⟨f,hf,hN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro s
    let K₀ := (Finset.univ : Finset K)
    have hs : (s ×ˢ K₀).map τ.toEmbedding ⊆ s.biUnion N ×ˢ K₀ := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
        ⟨q.1, (Finset.mem_product.mp hq).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ q⟩⟩, Finset.mem_univ _⟩
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
    simpa only [Finset.card_map, Finset.card_product, K₀, Finset.card_univ] using Finset.card_le_card hs)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i ↦ (Finset.mem_filter.mp (hN i)).2⟩

/-- An amplified witness whose straight segment is normal yields a one-copy
spectral matching at the norm of that witness. -/
theorem amplified_normal_segment_spectral_matching {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (hn : let A := diagonal (a ∘ Prod.fst : I × K → ℂ)
          let B := Unitary.conjStarAlgAut ℂ _ W (diagonal (b ∘ Prod.fst))
          ∀ t ∈ Icc (0 : ℝ) 1, IsStarNormal (A+t • (B-A))) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤
      ‖diagonal (a ∘ Prod.fst : I × K → ℂ) - Unitary.conjStarAlgAut ℂ _ W (diagonal (b ∘ Prod.fst))‖ := by
  obtain ⟨τ,hτ⟩ := normal_segment_spectral_matching _ _ (a ∘ Prod.fst) (b ∘ Prod.fst) 1 W
    (by simp) rfl hn
  exact spectral_matching_cancel_copies a b _ τ hτ

/-- A normal residual at any finite amplification gives a one-copy matching
of the original spectra at the norm of that residual. -/
theorem amplified_normal_residual_spectral_matching {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (a b : I → ℂ) (A B : Mat (I × K)) (P Q : unitaryGroup (I × K) ℂ)
    (hA : A = Unitary.conjStarAlgAut ℂ _ P (diagonal (a ∘ Prod.fst)))
    (hB : B = Unitary.conjStarAlgAut ℂ _ Q (diagonal (b ∘ Prod.fst)))
    (hD : IsStarNormal (A-B)) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤ ‖A-B‖ := by
  obtain ⟨τ,hτ⟩ := normal_sub_spectral_matching A B (a ∘ Prod.fst) (b ∘ Prod.fst) P Q hA hB hD
  exact spectral_matching_cancel_copies a b _ τ hτ

/-- The amplification conjecture holds at any normal pair admitting a
minimizing amplified unitary whose difference is normal. -/
theorem orbitDist_amplify_eq_of_normal_minimizer (k : ℕ) [NeZero k] (A B : Mat I)
    (hA : IsStarNormal A) (hB : IsStarNormal B) (W : unitaryGroup (I × Fin k) ℂ)
    (hW : orbitDist (amplify k A) (amplify k B) = ‖amplify k A-star W.val * amplify k B * W.val‖)
    (hD : IsStarNormal (amplify k A-star W.val * amplify k B * W.val)) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  obtain ⟨a,P,hP⟩ := normal_diagonalization A
  obtain ⟨b,Q,hQ⟩ := normal_diagonalization B
  let L (U : unitaryGroup I ℂ) : unitaryGroup (I × Fin k) ℂ :=
    ⟨amplify k U.val, Unitary.map_mem (amplify k) U.property⟩
  have lift (X : Mat I) (x : I → ℂ) (U : unitaryGroup I ℂ)
      (hX : X = Unitary.conjStarAlgAut ℂ _ U (diagonal x)) :
      amplify k X = Unitary.conjStarAlgAut ℂ _ (L U) (diagonal (x ∘ Prod.fst)) := by
    simp only [hX, Unitary.conjStarAlgAut_apply, map_mul, map_star, amplify_diagonal, L, Function.comp_def]
  have right : star W.val * amplify k B * W.val =
      Unitary.conjStarAlgAut ℂ _ (star W * L Q) (diagonal (b ∘ Prod.fst)) := by
    rw [Unitary.conjStarAlgAut_mul_apply, ← lift B b Q hQ]
    simp [Unitary.conjStarAlgAut_apply]
  obtain ⟨σ,hσ⟩ := amplified_normal_residual_spectral_matching a b _ _ (L P) (star W * L Q)
    (lift A a P hP) right hD
  refine le_antisymm (orbitDist_amplify_le ..) ?_
  rw [hW, hP, hQ, orbitDist_conj] at ⊢
  rw [hP, hQ] at hσ
  exact (orbitDist_diagonal_match a b σ).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hσ)

end UnitaryOrbitAmplification
