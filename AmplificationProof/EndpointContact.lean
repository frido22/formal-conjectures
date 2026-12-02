/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.InertiaComparison
public import AmplificationProof.PerturbedSiteBound

/-! # Opening equality edges while retaining protected contacts -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Counting the strict negative spectrum of the opposite matrix counts precisely
the eigenvalues omitted by the original weak negative count. -/
theorem negativeCount_neg_add_nonpositiveCount (A : Mat J) (hA : A.IsHermitian) :
    negativeCount (-A) + nonpositiveCount A = Fintype.card J := by
  classical
  let U := hA.eigenvectorUnitary
  let D := diagonal fun i ↦ (hA.eigenvalues i : ℂ)
  have hspec : A = U.val * D * U.valᴴ := hA.spectral_theorem
  have hneg : -A = U.val * (-D) * U.valᴴ := by rw [hspec, Matrix.mul_neg, Matrix.neg_mul]
  have hp : (-A).charpoly = (diagonal fun i ↦ ((-hA.eigenvalues i : ℝ) : ℂ)).charpoly := by
    rw [hneg, charpoly_mul_comm, ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]
    simp [D, diagonal_neg]
  have hroots (f : J → ℝ) : (diagonal fun i ↦ (f i : ℂ)).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (f i : ℂ)) := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [negativeCount, hp, hroots, nonpositiveCount, hA.roots_charpoly_eq_eigenvalues,
    Multiset.countP_map, Multiset.countP_map]
  change (Finset.univ.filter fun i ↦ -hA.eigenvalues i < 0).card +
    (Finset.univ.filter fun i ↦ hA.eigenvalues i ≤ 0).card = Fintype.card J
  simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ 0 < hA.eigenvalues i)

private theorem negativeCount_le_nonpositiveCount (A : Mat J) :
    negativeCount A ≤ nonpositiveCount A := by
  simp only [negativeCount, nonpositiveCount, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ (fun _ h ↦ le_of_lt h))

/-- When two Hermitian sites agree on a nonzero protected mode, their difference
has a zero eigenvalue. No correction retaining that action can balance both signs. -/
theorem shared_contact_precludes_balanced (A B : Mat J) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {x : J → ℂ} (hx : x ≠ 0) (he : A *ᵥ x = B *ᵥ x) :
    negativeCount (A-B) + negativeCount (B-A) < Fintype.card J := by
  classical
  let D := A-B
  have hD : D.IsHermitian := hA.sub hB
  have hdet : D.det = 0 := by
    by_contra h
    apply hx
    apply mulVec_injective_iff_isUnit.mpr (D.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
    simp [D, sub_mulVec, he]
  rw [hD.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
  obtain ⟨i, _, hi⟩ := hdet
  have hi' : hD.eigenvalues i = 0 := by simpa using congrArg Complex.re hi
  have ht : negativeCount D < nonpositiveCount D := by
    rw [negativeCount, nonpositiveCount, hD.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Multiset.countP_map]
    change (Finset.univ.filter fun j ↦ hD.eigenvalues j < 0).card < (Finset.univ.filter fun j ↦ hD.eigenvalues j ≤ 0).card
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun _ _ h ↦ le_of_lt h)).mpr
    exact ⟨i, by simp [hi'], by simp [hi']⟩
  have h := negativeCount_neg_add_nonpositiveCount D hD
  change negativeCount D + negativeCount (B-A) < _
  rw [show B-A = -D by simp [D]]
  omega

private theorem negativeCount_neg_of_posDef (E : Mat J) (hE : E.PosDef) : negativeCount (-E) = Fintype.card J := by
  have h := negativeCount_neg_add_nonpositiveCount E hE.isHermitian
  have hzero : nonpositiveCount E = 0 := by
    rw [nonpositiveCount, hE.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
    change (Finset.univ.filter fun i ↦ hE.isHermitian.eigenvalues i ≤ 0).card = 0
    simp [Finset.filter_false_of_mem, fun i ↦ (hE.eigenvalues_pos i).not_ge]
  simpa [hzero] using h

private theorem eventually_negativeCount_le [Nonempty J] (A E : Mat J)
    (hA : A.IsHermitian) (hE : E.IsHermitian) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, negativeCount A ≤ negativeCount (A+η • E) := by
  classical
  let F (t : ℝ) := A + t • E
  have hF (t) : (F t).IsHermitian := hA.add (hE.smul (isSelfAdjoint_iff.mpr (star_trivial t)))
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (hF 0).eigenvalues₀ i < 0 → (hF t).eigenvalues₀ i < 0 := by
    apply eventually_all.mpr
    intro i
    by_cases he : (hF 0).eigenvalues₀ i < 0
    · filter_upwards [(continuous_ordered_eigenvalue F hF hc i).continuousAt.eventually_lt continuousAt_const he] with t ht
      exact fun _ ↦ ht
    · simp [he]
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t ht
  have count (s : ℝ) : negativeCount (F s) = (Finset.univ.filter fun i ↦ (hF s).eigenvalues₀ i < 0).card := by
    rw [negativeCount, (hF s).roots_charpoly_eq_eigenvalues₀, Multiset.countP_map]; rfl
  have hb : negativeCount (F 0) ≤ negativeCount (F t) := by
    rw [count, count]
    exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i (Finset.mem_filter.mp hi).2⟩
  simpa only [F, zero_smul, add_zero] using hb

/-- A half-negative edge becomes balanced under a small positive parameter.
A positive definite direction opens a singular edge. Already balanced edges
permit every Hermitian direction. -/
theorem eventually_balanced_half_edge [Nonempty J] {m : ℕ} (hdim : Fintype.card J = 2*m)
    (A E : Mat J) (hA : A.IsHermitian) (hE : E.IsHermitian) (hneg : negativeCount A = m)
    (hopen : negativeCount (-A) = m ∨ E.PosDef) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, negativeCount (A+η • E) = m ∧ negativeCount (-(A+η • E)) = m := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  filter_upwards [hpos, eventually_negativeCount_le A E hA hE, eventually_negativeCount_le (-A) (-E) hA.neg hE.neg]
    with t ht hstrict hother
  have hM : (A+t • E).IsHermitian := hA.add (hE.smul (isSelfAdjoint_iff.mpr (star_trivial t)))
  have hcard := negativeCount_neg_add_nonpositiveCount _ hM
  have hle := negativeCount_le_nonpositiveCount (A+t • E)
  rw [hdim] at hcard
  rcases hopen with hinit | hp
  · have hrev : -A+t • (-E) = -(A+t • E) := by rw [smul_neg]; abel
    rw [hrev, hinit] at hother
    omega
  · have hPD : (t • E).PosDef := hp.smul ht
    have hupper := nonpositiveCount_le_negativeCount_add (A+t • E) A hM hA
    rw [show A-(A+t • E) = -(t • E) by abel, negativeCount_neg_of_posDef _ hPD] at hupper
    omega

/-- The complementary projections give a strictly positive edge correction
exactly when their protected fixed spaces share only the zero vector. -/
theorem complementary_sum_posDef_iff (P Q : Mat J) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hp : P*P = P) (hq : Q*Q = Q) :
    ((1-P)+(1-Q)).PosDef ↔ ∀ x : J → ℂ, P *ᵥ x = x → Q *ᵥ x = x → x = 0 := by
  have hcom (M : Mat J) (hm : M.IsHermitian) (he : M*M=M) : (1-M).PosSemidef := by
    have hH := isHermitian_one.sub hm
    have h : (1-M)ᴴ*(1-M) = 1-M := by simp only [hH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, he]; abel
    rw [← h]
    exact posSemidef_conjTranspose_mul_self _
  have hp' := hcom P hP hp
  have hq' := hcom Q hQ hq
  constructor
  · intro H x hx hy
    by_contra h
    have hz := H.dotProduct_mulVec_pos h
    simp [add_mulVec, sub_mulVec, hx, hy] at hz
  · intro h
    apply PosDef.of_dotProduct_mulVec_pos (hp'.isHermitian.add hq'.isHermitian)
    intro x hx
    rw [add_mulVec, dotProduct_add]
    have h₁ := hp'.dotProduct_mulVec_nonneg x
    have h₂ := hq'.dotProduct_mulVec_nonneg x
    apply lt_of_le_of_ne (add_nonneg h₁ h₂)
    intro hz
    obtain ⟨hv, hw⟩ := (add_eq_zero_iff_of_nonneg h₁ h₂).mp hz.symm
    have hv' := (hp'.dotProduct_mulVec_zero_iff x).mp hv
    have hw' := (hq'.dotProduct_mulVec_zero_iff x).mp hw
    simp only [sub_mulVec, one_mulVec, sub_eq_zero] at hv' hw'
    exact hx (h x hv'.symm hw'.symm)

/-- Both signs of the correction preserve the original action on every
protected vector, including all vectors in a higher-dimensional protected space. -/
theorem complementary_shift_preserves (M P : Mat J) (η : ℝ) (x : J → ℂ) (hx : P *ᵥ x = x) :
    (M+η • (1-P)) *ᵥ x = M *ᵥ x ∧ (M-η • (1-P)) *ᵥ x = M *ᵥ x := by
  simp [add_mulVec, sub_mulVec, smul_mulVec, hx]

/-- A left upward correction and a right downward correction balance an equality
edge whenever the two protected fixed spaces have trivial intersection. -/
theorem protected_endpoint_edge [Nonempty J] {m : ℕ} (hdim : Fintype.card J = 2*m)
    (X Y P Q : Mat J) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (hp : P*P = P) (hq : Q*Q = Q)
    (hneg : negativeCount (X-Y) = m)
    (hdisj : ∀ x : J → ℂ, P *ᵥ x = x → Q *ᵥ x = x → x = 0) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      negativeCount ((X+η • (1-P)) - (Y-η • (1-Q))) = m ∧
      negativeCount ((Y-η • (1-Q)) - (X+η • (1-P))) = m := by
  have hd := (complementary_sum_posDef_iff P Q hP hQ hp hq).mpr hdisj
  have H := eventually_balanced_half_edge hdim (X-Y) _ (hX.sub hY) hd.isHermitian hneg (Or.inr hd)
  filter_upwards [H] with t ht
  have he : (X-Y)+t • ((1-P)+(1-Q)) = (X+t • (1-P))-(Y-t • (1-Q)) := by rw [smul_add]; abel
  simpa only [he, neg_sub] using ht

/-- A single positive, arbitrarily small scalar balances every required edge of
a finite graph. Each site perturbation is also smaller in operator norm than
the supplied tolerance, so the same perturbed sites may be used in the gap bound. -/
theorem exists_small_balanced_site_perturbation {V : Type*} [Finite V] [Nonempty J] {m : ℕ}
    (hdim : Fintype.card J = 2*m) (M E : V → Mat J)
    (hM : ∀ i, (M i).IsHermitian) (hE : ∀ i, (E i).IsHermitian) (linked : V → V → Prop)
    (hedge : ∀ i j, linked i j → negativeCount (M i-M j) = m ∧
      (negativeCount (M j-M i) = m ∨ (E i-E j).PosDef)) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ (∀ i, ‖η • E i‖ < ε) ∧
      ∀ i j, linked i j → negativeCount ((M i+η • E i)-(M j+η • E j)) = m ∧
        negativeCount ((M j+η • E j)-(M i+η • E i)) = m := by
  have hlinks : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i j, linked i j →
      negativeCount ((M i+η • E i)-(M j+η • E j)) = m ∧
      negativeCount ((M j+η • E j)-(M i+η • E i)) = m := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : linked i j
    · obtain ⟨hneg, hopen⟩ := hedge i j h
      have H := eventually_balanced_half_edge hdim (M i-M j) (E i-E j) ((hM i).sub (hM j))
        ((hE i).sub (hE j)) hneg (by simpa only [neg_sub] using hopen)
      filter_upwards [H] with t ht
      have he : (M i-M j)+t • (E i-E j) = (M i+t • E i)-(M j+t • E j) := by rw [smul_sub]; abel
      exact fun _ ↦ by simpa only [he, neg_sub] using ht
    · simp [h]
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, ‖η • E i‖ < ε := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ ↦ ‖t • E i‖) := by fun_prop
    exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hε)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hparam := (eventually_lt_nhds hε).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  exact (hpos.and (hparam.and (hsmall.and hlinks))).exists

/-- Simultaneous opening of protected endpoint contacts. Left sites are marked
by `up = true` and right sites by `up = false`. Edges that already have balanced
inertia impose no condition on their protected spaces. -/
theorem exists_small_protected_edge_regularization {V : Type*} [Finite V] [Nonempty J] {m : ℕ}
    (hdim : Fintype.card J = 2*m) (M P : V → Mat J) (up : V → Bool)
    (hM : ∀ i, (M i).IsHermitian) (hP : ∀ i, (P i).IsHermitian) (hp : ∀ i, P i*P i = P i)
    (linked : V → V → Prop) (hedge : ∀ i j, linked i j → negativeCount (M i-M j) = m ∧
      (negativeCount (M j-M i) = m ∨ (up i = true ∧ up j = false ∧
        ∀ x : J → ℂ, P i *ᵥ x = x → P j *ᵥ x = x → x = 0))) (ε : ℝ) (hε : 0 < ε) :
    ∃ M' : V → Mat J, (∀ i, (M' i).IsHermitian ∧ ‖M' i-M i‖ < ε ∧
      ∀ x : J → ℂ, P i *ᵥ x = x → M' i *ᵥ x = M i *ᵥ x) ∧
      ∀ i j, linked i j → negativeCount (M' i-M' j) = m ∧ negativeCount (M' j-M' i) = m := by
  let E (i) := if up i then 1-P i else -(1-P i)
  have hE (i) : (E i).IsHermitian := by
    dsimp only [E]
    split
    · exact isHermitian_one.sub (hP i)
    · exact (isHermitian_one.sub (hP i)).neg
  have he (i j) (h : linked i j) : negativeCount (M i-M j) = m ∧
      (negativeCount (M j-M i) = m ∨ (E i-E j).PosDef) := by
    obtain ⟨hl, hr | ⟨hi, hj, hdisj⟩⟩ := hedge i j h
    · exact ⟨hl, Or.inl hr⟩
    · exact ⟨hl, Or.inr (by
        have hdir : E i-E j = (1-P i)+(1-P j) := by
          simp only [E, hi, hj, ↓reduceIte, Bool.false_eq_true, sub_neg_eq_add]
        rw [hdir]
        exact (complementary_sum_posDef_iff (P i) (P j) (hP i) (hP j) (hp i) (hp j)).mpr hdisj)⟩
  obtain ⟨t, _, _, hnorm, hlinks⟩ := exists_small_balanced_site_perturbation hdim M E hM hE linked he ε hε
  refine ⟨fun i ↦ M i+t • E i, fun i ↦ ⟨(hM i).add ((hE i).smul (isSelfAdjoint_iff.mpr (star_trivial t))),
    by simpa only [add_sub_cancel_left] using hnorm i, ?_⟩, hlinks⟩
  intro x hx
  cases hi : up i <;> simp [E, hi, add_mulVec, smul_mulVec, sub_mulVec, hx]

omit [DecidableEq J] in
private theorem exists_line_projection (u : J → ℂ) (hu : u ≠ 0) :
    ∃ P : Mat J, P.IsHermitian ∧ P*P = P ∧ ∀ x, P *ᵥ x = x ↔ ∃ c : ℂ, x = c • u := by
  let v := replicateCol Unit u
  let G := vᴴ*v
  have hG : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hu
    apply (replicateCol_eq_zero (ι := Unit) u).mp
    apply conjTranspose_mul_self_eq_zero.mp
    rw [det_unique] at hz
    ext ⟨⟩ ⟨⟩
    exact hz
  let P := v*G⁻¹*vᴴ
  have hP : P.IsHermitian := isHermitian_mul_mul_conjTranspose v (isHermitian_conjTranspose_mul_self v).inv
  have hPv : P*v = v := by
    change v*G⁻¹*vᴴ*v = v
    rw [Matrix.mul_assoc _ vᴴ v, Matrix.mul_assoc]
    change v*(G⁻¹*G) = v
    rw [nonsing_inv_mul _ hG, Matrix.mul_one]
  have hp : P*P = P := by
    change P*(v*G⁻¹*vᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPv]
  have hPu : P *ᵥ u = u := congrArg (fun W : Matrix J Unit ℂ ↦ W.col ()) hPv
  refine ⟨P, hP, hp, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · let w := (G⁻¹*vᴴ) *ᵥ x
    refine ⟨w (), hx.symm.trans ?_⟩
    change (v*G⁻¹*vᴴ) *ᵥ x = _
    rw [Matrix.mul_assoc, ← mulVec_mulVec]
    change v *ᵥ w = w () • u
    ext i
    simp [v, mulVec, dotProduct, mul_comm]
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hPu]

/-- Open every singular edge with distinct protected lines, while preserving
the original action on each prescribed nonzero vector. -/
theorem exists_small_protected_line_regularization {V : Type*} [Finite V] [Nonempty J] {m : ℕ}
    (hdim : Fintype.card J = 2*m) (M : V → Mat J) (u : V → J → ℂ) (up : V → Bool)
    (hM : ∀ i, (M i).IsHermitian) (hu : ∀ i, u i ≠ 0) (linked : V → V → Prop)
    (hedge : ∀ i j, linked i j → negativeCount (M i-M j) = m ∧
      (negativeCount (M j-M i) = m ∨ (up i = true ∧ up j = false ∧
        ∀ c d : ℂ, c • u i = d • u j → c • u i = 0))) (ε : ℝ) (hε : 0 < ε) :
    ∃ M' : V → Mat J, (∀ i, (M' i).IsHermitian ∧ ‖M' i-M i‖ < ε ∧
      M' i *ᵥ u i = M i *ᵥ u i) ∧ ∀ i j, linked i j →
        negativeCount (M' i-M' j) = m ∧ negativeCount (M' j-M' i) = m := by
  choose P hP hp hfix using fun i ↦ exists_line_projection (u i) (hu i)
  obtain ⟨M', hsite, hlinks⟩ := exists_small_protected_edge_regularization hdim M P up hM hP hp linked
    (fun i j h ↦ by
      obtain ⟨hl, hr | ⟨hi, hj, hdisj⟩⟩ := hedge i j h
      · exact ⟨hl, Or.inl hr⟩
      · refine ⟨hl, Or.inr ⟨hi, hj, ?_⟩⟩
        intro x hx hy
        obtain ⟨c, hc⟩ := (hfix i x).mp hx
        obtain ⟨d, hd⟩ := (hfix j x).mp hy
        exact hc.trans (hdisj c d (hc.symm.trans hd))) ε hε
  exact ⟨M', fun i ↦ ⟨(hsite i).1, (hsite i).2.1,
    (hsite i).2.2 _ ((hfix i _).mpr ⟨1, (one_smul _ _).symm⟩)⟩, hlinks⟩

omit [Fintype J] [DecidableEq J] in
/-- In an injective protected frame, a nonzero entry away from the matched
coordinate guarantees the required line separation. -/
theorem frame_column_lines_disjoint_of_offdiag {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix J I ℂ) (hT : Function.Injective T.mulVec) (U : Mat I)
    {i j k : I} (hki : k ≠ i) (hkj : U k j ≠ 0) (c d : ℂ)
    (h : c • T.col i = d • (T*U).col j) : c • T.col i = 0 := by
  have hv : c • Pi.single i (1 : ℂ) = d • U.col j := by
    apply hT
    rw [mulVec_smul, mulVec_smul, mulVec_single_one]
    exact h
  have hk := congrFun hv k
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hki, mul_zero, col_apply] at hk
  have hd : d = 0 := (mul_eq_zero.mp hk.symm).resolve_right hkj
  simp only [h, hd, zero_smul]

end UnitaryOrbitAmplification
