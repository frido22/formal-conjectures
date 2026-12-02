/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Multiplicity
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Isolation of two matrix clusters under a common translation -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private def clusterAlg : (Mat I × Mat J) →⋆ₐ[ℂ] Mat (I ⊕ J) where
  toFun M := fromBlocks M.1 0 0 M.2
  map_one' := fromBlocks_one
  map_zero' := fromBlocks_zero
  map_add' X Y := by simp [fromBlocks_add]
  map_mul' X Y := by simp [fromBlocks_multiply]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [fromBlocks_smul, smul_zero] using congrArg (c • ·) (fromBlocks_one (l := I) (m := J) (α := ℂ))
  map_star' M := by
    change _ = (fromBlocks M.1 0 0 M.2)ᴴ
    simp [fromBlocks_conjTranspose, star_eq_conjTranspose]

/-- The operator norm of a block direct sum, including unequal block sizes. -/
theorem norm_cluster_blocks (A : Mat I) (C : Mat J) :
    ‖fromBlocks A 0 0 C‖ = max ‖A‖ ‖C‖ := by
  have h : Function.Injective (clusterAlg (I := I) (J := J)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ H
    exact Prod.ext (congrArg toBlocks₁₁ H) (congrArg toBlocks₂₂ H)
  exact NonUnitalStarAlgHom.norm_map clusterAlg h (A,C)

/-- Independent optimizing unitaries give an upper bound for the joined pair. -/
theorem orbitDist_cluster_blocks_le [Nonempty I] [Nonempty J] (A B : Mat I) (C D : Mat J) :
    orbitDist (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) ≤ max (orbitDist A B) (orbitDist C D) := by
  obtain ⟨U,hU⟩ := exists_orbitDist_eq A B
  obtain ⟨V,hV⟩ := exists_orbitDist_eq C D
  let W : unitaryGroup (I ⊕ J) ℂ := ⟨clusterAlg (U.val,V.val),
    Unitary.map_mem clusterAlg (show (U.val,V.val) ∈ unitary (Mat I × Mat J) from
      ⟨Prod.ext U.property.1 V.property.1, Prod.ext U.property.2 V.property.2⟩)⟩
  have hw := orbitDist_le (fromBlocks A 0 0 C) (fromBlocks B 0 0 D) W
  rw [← norm_intertwiner] at hw
  rw [hU, hV, ← norm_intertwiner, ← norm_intertwiner]
  have he : fromBlocks B 0 0 D * W.val - W.val * fromBlocks A 0 0 C =
      fromBlocks (B*U.val-U.val*A) 0 0 (D*V.val-V.val*C) := by
    change clusterAlg (B,D) * clusterAlg (U.val,V.val) - clusterAlg (U.val,V.val) * clusterAlg (A,C) = _
    rw [← map_mul, ← map_mul, ← map_sub]
    rfl
  rwa [he, norm_cluster_blocks] at hw

/-- A common scalar translation cancels from every Sylvester residual. -/
theorem orbitDist_add_real_scalar (A B : Mat I) (s : ℝ) :
    orbitDist (A+s • (1 : Mat I)) (B+s • (1 : Mat I)) = orbitDist A B := by
  unfold orbitDist
  congr 1
  funext U
  have hu : star U.val*U.val = 1 := U.property.1
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, hu]
  congr 1
  abel

private theorem norm_first_block_le [Nonempty I] (W : Mat (I ⊕ J)) : ‖W.toBlocks₁₁‖ ≤ ‖W‖ := by
  let P := fromBlocks (1 : Mat I) 0 0 (0 : Mat J)
  have hp : ‖P‖ = 1 := by simp [P, norm_cluster_blocks]
  have he : P*W*P = fromBlocks W.toBlocks₁₁ 0 0 (0 : Mat J) := by
    conv_lhs => rw [← fromBlocks_toBlocks W]
    simp [P, fromBlocks_multiply]
  have hb := (norm_mul_le (P*W) P).trans (mul_le_mul_of_nonneg_right (norm_mul_le P W) (norm_nonneg _))
  simpa only [he, norm_cluster_blocks, norm_zero, max_eq_left (norm_nonneg _), hp, one_mul, mul_one] using hb

omit [DecidableEq I] [DecidableEq J] in
private theorem cluster_residual_first (A B : Mat I) (C D : Mat J) (W : Mat (I ⊕ J)) :
    (fromBlocks B 0 0 D * W - W * fromBlocks A 0 0 C).toBlocks₁₁ =
      B * W.toBlocks₁₁ - W.toBlocks₁₁*A := by
  conv_lhs => rw [← fromBlocks_toBlocks W]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rfl

private theorem unitary_first_of_commute (U : unitaryGroup (I ⊕ J) ℂ)
    (h : fromBlocks (0 : Mat I) 0 0 (1 : Mat J) * U.val = U.val * fromBlocks (0 : Mat I) 0 0 (1 : Mat J)) :
    U.val.toBlocks₁₁ ∈ unitaryGroup I ℂ := by
  let V := U.val
  change fromBlocks 0 0 0 1 * V = V * fromBlocks 0 0 0 1 at h
  rw [← fromBlocks_toBlocks V] at h
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add] at h
  have h₁ : V.toBlocks₁₂ = 0 := (congrArg toBlocks₁₂ h).symm
  have h₂ : V.toBlocks₂₁ = 0 := congrArg toBlocks₂₁ h
  have hv : V = fromBlocks V.toBlocks₁₁ 0 0 V.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks V, h₁, h₂]
  have ha : Vᴴ*V = 1 := U.property.1
  have hb : V*Vᴴ = 1 := U.property.2
  rw [hv] at ha hb
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at ha hb
  have hone : (1 : Mat (I ⊕ J)).toBlocks₁₁ = (1 : Mat I) := by rw [← fromBlocks_one]; rfl
  exact ⟨(congrArg toBlocks₁₁ ha).trans hone, (congrArg toBlocks₁₁ hb).trans hone⟩

/-- Sending the second pair of blocks to infinity makes every threshold below
the first pair's distance eventually infeasible for the joined matrices. -/
theorem eventually_lt_orbitDist_clusters [Nonempty I] (A B : Mat I) (C D : Mat J) {ρ : ℝ}
    (hρ : ρ < orbitDist A B) :
    ∀ᶠ s : ℝ in atTop, ρ < orbitDist (fromBlocks A 0 0 (C+s • (1 : Mat J)))
      (fromBlocks B 0 0 (D+s • (1 : Mat J))) := by
  classical
  let X := fromBlocks A 0 0 C
  let Y := fromBlocks B 0 0 D
  let P := fromBlocks (0 : Mat I) 0 0 (1 : Mat J)
  let F (W : Mat (I ⊕ J)) := ‖B*W.toBlocks₁₁-W.toBlocks₁₁*A‖
  let H (W : Mat (I ⊕ J)) := P*W-W*P
  let K := {W : Mat (I ⊕ J) | W ∈ unitaryGroup (I ⊕ J) ℂ ∧ F W ≤ ρ}
  have hK : IsCompact K := by
    have hf : Continuous F := by
      have ht : Continuous (fun W : Mat (I ⊕ J) ↦ W.toBlocks₁₁) := by
        apply continuous_matrix
        intro i j
        change Continuous (fun W : Mat (I ⊕ J) ↦ W (.inl i) (.inl j))
        fun_prop
      dsimp only [F]
      fun_prop
    have hunit : IsCompact (unitary (Mat (I ⊕ J)) : Set (Mat (I ⊕ J))) := by
      apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
      apply (Metric.isBounded_closedBall (x := (0 : Mat (I ⊕ J))) (r := (1 : ℝ))).subset
      intro W hW
      simpa only [Metric.mem_closedBall, dist_zero_right] using (CStarRing.norm_of_mem_unitary hW).le
    exact hunit.inter_right (isClosed_le hf continuous_const)
  have witness (s : ℝ) (h : orbitDist (fromBlocks A 0 0 (C+s • (1 : Mat J)))
      (fromBlocks B 0 0 (D+s • (1 : Mat J))) ≤ ρ) :
      ∃ W : unitaryGroup (I ⊕ J) ℂ, W.val ∈ K ∧
        ‖Y*W.val-W.val*X+s • H W.val‖ ≤ ρ := by
    let X' := fromBlocks A 0 0 (C+s • (1 : Mat J))
    let Y' := fromBlocks B 0 0 (D+s • (1 : Mat J))
    obtain ⟨W,hW⟩ := exists_orbitDist_eq X' Y'
    change orbitDist X' Y' ≤ ρ at h
    rw [hW, ← norm_intertwiner] at h
    have hf : F W.val ≤ ρ := by
      change ‖B*W.val.toBlocks₁₁-W.val.toBlocks₁₁*A‖ ≤ ρ
      rw [← cluster_residual_first A B (C+s • 1) (D+s • 1) W.val]
      exact (norm_first_block_le _).trans h
    refine ⟨W, ⟨W.property, hf⟩, ?_⟩
    have hs (a : Mat I) (c : Mat J) :
        fromBlocks a 0 0 (c+s • (1 : Mat J)) = fromBlocks a 0 0 c + s • P := by
      simp [P, fromBlocks_smul, fromBlocks_add]
    have he : Y'*W.val-W.val*X' = Y*W.val-W.val*X+s • H W.val := by
      simp only [Y', X', hs, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
        H, smul_sub, X, Y]
      abel
    rwa [← he]
  by_cases hn : K.Nonempty
  · obtain ⟨W, hW, hmin⟩ := hK.exists_isMinOn hn (f := fun U ↦ ‖H U‖) (by dsimp [H]; fun_prop)
    have hp : 0 < ‖H W‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have hu := unitary_first_of_commute (⟨W, hW.1⟩ : unitaryGroup (I ⊕ J) ℂ) (sub_eq_zero.mp hz)
      let V : unitaryGroup I ℂ := ⟨W.toBlocks₁₁, hu⟩
      have h := orbitDist_le A B V
      rw [← norm_intertwiner] at h
      exact hρ.not_ge (h.trans hW.2)
    filter_upwards [eventually_ge_atTop (max 0 ((ρ+‖X‖+‖Y‖+1)/‖H W‖))] with s hs
    by_contra! hbad
    obtain ⟨U,hU,hres⟩ := witness s hbad
    have hs₀ := (le_max_left ..).trans hs
    have hlt := (div_le_iff₀ hp).mp ((le_max_right ..).trans hs)
    have hsmall := hmin hU
    change ‖H W‖ ≤ ‖H U.val‖ at hsmall
    have h0 : ‖Y*U.val-U.val*X‖ ≤ ‖Y‖+‖X‖ := by
      simpa only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul] using norm_sub_le (Y*U.val) (U.val*X)
    have h1 := norm_sub_le (Y*U.val-U.val*X+s • H U.val) (Y*U.val-U.val*X)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀] at h1
    linarith [mul_le_mul_of_nonneg_left hsmall hs₀]
  · apply Filter.Eventually.of_forall
    intro s
    by_contra! hbad
    obtain ⟨U,hU,_⟩ := witness s hbad
    exact hn ⟨U.val,hU⟩

private theorem orbitDist_reflected_swap (A B : Mat I) (C D : Mat J) (s : ℝ) :
    orbitDist (fromBlocks (-C) 0 0 (-A+s • (1 : Mat I))) (fromBlocks (-D) 0 0 (-B+s • (1 : Mat I))) =
      orbitDist (fromBlocks A 0 0 (C+s • (1 : Mat J))) (fromBlocks B 0 0 (D+s • (1 : Mat J))) := by
  let φ := reindexStarAlgEquiv (Equiv.sumComm I J)
  have hf (a : Mat I) (c : Mat J) :
      -(fromBlocks a 0 0 (c+s • (1 : Mat J))) + s • (1 : Mat (I ⊕ J)) = fromBlocks (-a+s • (1 : Mat I)) 0 0 (-c) := by
    conv_lhs => rhs; rw [← fromBlocks_one]
    simp only [fromBlocks_neg, neg_zero, fromBlocks_smul, smul_zero, fromBlocks_add, add_zero, neg_add_rev]
    congr 1
    abel
  have he (a : Mat I) (c : Mat J) :
      φ (-(fromBlocks a 0 0 (c+s • (1 : Mat J))) + s • (1 : Mat (I ⊕ J))) =
        fromBlocks (-c) 0 0 (-a+s • (1 : Mat I)) := by
    rw [hf]
    exact fromBlocks_submatrix_sum_swap_sum_swap ..
  rw [← he A C, ← he B D, orbitDist_map, orbitDist_add_real_scalar]
  simpa using orbitDist_smul (-1) (fromBlocks A 0 0 (C+s • (1 : Mat J))) (fromBlocks B 0 0 (D+s • (1 : Mat J)))

/-- Under a common translation of the second block the joined distance converges
to the larger of the two separate orbit distances. -/
theorem tendsto_orbitDist_clusters [Nonempty I] [Nonempty J] (A B : Mat I) (C D : Mat J) :
    Tendsto (fun s : ℝ ↦ orbitDist (fromBlocks A 0 0 (C+s • (1 : Mat J)))
      (fromBlocks B 0 0 (D+s • (1 : Mat J)))) atTop (𝓝 (max (orbitDist A B) (orbitDist C D))) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    rcases lt_max_iff.mp hr with h | h
    · exact eventually_lt_orbitDist_clusters A B C D h
    · have hn : orbitDist (-C) (-D) = orbitDist C D := by simpa using orbitDist_smul (-1) C D
      have H := eventually_lt_orbitDist_clusters (-C) (-D) (-A) (-B) (h.trans_eq hn.symm)
      simpa only [orbitDist_reflected_swap] using H
  · intro r hr
    apply Filter.Eventually.of_forall
    intro s
    exact (orbitDist_cluster_blocks_le A B (C+s • 1) (D+s • 1)).trans_lt
      (by simpa only [orbitDist_add_real_scalar] using hr)

/-- In spectral coordinates, the second pair of lists receives the same real translation. -/
theorem eventually_lt_orbitDist_diagonal_clusters [Nonempty I] (a b : I → ℂ) (c d : J → ℂ)
    {ρ : ℝ} (hρ : ρ < orbitDist (diagonal a) (diagonal b)) :
    ∀ᶠ s : ℝ in atTop, ρ < orbitDist (diagonal (Sum.elim a (fun j ↦ c j + (s : ℂ))))
      (diagonal (Sum.elim b (fun j ↦ d j + (s : ℂ)))) := by
  have he (x : I → ℂ) (y : J → ℂ) (s : ℝ) :
      diagonal (Sum.elim x (fun j ↦ y j+(s : ℂ))) = fromBlocks (diagonal x) 0 0 (diagonal y+s • (1 : Mat J)) := by
    ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  simpa only [he] using eventually_lt_orbitDist_clusters (diagonal a) (diagonal b) (diagonal c) (diagonal d) hρ

end UnitaryOrbitAmplification
