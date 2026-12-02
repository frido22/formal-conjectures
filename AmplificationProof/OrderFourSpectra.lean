/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorGramForm
public import AmplificationProof.SharedTieSpectra
public import AmplificationProof.ClusterIsolation

/-! # Block coordinates for diagonal triples with multiplicities two, one, one -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {I K : Type*} [Fintype I] [DecidableEq I]

private theorem diagonal_permutation (a : I → ℂ) (p : Equiv.Perm I) :
    ∃ U : unitaryGroup I ℂ, Unitary.conjStarAlgAut ℂ _ U (diagonal a) = diagonal (a ∘ p) := by
  have hp : p.permMatrix ℂ ∈ unitaryGroup I ℂ := by
    change (p.permMatrix ℂ)ᴴ * _ = 1 ∧ _ * (p.permMatrix ℂ)ᴴ = 1
    simp [← Matrix.permMatrix_mul]
  refine ⟨⟨p.permMatrix ℂ,hp⟩, ?_⟩
  change p.permMatrix ℂ * diagonal a * (p.permMatrix ℂ)ᴴ = _
  rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]

/-- Relabeling the input and output spectra independently preserves the one-copy distance. -/
theorem orbitDist_diagonal_independent_reindex (a b : I → ℂ) (p q : Equiv.Perm I) :
    orbitDist (diagonal (a ∘ p)) (diagonal (b ∘ q)) = orbitDist (diagonal a) (diagonal b) := by
  obtain ⟨P,hP⟩ := diagonal_permutation a p
  obtain ⟨Q,hQ⟩ := diagonal_permutation b q
  rw [← hP, ← hQ, orbitDist_conj]

/-- Independent relabelings also preserve the distance at every copy count. -/
theorem orbitDist_amplify_diagonal_independent_reindex (k : ℕ) (a b : I → ℂ) (p q : Equiv.Perm I) :
    orbitDist (amplify k (diagonal (a ∘ p))) (amplify k (diagonal (b ∘ q))) =
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  simp only [amplify_diagonal]
  exact orbitDist_diagonal_independent_reindex (a ∘ Prod.fst) (b ∘ Prod.fst)
    (p.prodCongr (Equiv.refl (Fin k))) (q.prodCongr (Equiv.refl (Fin k)))

private theorem orbitDist_common_scalar (A B : Mat I) (u : ℂ) :
    orbitDist (A+u • (1 : Mat I)) (B+u • (1 : Mat I)) = orbitDist A B := by
  unfold orbitDist
  congr 1
  funext U
  have hu : star U.val*U.val = 1 := U.property.1
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, hu]
  congr 1
  abel

private theorem translate_four (u b s t : ℂ) :
    diagonal ![u+b,u+b,u+s,u+t] = diagonal ![b,b,s,t] + u • (1 : Mat (Fin 4)) := by
  ext i j
  by_cases h : i=j
  · subst j
    fin_cases i <;> simp [add_comm]
  · simp [h]

private def repeatedIndex (K : Type*) : (Fin 2 × K) ⊕ (K ⊕ K) ≃ Fin 4 × K where
  toFun := Sum.elim (fun x ↦ (x.1.castAdd 2,x.2)) (Sum.elim (fun k ↦ (2,k)) (fun k ↦ (3,k)))
  invFun := fun ⟨i,k⟩ ↦ ![Sum.inl (0,k), Sum.inl (1,k), Sum.inr (.inl k), Sum.inr (.inr k)] i
  left_inv := by
    rintro (⟨j,k⟩ | (k | k))
    · fin_cases j <;> rfl
    · rfl
    · rfl
  right_inv := by rintro ⟨i,k⟩; fin_cases i <;> rfl

private theorem repeated_diagonal [Fintype K] [DecidableEq K] (b s t : ℂ) :
    reindexStarAlgEquiv (repeatedIndex K).symm (diagonal (![b,b,s,t] ∘ Prod.fst)) =
      fromBlocks (b • (1 : Mat (Fin 2 × K))) 0 0 (sharedTieDiagonal s t) := by
  change (diagonal _).submatrix (repeatedIndex K) (repeatedIndex K) = _
  rw [submatrix_diagonal_equiv]
  have hv : (![b,b,s,t] ∘ Prod.fst) ∘ repeatedIndex K =
      Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ s) (fun _ ↦ t)) := by
    funext z
    rcases z with ⟨i,k⟩ | (k | k)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  rw [hv]
  ext (i | (i | i)) (j | (j | j)) <;> simp [sharedTieDiagonal, Matrix.diagonal_apply, Matrix.one_apply]

private theorem strict_block_trial [Nonempty I] (A B : Mat I) (r : ℝ) :
    orbitDist A B < r ↔ ∃ W : unitaryGroup I ℂ, ‖B*W.val-W.val*A‖ < r := by
  constructor
  · intro h
    obtain ⟨W,hw⟩ := exists_orbitDist_eq A B
    exact ⟨W, (norm_intertwiner A B W).trans_lt (hw.symm.trans_lt h)⟩
  · rintro ⟨W,hw⟩
    rw [norm_intertwiner] at hw
    exact (orbitDist_le A B W).trans_lt hw

/-- An amplified strict fit for multiplicities two, one, one is exactly a
strict exterior block fit with twice as many copies in its first summand. -/
theorem orderFour_amplified_lt_iff (k : ℕ) [NeZero k] (u b s t e₀ e₁ : ℂ) (r : ℝ) :
    orbitDist (amplify k (diagonal ![u,u,u+s,u+t])) (amplify k (diagonal ![u+b,u+b,u+e₀,u+e₁])) < r ↔
      ∃ W : unitaryGroup ((Fin 2 × Fin k) ⊕ (Fin k ⊕ Fin k)) ℂ,
        ‖exteriorBlockResidual b (sharedTieDiagonal s t) (sharedTieDiagonal e₀ e₁) W.val‖ < r := by
  have ha := translate_four u 0 s t
  simp only [add_zero] at ha
  rw [ha, translate_four]
  simp only [map_add, map_smul, map_one, orbitDist_common_scalar]
  let φ := reindexStarAlgEquiv (repeatedIndex (Fin k)).symm
  rw [amplify_diagonal, amplify_diagonal, ← orbitDist_map φ]
  change orbitDist (φ (diagonal (![0,0,s,t] ∘ Prod.fst))) (φ (diagonal (![b,b,e₀,e₁] ∘ Prod.fst))) < r ↔ _
  rw [show φ (diagonal (![0,0,s,t] ∘ Prod.fst)) = _ from repeated_diagonal 0 s t,
    show φ (diagonal (![b,b,e₀,e₁] ∘ Prod.fst)) = _ from repeated_diagonal b e₀ e₁, zero_smul]
  exact strict_block_trial _ _ r

private def splitFour : Unit ⊕ (Unit ⊕ Fin 2) ≃ Fin 4 where
  toFun := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun j ↦ j.succ.succ))
  invFun := fun i ↦ ![Sum.inl (), Sum.inr (.inl ()), Sum.inr (.inr 0), Sum.inr (.inr 1)] i
  left_inv := by
    rintro (i | (i | j))
    · cases i; rfl
    · cases i; rfl
    · fin_cases j <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem split_four_diagonal (b s t : ℂ) :
    reindexStarAlgEquiv splitFour.symm (diagonal ![b,b,s,t]) =
      fromBlocks (b • (1 : Mat Unit)) 0 0 (fromBlocks (b • (1 : Mat Unit)) 0 0 (diagonal ![s,t])) := by
  change (diagonal _).submatrix splitFour splitFour = _
  rw [submatrix_diagonal_equiv]
  have hv : ![b,b,s,t] ∘ splitFour = Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ b) ![s,t]) := by
    funext x
    rcases x with ⟨⟩ | (⟨⟩ | j)
    · rfl
    · rfl
    · fin_cases j <;> rfl
  rw [hv]
  ext (i | (i | i)) (j | (j | j)) <;> simp [Matrix.diagonal_apply]

/-- A three-by-three scalar exterior witness and the short repeated scalar
pair combine to give a strict fit of the original four entries. -/
theorem orderFour_strict_of_exterior_scalar (u b s t e₀ e₁ : ℂ) (r : ℝ) (hb : ‖b‖ < r)
    (V : unitaryGroup (Unit ⊕ Fin 2) ℂ)
    (hV : ‖exteriorBlockResidual b (diagonal ![s,t]) (diagonal ![e₀,e₁]) V.val‖ < r) :
    orbitDist (diagonal ![u,u,u+s,u+t]) (diagonal ![u+b,u+b,u+e₀,u+e₁]) < r := by
  have ha := translate_four u 0 s t
  simp only [add_zero] at ha
  rw [ha, translate_four, orbitDist_common_scalar, ← orbitDist_map (reindexStarAlgEquiv splitFour.symm),
    split_four_diagonal, split_four_diagonal, zero_smul]
  apply (orbitDist_cluster_blocks_le _ _ _ _).trans_lt
  apply max_lt
  · apply ((strict_block_trial _ _ r).mpr ⟨1, ?_⟩)
    simpa using hb
  · exact (strict_block_trial _ _ r).mpr ⟨V,hV⟩

end UnitaryOrbitAmplification
