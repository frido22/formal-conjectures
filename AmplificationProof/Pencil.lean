/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Multiplicity
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.CStarAlgebra.Hom

/-! # Hermitian matrix pencils as lower bounds for every amplification -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

private def blockPair : (Mat I × Mat I) →⋆ₐ[ℂ] Mat (I ⊕ I) where
  toFun P := fromBlocks P.1 0 0 P.2
  map_one' := fromBlocks_one
  map_zero' := fromBlocks_zero
  map_add' X Y := by simp [fromBlocks_add]
  map_mul' X Y := by simp [fromBlocks_multiply]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one]
    simpa only [fromBlocks_smul, smul_zero] using congrArg (c • ·) (fromBlocks_one (l := I) (m := I) (α := ℂ))
  map_star' X := by
    change _ = (fromBlocks X.1 0 0 X.2)ᴴ
    simp [fromBlocks_conjTranspose, star_eq_conjTranspose]

/-- The Hermitian dilation preserves the operator norm. -/
theorem norm_hermitianDilation (M : Mat I) :
    ‖fromBlocks (0 : Mat I) M Mᴴ (0 : Mat I)‖ = ‖M‖ := by
  let T : Mat (I ⊕ I) := fromBlocks (0 : Mat I) 1 1 (0 : Mat I)
  have ht : T ∈ unitaryGroup (I ⊕ I) ℂ := by
    constructor <;> change _ * _ = (1 : Mat (I ⊕ I)) <;>
      simp [T, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  let V : unitaryGroup (I ⊕ I) ℂ := ⟨T, ht⟩
  have he : fromBlocks (0 : Mat I) M Mᴴ (0 : Mat I) = blockPair (M, Mᴴ) * V.val := by
    change _ = fromBlocks M 0 0 Mᴴ * T
    simp [T, fromBlocks_multiply]
  rw [he, CStarRing.norm_mul_coe_unitary]
  have hi : Function.Injective (blockPair (I := I)) := by
    rintro ⟨X, Y⟩ ⟨X', Y'⟩ h
    exact Prod.ext (congrArg (fun P ↦ toBlocks₁₁ P) h) (congrArg (fun P ↦ toBlocks₂₂ P) h)
  simpa [Prod.norm_def, l2_opNorm_conjTranspose] using NonUnitalStarAlgHom.norm_map blockPair hi (M, Mᴴ)

/-- The upper off-diagonal matrix unit, repeated on the auxiliary copies. -/
def spinUpper (m : ℕ) : Mat (Fin m ⊕ Fin m) :=
  fromBlocks (0 : Mat (Fin m)) 1 0 0

/-- Add a constant auxiliary matrix to the Hermitian dilation of a repeated input. -/
def hermitianPencil {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (A : Mat I) :
    Mat ((Fin m ⊕ Fin m) × I) :=
  S ⊗ₖ (1 : Mat I) + (spinUpper m ⊗ₖ A + (spinUpper m ⊗ₖ A)ᴴ)

omit [Fintype I] in
/-- A self-adjoint constant makes the entire pencil self-adjoint. -/
theorem hermitianPencil_selfAdjoint {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S)
    (A : Mat I) : IsSelfAdjoint (hermitianPencil S A) := by
  change (hermitianPencil S A)ᴴ = _
  have hs : Sᴴ = S := hS
  simp only [hermitianPencil, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, hs]
  abel

private def spinShuffle (m : ℕ) : (Fin m ⊕ Fin m) × I ≃ (I ⊕ I) × Fin m where
  toFun p := match p.1 with
    | .inl h => (.inl p.2, h)
    | .inr h => (.inr p.2, h)
  invFun p := match p.1 with
    | .inl i => (.inl p.2, i)
    | .inr i => (.inr p.2, i)
  left_inv := by rintro ⟨s,i⟩; cases s <;> rfl
  right_inv := by rintro ⟨s,i⟩; cases s <;> rfl

private theorem amplify_entry (k : ℕ) (A : Mat I) (i j : I × Fin k) :
    amplify k A i j = if i.2 = j.2 then A i.1 j.1 else 0 := rfl

private theorem norm_spin_le (m : ℕ) [NeZero m] (M : Mat I) :
    ‖spinUpper m ⊗ₖ M + (spinUpper m ⊗ₖ M)ᴴ‖ ≤ ‖M‖ := by
  let e := spinShuffle (I := I) m
  have he : spinUpper m ⊗ₖ M + (spinUpper m ⊗ₖ M)ᴴ = reindexStarAlgEquiv e.symm
      (amplify m (fromBlocks (0 : Mat I) M Mᴴ (0 : Mat I))) := by
    ext ⟨s,i⟩ ⟨t,j⟩
    change _ = amplify m _ (e (s,i)) (e (t,j))
    cases s with | inl h | inr h =>
      cases t with | inl l | inr l =>
        by_cases he : h = l <;> simp [spinUpper, Matrix.kroneckerMap_apply,
          conjTranspose_apply, amplify_entry, e, spinShuffle, he, Ne.symm]
  rw [he, StarAlgEquiv.norm_map, norm_amplify]
  exact (norm_hermitianDilation M).le

private def liftPhysical {J : Type*} [Fintype J] [DecidableEq J] (U : unitaryGroup I ℂ) :
    unitaryGroup (J × I) ℂ := by
  refine ⟨(1 : Mat J) ⊗ₖ U.val, ?_, ?_⟩
  · change ((1 : Mat J) ⊗ₖ U.val)ᴴ * _ = _
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      one_mul, show U.valᴴ * U.val = 1 from U.property.1, one_kronecker_one]
  · change _ * ((1 : Mat J) ⊗ₖ U.val)ᴴ = _
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      one_mul, show U.val * U.valᴴ = 1 from U.property.2, one_kronecker_one]

private theorem pencil_conj {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (A : Mat I)
    (U : unitaryGroup I ℂ) :
    (liftPhysical U).valᴴ * hermitianPencil S A * (liftPhysical U).val =
      hermitianPencil S (U.valᴴ * A * U.val) := by
  let hU : U.valᴴ * U.val = 1 := U.property.1
  simp only [liftPhysical, hermitianPencil, conjTranspose_kronecker, conjTranspose_one,
    Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    ← mul_kronecker_mul, one_mul, mul_one, hU]
  simp only [mul_assoc]

private theorem pencil_dist_le {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m)) (A B : Mat I) :
    ‖hermitianPencil S A - hermitianPencil S B‖ ≤ ‖A - B‖ := by
  have he : hermitianPencil S A - hermitianPencil S B =
      spinUpper m ⊗ₖ (A - B) + (spinUpper m ⊗ₖ (A - B))ᴴ := by
    unfold hermitianPencil
    have hk : spinUpper m ⊗ₖ (A - B) = spinUpper m ⊗ₖ A - spinUpper m ⊗ₖ B := by
      ext ⟨s,i⟩ ⟨t,j⟩
      exact mul_sub _ _ _
    rw [hk, conjTranspose_sub]
    abel
  rw [he]
  exact norm_spin_le m _

/-- A common auxiliary pencil cannot increase the orbit distance, even when its
constant term mixes arbitrary auxiliary coordinates. -/
theorem orbitDist_hermitianPencil_le {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m)) (A B : Mat I) :
    orbitDist (hermitianPencil S A) (hermitianPencil S B) ≤ orbitDist A B := by
  refine le_ciInf fun U ↦ ?_
  apply (orbitDist_le _ _ (liftPhysical U)).trans
  change ‖_ - (liftPhysical U).valᴴ * _ * (liftPhysical U).val‖ ≤ _
  rw [pencil_conj]
  exact pencil_dist_le _ _ _

private theorem pencil_amplify {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (k : ℕ) (A : Mat I) :
    reindexStarAlgEquiv (Equiv.prodAssoc (Fin m ⊕ Fin m) I (Fin k)) (amplify k (hermitianPencil S A)) =
      hermitianPencil S (amplify k A) := by
  ext ⟨s,i,h⟩ ⟨t,j,l⟩
  change amplify k (hermitianPencil S A) ((s,i),h) ((t,j),l) = _
  by_cases hh : h = l <;> simp [amplify_entry, hermitianPencil, Matrix.kroneckerMap_apply,
    conjTranspose_apply, Matrix.one_apply, hh, Ne.symm, mul_ite]

/-- The orbit distance of any self-adjoint auxiliary pencils is a lower bound for
every finite amplified orbit distance of the original pair. -/
theorem hermitianPencil_lower_bound [Nonempty I] {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : IsSelfAdjoint S) (k : ℕ) [NeZero k] (A B : Mat I) :
    orbitDist (hermitianPencil S A) (hermitianPencil S B) ≤
      orbitDist (amplify k A) (amplify k B) := by
  rw [← orbitDist_amplify_selfAdjoint k _ _ (hermitianPencil_selfAdjoint S hS A) (hermitianPencil_selfAdjoint S hS B),
    ← orbitDist_map (reindexStarAlgEquiv (Equiv.prodAssoc _ I (Fin k))),
    pencil_amplify, pencil_amplify]
  exact orbitDist_hermitianPencil_le S _ _

/-- A pencil attaining the single-copy orbit distance certifies equality for every
copy count, with the same auxiliary certificate for all of them. -/
theorem orbitDist_amplify_of_pencil [Nonempty I] {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : IsSelfAdjoint S) (A B : Mat I)
    (htight : orbitDist A B ≤ orbitDist (hermitianPencil S A) (hermitianPencil S B))
    (k : ℕ) [NeZero k] :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B :=
  le_antisymm (orbitDist_amplify_le ..) (htight.trans (hermitianPencil_lower_bound S hS k A B))

omit [Fintype I] in
/-- With a diagonal input, the pencil splits into one small Hermitian matrix per site. -/
theorem hermitianPencil_diagonal {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (a : I → ℂ) :
    hermitianPencil S (diagonal a) =
      blockDiagonal (fun i ↦ S + (a i • spinUpper m + (a i • spinUpper m)ᴴ)) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases h : i = j
  · subst j
    simp [hermitianPencil, Matrix.kroneckerMap_apply, conjTranspose_apply, mul_comm]
  · simp [hermitianPencil, Matrix.kroneckerMap_apply, conjTranspose_apply,
      blockDiagonal_apply, h, Ne.symm h]

/-- One ordered eigenvalue of the two pencils already gives a certified lower bound at every
copy count. For diagonal inputs the lists can be obtained from the individual site matrices. -/
theorem pencil_eigenvalue_lower_bound [Nonempty I] {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : IsSelfAdjoint S) (k : ℕ) [NeZero k] (A B : Mat I)
    (i : Fin (Fintype.card ((Fin m ⊕ Fin m) × I))) :
    |Matrix.IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS A) i -
      Matrix.IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS B) i|
        ≤ orbitDist (amplify k A) (amplify k B) :=
  (abs_eigenvalue_sub_le_orbitDist ..).trans (hermitianPencil_lower_bound S hS k A B)

/-- A strict mismatch between the eigenvalue counts on two cutoffs certifies the
distance between the cutoffs at every copy count. Equality at the lower cutoff counts. -/
theorem pencil_inertia_lower_bound [Nonempty I] {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : IsSelfAdjoint S) (k : ℕ) [NeZero k] (A B : Mat I) (lo hi : ℝ)
    (hc : (Finset.univ.filter fun i ↦
        Matrix.IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS A) i < hi).card <
      (Finset.univ.filter fun i ↦
        Matrix.IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS B) i ≤ lo).card) :
    hi - lo ≤ orbitDist (amplify k A) (amplify k B) := by
  by_contra! h
  apply hc.not_ge (Finset.card_le_card ?_)
  intro i hbi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have hd := (le_abs_self _).trans_lt ((pencil_eigenvalue_lower_bound S hS k A B i).trans_lt h)
  have hb := (Finset.mem_filter.mp hbi).2
  linarith only [hd, hb]

/-- Certificates approaching the one-copy distance suffice, even when no finite auxiliary
matrix is known to attain it exactly. -/
theorem orbitDist_amplify_of_approximate_pencils [Nonempty I] (A B : Mat I)
    (h : ∀ r < orbitDist A B, ∃ (m : ℕ) (_ : NeZero m) (S : Mat (Fin m ⊕ Fin m)),
      IsSelfAdjoint S ∧ r < orbitDist (hermitianPencil S A) (hermitianPencil S B))
    (k : ℕ) [NeZero k] :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! hg
  obtain ⟨m, hm, S, hS, hr⟩ := h _ hg
  let _ := hm
  exact hr.not_ge (hermitianPencil_lower_bound S hS k A B)

/-- The characteristic polynomial needed for a pencil comparison factors into one
polynomial of auxiliary size per spectral site. -/
theorem charpoly_hermitianPencil_diagonal {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (a : I → ℂ) :
    (hermitianPencil S (diagonal a)).charpoly =
      ∏ i, (S + (a i • spinUpper m + (a i • spinUpper m)ᴴ)).charpoly := by
  let F (i : I) := S + (a i • spinUpper m + (a i • spinUpper m)ᴴ)
  rw [hermitianPencil_diagonal]
  change (blockDiagonal F).charmatrix.det = ∏ i, (F i).charmatrix.det
  have hc : (blockDiagonal F).charmatrix = blockDiagonal (fun i ↦ (F i).charmatrix) := by
    ext ⟨s,i⟩ ⟨t,j⟩
    by_cases h : i = j
    · subst j
      simp [charmatrix_apply, diagonal_apply, blockDiagonal_apply]
    · simp [blockDiagonal_apply, h]
  rw [hc, det_blockDiagonal]

/-- To settle the full conjecture by pencils, it suffices to separate the unamplified
Gaussian integer spectra at each infeasible integer radius. The auxiliary dimension may
depend on the two spectra and the radius. -/
theorem question_of_gaussian_pencil_separation
    (h : ∀ n ≥ 3, ∀ (p q : Fin n → ℤ × ℤ) (r : ℕ),
      Function.Injective (Sum.elim (Prod.fst ∘ p) (Prod.fst ∘ q)) →
      let A := diagonal (gaussianSite ∘ p)
      let B := diagonal (gaussianSite ∘ q)
      (r : ℝ) < orbitDist A B → ∃ (m : ℕ) (_ : NeZero m) (S : Mat (Fin m ⊕ Fin m)),
        IsSelfAdjoint S ∧ (r : ℝ) < orbitDist (hermitianPencil S A) (hermitianPencil S B)) :
    type_of% unitary_orbit_amplification := by
  apply question_iff_prime_integer_gram.mpr
  intro n hn k hk p q r hdistinct
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero k := ⟨hk.ne_zero⟩
  let a := gaussianSite ∘ p
  let b := gaussianSite ∘ q
  change (∃ W : unitaryGroup (Fin n × Fin k) ℂ, gramFit (a ∘ Prod.fst) (b ∘ Prod.fst) r W.val) →
    ∃ U : unitaryGroup (Fin n) ℂ, gramFit a b r U.val
  intro hw
  apply (diagonal_fit_iff ..).mp
  by_contra! hgap
  obtain ⟨m, hm, S, hS, hr⟩ := h n hn p q r hdistinct hgap
  let _ := hm
  have hb := hermitianPencil_lower_bound S hS k (diagonal a) (diagonal b)
  rw [amplify_diagonal, amplify_diagonal] at hb
  exact hr.not_ge (hb.trans ((diagonal_fit_iff ..).mpr hw))

end UnitaryOrbitAmplification
