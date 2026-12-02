/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Nonpositive inertia under rectangular compression -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem weak_count_eq (A : Mat I) (hA : A.IsHermitian) :
    nonpositiveCount A = Fintype.card {i // hA.eigenvalues i ≤ 0} := by
  rw [nonpositiveCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Fintype.card_subtype]
  rfl

private theorem diagonal_value (a : I → ℝ) (x : I → ℂ) :
    (star x ⬝ᵥ (diagonal (fun i ↦ (a i : ℂ)) *ᵥ x)).re = ∑ i, a i * ‖x i‖^2 := by
  have ht (s : ℝ) (z : ℂ) : (star z * ((s : ℂ)*z)).re = s * ‖z‖^2 := by
    rw [show star z*((s : ℂ)*z) = (s : ℂ)*(star z*z) by ring, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.sq_norm]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum, ht]

private theorem weak_diagonal_index_le (a : I → ℝ) (b : J → ℝ) (W : Matrix I J ℂ)
    (hW : Function.Injective W.mulVec)
    (hB : Wᴴ * diagonal (fun i ↦ (a i : ℂ)) * W = diagonal (fun j ↦ (b j : ℂ))) :
    Fintype.card {j // b j ≤ 0} ≤ Fintype.card {i // a i ≤ 0} := by
  classical
  let F := (LinearMap.funLeft ℂ ℂ (Subtype.val : {j // ¬ b j ≤ 0} → J)).prod
    ((LinearMap.funLeft ℂ ℂ (Subtype.val : {i // a i ≤ 0} → I)).comp W.mulVecLin)
  have hf : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    by_contra hn
    let y := W *ᵥ x
    have hsmall (j) (hj : ¬ b j ≤ 0) : x j = 0 := congrFun (congrArg Prod.fst hx) ⟨j,hj⟩
    have hbig (i) (hi : a i ≤ 0) : y i = 0 := congrFun (congrArg Prod.snd hx) ⟨i,hi⟩
    have hne : y ≠ 0 := fun hz ↦ hn (hW (hz.trans (mulVec_zero W).symm))
    have he : (∑ j, b j * ‖x j‖^2) = ∑ i, a i * ‖y i‖^2 := by
      rw [← diagonal_value, ← diagonal_value, ← hB]
      dsimp only [y]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    have hn₁ : (∑ j, b j * ‖x j‖^2) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases h : b j ≤ 0
      · exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)
      · simp [hsmall j h]
    have hn₂ : 0 < ∑ i, a i * ‖y i‖^2 := by
      apply Finset.sum_pos'
      · intro i _
        by_cases h : a i ≤ 0
        · simp [hbig i h]
        · exact mul_nonneg (le_of_not_ge h) (sq_nonneg _)
      · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by by_contra! hh; exact hne (funext hh)
        have hh : 0 < a i := lt_of_not_ge fun h ↦ hi (hbig i h)
        exact ⟨i, Finset.mem_univ _, mul_pos hh (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
    linarith
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_subtype_compl] at hdim
  have hcard := Fintype.card_subtype_le (fun j ↦ b j ≤ 0)
  omega

/-- Pullback of a Hermitian form along an injection cannot increase the
number of nonpositive eigenvalues, including multiplicities in the kernel. -/
theorem nonpositiveCount_pullback_le (A : Mat I) (V : Matrix I J ℂ) (hA : A.IsHermitian)
    (hV : Function.Injective V.mulVec) : nonpositiveCount (Vᴴ*A*V) ≤ nonpositiveCount A := by
  classical
  let B := Vᴴ*A*V
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  let P := hA.eigenvectorUnitary.val
  let Q := hB.eigenvectorUnitary.val
  let W := Pᴴ*V*Q
  have hP : P*Pᴴ=1 := hA.eigenvectorUnitary.property.2
  have hQ : Qᴴ*Q=1 := hB.eigenvectorUnitary.property.1
  have ha : P*diagonal (fun i ↦ (hA.eigenvalues i : ℂ))*Pᴴ = A := hA.spectral_theorem.symm
  have hb : Q*diagonal (fun j ↦ (hB.eigenvalues j : ℂ))*Qᴴ = B := hB.spectral_theorem.symm
  have hW : Function.Injective W.mulVec := by
    intro x y hh
    have h₁ := congrArg (P *ᵥ ·) hh
    change P *ᵥ ((Pᴴ*V*Q) *ᵥ x) = P *ᵥ ((Pᴴ*V*Q) *ᵥ y) at h₁
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hP, Matrix.one_mul] at h₁
    rw [← mulVec_mulVec, ← mulVec_mulVec] at h₁
    have h₂ := congrArg (Qᴴ *ᵥ ·) (hV h₁)
    simpa only [mulVec_mulVec, hQ, one_mulVec] using h₂
  have hdiag : Wᴴ * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * W =
      diagonal (fun j ↦ (hB.eigenvalues j : ℂ)) := by
    calc
      _ = Qᴴ * (Vᴴ*(P*diagonal (fun i ↦ (hA.eigenvalues i : ℂ))*Pᴴ)*V) * Q := by
        simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Qᴴ * B * Q := by rw [ha]
      _ = Qᴴ*(Q*diagonal (fun j ↦ (hB.eigenvalues j : ℂ))*Qᴴ)*Q :=
        congrArg (fun M : Mat J ↦ Qᴴ*M*Q) hb.symm
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul,
                        Matrix.mul_assoc, hQ, Matrix.mul_one]
  have h := weak_diagonal_index_le hA.eigenvalues hB.eigenvalues W hW hdiag
  change nonpositiveCount B ≤ _
  rwa [weak_count_eq B hB, weak_count_eq A hA]

/-- A rectangular isometry preserves the upper bound on nonpositive inertia. -/
theorem nonpositiveCount_compression_le (A : Mat I) (V : Matrix I J ℂ) (hA : A.IsHermitian)
    (hV : Vᴴ*V=1) : nonpositiveCount (Vᴴ*A*V) ≤ nonpositiveCount A := by
  apply nonpositiveCount_pullback_le A V hA
  intro x y h
  simpa only [mulVec_mulVec, hV, one_mulVec] using congrArg (Vᴴ *ᵥ ·) h

/-- The doubled isometry in the Hall-core compression also allows zero
eigenvalues on either side. -/
theorem nonpositiveCount_double_compression_le (A : Mat (I ⊕ I)) (B : Mat (J ⊕ J))
    (V : Matrix I J ℂ) (hA : A.IsHermitian) (hV : Vᴴ*V=1)
    (hB : B = (fromBlocks V 0 0 V)ᴴ*A*fromBlocks V 0 0 V) :
    nonpositiveCount B ≤ nonpositiveCount A := by
  rw [hB]
  apply nonpositiveCount_compression_le A _ hA
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hV, fromBlocks_one]

end UnitaryOrbitAmplification
