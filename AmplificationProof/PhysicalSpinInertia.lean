/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Physical strict and weak pencil cutoffs without spectral diagonalization -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Shifting the physical Hermitian matrix computes both cutoff counts from its inertia. -/
theorem physical_shifted_counts (H : Mat I) (hh : H.IsHermitian) (t : ℝ) :
    negativeCount (H - scalar I (t : ℂ)) = (Finset.univ.filter (fun i ↦ hh.eigenvalues₀ i < t)).card ∧
    nonpositiveCount (H - scalar I (t : ℂ)) = (Finset.univ.filter (fun i ↦ hh.eigenvalues₀ i ≤ t)).card := by
  have h (p : Polynomial ℂ) := Polynomial.roots_comp_C_mul_X_add_C p 1 (t : ℂ) isUnit_one
  simp only [map_one, one_mul, Ring.inverse_one] at h
  simp only [negativeCount, nonpositiveCount, charpoly_sub_scalar, h, hh.roots_charpoly_eq_eigenvalues₀,
    Multiset.countP_map, Function.comp_apply, Complex.sub_re, Complex.ofReal_re, sub_lt_zero,
    sub_nonpos, Multiset.filter_map, Multiset.card_map]
  exact ⟨rfl,rfl⟩

/-- A strict input and weak output inertia gap on the full physical matrices bounds
the orbit distance at every positive multiplicity. -/
theorem physical_pencil_inertia_lower [Nonempty I] {m : ℕ} [NeZero m]
    (S : Mat (Fin m ⊕ Fin m)) (hS : S.IsHermitian) (A B : Mat I) (lo hi : ℝ)
    (gap : negativeCount (hermitianPencil S A - scalar _ (hi : ℂ)) <
      nonpositiveCount (hermitianPencil S B - scalar _ (lo : ℂ))) (k : ℕ) [NeZero k] :
    hi - lo ≤ orbitDist (amplify k A) (amplify k B) := by
  apply pencil_inertia_lower_bound S hS k A B lo hi
  simpa only [(physical_shifted_counts _ (hermitianPencil_selfAdjoint S hS A) hi).1,
    (physical_shifted_counts _ (hermitianPencil_selfAdjoint S hS B) lo).2] using gap

namespace RealFourSpin

abbrev Spin := Fin 2 ⊕ Fin 2
abbrev Four := Fin 4

def base : Mat Four := !![1,0,1,0; -Complex.I,0,Complex.I,0;
  0,1,0,1; 0,-Complex.I,0,Complex.I]

def T : Matrix Four Spin ℂ := base.submatrix id finSumFinEquiv
noncomputable def V : Matrix Spin Four ℂ := (1/2 : ℂ) • Tᴴ

theorem tv : T * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, V, base, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply, finSumFinEquiv, Fin.castAdd, Fin.castLE, Fin.natAdd, cons_val_two, cons_val_three] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem vt : V * T = 1 := by
  have e₀ : finSumFinEquiv (Sum.inl (0 : Fin 2) : Spin) = 0 := rfl
  have e₁ : finSumFinEquiv (Sum.inl (1 : Fin 2) : Spin) = 1 := rfl
  have e₂ : finSumFinEquiv (Sum.inr (0 : Fin 2) : Spin) = 2 := rfl
  have e₃ : finSumFinEquiv (Sum.inr (1 : Fin 2) : Spin) = 3 := rfl
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [T, V, base, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply,
      Matrix.one_apply, e₀, e₁, e₂, e₃, cons_val_two, cons_val_three, Sum.inl_ne_inr, Sum.inr_ne_inl] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

/-- Spin coefficient in the basis where a scalar site has two copies of
the real matrix with rows (Re z, Im z) and (Im z, -Re z). -/
noncomputable def upper : Mat Four :=
  (1/2 : ℂ) • !![1,-Complex.I,0,0; -Complex.I,-1,0,0; 0,0,1,-Complex.I; 0,0,-Complex.I,-1]

theorem spin_transport : T * spinUpper 2 * V = upper := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, V, base, spinUpper, upper, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply, finSumFinEquiv, Fin.castAdd, Fin.castLE,
      Fin.natAdd, cons_val_two, cons_val_three] <;>
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

theorem adjoint_transport : T * (spinUpper 2)ᴴ * V = upperᴴ := by
  rw [← spin_transport]
  simp [V, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.mul_assoc]

noncomputable def seed (K : Mat Four) : Mat Spin := V*K*T

theorem seed_hermitian {K : Mat Four} (hK : K.IsHermitian) : (seed K).IsHermitian := by
  have h := (isHermitian_conjTranspose_mul_mul T hK).smul
    (show IsSelfAdjoint (1/2 : ℂ) by simp [IsSelfAdjoint])
  simpa only [seed, V, Matrix.smul_mul] using h

/-- The full physical pencil in real-spin coordinates, including for a nondiagonal input. -/
noncomputable def pencil (K : Mat Four) (A : Mat I) : Mat (Four × I) :=
  K ⊗ₖ (1 : Mat I) + (upper ⊗ₖ A + (upper ⊗ₖ A)ᴴ)

private theorem tensor_transport (C : Mat Spin) (A : Mat I) :
    (T ⊗ₖ (1 : Mat I)) * (C ⊗ₖ A) * (V ⊗ₖ (1 : Mat I)) = (T*C*V) ⊗ₖ A := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem transported (K : Mat Four) (A : Mat I) :
    (T ⊗ₖ (1 : Mat I)) * hermitianPencil (seed K) A * (V ⊗ₖ (1 : Mat I)) = pencil K A := by
  have hk : T*seed K*V = K := by
    rw [seed, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tv, Matrix.one_mul, Matrix.mul_assoc, tv, Matrix.mul_one]
  simp only [hermitianPencil, pencil, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
    tensor_transport, hk, spin_transport, adjoint_transport]

private theorem same_charpoly (K : Mat Four) (A : Mat I) :
    (pencil K A).charpoly = (hermitianPencil (seed K) A).charpoly := by
  rw [← transported]
  have hdim : Fintype.card (Spin × I) = Fintype.card (Four × I) := by simp [Spin, Four]
  rw [Matrix.charpoly_mul_comm_of_le _ _ hdim.le, hdim, Nat.sub_self, pow_zero, one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, vt, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.one_mul]

/-- The real-spin arithmetic of the physical pencils suffices to certify any two cutoffs. -/
theorem inertia_lower [Nonempty I] (K : Mat Four) (hK : K.IsHermitian) (A B : Mat I) (lo hi : ℝ)
    (gap : negativeCount (pencil K A - scalar _ (hi : ℂ)) <
      nonpositiveCount (pencil K B - scalar _ (lo : ℂ))) (k : ℕ) [NeZero k] :
    hi-lo ≤ orbitDist (amplify k A) (amplify k B) := by
  apply physical_pencil_inertia_lower (seed K) (seed_hermitian hK) A B lo hi _ k
  simpa only [negativeCount, nonpositiveCount, charpoly_sub_scalar, same_charpoly] using gap

/-- The cutoffs zero and minus one express an exact unit lower bound with an unshifted input. -/
theorem unit_lower [Nonempty I] (K : Mat Four) (hK : K.IsHermitian) (A B : Mat I)
    (gap : negativeCount (pencil K A) < nonpositiveCount (pencil K B + 1)) (k : ℕ) [NeZero k] :
    1 ≤ orbitDist (amplify k A) (amplify k B) := by
  have h : diagonal (fun _ : Four × I ↦ (-1 : ℂ)) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simpa using inertia_lower K hK A B (-1) 0 (by simpa [h] using gap) k

end RealFourSpin

end UnitaryOrbitAmplification
