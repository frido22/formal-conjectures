/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.IrreducibleFourPencilData
public import AmplificationProof.StrictGram
public import AmplificationProof.Separation

/-! # Four-dimensional pencil bounds for two three-site omissions -/

@[expose] public section

namespace UnitaryOrbitAmplification.IrreducibleFourExample

open Matrix Complex PencilData
open scoped Matrix.Norms.L2Operator

private abbrev Spin := Fin 2 ⊕ Fin 2
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

private def e : Spin ≃ Fin 4 := finSumFinEquiv

private def U : Mat4 := !![1,0,1,0; -I,0,I,0; 0,1,0,1; 0,-I,0,I]
private noncomputable def V : Mat4 := (1/2 : ℂ) • Uᴴ

private theorem uv : U * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.one_apply,
      cons_val_two, cons_val_three] <;> apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private theorem vu : V * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, V, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.one_apply,
      cons_val_two, cons_val_three] <;> apply Complex.ext <;>
      norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]

private noncomputable def basis (A : Mat4) : Mat4 := V * A * U

private theorem basis_charpoly (A : Mat4) : (basis A).charpoly = A.charpoly := by
  rw [basis, charpoly_mul_comm, ← Matrix.mul_assoc, uv, Matrix.one_mul]

private noncomputable def aux (M : QMat 4) : Matrix Spin Spin ℂ :=
  (basis (liftQ M)).submatrix e e

private theorem aux_hermitian (M : QMat 4) (hM : Mᵀ = M) : (aux M).IsHermitian := by
  have hm : (liftQ M).IsHermitian := by
    apply IsHermitian.ext
    intro i j
    have h : M j i = M i j := congrFun (congrFun hM i) j
    simp [liftQ, h]
  have h := (isHermitian_conjTranspose_mul_mul U hm).smul
    (show IsSelfAdjoint (1/2 : ℂ) by simp [IsSelfAdjoint])
  apply IsHermitian.submatrix _ e
  simpa only [basis, V, Matrix.smul_mul] using h

/-- The Gaussian rational with the prescribed real and imaginary coordinates. -/
def qsite (x y : ℚ) : ℂ := (x : ℂ) + (y : ℂ) * I

private theorem spin_coordinates (x y : ℚ) :
    (qsite x y • spinUpper 2 + (qsite x y • spinUpper 2)ᴴ) =
      (basis (liftQ (realSpin x y))).submatrix e e := by
  have h₀ : e (Sum.inl 0) = 0 := rfl
  have h₁ : e (Sum.inl 1) = 1 := rfl
  have h₂ : e (Sum.inr 0) = 2 := rfl
  have h₃ : e (Sum.inr 1) = 3 := rfl
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.submatrix_apply, basis, V, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num [h₀, h₁, h₂, h₃, spinUpper, realSpin, liftQ, U, qsite,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def,
      cons_val_two, cons_val_three] <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

private theorem qlift_site (M : QMat 4) (x y t : ℚ) :
    liftQ (siteMatrix M x y t) = liftQ M + liftQ (realSpin x y) - scalar _ (t : ℂ) := by
  ext i j
  by_cases h : i = j <;>
    simp [siteMatrix, liftQ, scalar_apply, h]

private theorem basis_scalar (t : ℚ) : basis (scalar _ (t : ℂ)) = scalar _ (t : ℂ) := by
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, basis,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, vu]

private theorem count_at_site (M : QMat 4) (x y t : ℚ) :
    siteCount (aux M) (qsite x y) (· < (t : ℝ)) = negativeCount (liftQ (siteMatrix M x y t)) := by
  have hs : shiftedSite (aux M) (qsite x y) (t : ℝ) =
      (basis (liftQ (siteMatrix M x y t))).reindex e.symm e.symm := by
    rw [shiftedSite, spin_coordinates, qlift_site]
    have h : basis (liftQ M + liftQ (realSpin x y) - scalar _ (t : ℂ)) =
        basis (liftQ M) + basis (liftQ (realSpin x y)) - scalar _ (t : ℂ) := by
      simpa only [basis, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul] using
        congrArg (fun C ↦ basis (liftQ M) + basis (liftQ (realSpin x y)) - C) (basis_scalar t)
    rw [h]
    ext i j
    by_cases h' : i = j <;>
      simp [aux, Matrix.reindex_apply, Matrix.scalar_apply, h']
  have he : negativeCount (shiftedSite (aux M) (qsite x y) (t : ℝ)) =
      siteCount (aux M) (qsite x y) (· < (t : ℝ)) := by
    rw [negativeCount, shiftedSite, charpoly_sub_scalar, Complex.ofReal_ratCast]
    have h (p : Polynomial ℂ) := Polynomial.roots_comp_C_mul_X_add_C p 1 (t : ℂ) isUnit_one
    simp only [map_one, one_mul, Ring.inverse_one] at h
    rw [h, Multiset.countP_map]
    simp [siteCount, Complex.sub_re, Multiset.countP_eq_card_filter]
  rw [← he, hs, negativeCount, Matrix.charpoly_reindex, basis_charpoly, negativeCount]

/-- A strict gap in the certified rational pivot counts gives a lower bound for
every amplification of spectra with rational real and imaginary coordinates. -/
theorem rationalCoordinatePencil_lower {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (M : QMat 4) (hM : Mᵀ = M) (a b : J → ℂ) (p q : J → ℚ × ℚ)
    (hp : ∀ i, a i = qsite (p i).1 (p i).2) (hq : ∀ i, b i = qsite (q i).1 (q i).2)
    (r : ℚ) (u v : J → ℕ)
    (hc : ∀ i, pivots 3 (siteMatrix M (p i).1 (p i).2 0) = some (u i) ∧
      pivots 3 (siteMatrix M (q i).1 (q i).2 (-r)) = some (v i))
    (gap : ∑ i, u i < ∑ i, v i) (k : ℕ) [NeZero k] :
    (r : ℝ) ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  have ha (i : J) : siteCount (aux M) (a i) (· < (0 : ℝ)) = u i := by
    rw [hp]
    have he := count_at_site M (p i).1 (p i).2 0
    rw [Rat.cast_zero] at he
    exact he.trans (pivots_sound 3 _ (siteMatrix_symmetric M hM ..) _ (hc i).1)
  have hb (i : J) : siteCount (aux M) (b i) (· < ((-r : ℚ) : ℝ)) = v i := by
    rw [hq, count_at_site]
    exact pivots_sound 3 _ (siteMatrix_symmetric M hM ..) _ (hc i).2
  have hg : (∑ i, siteCount (aux M) (a i) (· < (0 : ℝ))) <
      ∑ i, siteCount (aux M) (b i) (· < ((-r : ℚ) : ℝ)) := by simpa only [ha, hb] using gap
  rw [← pencil_site_counts (aux M) (aux_hermitian M hM) a,
    ← pencil_site_counts (aux M) (aux_hermitian M hM) b] at hg
  have hw := pencil_inertia_lower_bound (aux M) (aux_hermitian M hM) k (diagonal a) (diagonal b)
    ((-r : ℚ) : ℝ) 0 (hg.trans_le (Finset.card_le_card (by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩)))
  simpa using hw

end UnitaryOrbitAmplification.IrreducibleFourExample
