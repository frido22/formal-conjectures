/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PhysicalSpinInertia
public import AmplificationProof.IrreducibleFourPencilData
public import AmplificationProof.RadicalFourData

/-! # Strict input inertia of the exact unit-radius four-site example -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix Complex RadicalFourArithmetic IrreducibleFourExample.PencilData
open scoped Kronecker Matrix.Norms.L2Operator

private def qK : QMat 4 := fun i j ↦ (rawK i j).re.re
private def x (i : Four) : ℚ := (rawSites i).re.re
private def y (i : Four) : ℚ := (rawSites i).im.re
private noncomputable def z (i : Four) : ℂ := ⟨(x i : ℝ), (y i : ℝ)⟩

private theorem qK_symm : qKᵀ = qK := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem qK_eq : K = liftQ qK := by
  have h (i j : Four) : rawK i j = rat (qK i j) 0 := by fin_cases i <;> fin_cases j <;> rfl
  ext i j : 1
  change catSqrt radicand (rawK i j) = (qK i j : ℂ)
  rw [h]
  apply Complex.ext <;> simp [rat]

theorem K_hermitian : K.IsHermitian := by
  rw [qK_eq]
  apply IsHermitian.ext
  intro i j
  have h : qK j i = qK i j := congrFun (congrFun qK_symm i) j
  simp [liftQ, h]

private theorem A_eq : A = diagonal z := by
  have h (i : Four) : rawSites i = rat (x i) (y i) := by fin_cases i <;> rfl
  ext i j : 1
  by_cases hi : i = j
  · subst j
    change catSqrt radicand (diagonal rawSites i i) = diagonal z i i
    rw [diagonal_apply_eq, diagonal_apply_eq, h]
    apply Complex.ext <;> simp [rat, z]
  · simp [A, evaluated, rawA, Matrix.diagonal_apply_ne _ hi]

private theorem on_site (u v : ℚ) :
    let w : ℂ := ⟨(u : ℝ), (v : ℝ)⟩
    w • RealFourSpin.upper + (w • RealFourSpin.upper)ᴴ = liftQ (realSpin u v) := by
  dsimp only
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [RealFourSpin.upper, liftQ, realSpin, cons_val_two, cons_val_three, Complex.star_def,
      Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im] <;> ring

/-- The rational spin block of the source at one physical site. -/
def sourceBlock (i : Four) : QMat 4 :=
  siteMatrix (fun s t ↦ (rawK s t).re.re) (rawSites i).re.re (rawSites i).im.re 0

theorem source_block_diagonal : RealFourSpin.pencil K A = blockDiagonal (fun i ↦ liftQ (sourceBlock i)) := by
  have site (i : Four) : K + (z i • RealFourSpin.upper + (z i • RealFourSpin.upper)ᴴ) = liftQ (sourceBlock i) := by
    have hc : z i • RealFourSpin.upper + (z i • RealFourSpin.upper)ᴴ = liftQ (realSpin (x i) (y i)) :=
      on_site (x i) (y i)
    rw [qK_eq, hc]
    change liftQ qK + liftQ (realSpin (x i) (y i)) = liftQ (siteMatrix qK (x i) (y i) 0)
    ext k l : 1
    simp [siteMatrix, liftQ]
  have full : RealFourSpin.pencil K (diagonal z) = blockDiagonal
      (fun i ↦ K + (z i • RealFourSpin.upper + (z i • RealFourSpin.upper)ᴴ)) := by
    ext ⟨s,i⟩ ⟨t,j⟩ : 1
    by_cases hi : i = j
    · subst j
      simp [RealFourSpin.pencil, Matrix.kroneckerMap_apply, conjTranspose_apply, mul_comm]
    · simp [RealFourSpin.pencil, Matrix.kroneckerMap_apply, conjTranspose_apply,
        blockDiagonal_apply, hi, Ne.symm hi]
  rw [A_eq, full]
  simp only [site]

private theorem block_count (i : Four) :
    negativeCount (liftQ (sourceBlock i)) = (![1,1,2,1] : Four → ℕ) i := by
  apply pivots_sound 3 _ (siteMatrix_symmetric qK qK_symm ..)
  fin_cases i <;> decide +kernel

/-- Strict counts add over blocks indexed by physical site. -/
theorem negativeCount_blockDiagonal {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : I → Matrix J J ℂ) : negativeCount (blockDiagonal M) = ∑ i, negativeCount (M i) := by
  have hc : (blockDiagonal M).charpoly = ∏ i, (M i).charpoly := by
    change (blockDiagonal M).charmatrix.det = ∏ i, (M i).charmatrix.det
    have h : (blockDiagonal M).charmatrix = blockDiagonal (fun i ↦ (M i).charmatrix) := by
      ext ⟨s,i⟩ ⟨t,j⟩
      by_cases hij : i = j
      · subst j
        simp [charmatrix_apply, diagonal_apply, blockDiagonal_apply]
      · simp [blockDiagonal_apply, hij]
    rw [h, det_blockDiagonal]
  rw [negativeCount, hc, Polynomial.roots_prod]
  · exact map_sum (Multiset.countPAddMonoidHom (fun w : ℂ ↦ w.re < 0))
      (fun i ↦ (M i).charpoly.roots) _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (M i).charpoly_monic.ne_zero

/-- The four input sites have respectively one, one, two, and one strictly negative eigenvalues. -/
theorem source_physical_negative : negativeCount (RealFourSpin.pencil K A) = 5 := by
  rw [source_block_diagonal, negativeCount_blockDiagonal]
  simp only [block_count, Fin.sum_univ_four]
  rfl

end UnitaryOrbitAmplification.RadicalFourExample
