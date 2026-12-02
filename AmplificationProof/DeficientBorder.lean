/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.EndpointContact
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Weak inertia of the two Schur complements at a deficient Hall rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {X L J : Type*} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
  [Fintype J] [DecidableEq J]

/-- The physical spin difference after subtracting the two omitted sites. -/
noncomputable def hallBorderFit (R : Mat X) (C : Mat L) (B : Mat J)
    (P : Matrix X L ℂ) (Q : Matrix X J ℂ) : Mat X :=
  R - P*C*Pᴴ + Q*B*Qᴴ

/-- The Schur complement on the retained input and output coordinates. -/
noncomputable def hallBorderCore (R : Mat X) (C : Mat L) (B : Mat J)
    (P : Matrix X L ℂ) (Q : Matrix X J ℂ) : Mat (L ⊕ J) :=
  fromBlocks (C⁻¹-Pᴴ*R⁻¹*P) (-(Pᴴ*R⁻¹*Q)) (-(Qᴴ*R⁻¹*P)) (-B⁻¹-Qᴴ*R⁻¹*Q)

omit [Fintype X] [DecidableEq X] [DecidableEq L] [DecidableEq J] in
/-- The physical spin difference is Hermitian. -/
theorem hallBorderFit_isHermitian (R : Mat X) (C : Mat L) (B : Mat J)
    (P : Matrix X L ℂ) (Q : Matrix X J ℂ)
    (hR : R.IsHermitian) (hC : C.IsHermitian) (hB : B.IsHermitian) :
    (hallBorderFit R C B P Q).IsHermitian :=
  (hR.sub (isHermitian_mul_mul_conjTranspose P hC)).add (isHermitian_mul_mul_conjTranspose Q hB)

/-- The Schur complement is Hermitian. -/
theorem hallBorderCore_isHermitian (R : Mat X) (C : Mat L) (B : Mat J)
    (P : Matrix X L ℂ) (Q : Matrix X J ℂ)
    (hR : R.IsHermitian) (hC : C.IsHermitian) (hB : B.IsHermitian) :
    (hallBorderCore R C B P Q).IsHermitian := by
  apply (hC.inv.sub (isHermitian_conjTranspose_mul_mul P hR.inv)).fromBlocks
    _ (hB.inv.neg.sub (isHermitian_conjTranspose_mul_mul Q hR.inv))
  simp only [conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose, hR.inv.eq,
    Matrix.mul_assoc]

/-- A Hermitian matrix is strictly positive precisely when its weak negative count vanishes. -/
theorem nonpositiveCount_eq_zero_iff_posDef {A : Mat X} (hA : A.IsHermitian) :
    nonpositiveCount A = 0 ↔ A.PosDef := by
  rw [nonpositiveCount, hA.posDef_iff_eigenvalues_pos, hA.roots_charpoly_eq_eigenvalues,
    Multiset.countP_eq_zero]
  simp

/-- Schur complementation at a regular Hermitian pivot also preserves the count at zero. -/
theorem nonpositiveCount_schur [Nonempty L] (A : Mat X) (U : Matrix X L ℂ) (D : Mat L)
    (hA : A.IsHermitian) (hD : D.IsHermitian) (ha : A.det ≠ 0) :
    nonpositiveCount (fromBlocks A U Uᴴ D) =
      nonpositiveCount A + nonpositiveCount (D-Uᴴ*A⁻¹*U) := by
  have hn : (-A).det ≠ 0 := by simp [det_neg, ha]
  have hi : (-A)⁻¹ = -A⁻¹ := inv_eq_left_inv (by
    simp [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha)])
  have h := negativeCount_schur (-A) (-U) (-D) hA.neg hD.neg hn
  have hb : -(fromBlocks A U Uᴴ D) = fromBlocks (-A) (-U) (-U)ᴴ (-D) := by
    rw [fromBlocks_neg, conjTranspose_neg]
  have hs : -D-(-U)ᴴ*(-A)⁻¹*(-U) = -(D-Uᴴ*A⁻¹*U) := by
    rw [conjTranspose_neg, hi]
    simp [Matrix.neg_mul, Matrix.mul_neg]
    abel
  rw [← hb, hs] at h
  have h₁ := negativeCount_neg_add_nonpositiveCount _ (hA.fromBlocks (by rfl) hD : (fromBlocks A U Uᴴ D).IsHermitian)
  have h₂ := negativeCount_neg_add_nonpositiveCount A hA
  have h₃ := negativeCount_neg_add_nonpositiveCount _ (hD.sub (isHermitian_conjTranspose_mul_mul U hA.inv))
  rw [Fintype.card_sum] at h₁
  omega

/-- The physical and retained spin differences are complementary Schur complements
of one bordered Hermitian matrix. The identity includes nullities of both differences. -/
theorem nonpositiveCount_hallBorder [Nonempty X] [Nonempty L] (R : Mat X) (C : Mat L) (B : Mat J)
    (P : Matrix X L ℂ) (Q : Matrix X J ℂ)
    (hR : R.IsHermitian) (hC : C.IsHermitian) (hB : B.IsHermitian)
    (hr : R.det ≠ 0) (hc : C.det ≠ 0) (hb : B.det ≠ 0) :
    nonpositiveCount R + nonpositiveCount (hallBorderCore R C B P Q) =
      nonpositiveCount (C⁻¹) + nonpositiveCount (-B⁻¹) + nonpositiveCount (hallBorderFit R C B P Q) := by
  let D := fromBlocks C⁻¹ (0 : Matrix L J ℂ) 0 (-B⁻¹)
  let U := fromCols P Q
  have hD : D.IsHermitian := hC.inv.fromBlocks (by simp) hB.inv.neg
  have hi : D⁻¹ = fromBlocks C 0 0 (-B) := by
    apply inv_eq_left_inv
    simp [D, fromBlocks_multiply, Matrix.mul_neg,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc), mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)]
  have hd : D.det ≠ 0 := by
    have hcd := isUnit_nonsing_inv_det_iff.mpr (isUnit_iff_ne_zero.mpr hc)
    have hbd := isUnit_nonsing_inv_det_iff.mpr (isUnit_iff_ne_zero.mpr hb)
    simpa [D, det_fromBlocks_zero₂₁, det_neg] using And.intro hcd.ne_zero hbd.ne_zero
  have hdiag : nonpositiveCount D = nonpositiveCount (C⁻¹) + nonpositiveCount (-B⁻¹) := by
    rw [nonpositiveCount, show D.charpoly = _ from
      charpoly_fromBlocks_zero₂₁ C⁻¹ (0 : Matrix L J ℂ) (-B⁻¹),
      Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero),
      Multiset.countP_add]
    rfl
  have hcore : D-Uᴴ*R⁻¹*U = hallBorderCore R C B P Q := by
    simp only [D, U, hallBorderCore, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul]
    ext (i | i) (j | j) <;> simp
  have hfit : R-U*D⁻¹*Uᴴ = hallBorderFit R C B P Q := by
    rw [hi]
    simp only [U, hallBorderFit, fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, add_zero,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, Matrix.mul_neg,
      Matrix.neg_mul]
    abel
  have hswap : nonpositiveCount (fromBlocks R U Uᴴ D) = nonpositiveCount (fromBlocks D Uᴴ U R) := by
    have he : reindex (Equiv.sumComm X (L ⊕ J)) (Equiv.sumComm X (L ⊕ J)) (fromBlocks R U Uᴴ D) =
        fromBlocks D Uᴴ U R := fromBlocks_submatrix_sum_swap_sum_swap ..
    rw [← he]
    simp only [nonpositiveCount, charpoly_reindex]
  have h₁ := nonpositiveCount_schur R U D hR hD hr
  have h₂ := nonpositiveCount_schur D Uᴴ R hD hR hd
  rw [hcore] at h₁
  rw [conjTranspose_conjTranspose, hdiag, hfit] at h₂
  exact h₁.symm.trans (hswap.trans h₂)

/-- Equal inertia offsets let the same Hall defect be used before and after compression. -/
theorem nonpositiveCount_hallBorderCore [Nonempty X] [Nonempty L] (R : Mat X) (C : Mat L)
    (B : Mat J) (P : Matrix X L ℂ) (Q : Matrix X J ℂ)
    (hR : R.IsHermitian) (hC : C.IsHermitian) (hB : B.IsHermitian)
    (hr : R.det ≠ 0) (hc : C.det ≠ 0) (hb : B.det ≠ 0) {q : ℕ}
    (hq : nonpositiveCount R + q = nonpositiveCount (C⁻¹) + nonpositiveCount (-B⁻¹)) :
    nonpositiveCount (hallBorderCore R C B P Q) = q + nonpositiveCount (hallBorderFit R C B P Q) := by
  have h := nonpositiveCount_hallBorder R C B P Q hR hC hB hr hc hb
  omega

end UnitaryOrbitAmplification
