/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LSpinSites
public import AmplificationProof.LBorderComparison
public import AmplificationProof.LBorderInertia

/-! # Bordered spin counts under a strict physical fit -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

local notation "Mat" X:arg => Matrix X X ℂ
private abbrev Spin := Fin 2 ⊕ Fin 2
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private def raising : Mat Spin :=
  let j : Mat (Fin 2) := !![0,1; 0,0]
  fromBlocks j 0 0 j

private def spinConstant : Mat Spin := lSpinInput 0

private def site (C : Mat Spin) (z : ℂ) : Mat Spin :=
  C + (z • raising + (z • raising)ᴴ)

private theorem site_input (z : ℂ) : site spinConstant z = lSpinInput z := by
  ext (i|i) (j|j) : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [site, spinConstant, raising, lSpinInput, lSpin, conjTranspose_apply, sub_eq_add_neg,
      add_comm]

private theorem site_output (z : ℂ) : site (spinConstant+1) z = lSpinOutput z := by
  ext (i|i) (j|j) : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [site, spinConstant, raising, lSpinInput, lSpinOutput, lSpin, conjTranspose_apply,
      sub_eq_add_neg, add_comm]

private theorem spinConstant_hermitian : spinConstant.IsHermitian := by
  change spinConstantᴴ = spinConstant
  ext (i|i) (j|j) : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [spinConstant, lSpinInput, lSpin, conjTranspose_apply]

private def physical (C : Mat Spin) (A : Mat I) : Mat (Spin × I) :=
  C ⊗ₖ (1 : Mat I) + (raising ⊗ₖ A + (raising ⊗ₖ A)ᴴ)

omit [Fintype I] in
private theorem physical_hermitian (C : Mat Spin) (hC : C.IsHermitian) (A : Mat I) :
    (physical C A).IsHermitian := by
  change _ᴴ = _
  simp [physical, conjTranspose_kronecker, hC.eq, add_comm]

private theorem physical_conj (C : Mat Spin) (A : Mat I) (V : unitaryGroup I ℂ) :
    ((1 : Mat Spin) ⊗ₖ V.val)ᴴ * physical C A * ((1 : Mat Spin) ⊗ₖ V.val) =
      physical C (V.valᴴ * A * V.val) := by
  have hv : V.valᴴ * V.val = 1 := V.property.1
  simp only [physical, conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
    one_mul, mul_one, hv]
  simp only [mul_assoc]

omit [Fintype I] in
private theorem physical_diagonal (C : Mat Spin) (a : I → ℂ) :
    physical C (diagonal a) = blockDiagonal (fun i ↦ site C (a i)) := by
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases h : i=j
  · subst j
    simp [physical, site, Matrix.kroneckerMap_apply, conjTranspose_apply, mul_comm]
  · simp [physical, site, Matrix.kroneckerMap_apply, conjTranspose_apply,
      blockDiagonal_apply, h, Ne.symm h]

private theorem double_posDef (A : Mat K) (ha : A.PosDef) :
    (fromBlocks A (0 : Mat K) 0 A).PosDef := by
  let _ := A.invertibleOfIsUnitDet (A.isUnit_iff_isUnit_det.mp ha.isUnit)
  have h := (PosDef.fromBlocks₁₁ (0 : Mat K) A ha).mpr (by simpa using ha.posSemidef)
  apply (by simpa using h : (fromBlocks A (0 : Mat K) 0 A).PosSemidef).posDef_iff_det_ne_zero.mpr
  rw [det_fromBlocks_zero₂₁]
  exact mul_ne_zero (ne_of_gt ha.det_pos) (ne_of_gt ha.det_pos)

private theorem physical_gap [Nonempty I] (A B : Mat I) (h : ‖B-A‖<1) :
    (physical (spinConstant+1) B - physical spinConstant A).PosDef := by
  let M := hallSpin 1 (B-A)
  let e := Equiv.sumProdDistrib (Fin 2) (Fin 2) I
  have hM : M.PosDef := (hallSpin_posDef_iff 1 _ zero_lt_one).mpr h
  have he : physical (spinConstant+1) B - physical spinConstant A =
      (fromBlocks M (0 : Mat (Fin 2 × I)) 0 M).submatrix e e := by
    ext ⟨s,i⟩ ⟨q,j⟩
    obtain s|s := s <;> obtain q|q := q <;> fin_cases s <;> fin_cases q <;>
      by_cases hij : i=j <;>
      simp [physical, raising, M, hallSpin, hallSpinIndex, e, Equiv.sumProdDistrib,
        hermitianDilation, Matrix.kroneckerMap_apply, conjTranspose_apply,
        hij, Ne.symm, sub_eq_add_neg] <;> abel
  rw [he]
  exact (double_posDef M hM).submatrix e.injective

private theorem diagonal_count {J : Type*} [Fintype J] [DecidableEq J]
    (H : I → Mat J) (p : ℂ → Prop) [DecidablePred p] :
    (blockDiagonal H).charpoly.roots.countP p = ∑ i, (H i).charpoly.roots.countP p := by
  have hc : (blockDiagonal H).charmatrix = blockDiagonal (fun i ↦ (H i).charmatrix) := by
    ext ⟨s,i⟩ ⟨t,j⟩
    by_cases h : i=j
    · subst j
      simp [charmatrix_apply, diagonal_apply, blockDiagonal_apply]
    · simp [blockDiagonal_apply, h]
  have hd : (blockDiagonal H).charpoly = ∏ i, (H i).charpoly := by
    change (blockDiagonal H).charmatrix.det = _
    rw [hc, det_blockDiagonal]
    rfl
  rw [hd, Polynomial.roots_prod]
  · exact map_sum (Multiset.countPAddMonoidHom p) _ _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (H i).charpoly_monic.ne_zero

private theorem lift_column_injective (u : Matrix Spin Unit ℂ) (hu : u≠0) :
    Function.Injective (u ⊗ₖ (1 : Mat I)).mulVec := by
  obtain ⟨s,hs⟩ : ∃ s, u s () ≠ 0 := by
    by_contra! h
    exact hu (Matrix.ext fun i ⟨⟩ ↦ h i)
  intro x y hxy
  funext ⟨⟨⟩,i⟩
  have h := congrFun hxy (s,i)
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, ite_mul, hs] using h


private def physicalBorder (C : Mat Spin) (A : Mat I) (u : Matrix Spin Unit ℂ) (t : ℝ) :
    Mat ((Spin × I) ⊕ (Unit × I)) :=
  let U := u ⊗ₖ (1 : Mat I)
  fromBlocks (physical C A) U Uᴴ ((t : ℂ) • 1)

private theorem physicalBorder_conj_charpoly (C : Mat Spin) (A : Mat I) (V : unitaryGroup I ℂ)
    (u : Matrix Spin Unit ℂ) (t : ℝ) :
    (physicalBorder C (V.valᴴ*A*V.val) u t).charpoly = (physicalBorder C A u t).charpoly := by
  let P := fromBlocks ((1 : Mat Spin) ⊗ₖ V.val) (0 : Matrix (Spin × I) (Unit × I) ℂ) 0
    ((1 : Mat Unit) ⊗ₖ V.val)
  have hV : V.valᴴ*V.val=1 := V.property.1
  have hV' : V.val*V.valᴴ=1 := V.property.2
  have hp : P*Pᴴ=1 := by
    simp [P, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_kronecker,
      ← mul_kronecker_mul, hV', fromBlocks_one]
  have he : Pᴴ * physicalBorder C A u t * P = physicalBorder C (V.valᴴ*A*V.val) u t := by
    simp only [P, physicalBorder, fromBlocks_conjTranspose, fromBlocks_multiply,
      conjTranspose_zero]
    simp [conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_smul, hV]
    simpa only [conjTranspose_kronecker, conjTranspose_one] using physical_conj C A V
  rw [← he, charpoly_mul_comm, ← mul_assoc, hp, one_mul]

private theorem physicalBorder_diagonal_count (C : Mat Spin) (a : I → ℂ) (u : Matrix Spin Unit ℂ)
    (t : ℝ) (p : ℂ → Prop) [DecidablePred p] :
    (physicalBorder C (diagonal a) u t).charpoly.roots.countP p =
      ∑ i, (fromBlocks (site C (a i)) u uᴴ ((t : ℂ) • (1 : Mat Unit))).charpoly.roots.countP p := by
  let e := Equiv.sumProdDistrib Spin Unit I
  let H (i : I) := fromBlocks (site C (a i)) u uᴴ ((t : ℂ) • (1 : Mat Unit))
  have he : reindex e.symm e.symm (physicalBorder C (diagonal a) u t) = blockDiagonal H := by
    ext ⟨s,i⟩ ⟨q,j⟩
    change physicalBorder C (diagonal a) u t (e (s,i)) (e (q,j)) = _
    cases s <;> cases q <;> by_cases hij : i=j <;>
      simp [physicalBorder, physical_diagonal, e, Equiv.sumProdDistrib, H, blockDiagonal_apply,
        Matrix.kroneckerMap_apply, conjTranspose_apply, hij, Ne.symm]
  rw [← charpoly_reindex e.symm (physicalBorder C (diagonal a) u t), he]
  exact diagonal_count H p

/-- A strict fit between two diagonal matrices bounds the sum of weak upper
site counts by the sum of strict lower site counts for every common border. -/
theorem lSpin_weighted_counts_of_strict_fit [Nonempty I] (a b : I → ℂ)
    (u : Matrix (Fin 2 ⊕ Fin 2) Unit ℂ) (hu : u≠0) (t : ℝ)
    (hfit : orbitDist (diagonal a) (diagonal b) < 1) :
    (∑ i, nonpositiveCount (lBorder (lSpinOutput (b i)) u t)) ≤
      ∑ i, negativeCount (lBorder (lSpinInput (a i)) u t) := by
  let A := diagonal a
  let B := diagonal b
  obtain ⟨V,hV⟩ := exists_orbitDist_eq A B
  let B' := V.valᴴ * B * V.val
  have hnorm : ‖B'-A‖<1 := by
    rw [norm_sub_rev]
    exact hV.symm.trans_lt hfit
  have hw := nonpositiveCount_bordered_le_negativeCount
    (physical spinConstant A) (physical (spinConstant+1) B')
    (physical_hermitian _ spinConstant_hermitian _)
    (physical_hermitian _ (spinConstant_hermitian.add isHermitian_one) _)
    (physical_gap A B' hnorm) _ (lift_column_injective (I := I) u hu)
    ((t : ℂ) • (1 : Mat (Unit × I))) (by simp [IsHermitian])
  change (physicalBorder (spinConstant+1) B' u t).charpoly.roots.countP
    (fun z ↦ z.re ≤ 0) ≤
    (physicalBorder spinConstant A u t).charpoly.roots.countP (fun z ↦ z.re < 0) at hw
  rw [physicalBorder_conj_charpoly (spinConstant+1) B V u t,
    physicalBorder_diagonal_count (spinConstant+1) b,
    physicalBorder_diagonal_count spinConstant a] at hw
  simpa only [site_output, site_input, lBorder, nonpositiveCount, negativeCount] using hw

end UnitaryOrbitAmplification
