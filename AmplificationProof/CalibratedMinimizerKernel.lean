/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.StationaryPencilCalibration
public import AmplificationProof.SecondVariation

/-! # Common kernels of amplified trials at a calibrated radius -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Module
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" I:arg => Matrix I I ℂ

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A spectral cutoff counts the roots in each physical site block with multiplicity. -/
theorem block_site_root_count (H : I → Mat J) (p : ℂ → Prop) [DecidablePred p] :
    (blockDiagonal H).charpoly.roots.countP p=∑ i, (H i).charpoly.roots.countP p := by
  have h : (blockDiagonal H).charmatrix=blockDiagonal (fun i ↦ (H i).charmatrix) := by
    ext ⟨s,i⟩ ⟨t,j⟩
    by_cases eq : i=j
    · subst j
      simp [charmatrix_apply,diagonal_apply,blockDiagonal_apply]
    · simp [blockDiagonal_apply,eq]
  have poly : (blockDiagonal H).charpoly=∏ i, (H i).charpoly := by
    change (blockDiagonal H).charmatrix.det=_
    rw [h,det_blockDiagonal]
    rfl
  rw [poly,Polynomial.roots_prod]
  · exact map_sum (Multiset.countPAddMonoidHom p) _ _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (H i).charpoly_monic.ne_zero

private theorem repeated_site_count (k : ℕ) (H : I → Mat J) (p : ℂ → Prop) [DecidablePred p] :
    (blockDiagonal (fun v : I×Fin k ↦ H v.1)).charpoly.roots.countP p=
      k*(∑ i, (H i).charpoly.roots.countP p) := by
  rw [block_site_root_count,Fintype.sum_prod_type]
  simp [Finset.mul_sum]

omit [Fintype I] in
private theorem shifted_blocks {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (a : I → ℂ) (t : ℝ) :
    blockDiagonal (fun i ↦ shiftedSite S (a i) t)=hermitianPencil S (diagonal a)-t • 1 := by
  rw [hermitianPencil_diagonal]
  ext ⟨s,i⟩ ⟨q,j⟩
  by_cases eq : i=j
  · subst j
    simp [shiftedSite,scalar_apply,Matrix.one_apply,Matrix.diagonal_apply,Complex.real_smul]
  · simp [blockDiagonal_apply,eq]

/-- A physical fit gives a positive semidefinite gap on every standard spin pencil. -/
theorem ordered_spin_pencils {m : ℕ} (S : Mat (Fin m ⊕ Fin m))
    (A B : Mat I) (r : ℝ) (fit : ‖A-B‖≤r) :
    (hermitianPencil S B+r • 1-hermitianPencil S A).PosSemidef := by
  let e : (Fin m ⊕ Fin m) × I → (I⊕I) × Fin m := fun p ↦
    match p.1 with
    | .inl h => (.inl p.2,h)
    | .inr h => (.inr p.2,h)
  have hp := ((norm_dilation_gap_posSemidef (A-B) r fit).kronecker
    (PosSemidef.one : (1 : Mat (Fin m)).PosSemidef)).submatrix e
  have eq : hermitianPencil S B+r • 1-hermitianPencil S A=
      ((r • (1 : Mat (I ⊕ I))-hermitianDilation (A-B)) ⊗ₖ (1 : Mat (Fin m))).submatrix e e := by
    ext ⟨s,i⟩ ⟨t,j⟩
    cases s with | inl h | inr h =>
      cases t with | inl l | inr l =>
        by_cases eq : h=l <;> simp [e,hermitianPencil,hermitianDilation,spinUpper,
          kroneckerMap_apply,conjTranspose_apply,Matrix.one_apply,eq,Ne.symm,Complex.real_smul]
  rw [eq]
  exact hp

/-- At a certified radius, each unit of strict-to-weak site surplus forces one
common input/output contact per copy for the actual trial, including trials
which mix the copies. Both kernels are written in the input coordinates. -/
theorem calibrated_amplified_common_kernel [Nonempty I] {m k : ℕ} [NeZero m] [NeZero k]
    (S : Mat (Fin m ⊕ Fin m)) (hS : S.IsHermitian) (a b : I → ℂ) (r : ℝ) (d : ℕ)
    (index : (∑ i, negativeCount (shiftedSite S (a i) 0))+d ≤
      ∑ j, nonpositiveCount (shiftedSite S (b j) (-r)))
    (W : unitaryGroup (I×Fin k) ℂ)
    (fit : ‖diagonal (a ∘ Prod.fst)-W.valᴴ*diagonal (b ∘ Prod.fst)*W.val‖ ≤ r) :
    let V := (1 : Mat (Fin m ⊕ Fin m)) ⊗ₖ W.val
    let X := blockDiagonal (fun p : I×Fin k ↦ shiftedSite S (a p.1) 0)
    let Y := Vᴴ*blockDiagonal (fun p : I×Fin k ↦ shiftedSite S (b p.1) (-r))*V
    k*d ≤ finrank ℂ (X.mulVecLin.ker ⊓ Y.mulVecLin.ker :
      Submodule ℂ (((Fin m ⊕ Fin m) × (I × Fin k)) → ℂ)) := by
  intro V X Y
  let A := diagonal (a ∘ (Prod.fst : I × Fin k → I))
  let B := diagonal (b ∘ (Prod.fst : I × Fin k → I))
  let Y₀ := blockDiagonal (fun p : I×Fin k ↦ shiftedSite S (b p.1) (-r))
  have unit : V∈unitaryGroup _ ℂ := kronecker_mem_unitary (one_mem _) W.property
  have xx : X=hermitianPencil S A := by
    simpa only [X,A,Function.comp_apply,zero_smul,sub_zero] using
      shifted_blocks S (a ∘ (Prod.fst : I × Fin k → I)) 0
  have yy : Y₀=hermitianPencil S B+r • 1 := by
    simpa only [Y₀,B,Function.comp_apply,neg_smul,sub_neg_eq_add] using
      shifted_blocks S (b ∘ (Prod.fst : I × Fin k → I)) (-r)
  have conjP : Vᴴ*hermitianPencil S B*V=hermitianPencil S (W.valᴴ*B*W.val) := by
    simp only [V,hermitianPencil,conjTranspose_kronecker,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,
      one_mul,mul_one,show W.valᴴ*W.val=1 from W.property.1]
    simp only [mul_assoc]
  have fy : Y=hermitianPencil S (W.valᴴ*B*W.val)+r • 1 := by
    change Vᴴ*Y₀*V=_
    rw [yy,Matrix.mul_add,Matrix.add_mul,conjP]
    simp [show Vᴴ*V=1 from unit.1]
  have hX : X.IsHermitian := xx ▸ hermitianPencil_selfAdjoint S hS _
  have hY : Y.IsHermitian := by
    rw [fy]
    exact (show (hermitianPencil S (W.valᴴ*B*W.val)).IsHermitian from hermitianPencil_selfAdjoint S hS _).add
      (isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial r)))
  have order : (Y-X).PosSemidef := by rw [fy,xx]; exact ordered_spin_pencils S A _ r fit
  have nX : negativeCount X=k*(∑ i, negativeCount (shiftedSite S (a i) 0)) :=
    repeated_site_count k (fun i ↦ shiftedSite S (a i) 0) _
  have poly : Y.charpoly=Y₀.charpoly := by
    change (Vᴴ*Y₀*V).charpoly=_
    rw [charpoly_mul_comm,← Matrix.mul_assoc,show V*Vᴴ=1 from unit.2,Matrix.one_mul]
  have nY : nonpositiveCount Y=k*(∑ i, nonpositiveCount (shiftedSite S (b i) (-r))) := by
    unfold nonpositiveCount
    rw [poly]
    exact repeated_site_count k (fun i ↦ shiftedSite S (b i) (-r)) _
  have bound := monotone_inertia_common_kernel_bound X Y hX hY order
  rw [nY,nX] at bound
  have gap := Nat.mul_le_mul_left k index
  rw [Nat.mul_add] at gap
  omega

end UnitaryOrbitAmplification
