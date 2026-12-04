/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Complex.Basic

/-! # Unitary diagonalization of a complex normal matrix -/

@[expose] public section

open Module WithLp
open scoped Matrix.Norms.L2Operator

namespace Matrix

private theorem jointEigenbasis {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (hn : finrank ℂ E = n)
    {S T : Module.End ℂ E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hST : Commute S T) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (s t : Fin n → ℂ),
      ∀ i, S (b i) = s i • b i ∧ T (b i) = t i • b i := by
  classical
  let J := T.Eigenvalues × S.Eigenvalues
  let V (p : J) := S.eigenspace p.2.val ⊓ T.eigenspace p.1.val
  have ho : OrthogonalFamily ℂ (fun p ↦ V p) (fun p ↦ (V p).subtypeₗᵢ) := by
    intro p q hpq x y
    apply hS.orthogonalFamily_eigenspace_inf_eigenspace hT
      (i := (p.1.val, p.2.val)) (j := (q.1.val, q.2.val)) _ x y
    exact fun h ↦ hpq (Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
  have hi : DirectSum.IsInternal V := by
    apply ho.isInternal_iff.mpr
    apply Submodule.orthogonal_eq_bot_iff.mpr
    apply top_unique
    rw [← hS.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hT hST]
    refine iSup_le fun a ↦ iSup_le fun b ↦ ?_
    by_cases ha : S.HasEigenvalue a
    · by_cases hb : T.HasEigenvalue b
      · exact le_iSup V ((⟨b, hb⟩, ⟨a, ha⟩) : J)
      · simp [not_not.mp (show ¬ T.eigenspace b ≠ ⊥ from hb)]
    · simp [not_not.mp (show ¬ S.eigenspace a ≠ ⊥ from ha)]
  let b := hi.subordinateOrthonormalBasis hn ho
  let j := fun i ↦ hi.subordinateOrthonormalBasisIndex hn i ho
  refine ⟨b, fun i ↦ (j i).2.val, fun i ↦ (j i).1.val, fun i ↦ ?_⟩
  have hx : b i ∈ V (j i) := hi.subordinateOrthonormalBasis_subordinate hn i ho
  exact ⟨Module.End.mem_eigenspace_iff.mp hx.1, Module.End.mem_eigenspace_iff.mp hx.2⟩

/-- A normal complex matrix has an orthonormal eigenbasis, including at repeated eigenvalues. -/
theorem exists_unitary_diagonal_of_normal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsStarNormal A) :
    ∃ (a : Fin n → ℂ) (U : unitaryGroup (Fin n) ℂ),
      A = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal a * star (U : Matrix (Fin n) (Fin n) ℂ) := by
  classical
  let R : Matrix (Fin n) (Fin n) ℂ := realPart A
  let I' : Matrix (Fin n) (Fin n) ℂ := imaginaryPart A
  have hR : (toEuclideanLin R).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (realPart A).2
  have hI : (toEuclideanLin I').IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (imaginaryPart A).2
  have hc : Commute R I' := by
    change Commute (realPart A : Matrix (Fin n) (Fin n) ℂ) (imaginaryPart A : Matrix (Fin n) (Fin n) ℂ)
    rw [realPart_apply_coe, imaginaryPart_apply_coe]
    have h := hA.star_comm_self
    exact ((((Commute.refl A).add_left h).sub_right
      (h.symm.add_left (Commute.refl (star A)))).smul_left _).smul_right _ |>.smul_right _
  have hlin : Commute (toEuclideanLin R) (toEuclideanLin I') :=
    hc.map (Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ (Fin n)))
  obtain ⟨b, s, t, hb⟩ := jointEigenbasis (by simp : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n)
    hR hI hlin
  let U : unitaryGroup (Fin n) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let a := fun i ↦ s i + Complex.I * t i
  have hd : A = R + Complex.I • I' := (realPart_add_I_smul_imaginaryPart A).symm
  have he (i : Fin n) : toEuclideanLin A (b i) = a i • b i := by
    rw [hd, map_add, map_smul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, (hb i).1, (hb i).2,
      a, add_smul, smul_smul]
  have hmul : A * (U : Matrix _ _ ℂ) = (U : Matrix _ _ ℂ) * diagonal a := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    change (A *ᵥ (b j).ofLp) i = a j * b j i
    exact congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i) (he j)
  exact ⟨a, U, by rw [← hmul, mul_assoc, U.property.2, mul_one]⟩

end Matrix
