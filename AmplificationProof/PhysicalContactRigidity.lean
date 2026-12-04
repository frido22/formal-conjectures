/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PhysicalSpinInertia
public import AmplificationProof.QuadraticMomentHull

/-! # Optimal alignments from a common invertible contact frame -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" I:arg => Matrix I I ℂ

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Vectorize a contact frame with the spin coordinate first. -/
def physicalFrameVector (T : Mat I) : I × I → ℂ := fun p ↦ T p.1 p.2

theorem physicalFrameVector_action (C T : Mat I) :
    ((1 : Mat I) ⊗ₖ C) *ᵥ physicalFrameVector T = physicalFrameVector (T*Cᵀ) := by
  ext ⟨s,j⟩
  simp [physicalFrameVector,mulVec,dotProduct,Matrix.mul_apply,kroneckerMap_apply,one_apply,
    Fintype.sum_prod_type,mul_comm]

/-- An invertible contact frame in a normal matrix pencil generates an independent
family of null vectors indexed by the diagonal entries in any spectral basis. -/
theorem kernel_family_of_full_contact (A T : Mat I) (H : Mat (I × I)) (normal : IsStarNormal A)
    (full : IsUnit T) (hit : H *ᵥ physicalFrameVector T=0)
    (commute : ∀ C : Mat I, Commute C A → Commute ((1 : Mat I) ⊗ₖ C) H) :
    ∃ F : (I → ℂ) →ₗ[ℂ] H.mulVecLin.ker, Function.Injective F ∧
      ∀ f, ∃ C : Mat I, Commute C A ∧ (F f).val = ((1 : Mat I) ⊗ₖ C) *ᵥ physicalFrameVector T := by
  classical
  let : IsStarNormal A := normal
  let e := Fintype.equivFin I
  let φ := reindexStarAlgEquiv e.symm
  obtain ⟨a₀,U₀,h₀⟩ := Matrix.exists_unitary_diagonal_of_normal (φ.symm A) (IsStarNormal.map φ.symm A)
  let U : unitaryGroup I ℂ := ⟨φ U₀.val,Unitary.map_mem φ U₀.property⟩
  let a := a₀ ∘ e
  have diag : φ (diagonal a₀)=diagonal a := submatrix_diagonal_equiv a₀ e
  change φ.symm A=U₀.val*diagonal a₀*star U₀.val at h₀
  have hA : A=U.val*diagonal a*U.valᴴ := by
    change A=φ U₀.val*diagonal a*star (φ U₀.val)
    simpa only [StarAlgEquiv.apply_symm_apply,map_mul,map_star,diag] using congrArg φ h₀
  let D (f : I → ℂ) := U.val*diagonal f*U.valᴴ
  let F : (I → ℂ) →ₗ[ℂ] (I × I → ℂ) := {
    toFun f := physicalFrameVector (T*(D f)ᵀ)
    map_add' x y := by
      dsimp only [D]
      rw [show diagonal (x+y)=diagonal x+diagonal y from (diagonal_add x y).symm,Matrix.mul_add,
        Matrix.add_mul,transpose_add,Matrix.mul_add]
      rfl
    map_smul' c f := by
      dsimp only [D]
      rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul,transpose_smul,Matrix.mul_smul]
      rfl }
  have faithful : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have mat : T*(D f)ᵀ=0 := Matrix.ext fun i j ↦ congrFun hf (i,j)
    have zero := full.mul_left_cancel (mat.trans (Matrix.mul_zero T).symm)
    have z : D f=0 := by simpa using congrArg Matrix.transpose zero
    have y := congrArg (fun C : Mat I ↦ U.valᴴ*C*U.val) z
    simp only [D,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,
      show U.valᴴ*U.val=1 from U.property.1,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at y
    exact funext fun i ↦ by simpa using congrArg (fun C : Mat I ↦ C i i) y
  have dA (f : I → ℂ) : Commute (D f) A := by
    change D f*A=A*D f
    rw [hA]
    simp only [D,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ U.val,
      show U.valᴴ*U.val=1 from U.property.1,Matrix.one_mul,← Matrix.mul_assoc (diagonal _) (diagonal _),
      diagonal_mul_diagonal,mul_comm (f _) (a _)]
  have killed (f : I → ℂ) : F f ∈ H.mulVecLin.ker := by
    change H *ᵥ physicalFrameVector (T*(D f)ᵀ)=0
    rw [← physicalFrameVector_action,mulVec_mulVec,← (commute _ (dA f)).eq,← mulVec_mulVec,hit,mulVec_zero]
  exact ⟨F.codRestrict H.mulVecLin.ker killed,fun _ _ h ↦ faithful (congrArg Subtype.val h),
    fun f ↦ ⟨D f,dA f,(physicalFrameVector_action _ _).symm⟩⟩

/-- Commutants of a normal site act on the physical spin pencil in each physical fiber. -/
theorem physical_lifted_commute_pencil (S A : Mat (Fin 4)) (normal : IsStarNormal A) (C : Mat (Fin 4))
    (ca : Commute C A) : Commute ((1 : Mat (Fin 4)) ⊗ₖ C) (RealFourSpin.pencil S A) := by
  change _*RealFourSpin.pencil S A=RealFourSpin.pencil S A*_
  simp only [RealFourSpin.pencil,Matrix.mul_add,Matrix.add_mul,conjTranspose_kronecker,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,ca.eq,show C*Aᴴ=Aᴴ*C from (normal.commute_star_right ca).eq]

end UnitaryOrbitAmplification
