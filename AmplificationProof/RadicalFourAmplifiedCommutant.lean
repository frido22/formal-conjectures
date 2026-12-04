/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourIrreducible

/-! # The commuting matrices after amplification of an irreducible pair -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker

/-- If the original pair has scalar joint commutant, its amplification has exactly
the full matrix algebra acting on the copy coordinate as joint commutant. -/
theorem amplified_scalar_commutant {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (A B : Matrix I I ℂ) (scalar : ∀ M, Commute M A → Commute M B → ∃ c : ℂ, M=c • 1)
    (X : Matrix (I × K) (I × K) ℂ) :
    Commute X (A ⊗ₖ (1 : Matrix K K ℂ)) ∧ Commute X (B ⊗ₖ (1 : Matrix K K ℂ)) ↔
      ∃ C : Matrix K K ℂ, X=(1 : Matrix I I ℂ) ⊗ₖ C := by
  constructor
  · rintro ⟨hA,hB⟩
    let block (v w : K) := X.submatrix (fun i ↦ (i,v)) (fun j ↦ (j,w))
    have cut (D : Matrix I I ℂ) (h : Commute X (D ⊗ₖ (1 : Matrix K K ℂ))) (v w : K) :
        Commute (block v w) D := by
      ext i j
      have eq := congrFun (congrFun h.eq (i,v)) (j,w)
      simpa [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul] using eq
    choose c hc using fun v w ↦ scalar (block v w) (cut A hA v w) (cut B hB v w)
    refine ⟨c,?_⟩
    ext ⟨i,v⟩ ⟨j,w⟩
    have eq := congrFun (congrFun (hc v w) i) j
    change X (i,v) (j,w)=(1 : Matrix I I ℂ) i j*c v w
    simpa only [block,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,mul_comm (c v w)] using eq
  · rintro ⟨C,rfl⟩
    constructor <;> change (_ ⊗ₖ _)*(_ ⊗ₖ _)=(_ ⊗ₖ _)*(_ ⊗ₖ _) <;> simp [← Matrix.mul_kronecker_mul]

/-- The range of the copy-coordinate action is one independent copy of the range
of the small matrix for each original coordinate. -/
theorem rank_identity_kronecker (I : Type*) [Fintype I] [DecidableEq I] {K : Type*} [Fintype K] (C : Matrix K K ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ C).rank=Fintype.card I*C.rank := by
  classical
  let D := (1 : Matrix I I ℂ) ⊗ₖ C
  have slice (x : I × K → ℂ) (i : I) (v : K) :
      (D *ᵥ x) (i,v) = (C *ᵥ fun w ↦ x (i,w)) v := by
    simp [D,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,kroneckerMap_apply,ite_mul]
  have part (x : D.mulVecLin.range) (i : I) : (fun v ↦ x.val (i,v)) ∈ C.mulVecLin.range := by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨fun w ↦ y (i,w),funext fun v ↦ (slice y i v).symm.trans (congrFun hy (i,v))⟩
  let F : D.mulVecLin.range →ₗ[ℂ] (I → C.mulVecLin.range) := {
    toFun x i := ⟨_,part x i⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have inj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext p
    exact congrFun (congrArg Subtype.val (congrFun h p.1)) p.2
  have surj : Function.Surjective F := by
    intro y
    choose z hz using fun i ↦ (y i).property
    let x (p : I × K) := z p.1 p.2
    refine ⟨⟨_,⟨x,rfl⟩⟩,?_⟩
    funext i
    apply Subtype.ext
    funext v
    exact (slice x i v).trans (congrFun (hz i) v)
  have dim := (LinearEquiv.ofBijective F ⟨inj,surj⟩).finrank_eq
  rw [Module.finrank_pi_fintype] at dim
  simpa [D,Matrix.rank] using dim

namespace RadicalFourExample

/-- The exact identity alignment of the four-site pair at every multiplicity. -/
theorem identity_amplified_commutant (k : ℕ) (X : Matrix (Four × Fin k) (Four × Fin k) ℂ) :
    Commute X (amplify k A) ∧ Commute X (amplify k B) ↔ ∃ C : Matrix (Fin k) (Fin k) ℂ, X=(1 : Mat) ⊗ₖ C := by
  have eq (D : Mat) : amplify k D = D ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := (kronecker_one D).symm
  rw [eq A,eq B]
  exact amplified_scalar_commutant A B scalar_commutant X

/-- Output and input symmetries transport the entire identity commutant by the input
symmetry alone. -/
theorem commutant_of_symmetry_product (k : ℕ) (U V : unitaryGroup (Four × Fin k) ℂ)
    (hU : Commute U.val (amplify k B)) (hV : Commute V.val (amplify k A))
    (X : Matrix (Four × Fin k) (Four × Fin k) ℂ) :
    Commute X (amplify k A) ∧ Commute X ((U*V).valᴴ*amplify k B*(U*V).val) ↔
      ∃ C : Matrix (Fin k) (Fin k) ℂ, X=V.valᴴ*((1 : Mat) ⊗ₖ C)*V.val := by
  let φ := Unitary.conjStarAlgAut ℂ _ V
  have left : φ (amplify k A)=amplify k A := (commute_unitary_iff_star_right_conjugate V.property).mp hV
  have fixed : U.valᴴ*amplify k B*U.val=amplify k B := (commute_unitary_iff_star_left_conjugate U.property).mp hU
  have form : (U*V).valᴴ*amplify k B*(U*V).val=φ.symm (amplify k B) := by
    change (U.val*V.val)ᴴ*amplify k B*(U.val*V.val)=V.valᴴ*amplify k B*V.val
    calc
      _ = V.valᴴ*(U.valᴴ*amplify k B*U.val)*V.val := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [fixed]
  rw [form]
  have transfer (D : Matrix (Four × Fin k) (Four × Fin k) ℂ) :
      Commute X D ↔ Commute (φ X) (φ D) := (commute_map_iff φ.injective).symm
  rw [transfer (amplify k A),transfer (φ.symm (amplify k B)),left,φ.apply_symm_apply,identity_amplified_commutant]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,φ.eq_symm_apply.mpr h⟩
  · rintro ⟨C,h⟩
    exact ⟨C,φ.eq_symm_apply.mp h⟩

end RadicalFourExample
end UnitaryOrbitAmplification
