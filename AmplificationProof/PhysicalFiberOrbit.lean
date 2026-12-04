/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.FourSiteRigidity

/-! # Physical optimizers as products of commuting unitaries -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Independent unitary symmetries of the output and input preserve the full
residual norm of their original alignment. -/
theorem commuting_factors_residual_norm (A B : Mat I) (U V : unitaryGroup I ℂ)
    (hu : Commute U.val B) (hv : Commute V.val A) :
    ‖A-(U*V).valᴴ*B*(U*V).val‖=‖A-B‖ := by
  have ub : U.valᴴ*B*U.val=B := (commute_unitary_iff_star_left_conjugate U.property).mp hu
  have va : V.valᴴ*A*V.val=A := (commute_unitary_iff_star_left_conjugate V.property).mp hv
  have eq : A-(U*V).valᴴ*B*(U*V).val=V.valᴴ*(A-B)*V.val := by
    rw [Matrix.mul_sub,Matrix.sub_mul,va]
    congr 1
    change (U.val*V.val)ᴴ*B*(U.val*V.val)=V.valᴴ*B*V.val
    calc
      _ = V.valᴴ*(U.valᴴ*B*U.val)*V.val := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [ub]
  rw [eq]
  change ‖(star V).val*(A-B)*V.val‖=_
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

private def fiberUnitary (k : ℕ) (U : I → unitaryGroup (Fin k) ℂ) : unitaryGroup (I×Fin k) ℂ :=
  ⟨rigidityFiberMatrix (fun i ↦ (U i).val),mem_unitaryGroup_iff.mpr (fibers_unitary U)⟩

private theorem fiber_commutes (k : ℕ) (U : I → unitaryGroup (Fin k) ℂ) (d : I → ℂ) :
    Commute (fiberUnitary k U).val (diagonal (d ∘ (Prod.fst : I×Fin k → I))) := by
  change _*_= _*_
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i=j
  · subst j
    simp [fiberUnitary,rigidityFiberMatrix,diagonal_mul,mul_diagonal,mul_comm]
  · simp [fiberUnitary,rigidityFiberMatrix,diagonal_mul,mul_diagonal,h]

/-- A spectral classification by fiberwise basis changes is equivalent in the
original matrices to factoring each fit into an output symmetry and an input
symmetry. The converse uses just the reference residual bound. -/
theorem physical_fit_iff_commuting_factors (k : ℕ) [NeZero k] (A B : Mat I)
    (a b : I → ℂ) (O : unitaryGroup I ℂ) (hA : A=diagonal a) (hB : B=O.valᴴ*diagonal b*O.val)
    (r : ℝ) (referenceFit : ‖A-B‖≤r)
    (spectral : ∀ Q : unitaryGroup (I×Fin k) ℂ,
      ‖diagonal (a ∘ Prod.fst)-Q.valᴴ*diagonal (b ∘ Prod.fst)*Q.val‖≤r ↔
        ∃ U D : I → unitaryGroup (Fin k) ℂ, Q.val=rigidityFiberMatrix (fun i ↦ (U i).val) *
          (O.val ⊗ₖ (1 : Mat (Fin k))) * (rigidityFiberMatrix (fun j ↦ (D j).val))ᴴ)
    (W : unitaryGroup (I×Fin k) ℂ) :
    ‖amplify k A-W.valᴴ*amplify k B*W.val‖≤r ↔
      ∃ U V : unitaryGroup (I×Fin k) ℂ, Commute U.val (amplify k B) ∧
        Commute V.val (amplify k A) ∧ W=U*V := by
  let P : unitaryGroup (I×Fin k) ℂ := ⟨O.val ⊗ₖ (1 : Mat (Fin k)),kronecker_mem_unitary O.property (one_mem _)⟩
  let D (z : I → ℂ) := diagonal (z ∘ (Prod.fst : I×Fin k → I))
  have pk : P.val=amplify k O.val := kronecker_one O.val
  have ak : amplify k A=D a := hA ▸ amplify_diagonal k a
  have bk : amplify k B=P.valᴴ*D b*P.val := by
    rw [hB,pk,show D b=amplify k (diagonal b) from (amplify_diagonal k b).symm]
    change (amplify k) (star O.val*diagonal b*O.val)=
      star ((amplify k) O.val)*amplify k (diagonal b)*amplify k O.val
    simp only [map_mul,map_star]
  constructor
  · intro fit
    have trial : ‖D a-(P*W).valᴴ*D b*(P*W).val‖≤r := by
      change ‖D a-(P.val*W.val)ᴴ*D b*(P.val*W.val)‖≤r
      simpa only [ak,bk,conjTranspose_mul,Matrix.mul_assoc] using fit
    obtain ⟨U,V,shape⟩ := (spectral (P*W)).mp trial
    let L := fiberUnitary k U
    let R := fiberUnitary k V
    have same : P*W=L*P*star R := Subtype.ext shape
    refine ⟨star P*L*P,star R,?_,?_,?_⟩
    · have lc : L.val*D b=D b*L.val := (fiber_commutes k U b).eq
      have conjugate (M N : Mat (I×Fin k)) :
          (P.valᴴ*M*P.val)*(P.valᴴ*N*P.val)=P.valᴴ*(M*N)*P.val := by
        simp only [Matrix.mul_assoc,← Matrix.mul_assoc P.val P.valᴴ,
          show P.val*P.valᴴ=1 from P.property.2,Matrix.one_mul]
      rw [bk]
      change (P.valᴴ*L.val*P.val)*(P.valᴴ*D b*P.val)=(P.valᴴ*D b*P.val)*(P.valᴴ*L.val*P.val)
      rw [conjugate,conjugate,lc]
    · have h := (commute_unitary_iff_star_right_conjugate R.property).mp (fiber_commutes k V a)
      rw [ak]
      apply (commute_unitary_iff_star_left_conjugate (star R).property).mpr
      change R.valᴴᴴ*D a*R.valᴴ=D a
      rw [conjTranspose_conjTranspose]
      exact h
    · have e := congrArg (fun Q : unitaryGroup (I × Fin k) ℂ ↦ star P*Q) same
      simpa only [Unitary.star_eq_inv,← mul_assoc,inv_mul_cancel,one_mul] using e
  · rintro ⟨U,V,ub,va,rfl⟩
    rw [commuting_factors_residual_norm _ _ _ _ ub va,← map_sub,norm_amplify]
    exact referenceFit

end UnitaryOrbitAmplification
