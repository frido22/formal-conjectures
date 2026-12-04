/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.CalibratedRigidityKernel
public import AmplificationProof.RealFourSpinSite

/-! # Rigidity in real four-spin coordinates -/

@[expose] public section

namespace UnitaryOrbitAmplification.RealFourSpin

open Matrix Module
open scoped Kronecker Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ

/-- The real shift by (t) corresponds to the standard pencil cutoff (-t). -/
theorem site_transport (K : Mat Four) (z : ℂ) (t : ℝ) :
    T*shiftedSite (seed K) z (-t)*V=site K z t := by
  have base : T*seed K*V=K := by
    rw [seed,← Matrix.mul_assoc,← Matrix.mul_assoc,tv,Matrix.one_mul,Matrix.mul_assoc,tv,Matrix.mul_one]
  rw [shiftedSite,site,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  simp only [Complex.ofReal_neg,neg_smul,sub_neg_eq_add,Matrix.mul_add,Matrix.add_mul,
    conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,base,tv,
    spin_transport,adjoint_transport]

private theorem site_charpoly (K : Mat Four) (z : ℂ) (t : ℝ) :
    (site K z t).charpoly=(shiftedSite (seed K) z (-t)).charpoly := by
  rw [← site_transport]
  have dim : Fintype.card (Fin 2 ⊕ Fin 2)=Fintype.card Four := by decide
  rw [charpoly_mul_comm_of_le _ _ dim.le,dim,Nat.sub_self,pow_zero,one_mul,
    ← Matrix.mul_assoc,vt,Matrix.one_mul]

theorem site_hermitian (K : Mat Four) (hK : K.IsHermitian) (z : ℂ) (t : ℝ) :
    (site K z t).IsHermitian :=
  (hK.add (isHermitian_add_transpose_self _)).add
    (isHermitian_one.smul (show IsSelfAdjoint (t : ℂ) by simp [IsSelfAdjoint]))

private theorem site_nullity (K : Mat Four) (hK : K.IsHermitian) (z : ℂ) (t : ℝ) :
    finrank ℂ (shiftedSite (seed K) z (-t)).mulVecLin.ker=finrank ℂ (site K z t).mulVecLin.ker := by
  have a := weak_count_add_nullity _ (site_hermitian K hK z t)
  have b := weak_count_add_nullity _ (shiftedSite_hermitian (seed_hermitian hK) z (-t))
  simp only [negativeCount,nonpositiveCount,site_charpoly] at a b
  omega

private theorem shift_kernel_vector (K : Mat Four) (z : ℂ) (t : ℝ)
    (x : Four → ℂ) (kill : site K z t*ᵥx=0) :
    shiftedSite (seed K) z (-t)*ᵥ(V*ᵥx)=0 := by
  have link : V*site K z t=shiftedSite (seed K) z (-t)*V := by
    rw [← site_transport,← Matrix.mul_assoc,← Matrix.mul_assoc,vt,Matrix.one_mul]
  rw [mulVec_mulVec,← link,← mulVec_mulVec,kill,mulVec_zero]

private theorem simple_of_null_vector {J : Type*} [Fintype J] (H : Mat J)
    (v : J → ℂ) (nz : v≠0) (kill : H*ᵥv=0) (simple : finrank ℂ H.mulVecLin.ker≤1) :
    finrank ℂ H.mulVecLin.ker=1 := by
  apply le_antisymm simple
  apply Submodule.one_le_finrank_iff.mpr
  intro eq
  exact nz ((LinearMap.ker_eq_bot.mp eq) (show H.mulVecLin v=H.mulVecLin 0 by simpa using kill))

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- For calibrated real-spin sites with simple kernels, all amplified fitting
trials are the scalar reference with independent basis changes in each fiber. -/
theorem real_calibrated_fit_iff_fiber_orbit {k : ℕ} [NeZero k]
    (K : Mat Four) (hK : K.IsHermitian) (a b : I → ℂ) (r : ℝ)
    (index : (∑ i, negativeCount (site K (a i) 0)) < ∑ j, nonpositiveCount (site K (b j) r))
    (F : Matrix Four I ℂ) (injective : Function.Injective F.mulVec)
    (O : unitaryGroup I ℂ) (dense : ∀ i j, O.val i j≠0)
    (input : ∀ i, site K (a i) 0*ᵥF.col i=0 ∧ finrank ℂ (site K (a i) 0).mulVecLin.ker≤1)
    (output : ∀ j, site K (b j) r*ᵥ(F*O.valᵀ).col j=0 ∧ finrank ℂ (site K (b j) r).mulVecLin.ker≤1)
    (referenceFit : ‖diagonal a-O.valᴴ*diagonal b*O.val‖≤r) (W : unitaryGroup (I×Fin k) ℂ) :
    ‖diagonal (a ∘ Prod.fst)-W.valᴴ*diagonal (b ∘ Prod.fst)*W.val‖≤r ↔
      ∃ U D : I → unitaryGroup (Fin k) ℂ, W.val=rigidityFiberMatrix (fun i ↦ (U i).val) *
        (O.val ⊗ₖ (1 : Mat (Fin k))) * (rigidityFiberMatrix (fun j ↦ (D j).val))ᴴ := by
  have injV : Function.Injective V.mulVec := fun x y eq ↦ by
    simpa only [mulVec_mulVec,tv,one_mulVec] using congrArg (T*ᵥ ·) eq
  have fi : Function.Injective (V*F).mulVec := by
    intro x y eq
    apply injective
    apply injV
    simpa only [mulVec_mulVec] using eq
  have nz (i : I) : F.col i≠0 := by
    intro zero
    have e : Pi.single i (1 : ℂ)=0 := injective (by simpa using zero)
    simpa using congrFun e i
  have nz' (j : I) : (F*O.valᵀ).col j≠0 := by
    intro zero
    have e : O.val.row j=0 := injective (by rw [mulVec_zero]; exact zero)
    exact dense j j (congrFun e j)
  apply calibrated_fit_iff_fiber_orbit (seed K) (seed_hermitian hK) a b r _ (V*F) fi O dense _ _ referenceFit W
  · simpa only [negativeCount,nonpositiveCount,site_charpoly,neg_zero] using index
  · intro i
    constructor
    · change shiftedSite (seed K) (a i) 0*ᵥ(V*ᵥF.col i)=0
      simpa only [neg_zero] using shift_kernel_vector K (a i) 0 (F.col i) (input i).1
    · have h := (site_nullity K hK (a i) 0).trans
        (simple_of_null_vector _ _ (nz i) (input i).1 (input i).2)
      rw [neg_zero] at h
      exact h
  · intro j
    constructor
    · rw [Matrix.mul_assoc]
      exact shift_kernel_vector K (b j) r _ (output j).1
    · exact (site_nullity K hK (b j) r).trans
        (simple_of_null_vector _ _ (nz' j) (output j).1 (output j).2)

end UnitaryOrbitAmplification.RealFourSpin
