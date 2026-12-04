/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.CalibratedMinimizerKernel
public import AmplificationProof.FourSiteRigidity

/-! # Rigidity from a common amplified spin kernel -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Module
open scoped Kronecker Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

omit [DecidableEq J] in
private theorem coordinates_in_kernel (H : I → Mat J) (v : J × I → ℂ)
    (kill : blockDiagonal H *ᵥ v=0) (i : I) : H i *ᵥ (fun s ↦ v (s,i))=0 := by
  funext s
  simpa [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul] using congrFun kill (s,i)

omit [DecidableEq J] in
private theorem common_kernel_basis (E : Submodule ℂ (J → ℂ)) :
    ∃ Z : Matrix J (Fin (finrank ℂ E)) ℂ, Function.Injective Z.mulVec ∧ ∀ q, Z.col q∈E := by
  let e := (Module.finBasis ℂ E).equivFun.symm
  let f := E.subtype.comp e.toLinearMap
  refine ⟨LinearMap.toMatrix' f,?_,?_⟩
  · intro v w eq
    apply e.injective
    apply Subtype.ext
    change f v=f w
    simpa only [LinearMap.toMatrix'_mulVec] using eq
  · intro q
    rw [← mulVec_single_one,LinearMap.toMatrix'_mulVec]
    exact (e (Pi.single q 1)).property

/-- An injective spin frame and a full copy's worth of joint kernel vectors
force the trial to be the reference scalar unitary up to independent fiber
bases. The output kernel generators are the columns of the frame times the
transpose of the reference unitary. -/
theorem rigid_amplified_common_spin_kernel [Nonempty I]
    (A B : I → Mat J) (T : Matrix J I ℂ) (injective : Function.Injective T.mulVec)
    (O : unitaryGroup I ℂ) (dense : ∀ i j, O.val i j≠0) (W : unitaryGroup (I×K) ℂ)
    (input : ∀ i v, A i*ᵥv=0 → ∃ c : ℂ, c • T.col i=v)
    (output : ∀ j v, B j*ᵥv=0 → ∃ c : ℂ, c • (T*O.valᵀ).col j=v) :
    let V := (1 : Mat J) ⊗ₖ W.val
    let X := blockDiagonal (fun p : I×K ↦ A p.1)
    let Y := Vᴴ*blockDiagonal (fun p : I×K ↦ B p.1)*V
    let E := (X.mulVecLin.ker ⊓ Y.mulVecLin.ker : Submodule ℂ (J×(I×K) → ℂ))
    Fintype.card K ≤ finrank ℂ E → finrank ℂ E=Fintype.card K ∧
      ∃ U D : I → unitaryGroup K ℂ, W.val=rigidityFiberMatrix (fun i ↦ (U i).val) *
        (O.val ⊗ₖ (1 : Mat K)) * (rigidityFiberMatrix (fun j ↦ (D j).val))ᴴ := by
  intro V X Y E dim
  let n := finrank ℂ E
  obtain ⟨Z,inj,mem⟩ := common_kernel_basis E
  let F := V*Z
  have unit : V∈unitaryGroup _ ℂ := kronecker_mem_unitary (one_mem _) W.property
  have ik (q : Fin n) : X*ᵥZ.col q=0 := (mem q).1
  have ok (q : Fin n) : blockDiagonal (fun p : I×K ↦ B p.1)*ᵥF.col q=0 := by
    have eq : Y*ᵥZ.col q=0 := (mem q).2
    have h := congrArg (V *ᵥ ·) eq
    change blockDiagonal (fun p : I×K ↦ B p.1)*ᵥ(V*ᵥZ.col q)=0
    simpa only [Y,mulVec_mulVec,← Matrix.mul_assoc,show V*Vᴴ=1 from unit.2,
      Matrix.one_mul,mulVec_zero] using h
  have inputCol (i : I) (u : K) (q : Fin n) : ∃ c : ℂ, c • T.col i = fun s ↦ Z (s,(i,u)) q :=
    input i _ (coordinates_in_kernel _ (Z.col q) (ik q) (i,u))
  have outputCol (j : I) (u : K) (q : Fin n) : ∃ c : ℂ, c • (T*O.valᵀ).col j = fun s ↦ F (s,(j,u)) q :=
    output j _ (coordinates_in_kernel _ (F.col q) (ok q) (j,u))
  choose β hb using inputCol
  choose α ha using outputCol
  have zin (s i u q) : Z (s,(i,u)) q=T s i*β i u q := by
    simpa only [Pi.smul_apply,smul_eq_mul,col_apply,mul_comm] using (congrFun (hb i u q) s).symm
  have zout (s j u q) : F (s,(j,u)) q=(T*O.valᵀ) s j*α j u q := by
    simpa only [Pi.smul_apply,smul_eq_mul,col_apply,mul_comm] using (congrFun (ha j u q) s).symm
  have faithful (x : Fin n → ℂ) (kill : ∀ i, β i *ᵥ x=0) : x=0 := by
    apply inj
    rw [mulVec_zero]
    funext ⟨s,i,u⟩
    have e := congrFun (kill i) u
    rw [show (Z*ᵥx) (s,(i,u))=T s i*((β i)*ᵥx) u by
      simp only [mulVec,dotProduct,zin,Finset.mul_sum,mul_assoc]
      rfl]
    simp [e]
  have transported (s p q) : F (s,p) q=∑ l, W.val p l*Z (s,l) q := by
    simp [F,V,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,ite_mul]
  have mixed (j i u q) : (∑ d, W.val (j,u) (i,d)*β i d q)=O.val j i*α j u q := by
    have coeff :
        T*ᵥ(fun i ↦ ∑ d, W.val (j,u) (i,d)*β i d q)=T*ᵥ(fun i ↦ O.val j i*α j u q) := by
      funext s
      calc
        _ = F (s,(j,u)) q := by
          rw [transported,Fintype.sum_prod_type]
          simp only [mulVec,dotProduct,zin,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro v _
          ring
        _ = _ := by simp only [zout,Matrix.mul_apply,transpose_apply,mulVec,dotProduct,Finset.sum_mul,mul_assoc]
    exact congrFun (injective coeff) i
  have inter : W.val*rigidityFiberMatrix β=rigidityFiberMatrix α*(O.val ⊗ₖ (1 : Mat (Fin n))) := by
    ext ⟨j,u⟩ ⟨i,q⟩
    simpa [rigidityFiberMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,
      kroneckerMap_apply,mul_ite,ite_mul,mul_comm] using mixed j i u q
  obtain ⟨m,form⟩ := rigid_dense_fiber_intertwiner O W α β dense
    (by simpa only [Fintype.card_fin] using dim) faithful inter
  exact ⟨by simpa only [Fintype.card_fin] using m,form⟩

omit [DecidableEq J] in
private theorem ray_of_simple_kernel (H : Mat J) (v : J → ℂ) (nv : v≠0) (hv : H*ᵥv=0)
    (one : finrank ℂ H.mulVecLin.ker=1) (x : J → ℂ) (hx : H*ᵥx=0) :
    ∃ c : ℂ, c • v=x := by
  let w : H.mulVecLin.ker := ⟨v,hv⟩
  have nz : w≠0 := fun eq ↦ nv (congrArg Subtype.val eq)
  obtain ⟨c,eq⟩ := exists_smul_eq_of_finrank_eq_one one nz (⟨x,hx⟩ : H.mulVecLin.ker)
  exact ⟨c,congrArg Subtype.val eq⟩

/-- A calibrated fit with simple input/output kernels and a dense scalar
reference trial has exactly one shared mode per copy. Every fitting amplified
unitary is a fiberwise unitary conjugation on the two sides of that trial. -/
theorem calibrated_simple_site_rigidity [Nonempty I] {m k : ℕ} [NeZero m] [NeZero k]
    (S : Mat (Fin m ⊕ Fin m)) (hS : S.IsHermitian) (a b : I → ℂ) (r : ℝ)
    (index : (∑ i, negativeCount (shiftedSite S (a i) 0)) < ∑ j, nonpositiveCount (shiftedSite S (b j) (-r)))
    (T : Matrix (Fin m ⊕ Fin m) I ℂ) (injective : Function.Injective T.mulVec)
    (O : unitaryGroup I ℂ) (dense : ∀ i j, O.val i j≠0)
    (input : ∀ i, shiftedSite S (a i) 0*ᵥT.col i=0 ∧
      finrank ℂ (shiftedSite S (a i) 0).mulVecLin.ker=1)
    (output : ∀ j, shiftedSite S (b j) (-r)*ᵥ(T*O.valᵀ).col j=0 ∧
      finrank ℂ (shiftedSite S (b j) (-r)).mulVecLin.ker=1)
    (W : unitaryGroup (I×Fin k) ℂ)
    (fit : ‖diagonal (a ∘ Prod.fst)-W.valᴴ*diagonal (b ∘ Prod.fst)*W.val‖≤r) :
    let V := (1 : Mat (Fin m ⊕ Fin m)) ⊗ₖ W.val
    let X := blockDiagonal (fun p : I×Fin k ↦ shiftedSite S (a p.1) 0)
    let Y := Vᴴ*blockDiagonal (fun p : I×Fin k ↦ shiftedSite S (b p.1) (-r))*V
    finrank ℂ (X.mulVecLin.ker ⊓ Y.mulVecLin.ker : Submodule ℂ (((Fin m ⊕ Fin m)×(I×Fin k)) → ℂ))=k ∧
      ∃ U D : I → unitaryGroup (Fin k) ℂ, W.val=rigidityFiberMatrix (fun i ↦ (U i).val) *
        (O.val ⊗ₖ (1 : Mat (Fin k))) * (rigidityFiberMatrix (fun j ↦ (D j).val))ᴴ := by
  have nz (i : I) : T.col i ≠ 0 := by
    intro zero
    have eq : Pi.single i (1 : ℂ)=0 := injective (by simpa using zero)
    simpa using congrFun eq i
  have mz (j : I) : (T*O.valᵀ).col j≠0 := by
    intro zero
    have eq : O.val.row j=0 := injective (by rw [mulVec_zero]; exact zero)
    exact dense j j (congrFun eq j)
  have dim := calibrated_amplified_common_kernel S hS a b r 1 index W fit
  simpa only [Fintype.card_fin] using rigid_amplified_common_spin_kernel
    (fun i ↦ shiftedSite S (a i) 0) (fun j ↦ shiftedSite S (b j) (-r)) T injective O dense W
    (fun i ↦ ray_of_simple_kernel _ _ (nz i) (input i).1 (input i).2)
    (fun j ↦ ray_of_simple_kernel _ _ (mz j) (output j).1 (output j).2)
    (by simpa only [Fintype.card_fin,Nat.mul_one] using dim)

/-- When the scalar reference fits, the entire feasible set consists exactly
of its amplified trials in independently chosen input and output fiber bases. -/
theorem calibrated_fit_iff_fiber_orbit [Nonempty I] {m k : ℕ} [NeZero m] [NeZero k]
    (S : Mat (Fin m ⊕ Fin m)) (hS : S.IsHermitian) (a b : I → ℂ) (r : ℝ)
    (index : (∑ i, negativeCount (shiftedSite S (a i) 0)) < ∑ j, nonpositiveCount (shiftedSite S (b j) (-r)))
    (T : Matrix (Fin m ⊕ Fin m) I ℂ) (injective : Function.Injective T.mulVec)
    (O : unitaryGroup I ℂ) (dense : ∀ i j, O.val i j≠0)
    (input : ∀ i, shiftedSite S (a i) 0*ᵥT.col i=0 ∧
      finrank ℂ (shiftedSite S (a i) 0).mulVecLin.ker=1)
    (output : ∀ j, shiftedSite S (b j) (-r)*ᵥ(T*O.valᵀ).col j=0 ∧
      finrank ℂ (shiftedSite S (b j) (-r)).mulVecLin.ker=1)
    (referenceFit : ‖diagonal a-O.valᴴ*diagonal b*O.val‖≤r) (W : unitaryGroup (I×Fin k) ℂ) :
    ‖diagonal (a ∘ Prod.fst)-W.valᴴ*diagonal (b ∘ Prod.fst)*W.val‖≤r ↔
      ∃ U D : I → unitaryGroup (Fin k) ℂ, W.val=rigidityFiberMatrix (fun i ↦ (U i).val) *
        (O.val ⊗ₖ (1 : Mat (Fin k))) * (rigidityFiberMatrix (fun j ↦ (D j).val))ᴴ := by
  constructor
  · exact fun fit ↦ (calibrated_simple_site_rigidity S hS a b r index T injective O dense input output W fit).2
  · rintro ⟨U,D,eq⟩
    rw [eq,rigid_fiber_orbit_residual_norm]
    exact referenceFit

end UnitaryOrbitAmplification
