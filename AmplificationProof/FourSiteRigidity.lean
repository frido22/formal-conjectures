/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.QuadraticMomentHull

/-! # Rigidity of dense scalar intertwiners with equal-rank fibers -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ

/-- Assemble the site maps as diagonal blocks, with the site coordinate first. -/
def rigidityFiberMatrix {I K M : Type*} [DecidableEq I] (B : I → Matrix K M ℂ) :
    Matrix (I × K) (I × M) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then B q.1 p.2 q.2 else 0

variable {I K M : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype M] [DecidableEq M]

omit [DecidableEq K] [Fintype M] [DecidableEq M] in
private theorem times_fibers (W : Mat (I × K)) (B : I → Matrix K M ℂ) (i j : I) (u : K) (m : M) :
    (W * rigidityFiberMatrix B) (i,u) (j,m) =
      (W.submatrix (Prod.mk i) (Prod.mk j) * B j) u m := by
  simp [rigidityFiberMatrix, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]

omit [Fintype K] [DecidableEq K] in
private theorem fibers_times_site (B : I → Matrix K M ℂ) (O : Mat I) (i j : I) (u : K) (m : M) :
    (rigidityFiberMatrix B * (O ⊗ₖ (1 : Mat M))) (i,u) (j,m) = O i j * B i u m := by
  simp [rigidityFiberMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite,kroneckerMap_apply,mul_comm]

omit [DecidableEq K] [Fintype M] [DecidableEq M] in
private theorem fibers_gram (B : I → Matrix K M ℂ) :
    (rigidityFiberMatrix B)ᴴ * rigidityFiberMatrix B = rigidityFiberMatrix (fun i ↦ (B i)ᴴ*B i) := by
  ext ⟨i,u⟩ ⟨j,l⟩
  by_cases h : i=j
  · subst j
    simp [rigidityFiberMatrix, Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,apply_ite,ite_mul]
  · simp [rigidityFiberMatrix, Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,apply_ite,
      ite_mul,h,Ne.symm h]

omit [Fintype K] [DecidableEq K] in
private theorem site_times_fibers (B : I → Mat M) (O : Mat I) (i j : I) (u m : M) :
    ((O ⊗ₖ (1 : Mat M))*rigidityFiberMatrix B) (i,u) (j,m) = O i j * B j u m := by
  simp [rigidityFiberMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, Matrix.one_apply,
    mul_ite,kroneckerMap_apply]

omit [Fintype M] [DecidableEq M] in
theorem fibers_unitary (U : I → unitaryGroup K ℂ) :
    let D := rigidityFiberMatrix fun i ↦ (U i).val
    D*Dᴴ=1 := by
  intro D
  apply mem_unitaryGroup_iff.mp
  apply mem_unitaryGroup_iff'.mpr
  change Dᴴ*D=1
  rw [show D=_ from rfl,fibers_gram]
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i=j <;> simp [rigidityFiberMatrix,h,Matrix.one_apply,
    show ∀ i, (U i).valᴴ*(U i).val=1 from fun i ↦ (U i).property.1]

/-- In a faithful intertwiner of dimension at least one full fiber, dense scalar mixing
forces all fiber Grams to agree. Every realizing unitary is the scalar matrix amplified,
up to independent choices of bases in its input and output fibers. -/
theorem rigid_dense_fiber_intertwiner [Nonempty I] (O : unitaryGroup I ℂ) (W : unitaryGroup (I × K) ℂ)
    (α β : I → Matrix K M ℂ) (dense : ∀ i j, O.val i j ≠ 0) (dim : Fintype.card K ≤ Fintype.card M)
    (faithful : ∀ x : M → ℂ, (∀ j, β j *ᵥ x = 0) → x = 0)
    (intertwine : W.val * rigidityFiberMatrix β =
      rigidityFiberMatrix α * (O.val ⊗ₖ (1 : Mat M))) :
    Fintype.card M = Fintype.card K ∧ ∃ U V : I → unitaryGroup K ℂ,
      W.val = rigidityFiberMatrix (fun i ↦ (U i).val) * (O.val ⊗ₖ (1 : Mat K)) *
        (rigidityFiberMatrix (fun j ↦ (V j).val))ᴴ := by
  classical
  let Q := O.val ⊗ₖ (1 : Mat M)
  let A := rigidityFiberMatrix α
  let B := rigidityFiberMatrix β
  have qq : Q*Qᴴ=1 := by
    simp only [Q,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,show O.val*O.valᴴ=1 from O.property.2,
      Matrix.one_mul,one_kronecker_one]
  have grams : Bᴴ*B=Qᴴ*(Aᴴ*A)*Q := by
    have h := congrArg (fun C : Matrix (I × K) (I × M) ℂ ↦ Cᴴ*C) intertwine
    simpa only [A,B,Q,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc W.valᴴ W.val,
      show W.valᴴ*W.val=1 from W.property.1,Matrix.one_mul] using h
  have commute : Q*(Bᴴ*B)=(Aᴴ*A)*Q := by
    rw [grams,← Matrix.mul_assoc,← Matrix.mul_assoc,qq,Matrix.one_mul]
  rw [show A=_ from rfl,show B=_ from rfl,fibers_gram,fibers_gram] at commute
  have equal (i j) : (β j)ᴴ*β j=(α i)ᴴ*α i := by
    ext u m
    have h := congrArg (fun C : Mat (I × M) ↦ C (i,u) (j,m)) commute
    apply mul_left_cancel₀ (dense i j)
    simpa only [Q,site_times_fibers,fibers_times_site] using h
  let t : I := Classical.choice inferInstance
  choose U hU using fun i ↦ unitary_of_equal_gram (β t) (α i) (equal i t)
  choose V hV using fun j ↦ unitary_of_equal_gram (β t) (β j) ((equal t t).trans (equal t j).symm)
  have injective : Function.Injective (β t).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply faithful x
    intro j
    rw [← hV j,← mulVec_mulVec,show β t *ᵥ x = 0 from hx,mulVec_zero]
  have size : Fintype.card M=Fintype.card K :=
    le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective injective) dim
  have onto : Function.Surjective (β t).mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using size)).mp injective
  obtain ⟨S,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (show Function.Surjective (β t).mulVec from onto)
  have blocks (i j) : W.val.submatrix (Prod.mk i) (Prod.mk j) * (V j).val = O.val i j • (U i).val := by
    have h : W.val.submatrix (Prod.mk i) (Prod.mk j) * β j = O.val i j • α i := by
      ext u m
      have eq := congrArg (fun C : Matrix (I × K) (I × M) ℂ ↦ C (i,u) (j,m)) intertwine
      simpa only [times_fibers,fibers_times_site,Matrix.smul_apply,smul_eq_mul] using eq
    rw [← hV j,← hU i,← Matrix.mul_assoc,← Matrix.smul_mul] at h
    simpa only [Matrix.mul_assoc,inv,Matrix.mul_one] using congrArg (·*S) h
  have factor : W.val * rigidityFiberMatrix (fun j ↦ (V j).val) =
      rigidityFiberMatrix (fun i ↦ (U i).val)*(O.val ⊗ₖ (1 : Mat K)) := by
    ext ⟨i,u⟩ ⟨j,m⟩
    rw [times_fibers,fibers_times_site,blocks]
    rfl
  refine ⟨size,U,V,?_⟩
  rw [← factor,Matrix.mul_assoc,fibers_unitary,Matrix.mul_one]

/-- The full residual is a unitary conjugate of the amplified scalar residual. -/
theorem rigid_fiber_orbit_residual (k : ℕ) (a b : I → ℂ) (O : Mat I)
    (U V : I → unitaryGroup (Fin k) ℂ) :
    let W := rigidityFiberMatrix (fun i ↦ (U i).val) * (O ⊗ₖ (1 : Mat (Fin k))) *
      (rigidityFiberMatrix (fun j ↦ (V j).val))ᴴ
    diagonal (a ∘ (Prod.fst : I × Fin k → I)) - Wᴴ*diagonal (b ∘ (Prod.fst : I × Fin k → I))*W =
      rigidityFiberMatrix (fun i ↦ (V i).val) * amplify k (diagonal a-Oᴴ*diagonal b*O) *
        (rigidityFiberMatrix (fun j ↦ (V j).val))ᴴ := by
  intro W
  let A := amplify k (diagonal a)
  let B := amplify k (diagonal b)
  let P := amplify k O
  let lift (T : I → unitaryGroup (Fin k) ℂ) : unitaryGroup (I × Fin k) ℂ :=
    ⟨rigidityFiberMatrix (fun i ↦ (T i).val),mem_unitaryGroup_iff.mpr (fibers_unitary T)⟩
  let L := lift U
  let R := lift V
  have commute (d : I → ℂ) (T : I → unitaryGroup (Fin k) ℂ) :
      amplify k (diagonal d)*(lift T).val = (lift T).val * amplify k (diagonal d) := by
    rw [amplify_diagonal]
    ext ⟨i,u⟩ ⟨j,v⟩
    by_cases h : i=j
    · subst j
      simp [lift,rigidityFiberMatrix,diagonal_mul,mul_diagonal,mul_comm]
    · simp [lift,rigidityFiberMatrix,diagonal_mul,mul_diagonal,h]
  have lb : L.valᴴ*B*L.val=B := by
    rw [Matrix.mul_assoc,show B*L.val=L.val*B from commute b U,← Matrix.mul_assoc,
      show L.valᴴ*L.val=1 from L.property.1,Matrix.one_mul]
  have ra : R.val*A*R.valᴴ=A := by
    rw [← show A*R.val=R.val*A from commute a V,Matrix.mul_assoc,
      show R.val*R.valᴴ=1 from R.property.2,Matrix.mul_one]
  have w : W=L.val*P*R.valᴴ :=
    congrArg (fun X : Mat (I × Fin k) ↦ L.val*X*R.valᴴ) (kronecker_one O)
  have transformed : A-Wᴴ*B*W = R.val*(A-Pᴴ*B*P)*R.valᴴ := by
    rw [Matrix.mul_sub,Matrix.sub_mul,ra,w]
    congr 1
    calc
      _ = R.val*Pᴴ*(L.valᴴ*B*L.val)*P*R.valᴴ := by
        simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = _ := by rw [lb]; simp only [Matrix.mul_assoc]
  rw [show diagonal (a ∘ (Prod.fst : I × Fin k → I))=A from (amplify_diagonal k a).symm,
    show diagonal (b ∘ (Prod.fst : I × Fin k → I))=B from (amplify_diagonal k b).symm]
  have core : A-Pᴴ*B*P=amplify k (diagonal a-Oᴴ*diagonal b*O) := by
    change amplify k (diagonal a) - star (amplify k O) * amplify k (diagonal b) * amplify k O =
      amplify k (diagonal a - star O * diagonal b * O)
    simp only [map_sub,map_mul,map_star]
  rw [transformed,core]

/-- These fiberwise basis changes preserve the scalar orbit residual exactly, at
every positive copy count. -/
theorem rigid_fiber_orbit_residual_norm (k : ℕ) [NeZero k] (a b : I → ℂ) (O : Mat I)
    (U V : I → unitaryGroup (Fin k) ℂ) :
    let W := rigidityFiberMatrix (fun i ↦ (U i).val) * (O ⊗ₖ (1 : Mat (Fin k))) *
      (rigidityFiberMatrix (fun j ↦ (V j).val))ᴴ
    ‖diagonal (a ∘ (Prod.fst : I × Fin k → I)) -
      Wᴴ*diagonal (b ∘ (Prod.fst : I × Fin k → I))*W‖ = ‖diagonal a - Oᴴ*diagonal b*O‖ := by
  intro W
  let R : unitaryGroup (I × Fin k) ℂ :=
    ⟨rigidityFiberMatrix (fun i ↦ (V i).val),mem_unitaryGroup_iff.mpr (fibers_unitary V)⟩
  rw [rigid_fiber_orbit_residual k a b O U V]
  change ‖R.val*amplify k (diagonal a-Oᴴ*diagonal b*O)*(star R).val‖=_
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,norm_amplify]

end UnitaryOrbitAmplification
