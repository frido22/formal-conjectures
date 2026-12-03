/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Stationarity
public import AmplificationProof.StrictGram
public import AmplificationProof.RankOneInertia

/-! # Hermitian spin form and inertia for the omitted Hall edge -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

/-- The two copies in a Hermitian dilation, with the spin index first. -/
def hallSpinIndex (X : Type*) : Fin 2 × X ≃ X ⊕ X where
  toFun p := if p.1=0 then .inl p.2 else .inr p.2
  invFun := Sum.elim (Prod.mk 0) (Prod.mk 1)
  left_inv := by rintro ⟨i,x⟩; fin_cases i <;> simp
  right_inv := by rintro (x|x) <;> simp

/-- The scalar spin on an individual site. -/
noncomputable def hallSpinSite (r : ℝ) (z : ℂ) : Mat (Fin 2) := !![(r : ℂ),z; star z,(r : ℂ)]

/-- The shifted Hermitian dilation in spin-first coordinates. -/
noncomputable def hallSpin (r : ℝ) (A : Mat I) : Mat (Fin 2 × I) :=
  (((r : ℂ) • 1 : Mat (I ⊕ I)) + hermitianDilation A).submatrix (hallSpinIndex I) (hallSpinIndex I)

/-- Amplify a rectangular spatial embedding by the spin identity. -/
def hallSpinLift (P : Matrix I J ℂ) : Matrix (Fin 2 × I) (Fin 2 × J) ℂ :=
  (fromBlocks P 0 0 P).submatrix (hallSpinIndex I) (hallSpinIndex J)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem hallSpinLift_eq_kronecker (P : Matrix I J ℂ) : hallSpinLift P = (1 : Mat (Fin 2)) ⊗ₖ P := by
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [hallSpinLift,hallSpinIndex]

omit [Fintype I] in
theorem hallSpin_scalar (r : ℝ) (z : ℂ) :
    hallSpin r (z • (1 : Mat I)) = hallSpinSite r z ⊗ₖ (1 : Mat I) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> by_cases h : x=y <;>
    simp [hallSpin,hallSpinSite,hallSpinIndex,hermitianDilation,h,eq_comm]

private theorem spin_strict_schur (A : Mat I) (M : Mat I) (hA : A.PosDef) :
    (fromBlocks A M Mᴴ A).PosDef ↔ (A-Mᴴ*A⁻¹*M).PosDef := by
  let _ := A.invertibleOfIsUnitDet (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hs := Matrix.PosDef.fromBlocks₁₁ M A hA
  have hd : (fromBlocks A M Mᴴ A).det = A.det*(A-Mᴴ*A⁻¹*M).det := by
    rw [det_fromBlocks₁₁,invOf_eq_nonsing_inv]
  constructor
  · intro h
    apply (hs.mp h.posSemidef).posDef_iff_det_ne_zero.mpr
    exact fun hz ↦ (ne_of_gt h.det_pos) (by simp [hd,hz])
  · intro h
    exact (hs.mpr h.posSemidef).posDef_iff_det_ne_zero.mpr
      (hd.trans_ne (mul_ne_zero (ne_of_gt hA.det_pos) (ne_of_gt h.det_pos)))

/-- Strict positive definiteness of the spin dilation is exactly a strict
operator-norm fit. -/
theorem hallSpin_posDef_iff [Nonempty I] (r : ℝ) (A : Mat I) (hr : 0<r) :
    (hallSpin r A).PosDef ↔ ‖A‖<r := by
  let C := (r : ℂ) • (1 : Mat I)
  have hp : (0 : ℂ) < r := Complex.pos_iff.mpr ⟨hr,by simp⟩
  have hc : C.PosDef := Matrix.PosDef.one.smul hp
  have h₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hi : C⁻¹ = (r : ℂ)⁻¹ • (1 : Mat I) := by
    apply Matrix.inv_eq_left_inv
    simp only [C,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul,
      mul_inv_cancel₀ h₀,one_smul]
  have hh : (r : ℂ) • (1 : Mat (I ⊕ I)) + hermitianDilation A = fromBlocks C A Aᴴ C := by
    change (r : ℂ) • (1 : Mat (I ⊕ I)) + fromBlocks 0 A Aᴴ 0 = _
    conv_lhs => lhs; rw [← fromBlocks_one]
    simp only [C,fromBlocks_smul,smul_zero,fromBlocks_add,zero_add,add_zero]
  have hsub (M : Mat (I ⊕ I)) : (M.submatrix (hallSpinIndex I) (hallSpinIndex I)).PosDef ↔ M.PosDef := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix (hallSpinIndex I).injective⟩
    simpa [submatrix_submatrix] using h.submatrix (hallSpinIndex I).symm.injective
  rw [hallSpin,hsub,hh,spin_strict_schur _ _ hc,hi,
    norm_lt_iff_posDef_complex_gram _ _ hr]
  have hs : C-Aᴴ*((r : ℂ)⁻¹ • (1 : Mat I))*A =
      (r : ℂ)⁻¹ • ((r : ℂ)^2 • (1 : Mat I)-Aᴴ*A) := by
    simp only [C,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_sub,smul_smul]
    rw [show (r : ℂ)⁻¹*(r : ℂ)^2 = r by field_simp]
  rw [hs]
  constructor
  · intro h
    simpa only [smul_smul,mul_inv_cancel₀ h₀,one_smul] using h.smul hp
  · have hi' : (0 : ℂ) < (r : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.pos_iff.mpr ⟨inv_pos.mpr hr,by simp⟩
    exact fun h ↦ h.smul hi'

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
private theorem dilation_push (P : Matrix I J ℂ) (A : Mat J) :
    hermitianDilation (P*A*Pᴴ) = fromBlocks P 0 0 P * hermitianDilation A * (fromBlocks P 0 0 P)ᴴ := by
  simp [hermitianDilation,fromBlocks_multiply,fromBlocks_conjTranspose,Matrix.mul_assoc]

omit [Fintype I] in
/-- Spin dilation distributes across the two retained spectral corrections. -/
theorem hallSpin_retained (r : ℝ) (z : ℂ) (P : Matrix I J ℂ) (Q : Matrix I L ℂ) (A : Mat J) (B : Mat L) :
    hallSpin r (z • (1 : Mat I)-P*A*Pᴴ+Q*B*Qᴴ) =
      hallSpinSite r z ⊗ₖ (1 : Mat I) - hallSpinLift P*hallSpin 0 A*(hallSpinLift P)ᴴ +
      hallSpinLift Q*hallSpin 0 B*(hallSpinLift Q)ᴴ := by
  rw [← hallSpin_scalar]
  simp only [hallSpin,hallSpinLift,map_add,map_sub,Complex.ofReal_zero,zero_smul,zero_add,
    conjTranspose_submatrix,submatrix_mul_equiv,← dilation_push]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply]
  abel

/-- An exact two-sided spin certificate of a physical fit, in terms of the
retained input and output columns and the omitted scalar difference. -/
theorem hallSpin_retained_posDef_iff [Nonempty I] (r : ℝ) (z : ℂ) (P : Matrix I J ℂ) (Q : Matrix I L ℂ)
    (A : Mat J) (B : Mat L) (hr : 0<r) :
    (hallSpinSite r z ⊗ₖ (1 : Mat I) - hallSpinLift P*hallSpin 0 A*(hallSpinLift P)ᴴ +
      hallSpinLift Q*hallSpin 0 B*(hallSpinLift Q)ᴴ).PosDef ↔
      ‖z • (1 : Mat I)-P*A*Pᴴ+Q*B*Qᴴ‖<r := by
  rw [← hallSpin_retained,hallSpin_posDef_iff r _ hr]

set_option maxHeartbeats 500000 in
/-- The roots of a diagonal spin consist of the upper and lower norm offsets
for each spatial coordinate, with all multiplicities. -/
theorem hallSpin_diagonal_roots (r : ℝ) (a : I → ℂ) :
    (hallSpin r (diagonal a)).charpoly.roots =
      Finset.univ.val.map (fun i ↦ ((r+‖a i‖ : ℝ) : ℂ)) +
      Finset.univ.val.map (fun i ↦ ((r-‖a i‖ : ℝ) : ℂ)) := by
  classical
  let D := diagonal a
  let R := diagonal fun i ↦ ((‖a i‖ : ℝ) : ℂ)
  let f := fun i ↦ ((‖a i‖ : ℝ) : ℂ)/(a i)
  let T := diagonal f
  let K := (r : ℂ) • (1 : Mat I)
  have hd (i) : f i*a i = ‖a i‖ := by
    by_cases h : a i=0
    · simp [f,h]
    · exact div_mul_cancel₀ _ h
  have ht (i) : (‖a i‖ : ℂ)*f i = star (a i) := by
    by_cases h : a i=0
    · simp [f,h]
    · apply mul_right_cancel₀ h
      rw [mul_assoc,hd,← sq,← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
      rfl
  have hT : T*D=R := by
    dsimp only [T,D]
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext hd)
  have hD : D*T=R := by
    dsimp only [D,T]
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ (mul_comm ..).trans (hd i))
  have hR : R*T=Dᴴ := by
    dsimp only [R,T,D]
    rw [Matrix.diagonal_mul_diagonal,diagonal_conjTranspose]
    exact congrArg diagonal (funext ht)
  let U := fromBlocks (1 : Mat I) 0 T (1 : Mat I)
  let V := fromBlocks K D (Dᴴ-T*K) (K-R)
  have hU : U*V=fromBlocks K D Dᴴ K := by
    simp only [U,V,fromBlocks_multiply,Matrix.zero_mul,Matrix.one_mul,add_zero,hT]
    congr 1 <;> abel
  have hV : V*U=fromBlocks (K+R) D 0 (K-R) := by
    simp only [U,V,fromBlocks_multiply,Matrix.mul_zero,Matrix.mul_one,zero_add,hD,
      Matrix.sub_mul,hR]
    have hcomm : T*K=K*T := by simp only [K,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    rw [hcomm]
    congr 1
    abel
  have he : (r : ℂ) • (1 : Mat (I ⊕ I)) + hermitianDilation (diagonal a) = fromBlocks K D Dᴴ K := by
    change (r : ℂ) • (1 : Mat (I ⊕ I)) + fromBlocks 0 D Dᴴ 0 = _
    conv_lhs => lhs; rw [← fromBlocks_one]
    simp only [K, fromBlocks_smul, smul_zero, fromBlocks_add, zero_add, add_zero]
  have hplus : K+R=diagonal fun i ↦ ((r+‖a i‖ : ℝ) : ℂ) := by
    simp only [K,R,Matrix.smul_one_eq_diagonal,← Matrix.diagonal_add,Complex.ofReal_add]
  have hminus : K-R=diagonal fun i ↦ ((r-‖a i‖ : ℝ) : ℂ) := by
    simp only [K,R,Matrix.smul_one_eq_diagonal,Matrix.diagonal_sub,Complex.ofReal_sub]
  change ((reindex (hallSpinIndex I).symm (hallSpinIndex I).symm)
    ((r : ℂ) • (1 : Mat (I ⊕ I)) + hermitianDilation (diagonal a))).charpoly.roots = _
  rw [charpoly_reindex,he,← hU,charpoly_mul_comm,hV,charpoly_fromBlocks_zero₂₁,hplus,hminus,
    Polynomial.roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero)]
  have hroot (v : I → ℂ) : (diagonal v).charpoly.roots = Finset.univ.val.map v := by
    rw [charpoly_diagonal]
    change (Finset.univ.val.map (fun i ↦ Polynomial.X-Polynomial.C (v i))).prod.roots = _
    simpa only [Multiset.map_map,Function.comp_def] using
      Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map v)
  rw [hroot,hroot]

omit [Fintype I] in
theorem hallSpin_isHermitian (r : ℝ) (A : Mat I) : (hallSpin r A).IsHermitian := by
  apply Matrix.IsHermitian.submatrix _ (hallSpinIndex I)
  apply Matrix.IsHermitian.add _ (hermitianDilation_isHermitian A)
  change ((r : ℂ) • (1 : Mat (I ⊕ I)))ᴴ = _
  simp

private theorem far_spin_diagonal (r : ℝ) (a : I → ℂ) (hr : 0≤r) (ha : ∀ i, r<‖a i‖) :
    (hallSpin r (diagonal a)).det ≠ 0 ∧ nonpositiveCount (hallSpin r (diagonal a))=Fintype.card I := by
  have hp (i) : ¬ r+‖a i‖≤0 := by linarith [ha i]
  have hm (i) : r-‖a i‖≤0 := by linarith [ha i]
  constructor
  · intro hz
    have hroot : (0 : ℂ) ∈ (hallSpin r (diagonal a)).charpoly.roots := by
      apply (Polynomial.mem_roots (charpoly_monic _).ne_zero).mpr
      simp [Polynomial.IsRoot,eval_charpoly,det_neg,hz]
    rw [hallSpin_diagonal_roots] at hroot
    simp only [Multiset.mem_add,Multiset.mem_map] at hroot
    rcases hroot with ⟨i,_,hi⟩|⟨i,_,hi⟩
    · exact hp i (Complex.ofReal_eq_zero.mp hi).le
    · linarith [Complex.ofReal_eq_zero.mp hi,ha i]
  · rw [nonpositiveCount,hallSpin_diagonal_roots,Multiset.countP_add,Multiset.countP_map,Multiset.countP_map]
    simp only [Complex.ofReal_re,hp,hm]
    simp

/-- The inverse of the spin on distinct retained and omitted sites is another
diagonal spin. -/
theorem hallSpin_diagonal_inverse (a : I → ℂ) (ha : ∀ i, a i≠0) :
    (hallSpin 0 (diagonal a))⁻¹ = hallSpin 0 (diagonal (fun i ↦ (star (a i))⁻¹)) := by
  let v := fun i ↦ (star (a i))⁻¹
  have h₁ : diagonal v*(diagonal a)ᴴ = (1 : Mat I) := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (star_ne_zero.mpr (ha i)))
  have h₂ : (diagonal v)ᴴ*diagonal a = (1 : Mat I) := by
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    apply congrArg diagonal
    funext i
    simp [v,ha]
  apply Matrix.inv_eq_left_inv
  change hallSpin 0 (diagonal v)*hallSpin 0 (diagonal a)=1
  simp only [hallSpin,Complex.ofReal_zero,zero_smul,zero_add,submatrix_mul_equiv]
  change (fromBlocks 0 (diagonal v) (diagonal v)ᴴ 0 * fromBlocks 0 (diagonal a) (diagonal a)ᴴ 0).submatrix _ _ = _
  simp only [fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,h₁,h₂,
    fromBlocks_one,submatrix_one_equiv]

/-- The strictly exterior omitted edge contributes one nonpositive spin per
physical coordinate and has an invertible Hermitian pivot. -/
theorem hallSpin_far_pivot (r : ℝ) (z : ℂ) (hr : 0<r) (hz : r<‖z‖) :
    let R := hallSpinSite r z ⊗ₖ (1 : Mat I)
    R.IsHermitian ∧ R.det≠0 ∧ nonpositiveCount R=Fintype.card I := by
  rw [← hallSpin_scalar,Matrix.smul_one_eq_diagonal]
  exact ⟨hallSpin_isHermitian r _,far_spin_diagonal r (fun _ ↦ z) hr.le (fun _ ↦ hz)⟩

/-- Both signs of the inverse retained-site pivot have one nonpositive
spin eigenvalue per retained spectral occurrence. -/
theorem hallSpin_offset_pivot (a : I → ℂ) (ha : ∀ i, a i≠0) :
    let S := hallSpin 0 (diagonal a)
    S.IsHermitian ∧ S.det≠0 ∧ nonpositiveCount S⁻¹=Fintype.card I ∧
      nonpositiveCount (-S⁻¹)=Fintype.card I := by
  dsimp only
  let v := fun i ↦ (star (a i))⁻¹
  have hv i : v i≠0 := inv_ne_zero (star_ne_zero.mpr (ha i))
  have hneg : -hallSpin 0 (diagonal v) = hallSpin 0 (diagonal (-v)) := by
    rw [show diagonal (-v) = -(diagonal v) from (Matrix.diagonal_neg v).symm]
    simp only [hallSpin,Complex.ofReal_zero,zero_smul,zero_add,map_neg]
    rfl
  rw [hallSpin_diagonal_inverse a ha]
  change _ ∧ _ ∧ nonpositiveCount (hallSpin 0 (diagonal v)) = _ ∧ nonpositiveCount (-hallSpin 0 (diagonal v)) = _
  rw [hneg]
  exact ⟨hallSpin_isHermitian 0 _,(far_spin_diagonal 0 a le_rfl (fun i ↦ norm_pos_iff.mpr (ha i))).1,
    (far_spin_diagonal 0 v le_rfl (fun i ↦ norm_pos_iff.mpr (hv i))).2,
    (far_spin_diagonal 0 (-v) le_rfl (fun i ↦ norm_pos_iff.mpr (neg_ne_zero.mpr (hv i)))).2⟩

end UnitaryOrbitAmplification
