/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Interpolation
public import Mathlib.Data.Fintype.Prod

/-! # Rank reduction for stationary singular-vector densities -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexStarModule

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {E J : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem hermitian_kernel_of_dimension [Fintype J] (L : Mat J →ₗ[ℝ] E)
    (h : Module.finrank ℝ E < Fintype.card J * Fintype.card J) :
    ∃ Z : Mat J, Z.IsHermitian ∧ Z ≠ 0 ∧ L Z = 0 := by
  let F : Mat J →ₗ[ℝ] E × E :=
    { toFun W := (L (ℜ W : Mat J), L (ℑ W : Mat J))
      map_add' := by intro U V; simp
      map_smul' := by intro c U; simp }
  by_contra! hker
  have hinj : Function.Injective F := by
    intro X Y he
    have hz : F (X-Y) = 0 := by rw [map_sub, he, sub_self]
    have hzero (S : selfAdjoint (Mat J)) (hS : L (S : Mat J) = 0) : (S : Mat J) = 0 := by
      by_contra hn
      exact hker S S.property hn hS
    have h₁ := hzero (ℜ (X-Y)) (congrArg Prod.fst hz)
    have h₂ := hzero (ℑ (X-Y)) (congrArg Prod.snd hz)
    apply sub_eq_zero.mp
    rw [← realPart_add_I_smul_imaginaryPart (X-Y), h₁, h₂, smul_zero, add_zero]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_prod] at hdim
  omega

/-- If the real dimension of a linear observation space is less than the number
of real parameters of a complex Hermitian weight, the identity has the same
observations as a positive weight with one fewer factor column. -/
theorem exists_thinner_observation_factor {r : ℕ} (L : Mat (Fin (r+1)) →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E < (r+1)*(r+1)) :
    ∃ C : Matrix (Fin (r+1)) (Fin r) ℂ, L (C*Cᴴ) = L 1 := by
  classical
  obtain ⟨Z, hZ, hn, hz⟩ := hermitian_kernel_of_dimension L (by simpa using hdim)
  let e := hZ.eigenvalues
  obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := by
    by_contra! he
    apply hn
    rw [hZ.spectral_theorem]
    have hd : diagonal (RCLike.ofReal ∘ hZ.eigenvalues) = (0 : Mat (Fin (r+1))) := by
      ext i j
      by_cases hij : i=j <;> simp [hij, ← show e = hZ.eigenvalues from rfl, he]
    rw [hd, map_zero]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |e i|) Finset.univ_nonempty
  have hj' : e j ≠ 0 := by
    intro h
    have H := hj k (Finset.mem_univ _)
    rw [h, abs_zero] at H
    exact hk (abs_nonpos_iff.mp H)
  let w i := 1 - e i / e j
  have hw i : 0 ≤ w i := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hj')).mpr (hj i (Finset.mem_univ _))
  let Q : Mat (Fin (r+1)) := diagonal fun i ↦ (Real.sqrt (w i) : ℂ)
  let U := hZ.eigenvectorUnitary.val
  let V := U*Q
  let σ := Equiv.swap j (Fin.last r)
  let C := V.submatrix id (fun i : Fin r ↦ σ i.castSucc)
  have hzero (i) : V i j = 0 := by simp [V, Q, mul_diagonal, w, div_self hj']
  have hC : C*Cᴴ = V*Vᴴ := by
    ext i l
    change (∑ q : Fin r, V i (σ q.castSucc) * star (V l (σ q.castSucc))) =
      ∑ q, V i q * star (V l q)
    rw [← Equiv.sum_comp σ (fun q ↦ V i q * star (V l q)), Fin.sum_univ_castSucc]
    simp [σ, hzero]
  have hQ : Q*Qᴴ = (1 : Mat (Fin (r+1))) - (e j)⁻¹ • diagonal (RCLike.ofReal ∘ e) := by
    ext i l
    by_cases h : i = l
    · subst l
      simp only [Q, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq,
        Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Function.comp_apply, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
      simp [w, Complex.real_smul, div_eq_inv_mul]
    · simp [Q, h]
  have hU : U*Uᴴ = 1 := hZ.eigenvectorUnitary.property.2
  have hs : U*diagonal (RCLike.ofReal ∘ e)*Uᴴ = Z := hZ.spectral_theorem.symm
  have hV : V*Vᴴ = 1-(e j)⁻¹ • Z := by
    change (U*Q)*(U*Q)ᴴ = _
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, hU, Matrix.mul_smul, ← Matrix.mul_assoc, hs]
  exact ⟨C, by rw [hC, hV, map_sub, map_smul, hz, smul_zero, sub_zero]⟩

omit [FiniteDimensional ℝ E] in
/-- It suffices to count independent observations on Hermitian weights. -/
theorem exists_thinner_observation_factor_of_range {r : ℕ} (L : Mat (Fin (r+1)) →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ (L.comp (selfAdjoint.submodule ℝ _).subtype).range < (r+1)*(r+1)) :
    ∃ C : Matrix (Fin (r+1)) (Fin r) ℂ, L (C*Cᴴ) = L 1 := by
  let g := L.comp (selfAdjoint.submodule ℝ _).subtype
  let f := g.rangeRestrict.comp (realPart (A := Mat (Fin (r+1))))
  obtain ⟨C, he⟩ := exists_thinner_observation_factor f hdim
  have h := congrArg Subtype.val he
  change L (ℜ (C*Cᴴ) : Mat (Fin (r+1))) = L (ℜ (1 : Mat (Fin (r+1))) : Mat (Fin (r+1))) at h
  exact ⟨C, by simpa only [(isHermitian_mul_conjTranspose_self C).isSelfAdjoint.coe_realPart,
    (isHermitian_one (n := Fin (r+1)) (α := ℂ)).isSelfAdjoint.coe_realPart] using h⟩

/-- A normalized stationary factor at the indicated difference radius. The
number of columns bounds the rank of the density it represents. -/
def StationarySingularFrame {I K : Type*} [Fintype I] [Fintype K] (A B : Mat I)
    (d : ℝ) (X Y : Matrix I K ℂ) : Prop :=
  (X*Xᴴ).trace + (Y*Yᴴ).trace = 1 ∧ (A-B)*Y = d • X ∧ (A-B)ᴴ*X = d • Y ∧
    ((Y*Xᴴ)*A+(Y*Xᴴ)ᴴ*Aᴴ).IsHermitian

/-- Only pairs of different diagonal values impose a stationarity equation.
The reverse order of the same pair is its conjugate. -/
abbrev DistinctSitePair {n : ℕ} (a : Fin n → ℂ) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ a p.1 ≠ a p.2}

/-- One entry of the skew-Hermitian part before normalization by two. -/
def frameCommutatorEntry {n : ℕ} (a : Fin n → ℂ) (C : Mat (Fin n)) (i j : Fin n) : ℂ :=
  (a j-a i)*C i j + (star (a j)-star (a i))*star (C j i)

private theorem stationary_iff_frameCommutatorEntry {n : ℕ} (a : Fin n → ℂ) (C : Mat (Fin n)) :
    (C*diagonal a+Cᴴ*(diagonal a)ᴴ).IsHermitian ↔ ∀ q : DistinctSitePair a, frameCommutatorEntry a C q.1.1 q.1.2 = 0 := by
  let K := C*diagonal a+Cᴴ*(diagonal a)ᴴ
  have hd (i j) : K i j - star (K j i) = frameCommutatorEntry a C i j := by
    simp [K, frameCommutatorEntry, mul_diagonal, diagonal_conjTranspose, Matrix.conjTranspose_apply, star_mul']
    ring
  constructor
  · intro h q
    rw [← hd, h.apply, sub_self]
  · intro h
    apply IsHermitian.ext
    intro i j
    change star (K j i) = K i j
    by_cases he : a i = a j
    · exact (sub_eq_zero.mp ((hd i j).trans (by simp [frameCommutatorEntry, he]))).symm
    · rcases lt_trichotomy i j with hij | hij | hij
      · exact (sub_eq_zero.mp ((hd i j).trans (h ⟨(i,j),hij,he⟩))).symm
      · exact (he (hij ▸ rfl)).elim
      · simpa only [star_star] using congrArg star
          (sub_eq_zero.mp ((hd j i).trans (h ⟨(j,i),hij,Ne.symm he⟩)))

/-- The trace observation and one complex commutator equation for each relevant pair. -/
noncomputable def frameMeasurements {n r : ℕ} (a : Fin n → ℂ) (X Y : Matrix (Fin n) (Fin r) ℂ) :
    Mat (Fin r) →ₗ[ℝ] ℝ × (DistinctSitePair a → ℂ) where
  toFun W := (((X*W*Xᴴ).trace+(Y*W*Yᴴ).trace).re,
    fun q ↦ frameCommutatorEntry a (Y*W*Xᴴ) q.1.1 q.1.2)
  map_add' U V := by
    apply Prod.ext
    · simp [Matrix.mul_add, Matrix.add_mul, trace_add]
      ring
    · funext q
      simp [frameCommutatorEntry, Matrix.mul_add, Matrix.add_mul, mul_add]
      ring
  map_smul' c U := by
    apply Prod.ext
    · simp [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.real_smul]
      ring
    · funext q
      simp [frameCommutatorEntry, Matrix.mul_smul, Matrix.smul_mul, Complex.real_smul]
      ring

private theorem frame_comp {n r s : ℕ} (a : Fin n → ℂ) (B : Mat (Fin n)) (d : ℝ)
    (X Y : Matrix (Fin n) (Fin r) ℂ) (C : Matrix (Fin r) (Fin s) ℂ)
    (h : StationarySingularFrame (diagonal a) B d X Y)
    (hm : frameMeasurements a X Y (C*Cᴴ) = frameMeasurements a X Y 1) :
    StationarySingularFrame (diagonal a) B d (X*C) (Y*C) := by
  obtain ⟨htr, hx, hy, hs⟩ := h
  have hreal := congrArg Prod.fst hm
  change ((X*(C*Cᴴ)*Xᴴ).trace+(Y*(C*Cᴴ)*Yᴴ).trace).re =
    ((X*(1 : Mat (Fin r))*Xᴴ).trace+(Y*(1 : Mat (Fin r))*Yᴴ).trace).re at hreal
  simp only [Matrix.mul_one, htr, Complex.one_re] at hreal
  have ht : ((X*C)*(X*C)ᴴ + (Y*C)*(Y*C)ᴴ).IsHermitian :=
    (isHermitian_mul_conjTranspose_self _).add (isHermitian_mul_conjTranspose_self _)
  have hh : star (((X*C)*(X*C)ᴴ + (Y*C)*(Y*C)ᴴ).trace) = ((X*C)*(X*C)ᴴ + (Y*C)*(Y*C)ᴴ).trace := by
    rw [← trace_conjTranspose, ht.eq]
  obtain ⟨t, htt⟩ := RCLike.conj_eq_iff_real.mp hh
  have hre : (((X*C)*(X*C)ᴴ + (Y*C)*(Y*C)ᴴ).trace).re = 1 := by
    simpa only [trace_add, conjTranspose_mul, Matrix.mul_assoc] using hreal
  rw [htt] at hre
  change t = 1 at hre
  refine ⟨by rw [← trace_add, htt, hre]; rfl, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hx, Matrix.smul_mul]
  · rw [← Matrix.mul_assoc, hy, Matrix.smul_mul]
  · apply (stationary_iff_frameCommutatorEntry ..).mpr
    intro q
    have he := congrFun (congrArg Prod.snd hm) q
    change frameCommutatorEntry a (Y*(C*Cᴴ)*Xᴴ) _ _ = frameCommutatorEntry a (Y*(1 : Mat (Fin r))*Xᴴ) _ _ at he
    have hv := (stationary_iff_frameCommutatorEntry ..).mp hs q
    simpa only [conjTranspose_mul, Matrix.mul_assoc] using he.trans (by simpa only [Matrix.mul_one] using hv)

/-- The real dimension of the observations on the Hermitian weights of this frame. -/
noncomputable def stationaryMomentRank {n r : ℕ} (a : Fin n → ℂ) (X Y : Matrix (Fin n) (Fin r) ℂ) : ℕ :=
  Module.finrank ℝ ((frameMeasurements a X Y).comp (selfAdjoint.submodule ℝ _).subtype).range

/-- A stationary factor can be thinned until its measurements distinguish all
Hermitian perturbations of its weight. This bound uses the actual linear rank. -/
theorem thin_stationary_singular_frame {n p : ℕ} (a : Fin n → ℂ) (B : Mat (Fin n)) (d : ℝ)
    (X Y : Matrix (Fin n) (Fin p) ℂ) (hf : StationarySingularFrame (diagonal a) B d X Y) :
    ∃ (r : ℕ) (X' Y' : Matrix (Fin n) (Fin r) ℂ), StationarySingularFrame (diagonal a) B d X' Y' ∧
      r*r ≤ stationaryMomentRank a X' Y' := by
  induction p with
  | zero => exact ⟨0, X, Y, hf, by simp⟩
  | succ r ih =>
    by_cases h : (r+1)*(r+1) ≤ stationaryMomentRank a X Y
    · exact ⟨r+1, X, Y, hf, h⟩
    · obtain ⟨C, hC⟩ := exists_thinner_observation_factor_of_range (frameMeasurements a X Y) (lt_of_not_ge h)
      exact ih (X*C) (Y*C) (frame_comp a B d X Y C hf hC)

/-- An upper triangle pair with distinct eigenvalues contributes at most two
real independent measurements. The trace contributes at most one. -/
theorem stationaryMomentRank_le {n r : ℕ} (a : Fin n → ℂ) (X Y : Matrix (Fin n) (Fin r) ℂ) :
    stationaryMomentRank a X Y ≤ 1+2*Fintype.card (DistinctSitePair a) := by
  unfold stationaryMomentRank
  apply (Submodule.finrank_le _).trans_eq
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

/-- A minimizing position with the left input diagonal admits a stationary
factor whose width is bounded by the rank of its compressed measurements. -/
theorem orbit_minimizer_thin_frames {n : ℕ} [NeZero n] (a : Fin n → ℂ) (B : Mat (Fin n))
    (hmin : orbitDist (diagonal a) B = ‖diagonal a-B‖) :
    ∃ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) ℂ), StationarySingularFrame (diagonal a) B ‖diagonal a-B‖ X Y ∧
      r*r ≤ stationaryMomentRank a X Y := by
  obtain ⟨X,Y,htr,hx,hy,hs⟩ := orbit_minimizer_frames (diagonal a) B hmin
  let e : Fin (n+n) ≃ Fin n ⊕ Fin n := finSumFinEquiv.symm
  let P := (1 : Mat (Fin n ⊕ Fin n)).submatrix id e
  have hp : P*Pᴴ = 1 := by
    simp only [P, conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  have hprod (V W : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ) : (V*P)*(W*P)ᴴ = V*Wᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P, hp, Matrix.one_mul]
  apply thin_stationary_singular_frame a B _ (X*P) (Y*P)
  refine ⟨by simpa only [hprod] using htr, ?_, ?_, by simpa only [hprod] using hs⟩
  · rw [← Matrix.mul_assoc, hx, Matrix.smul_mul]
  · rw [← Matrix.mul_assoc, hy, Matrix.smul_mul]

private theorem selfAdjoint_matrix_finrank (n : ℕ) :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Mat (Fin n))) = n*n := by
  let f := (realPart (A := Mat (Fin n))).prod imaginaryPart
  have he : Function.Bijective f := by
    refine ⟨fun x y h ↦ ComplexStarModule.ext (congrArg Prod.fst h) (congrArg Prod.snd h), ?_⟩
    rintro ⟨p,q⟩
    exact ⟨(p : Mat (Fin n)) + Complex.I • (q : Mat (Fin n)), by simp [f]⟩
  let : FiniteDimensional ℝ (selfAdjoint (Mat (Fin n))) :=
    Module.Finite.of_injective (selfAdjoint.submodule ℝ _).subtype Subtype.val_injective
  have h := (LinearEquiv.ofBijective f he).finrank_eq
  rw [Module.finrank_matrix, Complex.finrank_real_complex, Module.finrank_prod, Fintype.card_fin] at h
  change Module.finrank ℝ (selfAdjoint (Mat (Fin n))) = n*n
  omega

/-- At the endpoint of rank reduction, the joint factor has independent columns.
Its compressed measurements would otherwise miss a nonzero rank-one Hermitian weight. -/
theorem full_column_rank_of_stationaryMomentRank {n r : ℕ} (a : Fin n → ℂ) (X Y : Matrix (Fin n) (Fin r) ℂ)
    (hr : r*r ≤ stationaryMomentRank a X Y) : (fromRows X Y).rank = r := by
  let f := (frameMeasurements a X Y).comp (selfAdjoint.submodule ℝ _).subtype
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := f.finrank_range_add_finrank_ker
    change Module.finrank ℝ f.range + Module.finrank ℝ f.ker = Module.finrank ℝ (selfAdjoint.submodule ℝ (Mat (Fin r))) at h
    change r*r ≤ Module.finrank ℝ f.range at hr
    rw [selfAdjoint_matrix_finrank] at h
    omega
  have hinj : Function.Injective (fromRows X Y).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    rw [mulVecLin_apply, fromRows_mulVec] at hv
    have hx : X *ᵥ v = 0 := funext fun i ↦ congrFun hv (Sum.inl i)
    have hy : Y *ᵥ v = 0 := funext fun i ↦ congrFun hv (Sum.inr i)
    let Z : selfAdjoint (Mat (Fin r)) := ⟨vecMulVec v (star v), by
      change (vecMulVec v (star v))ᴴ = _
      rw [conjTranspose_vecMulVec, star_star]⟩
    have hz : f Z = f 0 := by
      change frameMeasurements a X Y (vecMulVec v (star v)) = frameMeasurements a X Y 0
      simp [frameMeasurements, frameCommutatorEntry, mul_vecMulVec, hx, hy]
    have hz' : vecMulVec v (star v) = 0 := congrArg Subtype.val (hi hz)
    funext i
    have h := congrFun (congrFun hz' i) i
    simpa [vecMulVec, mul_eq_zero] using h
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  simp

/-- At every minimizing relative position in order three, two singular-vector
pairs suffice over the complex numbers. No simplicity of either spectrum is needed. -/
theorem orbit_minimizer_order_three_nonredundant (a : Fin 3 → ℂ) (B : Mat (Fin 3))
    (hmin : orbitDist (diagonal a) B = ‖diagonal a-B‖) :
    ∃ (r : ℕ) (X Y : Matrix (Fin 3) (Fin r) ℂ), r ≤ 2 ∧
      StationarySingularFrame (diagonal a) B ‖diagonal a-B‖ X Y ∧ (fromRows X Y).rank = r := by
  obtain ⟨r,X,Y,hf,hr⟩ := orbit_minimizer_thin_frames a B hmin
  have hnum : Fintype.card (DistinctSitePair a) ≤ 3 := by
    let f (q : DistinctSitePair a) : {p : Fin 3 × Fin 3 // p.1 < p.2} := ⟨q.1, q.2.1⟩
    apply (Fintype.card_le_of_injective f (fun i j h ↦ Subtype.ext (congrArg (fun q : {p : Fin 3 × Fin 3 // p.1 < p.2} ↦ q.val) h))).trans
    decide
  have h := hr.trans (stationaryMomentRank_le a X Y)
  exact ⟨r,X,Y, by nlinarith, hf, full_column_rank_of_stationaryMomentRank a X Y hr⟩


/-- At every minimizing relative position in order three, two singular-vector
pairs suffice over the complex numbers. No simplicity of either spectrum is needed. -/
theorem orbit_minimizer_order_three_rank_le_two (a : Fin 3 → ℂ) (B : Mat (Fin 3))
    (hmin : orbitDist (diagonal a) B = ‖diagonal a-B‖) :
    ∃ (r : ℕ) (X Y : Matrix (Fin 3) (Fin r) ℂ), r ≤ 2 ∧
      StationarySingularFrame (diagonal a) B ‖diagonal a-B‖ X Y := by
  obtain ⟨r,X,Y,hr,hf,_⟩ := orbit_minimizer_order_three_nonredundant a B hmin
  exact ⟨r,X,Y,hr,hf⟩

/-- The Hermitian generators that commute with a given input. -/
def hermitianCommutant {n : ℕ} (A : Mat (Fin n)) : Submodule ℝ (Mat (Fin n)) where
  carrier := {H | H.IsHermitian ∧ H*A = A*H}
  zero_mem' := by simp
  add_mem' := by
    rintro H K ⟨hH, hHA⟩ ⟨hK, hKA⟩
    exact ⟨hH.add hK, by rw [Matrix.add_mul, Matrix.mul_add, hHA, hKA]⟩
  smul_mem' := by
    rintro c H ⟨hH, hHA⟩
    exact ⟨hH.smul (isSelfAdjoint_iff.mpr (star_trivial c)), by rw [Matrix.smul_mul, Matrix.mul_smul, hHA]⟩

private def skewMoment {n : ℕ} (A C : Mat (Fin n)) : Mat (Fin n) :=
  (C*A-A*C) + (Cᴴ*Aᴴ-Aᴴ*Cᴴ)

private theorem skewMoment_star {n : ℕ} (A C : Mat (Fin n)) :
    (skewMoment A C)ᴴ = -skewMoment A C := by
  simp only [skewMoment, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
  abel

private theorem skewMoment_diag {n : ℕ} (a : Fin n → ℂ) (C : Mat (Fin n)) (i j) :
    skewMoment (diagonal a) C i j = frameCommutatorEntry a C i j := by
  simp [skewMoment, frameCommutatorEntry, mul_diagonal, diagonal_mul, diagonal_conjTranspose, conjTranspose_apply]
  ring

/-- On a Hermitian reweighting of the contact pairs the two physical
commutator measurements agree, including away from stationarity. -/
theorem contact_skew_moments_eq {n r : ℕ} (A B : Mat (Fin n)) (d : ℝ)
    (X Y : Matrix (Fin n) (Fin r) ℂ) (hx : (A-B)*Y = d • X) (hy : (A-B)ᴴ*X = d • Y)
    (W : Mat (Fin r)) (hW : W.IsHermitian) :
    let C := Y*W*Xᴴ
    (C*A-A*C)+(Cᴴ*Aᴴ-Aᴴ*Cᴴ) = (C*B-B*C)+(Cᴴ*Bᴴ-Bᴴ*Cᴴ) := by
  let T := A-B
  let C := Y*W*Xᴴ
  have hx' : Yᴴ*Tᴴ = d • Xᴴ := by simpa only [conjTranspose_mul, conjTranspose_smul, star_trivial] using congrArg conjTranspose hx
  have hy' : Xᴴ*T = d • Yᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, star_trivial] using congrArg conjTranspose hy
  have h₁ : C*T = d • (Y*W*Yᴴ) := by rw [show C*T = (Y*W)*(Xᴴ*T) from Matrix.mul_assoc .., hy', Matrix.mul_smul]
  have h₂ : T*C = d • (X*W*Xᴴ) := by change T*(Y*W*Xᴴ) = _; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx, Matrix.smul_mul, Matrix.smul_mul]
  have hC : Cᴴ = X*W*Yᴴ := by simp only [C, conjTranspose_mul, hW.eq, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h₃ : Cᴴ*Tᴴ = d • (X*W*Xᴴ) := by rw [hC, Matrix.mul_assoc, hx', Matrix.mul_smul]
  have h₄ : Tᴴ*Cᴴ = d • (Y*W*Yᴴ) := by rw [hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hy, Matrix.smul_mul, Matrix.smul_mul]
  have hzero : skewMoment T C = 0 := by rw [skewMoment, h₁, h₂, h₃, h₄]; abel
  change skewMoment A C = skewMoment B C
  apply sub_eq_zero.mp
  convert hzero using 1
  dsimp only [skewMoment, T]
  simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub]
  abel

private theorem skewMoment_trace_commutant {n : ℕ} (A C H : Mat (Fin n))
    (hH : H ∈ hermitianCommutant A) : (skewMoment A C * H).trace = 0 := by
  obtain ⟨hh, hc⟩ := hH
  have hc' : Aᴴ*H = H*Aᴴ := by simpa only [conjTranspose_mul, hh.eq] using congrArg conjTranspose hc
  have h₁ : (C*A*H).trace = (A*C*H).trace := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, trace_mul_cycle]
  have h₂ : (Cᴴ*Aᴴ*H).trace = (Aᴴ*Cᴴ*H).trace := by
    rw [Matrix.mul_assoc, hc', ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [skewMoment, Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub, h₁, h₂, sub_self, add_zero]

private noncomputable def commutatorWeights {n r : ℕ} (A : Mat (Fin n)) (X Y : Matrix (Fin n) (Fin r) ℂ) :
    (selfAdjoint.submodule ℝ (Mat (Fin r))) →ₗ[ℝ] Mat (Fin n) where
  toFun W := Complex.I • skewMoment A (Y*(W : Mat (Fin r))*Xᴴ)
  map_add' W V := by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul, skewMoment, conjTranspose_add, smul_add]
    module
  map_smul' c W := by
    simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, skewMoment, conjTranspose_smul,
      star_trivial, ← smul_sub, ← smul_add, RingHom.id_apply]
    exact smul_comm ..

open scoped ComplexOrder in
/-- The two sets of commuting unitary directions are invisible at every
Hermitian reweighting of the same contact space. -/
theorem stationaryMomentRank_add_commutants_le {n r : ℕ} (a : Fin n → ℂ) (B : Mat (Fin n)) (d : ℝ)
    (X Y : Matrix (Fin n) (Fin r) ℂ) (hx : (diagonal a-B)*Y = d • X) (hy : (diagonal a-B)ᴴ*X = d • Y) :
    stationaryMomentRank a X Y + Module.finrank ℝ (hermitianCommutant (diagonal a) ⊔ hermitianCommutant B : Submodule ℝ _) ≤ 1+n*n := by
  let A := diagonal a
  let F := commutatorWeights A X Y
  let D := hermitianCommutant A ⊔ hermitianCommutant B
  have hF : F.range ≤ selfAdjoint.submodule ℝ _ := by
    rintro _ ⟨W, rfl⟩
    change (Complex.I • skewMoment A (Y*(W : Mat (Fin r))*Xᴴ))ᴴ = _
    rw [conjTranspose_smul, skewMoment_star]
    simp [F, commutatorWeights]
  have hD : D ≤ selfAdjoint.submodule ℝ _ := sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hand : Disjoint F.range D := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨W,rfl⟩ hW
    let C := Y*(W : Mat (Fin r))*Xᴴ
    have he : skewMoment A C = skewMoment B C := contact_skew_moments_eq A B d X Y hx hy W W.property
    obtain ⟨H,hH,K,hK,e⟩ := Submodule.mem_sup.mp hW
    have hH' := skewMoment_trace_commutant A C H hH
    have hK' := skewMoment_trace_commutant B C K hK
    rw [← he] at hK'
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [show (F W)ᴴ = F W from hF ⟨W,rfl⟩]
    calc
      _ = ((Complex.I • skewMoment A C) * (H+K)).trace := congrArg (fun L ↦ (F W*L).trace) e.symm
      _ = 0 := by rw [Matrix.smul_mul, trace_smul, Matrix.mul_add, trace_add, hH', hK', zero_add, smul_zero]
  have hbound := Submodule.finrank_mono (sup_le hF hD)
  rw [selfAdjoint_matrix_finrank] at hbound
  have hdim : Module.finrank ℝ F.range + Module.finrank ℝ D ≤ n*n := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, hand.eq_bot, finrank_bot, add_zero]
    exact hbound
  let read : ℝ × F.range →ₗ[ℝ] ℝ × (DistinctSitePair a → ℂ) :=
    { toFun M := (M.1, fun q ↦ -Complex.I * (M.2 : Mat (Fin n)) q.1.1 q.1.2)
      map_add' U V := by ext <;> simp [mul_add]
      map_smul' c U := by
        apply Prod.ext
        · rfl
        · funext q
          simp [Complex.real_smul]
          ring }
  have hsub : ((frameMeasurements a X Y).comp (selfAdjoint.submodule ℝ _).subtype).range ≤ read.range := by
    rintro _ ⟨W,rfl⟩
    refine ⟨⟨(frameMeasurements a X Y W).1,F.rangeRestrict W⟩, Prod.ext rfl ?_⟩
    funext q
    change -Complex.I * (Complex.I * skewMoment (diagonal a) (Y*(W : Mat (Fin r))*Xᴴ) q.1.1 q.1.2) = _
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, skewMoment_diag]
    rfl
  have hreal : stationaryMomentRank a X Y ≤ 1 + Module.finrank ℝ F.range := by
    apply (Submodule.finrank_mono hsub).trans
    simpa [Module.finrank_prod] using read.finrank_range_le
  change stationaryMomentRank a X Y + Module.finrank ℝ D ≤ _
  omega

/-- In order four, a nine-dimensional span of the two Hermitian commutants
already forces a nonredundant stationary contact density of rank at most two. -/
theorem orbit_minimizer_order_four_rank_le_two (a : Fin 4 → ℂ) (B : Mat (Fin 4))
    (hmin : orbitDist (diagonal a) B = ‖diagonal a-B‖)
    (hcomm : 9 ≤ Module.finrank ℝ (hermitianCommutant (diagonal a) ⊔ hermitianCommutant B : Submodule ℝ _)) :
    ∃ (r : ℕ) (X Y : Matrix (Fin 4) (Fin r) ℂ), r ≤ 2 ∧
      StationarySingularFrame (diagonal a) B ‖diagonal a-B‖ X Y ∧ (fromRows X Y).rank = r := by
  obtain ⟨r,X,Y,hf,hr⟩ := orbit_minimizer_thin_frames a B hmin
  have h := stationaryMomentRank_add_commutants_le a B _ X Y hf.2.1 hf.2.2.1
  exact ⟨r,X,Y,by nlinarith, hf, full_column_rank_of_stationaryMomentRank a X Y hr⟩

/-- A free complex coordinate in a Hermitian matrix commuting with a diagonal input. -/
abbrev EqualSitePair {n : ℕ} (a : Fin n → ℂ) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ a p.1 = a p.2}

private noncomputable def commutantCoordinates {n : ℕ} (a : Fin n → ℂ)
    (u : (Fin n → ℝ) × (EqualSitePair a → ℂ)) : Mat (Fin n) := fun i j ↦
  if i = j then (u.1 i : ℂ) else
  if hij : i < j ∧ a i = a j then u.2 ⟨(i,j),hij⟩ else
  if hji : j < i ∧ a j = a i then star (u.2 ⟨(j,i),hji⟩) else 0

private theorem commutantCoordinates_mem {n : ℕ} (a : Fin n → ℂ) (u) :
    commutantCoordinates a u ∈ hermitianCommutant (diagonal a) := by
  constructor
  · apply IsHermitian.ext
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · by_cases he : a i = a j
      · simp [commutantCoordinates, h.ne, Ne.symm h.ne, h, h.asymm, he]
      · simp [commutantCoordinates, h.ne, Ne.symm h.ne, h, h.asymm, he, Ne.symm he]
    · subst j
      simp [commutantCoordinates]
    · by_cases he : a j = a i
      · simp [commutantCoordinates, h.ne, Ne.symm h.ne, h, h.asymm, he]
      · simp [commutantCoordinates, h.ne, Ne.symm h.ne, h, h.asymm, he, Ne.symm he]
  · ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases he : a i = a j
    · rw [he, mul_comm]
    · have hne : i ≠ j := fun eq ↦ he (congrArg a eq)
      simp [commutantCoordinates, hne, he, Ne.symm he]

/-- The real dimension of the Hermitian commutant counts one real diagonal
entry per site and one complex entry per equal-site upper pair. -/
theorem hermitianCommutant_diagonal_finrank {n : ℕ} (a : Fin n → ℂ) :
    Module.finrank ℝ (hermitianCommutant (diagonal a)) = n+2*Fintype.card (EqualSitePair a) := by
  let f : ((Fin n → ℝ) × (EqualSitePair a → ℂ)) →ₗ[ℝ] hermitianCommutant (diagonal a) :=
    { toFun u := ⟨commutantCoordinates a u, commutantCoordinates_mem a u⟩
      map_add' u v := by
        apply Subtype.ext
        ext i j
        change commutantCoordinates a (u+v) i j = commutantCoordinates a u i j + commutantCoordinates a v i j
        unfold commutantCoordinates
        split_ifs <;> simp
      map_smul' c u := by
        apply Subtype.ext
        ext i j
        change commutantCoordinates a (c • u) i j = c • commutantCoordinates a u i j
        unfold commutantCoordinates
        split_ifs <;> simp [Complex.real_smul] }
  have hi : Function.Injective f := by
    intro u v h
    apply Prod.ext
    · funext i
      have he := congrArg (fun H : hermitianCommutant (diagonal a) ↦ (H : Mat (Fin n)) i i) h
      simpa [f, commutantCoordinates] using he
    · funext q
      have he := congrArg (fun H : hermitianCommutant (diagonal a) ↦ (H : Mat (Fin n)) q.1.1 q.1.2) h
      simpa [f, commutantCoordinates, q.2.1.ne, q.2.1, q.2.2] using he
  have hs : Function.Surjective f := by
    rintro ⟨H,hH,hC⟩
    let u : (Fin n → ℝ) × (EqualSitePair a → ℂ) := (fun i ↦ (H i i).re, fun q ↦ H q.1.1 q.1.2)
    refine ⟨u, Subtype.ext ?_⟩
    ext i j
    change commutantCoordinates a u i j = H i j
    by_cases hd : i=j
    · subst j
      have hr := (RCLike.conj_eq_iff_real.mp (hH.apply i i))
      obtain ⟨x,hx⟩ := hr
      simp [commutantCoordinates, u, hx]
    · by_cases he : a i = a j
      · rcases lt_or_gt_of_ne hd with hl | hl
        · simp [commutantCoordinates, hd, hl, he, u]
        · simpa [commutantCoordinates, hd, hl.asymm, hl, he, u] using hH.apply i j
      · have h := congrFun (congrFun hC i) j
        rw [mul_diagonal, diagonal_mul] at h
        have hz : H i j = 0 := by apply (mul_eq_zero.mp (show H i j * (a j-a i) = 0 by linear_combination h)).resolve_right (sub_ne_zero.mpr (Ne.symm he))
        simp [commutantCoordinates, hd, he, Ne.symm he, hz]
  rw [← (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp [mul_comm]

/-- Simultaneous unitary conjugation transports Hermitian commuting directions. -/
theorem hermitianCommutant_finrank_unitary {n : ℕ} (A : Mat (Fin n)) (U : unitaryGroup (Fin n) ℂ) :
    Module.finrank ℝ (hermitianCommutant (Unitary.conjStarAlgAut ℂ _ U A)) =
      Module.finrank ℝ (hermitianCommutant A) := by
  let φ := Unitary.conjStarAlgAut ℝ _ U
  have carry (H : Mat (Fin n)) : φ H ∈ hermitianCommutant (φ A) ↔ H ∈ hermitianCommutant A := by
    change (star (φ H) = φ H ∧ φ H * φ A = φ A * φ H) ↔ (star H = H ∧ H*A=A*H)
    rw [← map_star φ, ← map_mul φ, ← map_mul φ]
    exact and_congr φ.injective.eq_iff φ.injective.eq_iff
  let F : hermitianCommutant A →ₗ[ℝ] hermitianCommutant (φ A) :=
    { toFun H := ⟨φ (H : Mat (Fin n)), (carry H).mpr H.property⟩
      map_add' H K := Subtype.ext (map_add φ _ _)
      map_smul' c H := Subtype.ext (map_smul φ _ _) }
  have hi : Function.Injective F := fun _ _ h ↦ Subtype.ext (φ.injective (congrArg Subtype.val h))
  have hs : Function.Surjective F := by
    intro H
    have hH : φ (φ.symm (H : Mat (Fin n))) ∈ hermitianCommutant (φ A) := by simp [H.property]
    exact ⟨⟨φ.symm (H : Mat (Fin n)), (carry _).mp hH⟩, Subtype.ext (φ.apply_symm_apply _)⟩
  exact (LinearEquiv.ofBijective F ⟨hi,hs⟩).finrank_eq.symm

/-- A normal input has at least one independent commuting diagonal generator per site. -/
theorem le_hermitianCommutant_finrank_of_normal {n : ℕ} (B : Mat (Fin n)) (hB : IsStarNormal B) :
    n ≤ Module.finrank ℝ (hermitianCommutant B) := by
  obtain ⟨b,U,hU⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change B = Unitary.conjStarAlgAut ℂ _ U (diagonal b) at hU
  rw [hU, hermitianCommutant_finrank_unitary, hermitianCommutant_diagonal_finrank]
  omega

/-- In order four, a repeated left eigenvalue gives the rank-two bound whenever
the only common Hermitian commuting directions are scalar. -/
theorem orbit_minimizer_order_four_repeated_nonredundant (a : Fin 4 → ℂ) (B : Mat (Fin 4))
    (hmin : orbitDist (diagonal a) B = ‖diagonal a-B‖) (hB : IsStarNormal B)
    (hrepeat : ∃ i j, i < j ∧ a i = a j)
    (hcommon : Module.finrank ℝ (hermitianCommutant (diagonal a) ⊓ hermitianCommutant B : Submodule ℝ _) ≤ 1) :
    ∃ (r : ℕ) (X Y : Matrix (Fin 4) (Fin r) ℂ), r ≤ 2 ∧
      StationarySingularFrame (diagonal a) B ‖diagonal a-B‖ X Y ∧ (fromRows X Y).rank = r := by
  apply orbit_minimizer_order_four_rank_le_two a B hmin
  obtain ⟨i,j,hij,he⟩ := hrepeat
  have hp := Fintype.card_pos_iff.mpr (show Nonempty (EqualSitePair a) from ⟨⟨(i,j),hij,he⟩⟩)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (hermitianCommutant (diagonal a)) (hermitianCommutant B)
  rw [hermitianCommutant_diagonal_finrank] at h
  have hdim := le_hermitianCommutant_finrank_of_normal B hB
  omega

/-- At a positive contact radius either half of a joint singular frame has
the same kernel as the full stacked factor. -/
theorem contact_half_rank_eq_joint_rank {n r : ℕ} (A B : Mat (Fin n)) (d : ℝ) (hd : d ≠ 0)
    (X Y : Matrix (Fin n) (Fin r) ℂ) (hx : (A-B)*Y = d • X) (hy : (A-B)ᴴ*X = d • Y) :
    X.rank = (fromRows X Y).rank ∧ Y.rank = (fromRows X Y).rank := by
  have transfer (D : Mat (Fin n)) (T S : Matrix (Fin n) (Fin r) ℂ) (hp : D*T = d • S)
      (v : Fin r → ℂ) (hv : T*ᵥv = 0) : S*ᵥv = 0 := by
    have he : D*ᵥ(T*ᵥv) = 0 := by rw [hv, mulVec_zero]
    rw [mulVec_mulVec, hp, smul_mulVec] at he
    exact (smul_eq_zero.mp he).resolve_left hd
  have hker (v : Fin r → ℂ) : (fromRows X Y).mulVecLin v = 0 ↔ X*ᵥv = 0 ∧ Y*ᵥv = 0 := by
    rw [mulVecLin_apply, fromRows_mulVec]
    constructor
    · intro he
      exact ⟨funext fun i ↦ congrFun he (Sum.inl i), funext fun i ↦ congrFun he (Sum.inr i)⟩
    · rintro ⟨he,he'⟩
      rw [he,he']
      funext i
      cases i <;> rfl
  have hxk : X.mulVecLin.ker = (fromRows X Y).mulVecLin.ker := by
    ext v
    change X*ᵥv = 0 ↔ _
    rw [LinearMap.mem_ker, hker]
    exact ⟨fun h ↦ ⟨h, transfer _ _ _ hy v h⟩, And.left⟩
  have hyk : Y.mulVecLin.ker = (fromRows X Y).mulVecLin.ker := by
    ext v
    change Y*ᵥv = 0 ↔ _
    rw [LinearMap.mem_ker, hker]
    exact ⟨fun h ↦ ⟨transfer _ _ _ hx v h, h⟩, And.right⟩
  have hxx := X.mulVecLin.finrank_range_add_finrank_ker
  have hyy := Y.mulVecLin.finrank_range_add_finrank_ker
  have hxy := (fromRows X Y).mulVecLin.finrank_range_add_finrank_ker
  rw [hxk] at hxx
  rw [hyk] at hyy
  exact ⟨Nat.add_right_cancel (hxx.trans hxy.symm), Nat.add_right_cancel (hyy.trans hxy.symm)⟩

end UnitaryOrbitAmplification
