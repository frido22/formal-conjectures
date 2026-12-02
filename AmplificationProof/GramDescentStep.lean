/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ZeroBlock
public import AmplificationProof.Multiplicity
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Descent along invariant fibers and irreducible three-site witnesses -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

private theorem isometric_restriction {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (W : unitaryGroup X ℂ) (C D : Mat Y) (M : Mat X)
    (L R : Matrix X Y ℂ) (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1)
    (h : W.val * R = L * C) (hr : M * R = L * D) :
    C ∈ unitaryGroup Y ℂ ∧ ‖D‖ ≤ ‖M‖ := by
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    have he := congrArg (fun A : Matrix X Y ℂ ↦ Aᴴ * A) h
    simp only [conjTranspose_mul, Matrix.mul_assoc] at he
    rw [← Matrix.mul_assoc W.valᴴ, show W.valᴴ * W.val = 1 from W.property.1,
      Matrix.one_mul, hR, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul] at he
    exact he.symm
  · have hnorm (A : Matrix X Y ℂ) (hh : Aᴴ * A = 1) : ‖A‖ = 1 := by
      have he := l2_opNorm_conjTranspose_mul_self A
      rw [hh, norm_one] at he
      nlinarith [norm_nonneg A]
    have hd : Lᴴ * (M * R) = D := by rw [hr, ← Matrix.mul_assoc, hL, Matrix.one_mul]
    rw [← hd]
    calc
      _ ≤ ‖Lᴴ‖ * ‖M * R‖ := Matrix.l2_opNorm_mul ..
      _ = ‖M * R‖ := by rw [Matrix.l2_opNorm_conjTranspose, hnorm L hL, one_mul]
      _ ≤ ‖M‖ * ‖R‖ := Matrix.l2_opNorm_mul ..
      _ = ‖M‖ := by rw [hnorm R hR, mul_one]

/-- A common line in each input and output fiber gives a scalar unitary fit, with
the residual compressed to those lines. -/
theorem descent_of_fiber_lines [Nonempty I] (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (u v : I → EuclideanSpace ℂ K) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (C : Mat I) (hC : ∀ j i, W.val.submatrix (Prod.mk j) (Prod.mk i) *ᵥ (u i).ofLp = C j i • (v j).ofLp) :
    ∃ U : unitaryGroup I ℂ, ‖spectralResidual a b U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  let L := siteEmbedding v
  let R := siteEmbedding u
  have hL : Lᴴ*L = 1 := siteEmbedding_gram v hv
  have hR : Rᴴ*R = 1 := siteEmbedding_gram u hu
  have embed (M : Mat (I × K)) (D : Mat I)
      (hh : ∀ j i, M.submatrix (Prod.mk j) (Prod.mk i) *ᵥ (u i).ofLp = D j i • (v j).ofLp) :
      M*R = L*D := by
    ext ⟨j,l⟩ i
    have he := congrFun (hh j i) l
    simpa [R, L, siteEmbedding, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, mul_ite, ite_mul, mul_comm] using he
  let M := spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val
  let D := spectralResidual a b C
  have hr : M*R = L*D := by
    apply embed
    intro j i
    have he : M.submatrix (Prod.mk j) (Prod.mk i) =
        (b j - a i) • W.val.submatrix (Prod.mk j) (Prod.mk i) := rfl
    rw [he, Matrix.smul_mulVec, hC, smul_smul]
    rfl
  obtain ⟨hc, hd⟩ := isometric_restriction W C D M L R hL hR (embed _ _ hC) hr
  exact ⟨⟨C, hc⟩, hd⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

private def fiberIsometry (E : I → Matrix K J ℂ) : Matrix (I × K) (I × J) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then E q.1 p.2 q.2 else 0

omit [DecidableEq K] [Fintype J] in
private theorem fiberIsometry_gram (E : I → Matrix K J ℂ) (hE : ∀ i, (E i)ᴴ * E i = 1) :
    (fiberIsometry E)ᴴ * fiberIsometry E = 1 := by
  ext ⟨i,l⟩ ⟨j,m⟩
  by_cases h : i = j
  · subst j
    have he := congrArg (fun M : Mat J ↦ M l m) (hE i)
    simpa [fiberIsometry, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, apply_ite,
      one_apply] using he
  · simp [fiberIsometry, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, apply_ite,
      h, Ne.symm h, ite_mul, one_apply]

/-- A family of equally dimensional invariant fiber subspaces gives a witness at
that multiplicity, with no increase in the operator-norm residual. -/
theorem descent_to_balanced_fibers [Nonempty I] [Nonempty J] (a b : I → ℂ)
    (W : unitaryGroup (I × K) ℂ) (E F : I → Matrix K J ℂ)
    (hE : ∀ i, (E i)ᴴ * E i = 1) (hF : ∀ j, (F j)ᴴ * F j = 1)
    (hWF : ∀ j i, (F j * (F j)ᴴ) * (W.val.submatrix (Prod.mk j) (Prod.mk i) * E i) =
      W.val.submatrix (Prod.mk j) (Prod.mk i) * E i) :
    ∃ U : unitaryGroup (I × J) ℂ, ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
        ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  let L := fiberIsometry F
  let R := fiberIsometry E
  have hL : Lᴴ * L = 1 := fiberIsometry_gram F hF
  have hR : Rᴴ * R = 1 := fiberIsometry_gram E hE
  let C : Mat (I × J) := Matrix.of fun p q ↦
    ((F p.1)ᴴ * (W.val.submatrix (Prod.mk p.1) (Prod.mk q.1) * E q.1)) p.2 q.2
  have hblock (j i) : W.val.submatrix (Prod.mk j) (Prod.mk i) * E i =
      F j * C.submatrix (Prod.mk j) (Prod.mk i) := by
    change _ = F j * ((F j)ᴴ * (W.val.submatrix (Prod.mk j) (Prod.mk i) * E i))
    rw [← Matrix.mul_assoc, hWF]
  have embed (M : Mat (I × K)) (D : Mat (I × J))
      (hh : ∀ j i, M.submatrix (Prod.mk j) (Prod.mk i) * E i =
        F j * D.submatrix (Prod.mk j) (Prod.mk i)) : M * R = L * D := by
    ext ⟨j,l⟩ ⟨i,q⟩
    have he := congrArg (fun A : Matrix K J ℂ ↦ A l q) (hh j i)
    simpa [R, L, fiberIsometry, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul]
      using he
  let M := spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val
  let D := spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) C
  have hr : M * R = L * D := by
    apply embed
    intro j i
    change ((b j - a i) • W.val.submatrix (Prod.mk j) (Prod.mk i)) * E i =
      F j * ((b j - a i) • C.submatrix (Prod.mk j) (Prod.mk i))
    rw [Matrix.smul_mul, Matrix.mul_smul, hblock]
  obtain ⟨hc, hd⟩ := isometric_restriction W C D M L R hL hR (embed _ _ hblock) hr
  exact ⟨⟨C, hc⟩, hd⟩

omit [DecidableEq K] in
/-- A finite-dimensional subspace has an orthonormal frame spanning exactly that subspace. -/
theorem exists_subspace_frame (S : Submodule ℂ (EuclideanSpace ℂ K)) (m : ℕ)
    (hdim : Module.finrank ℂ S = m) :
    ∃ E : Matrix K (Fin m) ℂ, Eᴴ * E = 1 ∧
      (∀ q, toLp 2 (E.col q) ∈ S) ∧
      ∀ x ∈ S, ∃ y : Fin m → ℂ, E *ᵥ y = x.ofLp := by
  let v := (stdOrthonormalBasis ℂ S).reindex (finCongr hdim)
  let E : Matrix K (Fin m) ℂ := Matrix.of fun i q ↦ (v q).val.ofLp i
  refine ⟨E, ?_, fun q ↦ (v q).property, ?_⟩
  · ext i j
    have hh : ⟪(v i).val, (v j).val⟫_ℂ = if i = j then 1 else 0 :=
      orthonormal_iff_ite.mp v.orthonormal i j
    simpa [E, mul_apply, conjTranspose_apply, one_apply, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm] using hh
  · intro x hx
    let z : S := ⟨x,hx⟩
    refine ⟨(v.repr z).ofLp, funext fun t ↦ ?_⟩
    have hc := congrArg (fun u : S ↦ u.val.ofLp t) (v.sum_repr z)
    simpa [E, z, mulVec, dotProduct, mul_comm] using hc

/-- A common collection of fiber subspaces of dimension m gives an amplified
unitary at that same multiplicity. -/
theorem descent_to_invariant_subspaces [Nonempty I] (m : ℕ) [NeZero m] (a b : I → ℂ)
    (W : unitaryGroup (I × K) ℂ) (S T : I → Submodule ℂ (EuclideanSpace ℂ K))
    (hS : ∀ i, Module.finrank ℂ (S i) = m) (hT : ∀ j, Module.finrank ℂ (T j) = m)
    (hWS : ∀ j i, ∀ x ∈ S i,
      toEuclideanLin (W.val.submatrix (Prod.mk j) (Prod.mk i)) x ∈ T j) :
    ∃ U : unitaryGroup (I × Fin m) ℂ, ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  choose E hE hES _ using fun i ↦ exists_subspace_frame (S i) m (hS i)
  choose F hF _ hFT using fun j ↦ exists_subspace_frame (T j) m (hT j)
  apply descent_to_balanced_fibers a b W E F hE hF
  intro j i
  apply Matrix.ext_col
  intro t
  let B := W.val.submatrix (Prod.mk j) (Prod.mk i)
  let x := toLp 2 ((E i).col t)
  obtain ⟨y, hy⟩ := hFT j (toEuclideanLin B x) (hWS j i x (hES i t))
  change (F j * (F j)ᴴ) *ᵥ (B *ᵥ (E i).col t) = B *ᵥ (E i).col t
  change F j *ᵥ y = B *ᵥ (E i).col t at hy
  rw [← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc, hF, Matrix.mul_one]

private abbrev transition (W : unitaryGroup (I × K) ℂ) (j i : I) : Mat K :=
  W.val.submatrix (Prod.mk j) (Prod.mk i)

private theorem row_orthogonal (W : unitaryGroup (I × K) ℂ) {j q : I} (h : j ≠ q) :
    ∑ i, transition W j i * (transition W q i)ᴴ = 0 := by
  ext l m
  have he := congrArg (fun M : Mat (I × K) ↦ M (j,l) (q,m)) W.property.2
  simpa [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, one_apply, h] using he

private theorem col_orthogonal (W : unitaryGroup (I × K) ℂ) {i p : I} (h : i ≠ p) :
    ∑ j, (transition W j i)ᴴ * transition W j p = 0 := by
  ext l m
  have he := congrArg (fun M : Mat (I × K) ↦ M (i,l) (p,m)) W.property.1
  simpa [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, one_apply, h] using he

private def gaugeBlock (W : unitaryGroup (I × K) ℂ) (L R : I → unitaryGroup K ℂ) (j i : I) :
    Mat K := (L j).valᴴ * transition W j i * (R i).val

private theorem gauge_row_orthogonal (W : unitaryGroup (I × K) ℂ)
    (L R : I → unitaryGroup K ℂ) {j q : I} (h : j ≠ q) :
    ∑ i, gaugeBlock W L R j i * (gaugeBlock W L R q i)ᴴ = 0 := by
  have he (i) : gaugeBlock W L R j i * (gaugeBlock W L R q i)ᴴ =
      (L j).valᴴ * (transition W j i * (transition W q i)ᴴ) * (L q).val := by
    simp only [gaugeBlock, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R i).val, show (R i).val*(R i).valᴴ = 1 from (R i).property.2,
      Matrix.one_mul]
  simp_rw [he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, row_orthogonal W h, Matrix.mul_zero, Matrix.zero_mul]

private theorem gauge_col_orthogonal (W : unitaryGroup (I × K) ℂ)
    (L R : I → unitaryGroup K ℂ) {i p : I} (h : i ≠ p) :
    ∑ j, (gaugeBlock W L R j i)ᴴ * gaugeBlock W L R j p = 0 := by
  have he (j) : (gaugeBlock W L R j i)ᴴ * gaugeBlock W L R j p =
      (R i).valᴴ * ((transition W j i)ᴴ * transition W j p) * (R p).val := by
    simp only [gaugeBlock, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L j).val, show (L j).val*(L j).valᴴ = 1 from (L j).property.2,
      Matrix.one_mul]
  simp_rw [he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, col_orthogonal W h, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq K] in
private theorem third_preserves_line (A B D : Mat K) (α β γ : ℂ) (hγ : γ ≠ 0)
    (h : α • A + β • B + γ • D = 0) (v : K → ℂ)
    (hA : ∃ c : ℂ, A *ᵥ v = c • v) (hB : ∃ c : ℂ, B *ᵥ v = c • v) :
    ∃ c : ℂ, D *ᵥ v = c • v := by
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  have H : γ • D = -(α • A + β • B) := eq_neg_of_add_eq_zero_right h
  have hh : D = γ⁻¹ • -(α • A + β • B) := by rw [← H, inv_smul_smul₀ hγ]
  exact ⟨γ⁻¹ * -(α*s + β*t), by rw [hh, smul_mulVec, neg_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, hs, ht, smul_smul, smul_smul, ← add_smul, ← neg_smul, smul_smul]⟩

omit [DecidableEq K] in
private theorem exists_unit_eigenvector [Nonempty K] (A : Mat K) :
    ∃ (v : EuclideanSpace ℂ K) (c : ℂ), ‖v‖ = 1 ∧ A *ᵥ v.ofLp = c • v.ofLp := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨x, he, hne⟩ := hc.exists_hasEigenvector
  let v := (toLp 2 x : EuclideanSpace ℂ K)
  have hn : v ≠ 0 := (WithLp.toLp_eq_zero 2).ne.mpr hne
  have hev : A *ᵥ x = c • x := Module.End.mem_eigenspace_iff.mp he
  refine ⟨(‖v‖⁻¹ : ℝ) • v, c, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · change A *ᵥ ((‖v‖⁻¹ : ℝ) • x) = c • ((‖v‖⁻¹ : ℝ) • x)
    rw [Matrix.mulVec_smul, hev, smul_comm]

private theorem unitary_image_norm [Nonempty K] (V : unitaryGroup K ℂ) (x : EuclideanSpace ℂ K) :
    ‖(toLp 2 (V.val *ᵥ x.ofLp) : EuclideanSpace ℂ K)‖ = ‖x‖ := by
  have ub (Q : unitaryGroup K ℂ) (y : EuclideanSpace ℂ K) :
      ‖(toLp 2 (Q.val *ᵥ y.ofLp) : EuclideanSpace ℂ K)‖ ≤ ‖y‖ := by
    have h := l2_opNorm_mulVec Q.val y
    change ‖(toLp 2 (Q.val *ᵥ y.ofLp) : EuclideanSpace ℂ K)‖ ≤ ‖Q.val‖ * ‖y‖ at h
    simpa only [CStarRing.norm_of_mem_unitary Q.property, one_mul] using h
  refine le_antisymm (ub V x) ?_
  have hh := ub (star V) (toLp 2 (V.val *ᵥ x.ofLp))
  simpa only [WithLp.ofLp_toLp, Unitary.coe_star, star_eq_conjTranspose, Matrix.mulVec_mulVec,
    show V.valᴴ*V.val = 1 from V.property.1, Matrix.one_mulVec, WithLp.toLp_ofLp] using hh

private theorem descent_of_scalar_cross (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) (L R : Fin 3 → unitaryGroup (Fin k) ℂ)
    (s t : Fin 3 → ℂ) (hs : ∀ i, gaugeBlock W L R 0 i = s i • 1)
    (ht : ∀ j, gaugeBlock W L R j 0 = t j • 1) (hs₂ : s 2 ≠ 0) (ht₂ : t 2 ≠ 0) :
    ∃ U : unitaryGroup (Fin 3) ℂ, ‖spectralResidual a b U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  let D := gaugeBlock W L R
  obtain ⟨v, mu, hv, he⟩ := exists_unit_eigenvector (D 1 1)
  let line (j i : Fin 3) := ∃ c : ℂ, D j i *ᵥ v.ofLp = c • v.ofLp
  have firstRow (i) : line 0 i := ⟨s i, by simp [D, hs, Matrix.smul_mulVec]⟩
  have firstCol (j) : line j 0 := ⟨t j, by simp [D, ht, Matrix.smul_mulVec]⟩
  have lastEntry (j : Fin 3) (hj : j ≠ 0) (h₁ : line j 1) : line j 2 := by
    have h := gauge_row_orthogonal W L R hj
    simp only [hs, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul,
      Matrix.mul_one, Fin.sum_univ_three] at h
    exact third_preserves_line _ _ _ _ _ _ (map_ne_zero (starRingEnd ℂ) |>.mpr hs₂) h
      v.ofLp (firstCol j) h₁
  have h₂₁ : line 2 1 := by
    have h := gauge_col_orthogonal W L R (show (0 : Fin 3) ≠ 1 by decide)
    simp only [ht, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul,
      Matrix.one_mul, Fin.sum_univ_three] at h
    exact third_preserves_line _ _ _ _ _ _ (map_ne_zero (starRingEnd ℂ) |>.mpr ht₂) h
      v.ofLp (firstRow 1) ⟨mu, he⟩
  have hall (j i) : line j i := by
    fin_cases j
    · exact firstRow i
    · fin_cases i
      · exact firstCol 1
      · exact ⟨mu, he⟩
      · exact lastEntry 1 (by decide) ⟨mu, he⟩
    · fin_cases i
      · exact firstCol 2
      · exact h₂₁
      · exact lastEntry 2 (by decide) h₂₁
  choose C hC using hall
  let input (i : Fin 3) : EuclideanSpace ℂ (Fin k) := toLp 2 ((R i).val *ᵥ v.ofLp)
  let output (j : Fin 3) : EuclideanSpace ℂ (Fin k) := toLp 2 ((L j).val *ᵥ v.ofLp)
  apply descent_of_fiber_lines a b W input output (fun i ↦ (unitary_image_norm (R i) v).trans hv)
    (fun j ↦ (unitary_image_norm (L j) v).trans hv) C
  intro j i
  have H := congrArg (fun w ↦ (L j).val *ᵥ w) (hC j i)
  change transition W j i *ᵥ ((R i).val *ᵥ v.ofLp) = C j i • ((L j).val *ᵥ v.ofLp)
  simp only [D, gaugeBlock, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    show (L j).val * (L j).valᴴ = 1 from (L j).property.2, Matrix.one_mul] at H
  simpa only [Matrix.mulVec_mulVec] using H

/-- A triple descends if every transition in one chosen row and column is a scalar
multiple of a unitary. The other four blocks can have arbitrary singular values. -/
theorem order_three_descent_of_unitary_cross (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ)
    (hrow : ∀ i, ∃ (s : ℂ) (P : unitaryGroup (Fin k) ℂ),
      W.val.submatrix (Prod.mk 0) (Prod.mk i) = s • P.val)
    (hcol : ∀ j, ∃ (t : ℂ) (Q : unitaryGroup (Fin k) ℂ),
      W.val.submatrix (Prod.mk j) (Prod.mk 0) = t • Q.val) :
    ∃ U : unitaryGroup (Fin 3) ℂ, ‖spectralResidual a b U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  classical
  by_cases hz : ∃ j i, transition W j i = 0
  · obtain ⟨j, i, h⟩ := hz
    exact order_three_descent_of_zero_block k a b W i j h
  choose s P hp using hrow
  choose t Q hq using hcol
  let R (i : Fin 3) := star (P i)
  let L (j : Fin 3) : unitaryGroup (Fin k) ℂ := if j = 0 then 1 else Q j * R 0
  have hs (i) : gaugeBlock W L R 0 i = s i • 1 := by
    change (L 0).valᴴ * W.val.submatrix (Prod.mk 0) (Prod.mk i) * (R i).val = _
    rw [hp]
    simp [L, R, show (P i).val * (P i).valᴴ = 1 from (P i).property.2,
      star_eq_conjTranspose]
  let t' (j : Fin 3) := if j = 0 then s 0 else t j
  have ht (j) : gaugeBlock W L R j 0 = t' j • 1 := by
    by_cases hj : j = 0
    · subst j
      simpa [t'] using hs 0
    change (L j).valᴴ * W.val.submatrix (Prod.mk j) (Prod.mk 0) * (R 0).val = _
    rw [hq]
    simp only [t', L, if_neg hj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    exact congrArg (t j • ·) (show (Q j * R 0).valᴴ * (Q j * R 0).val = 1 from (Q j * R 0).property.1)
  apply descent_of_scalar_cross k a b W L R s t' hs ht
  · intro h
    exact hz ⟨0,2, by simpa [h] using hp 2⟩
  · intro h
    have ht₂ : t 2 = 0 := by simpa [t'] using h
    exact hz ⟨2,0, by simpa [ht₂] using hq 2⟩

private def scaledUnitary (M : Mat K) : Prop := ∃ (s : ℝ) (V : unitaryGroup K ℂ), M = s • V.val

open scoped ComplexOrder in
private theorem scaledUnitary_of_scalar_gram [Nonempty K] (M : Mat K) (s : ℝ)
    (hm : M*Mᴴ = s • (1 : Mat K)) : scaledUnitary M := by
  have hs : 0 ≤ s := by
    let i := Classical.arbitrary K
    have he := (Matrix.posSemidef_self_mul_conjTranspose M).diag_nonneg (i := i)
    rw [hm, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one] at he
    exact_mod_cast he
  by_cases hz : s = 0
  · have hM : Mᴴ = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp
        (by simpa [hz] using (show M*Mᴴ = s • (1 : Mat K) from hm))
    have hM' : M = 0 := by simpa using congrArg conjTranspose hM
    exact ⟨0, 1, by simp [hM']⟩
  let c := Real.sqrt s
  have hpos : c ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hs (Ne.symm hz))).ne'
  have hsq : c*c = s := by simpa [c, pow_two] using Real.sq_sqrt hs
  let Q := c⁻¹ • M
  have hQ : Q*Qᴴ = 1 := by
    simp only [Q, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, hm,
      smul_smul, ← hsq]
    rw [show c⁻¹ * (c⁻¹ * (c*c)) = 1 by field_simp, one_smul]
  refine ⟨c, ⟨Q, Matrix.mem_unitaryGroup_iff.mpr hQ⟩, ?_⟩
  change M = c • c⁻¹ • M
  rw [smul_inv_smul₀ hpos]

private theorem scaledUnitary_adjoint (M : Mat K) (hm : scaledUnitary M) : scaledUnitary Mᴴ := by
  obtain ⟨s, V, hV⟩ := hm
  exact ⟨s, star V, by simp [hV, star_eq_conjTranspose]⟩

private theorem scaledUnitary_gram (M : Mat K) (hm : scaledUnitary M) :
    ∃ c : ℝ, M*Mᴴ = c • (1 : Mat K) := by
  obtain ⟨s, V, rfl⟩ := hm
  exact ⟨s*s, by simp only [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    show V.val*V.valᴴ = 1 from V.property.2, smul_smul]⟩

private theorem complete_scaled_row [Nonempty K] (M : Fin 3 → Mat K)
    (h : (∑ i, M i*(M i)ᴴ) = 1) (h₀ : scaledUnitary (M 0)) (h₁ : scaledUnitary (M 1)) :
    scaledUnitary (M 2) := by
  obtain ⟨s, hs⟩ := scaledUnitary_gram _ h₀
  obtain ⟨t, ht⟩ := scaledUnitary_gram _ h₁
  rw [Fin.sum_univ_three, hs, ht] at h
  apply scaledUnitary_of_scalar_gram (M 2) (1-s-t)
  rw [sub_smul, sub_smul, one_smul]
  calc
    _ = (s • 1 + t • 1 + M 2*(M 2)ᴴ) - s • 1 - t • 1 := by abel
    _ = _ := by rw [h]

private theorem row_gram (W : unitaryGroup (I × K) ℂ) (j : I) :
    ∑ i, transition W j i * (transition W j i)ᴴ = 1 := by
  ext l m
  have he := congrArg (fun M : Mat (I × K) ↦ M (j,l) (j,m)) W.property.2
  simpa [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, one_apply] using he

private theorem col_gram (W : unitaryGroup (I × K) ℂ) (i : I) :
    ∑ j, (transition W j i)ᴴ * transition W j i = 1 := by
  ext l m
  have he := congrArg (fun M : Mat (I × K) ↦ M (i,l) (i,m)) W.property.1
  simpa [Matrix.sum_apply, mul_apply, Fintype.sum_prod_type, conjTranspose_apply, one_apply] using he

/-- Three scalar block Grams at a corner and its two neighbors suffice for a
one-copy Gram witness. Unitarity forces scalar Grams on the rest of the cross. -/
theorem order_three_descent_of_three_scalar_grams (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ)
    (h : ∀ ji ∈ ({(0,0), (0,1), (1,0)} : Finset (Fin 3 × Fin 3)), ∃ s : ℝ,
      let B := W.val.submatrix (Prod.mk ji.1) (Prod.mk ji.2)
      B*Bᴴ = s • (1 : Mat (Fin k))) :
    ∃ U : unitaryGroup (Fin 3) ℂ, ‖spectralResidual a b U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  have H (ji) (hji : ji ∈ ({(0,0), (0,1), (1,0)} : Finset (Fin 3 × Fin 3))) :
      scaledUnitary (transition W ji.1 ji.2) := by
    obtain ⟨s, hs⟩ := h ji hji
    exact scaledUnitary_of_scalar_gram _ s hs
  have h₀₀ := H (0,0) (by decide)
  have h₀₁ := H (0,1) (by decide)
  have h₁₀ := H (1,0) (by decide)
  have h₀₂ := complete_scaled_row (fun i ↦ transition W 0 i) (row_gram W 0) h₀₀ h₀₁
  have h₂₀ := complete_scaled_row (fun j ↦ (transition W j 0)ᴴ)
    (by simpa only [conjTranspose_conjTranspose] using col_gram W 0)
    (scaledUnitary_adjoint _ h₀₀) (scaledUnitary_adjoint _ h₁₀)
  have castUnit (M : Mat (Fin k)) (hm : scaledUnitary M) :
      ∃ (c : ℂ) (V : unitaryGroup (Fin k) ℂ), M = c • V.val := by
    obtain ⟨s, V, hs⟩ := hm
    exact ⟨s, V, hs.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) s V.val)⟩
  apply order_three_descent_of_unitary_cross k a b W
  · intro i
    apply castUnit
    fin_cases i
    · exact h₀₀
    · exact h₀₁
    · exact h₀₂
  · intro j
    apply castUnit
    fin_cases j
    · exact h₀₀
    · exact h₁₀
    · simpa using scaledUnitary_adjoint _ h₂₀

/-- In a strict three-site improvement, all corresponding fiber intertwiners have
the same rank, including at the sole possibly singular transition. -/
theorem order_three_intertwiner_ranks (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) {r : ℝ}
    (hW : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b))
    (P Q : Fin 3 → Mat (Fin k))
    (hPQ : ∀ j i, W.val.submatrix (Prod.mk j) (Prod.mk i) * P i =
      Q j * W.val.submatrix (Prod.mk j) (Prod.mk i)) :
    ∀ i j, (P i).rank = (Q j).rank := by
  obtain ⟨i₀, j₀, _, hb⟩ := order_three_eight_invertible_blocks k a b W hW hunfit
  have eqrank (i j) (h : i ≠ i₀ ∨ j ≠ j₀) : (P i).rank = (Q j).rank := by
    have hB := Matrix.isUnit_iff_isUnit_det _ |>.mp (hb i j h)
    simpa only [rank_mul_eq_left_of_isUnit_det _ _ hB,
      rank_mul_eq_right_of_isUnit_det _ _ hB] using congrArg Matrix.rank (hPQ j i)
  obtain ⟨i', hi'⟩ := exists_ne i₀
  obtain ⟨j', hj'⟩ := exists_ne j₀
  intro i j
  exact (eqrank i j' (.inr hj')).trans ((eqrank i' j' (.inl hi')).symm.trans
    (eqrank i' j (.inl hi')))

private theorem image_finrank (A : Mat K) :
    Module.finrank ℂ (LinearMap.range (toEuclideanLin A)) = A.rank := by
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact (A.rank_eq_finrank_range_toLin _ _).symm

private theorem eq_zero_of_rank_eq_zero (A : Mat K) (h : A.rank = 0) : A = 0 := by
  have hr := Submodule.finrank_eq_zero.mp ((image_finrank A).trans h)
  have hf : toEuclideanLin A = 0 := LinearMap.range_eq_bot.mp hr
  exact toEuclideanLin.injective (by simpa using hf)

private theorem shifted_intertwiner (B P Q : Mat K) (c : ℂ) (h : B * P = Q * B) :
    B * (P - c • 1) = (Q - c • 1) * B := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, h]

/-- A nonscalar fiber endomorphism of a strict three-site witness gives a
strictly smaller positive copy number with no increase in its error. -/
theorem order_three_smaller_multiplicity_of_intertwiner (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) {r : ℝ}
    (hW : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b))
    (P Q : Fin 3 → Mat (Fin k))
    (hPQ : ∀ j i, W.val.submatrix (Prod.mk j) (Prod.mk i) * P i =
      Q j * W.val.submatrix (Prod.mk j) (Prod.mk i))
    (p : Fin 3) (hP : ∀ c : ℂ, P p ≠ c • 1) :
    ∃ m, 0 < m ∧ m < k ∧ ∃ U : unitaryGroup (Fin 3 × Fin m) ℂ,
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
        ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  obtain ⟨v, c, hv, he⟩ := exists_unit_eigenvector (P p)
  let A (i) := P i - c • 1
  let D (j) := Q j - c • 1
  have hAD (j i) : transition W j i * A i = D j * transition W j i :=
    shifted_intertwiner _ _ _ c (hPQ j i)
  have hRanks := order_three_intertwiner_ranks k a b W hW hunfit A D hAD
  let S (i) := LinearMap.range (toEuclideanLin (A i))
  let T (j) := LinearMap.range (toEuclideanLin (D j))
  let m := (A p).rank
  have hS (i) : Module.finrank ℂ (S i) = m :=
    (image_finrank (A i)).trans ((hRanks i 0).trans (hRanks p 0).symm)
  have hT (j) : Module.finrank ℂ (T j) = m := (image_finrank (D j)).trans (hRanks p j).symm
  have hm : m ≠ 0 := fun hz ↦ hP c (sub_eq_zero.mp (eq_zero_of_rank_eq_zero (A p) hz))
  have hv₀ : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  have hker : v ∈ (toEuclideanLin (A p)).ker := by
    change toLp 2 ((P p - c • 1) *ᵥ v.ofLp) = 0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]
    rfl
  have hkerpos : 0 < Module.finrank ℂ (toEuclideanLin (A p)).ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v,hker⟩, fun hz ↦ hv₀ (congrArg Subtype.val hz)⟩
  have hsum := (toEuclideanLin (A p)).finrank_range_add_finrank_ker
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) = k := by
    simp
  rw [hdim, image_finrank] at hsum
  have : NeZero m := ⟨hm⟩
  refine ⟨m, Nat.pos_of_ne_zero hm, by dsimp [m]; omega, ?_⟩
  apply descent_to_invariant_subspaces m a b W S T hS hT
  intro j i x hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨toEuclideanLin (transition W j i) y, ?_⟩
  change toLp 2 (D j *ᵥ (transition W j i *ᵥ y.ofLp)) =
    toLp 2 (transition W j i *ᵥ (A i *ᵥ y.ofLp))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAD]

private theorem minimal_copy_witness (k : ℕ) [NeZero k] (a b : I → ℂ)
    (W : unitaryGroup (I × Fin k) ℂ) :
    ∃ m, 0 < m ∧ m ≤ k ∧ ∃ U : unitaryGroup (I × Fin m) ℂ,
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
        ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ∧
      ∀ l, 0 < l → l < m → ∀ V : unitaryGroup (I × Fin l) ℂ,
        ¬‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) V.val‖ ≤
          ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ := by
  classical
  let fit (m : ℕ) := 0 < m ∧ ∃ U : unitaryGroup (I × Fin m) ℂ,
    ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖
  have hk : fit k := ⟨NeZero.pos k, W, le_rfl⟩
  have hex : ∃ m, fit m := ⟨k, hk⟩
  obtain ⟨hm, U, hU⟩ : fit (Nat.find hex) := Nat.find_spec hex
  exact ⟨Nat.find hex, hm, Nat.find_min' hex hk, U, hU, fun l hl₀ hl V hV ↦
    Nat.find_min hex hl (show fit l from ⟨hl₀, V, hV.trans hU⟩)⟩

private theorem one_lt_of_strict_improvement (m : ℕ) (hm : 0 < m) (a b : I → ℂ)
    (U : unitaryGroup (I × Fin m) ℂ) {r : ℝ}
    (hU : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) : 1 < m := by
  by_contra! hle
  have h₁ : m = 1 := by omega
  subst m
  have hh : orbitDist (diagonal a) (diagonal b) ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ := by
    rw [← diagonal_reindex (Equiv.prodUnique I (Fin 1)) a b, spectralResidual_eq,
      norm_intertwiner]
    apply orbitDist_le
  exact (not_lt_of_ge hh) (hU.trans hunfit)

private theorem scalar_intertwiners_of_minimum (m : ℕ) [NeZero m] (a b : Fin 3 → ℂ)
    (U : unitaryGroup (Fin 3 × Fin m) ℂ) {r : ℝ}
    (hU : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b))
    (hmin : ∀ l, 0 < l → l < m → ∀ V : unitaryGroup (Fin 3 × Fin l) ℂ,
      ¬‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) V.val‖ ≤
        ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖) :
    ∀ P Q : Fin 3 → Mat (Fin m), (∀ j i, U.val.submatrix (Prod.mk j) (Prod.mk i) * P i =
      Q j * U.val.submatrix (Prod.mk j) (Prod.mk i)) →
      ∃ c : ℂ, (∀ i, P i = c • 1) ∧ ∀ j, Q j = c • 1 := by
  intro P Q hPQ
  have hp : ∃ c : ℂ, P 0 = c • 1 := by
    by_contra! h
    obtain ⟨l, hl₀, hl, V, hV⟩ := order_three_smaller_multiplicity_of_intertwiner m
      a b U hU hunfit P Q hPQ 0 h
    exact hmin l hl₀ hl V hV
  obtain ⟨c, hc⟩ := hp
  have hh := order_three_intertwiner_ranks m a b U hU hunfit
    (fun i ↦ P i - c • 1) (fun j ↦ Q j - c • 1)
    (fun j i ↦ shifted_intertwiner _ _ _ c (hPQ j i))
  have hz (j) : (Q j - c • 1).rank = 0 := by simpa [hc] using (hh 0 j).symm
  exact ⟨c, fun i ↦ sub_eq_zero.mp (eq_zero_of_rank_eq_zero _ ((hh i 0).trans (hz 0))),
    fun j ↦ sub_eq_zero.mp (eq_zero_of_rank_eq_zero _ (hz j))⟩

/-- Every strict three-site improvement has a witness, of at most the original
multiplicity and error, whose only fiber endomorphisms are common scalars. -/
theorem order_three_irreducible_witness (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) {r : ℝ}
    (hW : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ m, 1 < m ∧ m ≤ k ∧ ∃ U : unitaryGroup (Fin 3 × Fin m) ℂ,
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
        ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ∧
      ∀ P Q : Fin 3 → Mat (Fin m), (∀ j i, U.val.submatrix (Prod.mk j) (Prod.mk i) * P i =
        Q j * U.val.submatrix (Prod.mk j) (Prod.mk i)) →
      ∃ c : ℂ, (∀ i, P i = c • 1) ∧ ∀ j, Q j = c • 1 := by
  obtain ⟨m,hm,hk,U,hU,hmin⟩ := minimal_copy_witness k a b W
  have : NeZero m := ⟨hm.ne'⟩
  exact ⟨m,one_lt_of_strict_improvement m hm a b U (hU.trans_lt hW) hunfit,hk,U,hU,
    scalar_intertwiners_of_minimum m a b U (hU.trans_lt hW) hunfit hmin⟩

/-- The return map along the rectangle through a chosen reference row and column. -/
noncomputable def fiberCycle (W : unitaryGroup (I × K) ℂ) (row col j i : I) : Mat K :=
  let B (j i) := W.val.submatrix (Prod.mk j) (Prod.mk i)
  (B j col)⁻¹ * B j i * ((B row i)⁻¹ * B row col)

private theorem fiberCycle_on_cross (W : unitaryGroup (I × K) ℂ) (row col j i : I)
    (hrow : ∀ i, IsUnit (W.val.submatrix (Prod.mk row) (Prod.mk i)))
    (hcol : ∀ j, IsUnit (W.val.submatrix (Prod.mk j) (Prod.mk col)))
    (h : j = row ∨ i = col) : fiberCycle W row col j i = 1 := by
  have hA (p) := (isUnit_iff_isUnit_det _).mp (hrow p)
  have hB (q) := (isUnit_iff_isUnit_det _).mp (hcol q)
  change (transition W j col)⁻¹ * transition W j i *
    ((transition W row i)⁻¹ * transition W row col) = 1
  rcases h with rfl | rfl
  · rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (hA i), nonsing_inv_mul _ (hA col)]
  · rw [nonsing_inv_mul _ (hA i), Matrix.mul_one, nonsing_inv_mul _ (hB j)]

/-- An operator commuting with the rectangular cycles extends to a compatible
family on all fibers. Only cycles off the reference row and column are needed. -/
theorem intertwiner_of_commuting_cycles (W : unitaryGroup (I × K) ℂ) (row col : I)
    (hrow : ∀ i, IsUnit (W.val.submatrix (Prod.mk row) (Prod.mk i)))
    (hcol : ∀ j, IsUnit (W.val.submatrix (Prod.mk j) (Prod.mk col))) (X : Mat K)
    (hX : ∀ j ≠ row, ∀ i ≠ col, Commute (fiberCycle W row col j i) X) :
    ∃ P Q : I → Mat K, P col = X ∧ ∀ j i, W.val.submatrix (Prod.mk j) (Prod.mk i) * P i =
      Q j * W.val.submatrix (Prod.mk j) (Prod.mk i) := by
  let L (j) := transition W j col
  let R (i) := (transition W row i)⁻¹ * transition W row col
  have hA (i) : IsUnit (transition W row i).det := (isUnit_iff_isUnit_det _).mp (hrow i)
  have hL (j) : IsUnit (L j).det := (isUnit_iff_isUnit_det _).mp (hcol j)
  have hR (i) : IsUnit (R i).det := by
    change IsUnit (((transition W row i)⁻¹ * transition W row col).det)
    rw [det_mul]
    exact ((transition W row i).isUnit_nonsing_inv_det (hA i)).mul (hA col)
  have rc : R col = 1 := nonsing_inv_mul _ (hA col)
  have comm (j i) : Commute ((L j)⁻¹ * transition W j i * R i) X := by
    change Commute (fiberCycle W row col j i) X
    by_cases h : j = row ∨ i = col
    · simp [fiberCycle_on_cross W row col j i hrow hcol h]
    · push Not at h
      exact hX j h.1 i h.2
  refine ⟨fun i ↦ R i * X * (R i)⁻¹, fun j ↦ L j * X * (L j)⁻¹, by simp [rc], ?_⟩
  intro j i
  let B := transition W j i
  change B * (R i * X * (R i)⁻¹) = L j * X * (L j)⁻¹ * B
  calc
    _ = L j * (((L j)⁻¹ * B * R i) * X) * (R i)⁻¹ := by
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left _ _ (hL j)]
    _ = L j * (X * ((L j)⁻¹ * B * R i)) * (R i)⁻¹ := by rw [(comm j i).eq]
    _ = _ := by simp only [Matrix.mul_assoc, mul_nonsing_inv _ (hR i), Matrix.mul_one]

private theorem euclideanLin_injective_of_isUnit (A : Mat K) (hA : IsUnit A) :
    Function.Injective (toEuclideanLin A) := by
  intro x y hxy
  exact congrArg (toLp 2) ((mulVec_injective_iff_isUnit.mpr hA)
    (congrArg (fun z : EuclideanSpace ℂ K ↦ z.ofLp) hxy))

/-- A common invariant subspace for the rectangular cycles yields a witness at
exactly its dimension, for arbitrary finite site and copy counts. -/
theorem descent_of_invariant_cycles [Nonempty I] (m : ℕ) [NeZero m] (a b : I → ℂ)
    (W : unitaryGroup (I × K) ℂ) (row col : I)
    (hrow : ∀ i, IsUnit (W.val.submatrix (Prod.mk row) (Prod.mk i)))
    (hcol : ∀ j, IsUnit (W.val.submatrix (Prod.mk j) (Prod.mk col)))
    (S : Submodule ℂ (EuclideanSpace ℂ K)) (hdim : Module.finrank ℂ S = m)
    (hs : ∀ j ≠ row, ∀ i ≠ col, ∀ x ∈ S, toEuclideanLin (fiberCycle W row col j i) x ∈ S) :
    ∃ U : unitaryGroup (I × Fin m) ℂ, ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  let L (j) := transition W j col
  let R (i) := (transition W row i)⁻¹ * transition W row col
  have hL (j) : IsUnit (L j) := hcol j
  have hR (i) : IsUnit (R i) := (isUnit_nonsing_inv_iff.mpr (hrow i)).mul (hrow col)
  have transB (j i) : transition W j i * R i = L j * fiberCycle W row col j i := by
    change _ = L j * ((L j)⁻¹ * transition W j i * R i)
    rw [Matrix.mul_assoc (L j)⁻¹, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp (hL j))]
  have dim (A : Mat K) (hA : IsUnit A) : Module.finrank ℂ (S.map (toEuclideanLin A)) = m :=
    (S.equivMapOfInjective _ (euclideanLin_injective_of_isUnit A hA)).finrank_eq.symm.trans hdim
  apply descent_to_invariant_subspaces m a b W (fun i ↦ S.map (toEuclideanLin (R i)))
    (fun j ↦ S.map (toEuclideanLin (L j))) (fun i ↦ dim _ (hR i)) (fun j ↦ dim _ (hL j))
  intro j i x hx
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨toEuclideanLin (fiberCycle W row col j i) y, ?_, ?_⟩
  · by_cases h : j = row ∨ i = col
    · rw [fiberCycle_on_cross W row col j i hrow hcol h]
      change toLp 2 ((1 : Mat K) *ᵥ y.ofLp) ∈ S
      simpa using hy
    · push Not at h
      exact hs j h.1 i h.2 y hy
  · change toLp 2 (L j *ᵥ (fiberCycle W row col j i *ᵥ y.ofLp)) =
      toLp 2 (transition W j i *ᵥ (R i *ᵥ y.ofLp))
    rw [mulVec_mulVec, mulVec_mulVec, transB]

/-- A strict improvement has a witness with an invertible reference row and
column whose four remaining rectangular cycles have no proper nonzero common
invariant subspace and only scalar common commutants. -/
theorem order_three_irreducible_cycles (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (W : unitaryGroup (Fin 3 × Fin k) ℂ) {r : ℝ}
    (hW : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hunfit : r < orbitDist (diagonal a) (diagonal b)) :
    ∃ m, 1 < m ∧ m ≤ k ∧ ∃ (U : unitaryGroup (Fin 3 × Fin m) ℂ) (row col : Fin 3),
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) U.val‖ ≤
        ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ∧
      (∀ i, IsUnit (U.val.submatrix (Prod.mk row) (Prod.mk i))) ∧
      (∀ j, IsUnit (U.val.submatrix (Prod.mk j) (Prod.mk col))) ∧
      (∀ X : Mat (Fin m), (∀ j ≠ row, ∀ i ≠ col, Commute (fiberCycle U row col j i) X) →
        ∃ c : ℂ, X = c • 1) ∧
      ∀ S : Submodule ℂ (EuclideanSpace ℂ (Fin m)),
        (∀ j ≠ row, ∀ i ≠ col, ∀ x ∈ S, toEuclideanLin (fiberCycle U row col j i) x ∈ S) →
          S = ⊥ ∨ S = ⊤ := by
  obtain ⟨m,hm,hk,U,hU,hmin⟩ := minimal_copy_witness k a b W
  have : NeZero m := ⟨hm.ne'⟩
  have hi := scalar_intertwiners_of_minimum m a b U (hU.trans_lt hW) hunfit hmin
  obtain ⟨i₀,j₀,_,hB⟩ := order_three_eight_invertible_blocks m a b U (hU.trans_lt hW) hunfit
  obtain ⟨row,hrow⟩ := exists_ne j₀
  obtain ⟨col,hcol⟩ := exists_ne i₀
  have hr (i) := hB i row (.inr hrow)
  have hc (j) := hB col j (.inl hcol)
  refine ⟨m,one_lt_of_strict_improvement m hm a b U (hU.trans_lt hW) hunfit,hk,U,row,col,
    hU,hr,hc,?_,?_⟩
  · intro X hX
    obtain ⟨P,Q,hp,hPQ⟩ := intertwiner_of_commuting_cycles U row col hr hc X hX
    obtain ⟨c,hPc,_⟩ := hi P Q hPQ
    exact ⟨c,hp.symm.trans (hPc col)⟩
  · intro S hs
    by_cases hz : S = ⊥
    · exact .inl hz
    right
    by_contra htop
    let s := Module.finrank ℂ S
    have hs₀ : s ≠ 0 := fun h ↦ hz (Submodule.finrank_eq_zero.mp h)
    have hslt : s < m := (Submodule.finrank_lt htop).trans_eq (by simp)
    have : NeZero s := ⟨hs₀⟩
    obtain ⟨V,hV⟩ := descent_of_invariant_cycles s a b U row col hr hc S rfl hs
    exact hmin s (Nat.pos_of_ne_zero hs₀) hslt V hV

end UnitaryOrbitAmplification
