/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Amplification.Orbit
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Matrix.Order

/-! # Compressing a unitary on a deficient Hall rectangle -/

@[expose] public section

namespace Matrix

open WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Embed each scalar coordinate along one vector in its own spectral fiber. -/
def siteEmbedding (v : ι → EuclideanSpace ℂ κ) : Matrix (ι × κ) ι ℂ :=
  Matrix.of fun p i ↦ if p.1 = i then v i p.2 else 0

omit [DecidableEq κ] in
/-- Unit fiber vectors give an isometry on the scalar coordinates. -/
theorem siteEmbedding_gram (v : ι → EuclideanSpace ℂ κ) (hv : ∀ i, ‖v i‖ = 1) :
    (siteEmbedding v)ᴴ * siteEmbedding v = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    have hn : ∑ l, star (v i l) * v i l = (1 : ℂ) := by
      calc
        _ = ⟪v i, v i⟫_ℂ := by simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]; rfl
        _ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    simpa [mul_apply, Fintype.sum_prod_type, siteEmbedding, conjTranspose_apply, apply_ite] using hn
  · simp [mul_apply, Fintype.sum_prod_type, siteEmbedding, conjTranspose_apply, apply_ite,
      h, Ne.symm h, ite_mul]

private theorem siteEmbedding_diagonal (v : ι → EuclideanSpace ℂ κ) (a : ι → ℂ) :
    (diagonal (a ∘ Prod.fst)) * siteEmbedding v = siteEmbedding v * diagonal a := by
  ext p i
  by_cases h : p.1 = i <;> simp [siteEmbedding, diagonal_mul, mul_diagonal, h, mul_comm]

private theorem siteEmbedding_diagonal_adjoint (v : ι → EuclideanSpace ℂ κ) (a : ι → ℂ) :
    diagonal a * (siteEmbedding v)ᴴ = (siteEmbedding v)ᴴ * diagonal (a ∘ Prod.fst) := by
  ext i p
  by_cases h : p.1 = i <;> simp [siteEmbedding, conjTranspose_apply, diagonal_mul, mul_diagonal, h, mul_comm]

omit [DecidableEq κ] in
/-- The embedding along unit vectors has operator norm one. -/
theorem siteEmbedding_norm [Nonempty ι] (v : ι → EuclideanSpace ℂ κ) (hv : ∀ i, ‖v i‖ = 1) :
    ‖siteEmbedding v‖ = 1 := by
  have hn := l2_opNorm_conjTranspose_mul_self (siteEmbedding v)
  rw [siteEmbedding_gram v hv, norm_one] at hn
  nlinarith [norm_nonneg (siteEmbedding v)]

/-- The length of the vector in each spectral fiber. -/
noncomputable def fiberLengths (x : ι × κ → ℂ) (i : ι) : ℂ :=
  (‖(toLp 2 (fun l ↦ x (i, l)) : EuclideanSpace ℂ κ)‖ : ℝ)

private theorem exists_siteEmbedding [Nonempty κ] (x : ι × κ → ℂ) :
    ∃ v : ι → EuclideanSpace ℂ κ, (∀ i, ‖v i‖ = 1) ∧ siteEmbedding v *ᵥ fiberLengths x = x := by
  classical
  let w (i : ι) : EuclideanSpace ℂ κ := toLp 2 fun l ↦ x (i, l)
  have direction (i : ι) : ∃ v : EuclideanSpace ℂ κ, ‖v‖ = 1 ∧ (‖w i‖ : ℂ) • v = w i := by
    by_cases h : w i = 0
    · exact ⟨EuclideanSpace.single (Classical.arbitrary κ) 1, by simp, by simp [h]⟩
    · refine ⟨(‖w i‖⁻¹ : ℂ) • w i, norm_smul_inv_norm h, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr h), one_smul]
  choose v hv hw using direction
  refine ⟨v, hv, ?_⟩
  funext ⟨i, l⟩
  have hc := congrArg (fun y : EuclideanSpace ℂ κ ↦ y l) (hw i)
  simpa [mulVec, dotProduct, siteEmbedding, fiberLengths, w, mul_comm, ite_mul] using hc

omit [DecidableEq κ] in
private theorem siteEmbedding_entry (u v : ι → EuclideanSpace ℂ κ)
    (M : Matrix (ι × κ) (ι × κ) ℂ) (i j : ι) :
    ((siteEmbedding v)ᴴ * M * siteEmbedding u) i j =
      ∑ h, star (v i h) * ((M.submatrix (Prod.mk i) (Prod.mk j)) *ᵥ (u j).ofLp) h := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, siteEmbedding,
    conjTranspose_apply, Matrix.submatrix_apply, apply_ite, ite_mul]

/-- Compressing one direction per spectral site gives a scalar contraction. It preserves
the lengths of the input and output fibers on the chosen vector in both directions,
and its Sylvester residual is bounded by the original amplified residual. -/
theorem exists_fiber_contraction [Nonempty ι] [Nonempty κ] (a b : ι → ℂ)
    (W : unitaryGroup (ι × κ) ℂ) (x : ι × κ → ℂ) :
    ∃ C : Matrix ι ι ℂ, ‖C‖ ≤ 1 ∧
      C *ᵥ fiberLengths x = fiberLengths ((W : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ x) ∧
      Cᴴ *ᵥ fiberLengths ((W : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ x) = fiberLengths x ∧
      (∀ i j, fiberLengths x j ≠ 0 → (W.val.submatrix (Prod.mk i) (Prod.mk j)) *ᵥ
        (fun l ↦ x (j, l)) = 0 → C i j = 0) ∧
      ‖diagonal b * C - C * diagonal a‖ ≤
        ‖diagonal (b ∘ Prod.fst) * (W : Matrix (ι × κ) (ι × κ) ℂ) - W.val * diagonal (a ∘ Prod.fst)‖ := by
  let y := (W : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ x
  obtain ⟨u, hu, hx⟩ := exists_siteEmbedding x
  obtain ⟨v, hv, hy⟩ := exists_siteEmbedding y
  let R := siteEmbedding u
  let L := siteEmbedding v
  let C := Lᴴ * (W : Matrix (ι × κ) (ι × κ) ℂ) * R
  have bound (M : Matrix (ι × κ) (ι × κ) ℂ) : ‖Lᴴ * M * R‖ ≤ ‖M‖ := calc
    _ ≤ ‖Lᴴ * M‖ * ‖R‖ := l2_opNorm_mul _ _
    _ = ‖Lᴴ * M‖ := by rw [siteEmbedding_norm u hu, mul_one]
    _ ≤ ‖Lᴴ‖ * ‖M‖ := l2_opNorm_mul _ _
    _ = _ := by rw [l2_opNorm_conjTranspose, siteEmbedding_norm v hv, one_mul]
  refine ⟨C, (bound _).trans_eq (CStarRing.norm_of_mem_unitary W.property), ?_, ?_, ?_, ?_⟩
  · change C *ᵥ fiberLengths x = fiberLengths y
    calc
      _ = Lᴴ *ᵥ y := by simp only [C, R, ← mulVec_mulVec, hx, y]
      _ = Lᴴ *ᵥ (L *ᵥ fiberLengths y) := congrArg (fun z ↦ Lᴴ *ᵥ z) hy.symm
      _ = _ := by rw [mulVec_mulVec, siteEmbedding_gram v hv, one_mulVec]
  · change Cᴴ *ᵥ fiberLengths y = fiberLengths x
    have hW : (W : Matrix (ι × κ) (ι × κ) ℂ)ᴴ *ᵥ y = x := by
      change _ *ᵥ ((W : Matrix (ι × κ) (ι × κ) ℂ) *ᵥ x) = _
      rw [mulVec_mulVec, show (W : Matrix (ι × κ) (ι × κ) ℂ)ᴴ * W = 1 from W.property.1, one_mulVec]
    calc
      _ = Rᴴ *ᵥ x := by
        simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec, L, hy, hW]
      _ = Rᴴ *ᵥ (R *ᵥ fiberLengths x) := congrArg (fun z ↦ Rᴴ *ᵥ z) hx.symm
      _ = _ := by rw [mulVec_mulVec, siteEmbedding_gram u hu, one_mulVec]
  · intro i j hj hz
    let M := W.val.submatrix (Prod.mk i) (Prod.mk j)
    have hcol : fiberLengths x j • (u j).ofLp = fun l ↦ x (j,l) := by
      funext l
      simpa [siteEmbedding, mulVec, dotProduct, ite_mul, mul_comm] using congrFun hx (j, l)
    have hm : M *ᵥ (u j).ofLp = 0 := by
      have hzero : fiberLengths x j • (M *ᵥ (u j).ofLp) = 0 := by
        rw [← Matrix.mulVec_smul, hcol]
        exact hz
      exact (smul_eq_zero.mp hzero).resolve_left hj
    change ((siteEmbedding v)ᴴ * W.val * siteEmbedding u) i j = 0
    rw [siteEmbedding_entry]
    change ∑ l, star (v i l) * (M *ᵥ (u j).ofLp) l = 0
    simp [hm]
  · let A := diagonal (a ∘ (Prod.fst : ι × κ → ι))
    let B := diagonal (b ∘ (Prod.fst : ι × κ → ι))
    have hb : diagonal b * C = Lᴴ * (B * W.val) * R := by
      rw [show Lᴴ * (B * W.val) = (Lᴴ * B) * W.val from (Matrix.mul_assoc ..).symm,
        ← siteEmbedding_diagonal_adjoint v b]
      simp only [C, L, Matrix.mul_assoc]
    have ha : C * diagonal a = Lᴴ * ((W : Matrix (ι × κ) (ι × κ) ℂ) * A) * R := by
      simp only [C, Matrix.mul_assoc]
      rw [siteEmbedding_diagonal u a]
    rw [hb, ha, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact bound _

private theorem exists_supported_vector (M : Matrix ι ι ℂ) (s t : Finset ι)
    (hsz : Fintype.card ι < s.card + t.card) :
    ∃ x : ι → ℂ, x ≠ 0 ∧ (∀ i ∉ s, x i = 0) ∧ (∀ j ∉ t, (M *ᵥ x) j = 0) := by
  classical
  let E := Function.ExtendByZero.linearMap ℂ ℂ (Subtype.val : s → ι)
  let F := (LinearMap.funLeft ℂ ℂ (Subtype.val : ↥tᶜ → ι)).comp (M.mulVecLin.comp E)
  have hk : ∃ v, F v = 0 ∧ v ≠ 0 := by
    by_contra! h
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hc := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hc
    have := t.card_add_card_compl
    omega
  obtain ⟨v, hv, hne⟩ := hk
  refine ⟨E v, ?_, ?_, fun j hj ↦ congrFun hv ⟨j, Finset.mem_compl.mpr hj⟩⟩
  · intro h
    apply hne
    funext i
    simpa only [E, Function.ExtendByZero.linearMap_apply, Subtype.val_injective.extend_apply, Pi.zero_apply]
      using congrFun h i.val
  · intro i hi
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hi j.property

private def siteMask (s : Finset ι) : Matrix ι ι ℂ :=
  diagonal (fun i ↦ if i ∈ s then 1 else 0)

private theorem siteMask_norm (s : Finset ι) : ‖siteMask s‖ ≤ 1 := by
  rw [siteMask, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split <;> simp

private theorem siteMask_fix (s : Finset ι) (x : ι → ℂ) (hx : ∀ i ∉ s, x i = 0) :
    siteMask s *ᵥ x = x := by
  funext i
  by_cases hi : i ∈ s <;> simp [siteMask, mulVec_diagonal, hi, hx]

omit [Fintype ι] in
private theorem siteMask_adjoint (s : Finset ι) : (siteMask s)ᴴ = siteMask s := by
  simp [siteMask, Matrix.diagonal_conjTranspose, apply_ite]

private theorem siteMask_comm (a : ι → ℂ) (s : Finset ι) :
    diagonal a * siteMask s = siteMask s * diagonal a := by
  simp [siteMask, diagonal_mul_diagonal, mul_comm]

private theorem norm_eq_one_of_recovery (C : Matrix ι ι ℂ) (hc : ‖C‖ ≤ 1)
    (x : ι → ℂ) (hx : x ≠ 0) (hrec : Cᴴ *ᵥ (C *ᵥ x) = x) : ‖C‖ = 1 := by
  let v : EuclideanSpace ℂ ι := toLp 2 x
  have hv : v ≠ 0 := by
    intro hv
    exact hx (congrArg (fun w : EuclideanSpace ℂ ι ↦ w.ofLp) hv)
  have hr := l2_opNorm_mulVec (Cᴴ * C) v
  change ‖(toLp 2 ((Cᴴ * C) *ᵥ x) : EuclideanSpace ℂ ι)‖ ≤ _ at hr
  rw [← mulVec_mulVec, hrec, l2_opNorm_conjTranspose_mul_self] at hr
  have h1 : 1 ≤ ‖C‖ * ‖C‖ := (le_of_mul_le_mul_right (a := ‖v‖) (by simpa [v] using hr)
    (norm_pos_iff.mpr hv))
  nlinarith [norm_nonneg C]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- A fiber has length zero exactly when all of its coordinates vanish. -/
theorem fiberLengths_eq_zero (x : ι × κ → ℂ) (i : ι) :
    fiberLengths x i = 0 ↔ ∀ l, x (i, l) = 0 := by
  rw [fiberLengths, Complex.ofReal_eq_zero, norm_eq_zero]
  exact ⟨fun h l ↦ congrArg (fun v : EuclideanSpace ℂ κ ↦ v l) h,
    fun h ↦ (WithLp.equiv 2 _).injective (funext h)⟩

/-- A chosen vector supported on the input sites, whose image lies on the output
sites, gives a norm-one compressed matrix. A block killing a nonzero input fiber
gives a zero entry in the compression. -/
theorem exists_supported_compression [Nonempty ι] [Nonempty κ] (a b : ι → ℂ)
    (W : unitaryGroup (ι × κ) ℂ) (s t : Finset ι) (x : ι × κ → ℂ) (hne : x ≠ 0)
    (hx : ∀ i ∉ s, ∀ l, x (i, l) = 0) (hy : ∀ i ∉ t, ∀ l, (W.val *ᵥ x) (i, l) = 0) :
    ∃ Z : Matrix ι ι ℂ, ‖Z‖ = 1 ∧ (∀ i j, i ∉ t ∨ j ∉ s → Z i j = 0) ∧
      (∀ i j, fiberLengths x j ≠ 0 → (W.val.submatrix (Prod.mk i) (Prod.mk j)) *ᵥ
        (fun l ↦ x (j, l)) = 0 → Z i j = 0) ∧
      ‖diagonal b * Z - Z * diagonal a‖ ≤
        ‖diagonal (b ∘ Prod.fst) * W.val - W.val * diagonal (a ∘ Prod.fst)‖ := by
  let y := W.val *ᵥ x
  obtain ⟨C, hc, hfor, hback, hzero, hres⟩ := exists_fiber_contraction a b W x
  change C *ᵥ fiberLengths x = fiberLengths y at hfor
  change Cᴴ *ᵥ fiberLengths y = fiberLengths x at hback
  have hxs : siteMask s *ᵥ fiberLengths x = fiberLengths x := siteMask_fix s _ fun i hi ↦
    (fiberLengths_eq_zero ..).mpr (hx i hi)
  have hyt : siteMask t *ᵥ fiberLengths y = fiberLengths y := siteMask_fix t _ fun i hi ↦
    (fiberLengths_eq_zero ..).mpr (hy i hi)
  have hu : fiberLengths x ≠ 0 := by
    intro h
    apply hne
    funext ⟨i,l⟩
    exact (fiberLengths_eq_zero x i).mp (congrFun h i) l
  let Z := siteMask t * C * siteMask s
  have bound (M : Matrix ι ι ℂ) : ‖siteMask t * M * siteMask s‖ ≤ ‖M‖ :=
    (l2_opNorm_mul ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (siteMask_norm s)).trans
      ((l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) (siteMask_norm t))))
  have hz : Z *ᵥ fiberLengths x = fiberLengths y := by
    simp only [Z, ← mulVec_mulVec, hxs, hfor, hyt]
  refine ⟨Z, norm_eq_one_of_recovery Z ((bound C).trans hc) _ hu ?_, ?_, ?_, ?_⟩
  · simp only [hz, Z, conjTranspose_mul, siteMask_adjoint, ← mulVec_mulVec, hyt, hback, hxs]
  · intro i j hij
    rcases hij with hi | hj <;> simp [Z, siteMask, Matrix.diagonal_mul, Matrix.mul_diagonal, *]
  · intro i j hj hz
    simp [Z, siteMask, Matrix.diagonal_mul, Matrix.mul_diagonal, hzero i j hj hz]
  · have hb : diagonal b * Z = siteMask t * (diagonal b * C) * siteMask s := by
      rw [show siteMask t * (diagonal b * C) = (siteMask t * diagonal b) * C from (Matrix.mul_assoc ..).symm,
        ← siteMask_comm b t]
      simp only [Z, Matrix.mul_assoc]
    have ha : Z * diagonal a = siteMask t * (C * diagonal a) * siteMask s := by
      simp only [Z, Matrix.mul_assoc]
      rw [siteMask_comm a s]
    rw [hb, ha, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact (bound _).trans hres

/-- A Hall rectangle supports a nonzero input whose image is supported on its output sites. -/
theorem exists_vector_on_fibers [Nonempty κ] (M : Matrix (ι × κ) (ι × κ) ℂ)
    (s t : Finset ι) (hsz : Fintype.card ι < s.card + t.card) :
    ∃ x : ι × κ → ℂ, x ≠ 0 ∧ (∀ i ∉ s, ∀ l, x (i,l) = 0) ∧
      (∀ j ∉ t, ∀ l, (M *ᵥ x) (j,l) = 0) := by
  classical
  let s' := s ×ˢ (Finset.univ : Finset κ)
  let t' := t ×ˢ (Finset.univ : Finset κ)
  have hdim : Fintype.card (ι × κ) < s'.card + t'.card := by
    simpa [s', t', Nat.add_mul] using Nat.mul_lt_mul_of_pos_right hsz (Fintype.card_pos (α := κ))
  obtain ⟨x, hne, hx, hy⟩ := exists_supported_vector M s' t' hdim
  exact ⟨x, hne, fun i hi l ↦ hx (i,l) (by simp [s', hi]),
    fun j hj l ↦ hy (j,l) (by simp [t', hj])⟩

/-- In any rectangle with more input and output sites together than the base dimension,
an amplified unitary yields a norm-one scalar matrix supported on that rectangle.
Its spectral residual is bounded by the full amplified residual. -/
theorem exists_rectangle_compression [Nonempty ι] [Nonempty κ] (a b : ι → ℂ)
    (W : unitaryGroup (ι × κ) ℂ) (s t : Finset ι) (hsz : Fintype.card ι < s.card + t.card) :
    ∃ Z : Matrix ι ι ℂ, ‖Z‖ = 1 ∧ (∀ i j, i ∉ t ∨ j ∉ s → Z i j = 0) ∧
      ‖diagonal b * Z - Z * diagonal a‖ ≤
        ‖diagonal (b ∘ Prod.fst) * W.val - W.val * diagonal (a ∘ Prod.fst)‖ := by
  obtain ⟨x, hne, hx, hy⟩ := exists_vector_on_fibers W.val s t hsz
  obtain ⟨Z, hn, hz, _, hres⟩ := exists_supported_compression a b W s t x hne hx hy
  exact ⟨Z, hn, hz, hres⟩

end Matrix

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] [Nonempty K]

omit [Nonempty I] in
private theorem schur_compression_entry {m : ℕ} (M : Mat I) (u v : I → EuclideanSpace ℂ (Fin m)) (i j : I) :
    ((siteEmbedding v)ᴴ * amplify m M * siteEmbedding u) i j =
      (∑ l, star (v i l) * u j l) * M i j := by
  change ((siteEmbedding v)ᴴ * blockDiagonal (fun _ : Fin m ↦ M) * siteEmbedding u) i j = _
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, siteEmbedding, conjTranspose_apply,
    blockDiagonal_apply, apply_ite, ite_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A unit-vector factorization of the inverse residual entries on a deficient
rectangle gives an amplification-independent lower bound. -/
theorem schur_rectangle_lower {m : ℕ} [NeZero m] (a b : I → ℂ)
    (W : unitaryGroup (I × K) ℂ) (S T : Finset I) (hs : Fintype.card I < S.card+T.card)
    (c : ℂ) (u v : I → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (h : ∀ i ∈ S, ∀ j ∈ T, (∑ l, star (v j l) * u i l) * (b j-a i) = c) :
    ‖c‖ ≤ ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  obtain ⟨Z,hZ,hzero,hres⟩ := Matrix.exists_rectangle_compression a b W S T hs
  let R := spectralResidual a b Z
  have he : c • Z = (siteEmbedding v)ᴴ * amplify m R * siteEmbedding u := by
    ext j i
    rw [schur_compression_entry]
    change c * Z j i = (∑ l, star (v j l) * u i l) * ((b j-a i) * Z j i)
    by_cases hst : i ∈ S ∧ j ∈ T
    · rw [← mul_assoc, h i hst.1 j hst.2]
    · rw [hzero j i (by tauto), mul_zero, mul_zero, mul_zero]
  rw [← spectralResidual_eq, ← spectralResidual_eq] at hres
  suffices hnorm : ‖c • Z‖ ≤ ‖R‖ by simpa only [norm_smul, hZ, mul_one] using hnorm.trans hres
  rw [he]
  calc
    _ ≤ ‖(siteEmbedding v)ᴴ * amplify m R‖ * ‖siteEmbedding u‖ := l2_opNorm_mul _ _
    _ = ‖(siteEmbedding v)ᴴ * amplify m R‖ := by rw [siteEmbedding_norm u hu, mul_one]
    _ ≤ ‖(siteEmbedding v)ᴴ‖ * ‖amplify m R‖ := l2_opNorm_mul _ _
    _ = ‖R‖ := by rw [l2_opNorm_conjTranspose, siteEmbedding_norm v hv, one_mul, norm_amplify]

end UnitaryOrbitAmplification
