/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit
public import AmplificationProof.SpectralCompression
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Amplification and spectral matching on concentric circles -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp InnerProductGeometry
open scoped Matrix.Norms.L2Operator InnerProductSpace Real

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

noncomputable local instance (J : Type*) [Fintype J] : InnerProductSpace ℝ (EuclideanSpace ℂ J) :=
  InnerProductSpace.rclikeToReal ℂ _

/-- A strict amplified fit gives each input site a strict neighbor. -/
private theorem exists_near_of_amplified_fit {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (k : ℕ) [NeZero k]
    (a b : ι → ℂ) {r : ℝ} (hfit : orbitDist (amplify k (diagonal a))
      (amplify k (diagonal b)) < r) (i : ι) : ∃ j, ‖a i - b j‖ < r := by
  by_contra! h
  have hc := diagonal_disk_count k a b {i} ∅ (a i) (R := 0) (by simp)
    (by intro j hj; simp [Finset.mem_singleton.mp hj])
    (fun j _ ↦ by simpa [norm_sub_rev (b j) (a i)] using h j) hfit
  simp at hc

private theorem radial_diagonal_norm (a : I → ℂ) (x : EuclideanSpace ℂ I) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ i, x i ≠ 0 → ‖a i‖ = R) :
    ‖toEuclideanCLM (𝕜 := ℂ) (diagonal a) x‖ = R*‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, mulVec_diagonal, norm_mul,
    mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h]
  · rw [ha i h]

private theorem diagonal_real_inner (a : I → ℂ) (x : EuclideanSpace ℂ I) :
    ⟪x, toEuclideanCLM (𝕜 := ℂ) (diagonal a) x⟫_ℝ = ∑ i, (a i).re*‖x i‖^2 := by
  rw [real_inner_eq_re_inner ℂ, PiLp.inner_apply]
  change (∑ i, ⟪x i, (diagonal a *ᵥ x.ofLp) i⟫_ℂ).re = _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulVec_diagonal, RCLike.inner_apply]
  have he : (a i*x i)*star (x i) = a i*((‖x i‖^2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [Complex.star_def] at he
  simp only [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem cosine_angle_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u v : E) {X Y α θ : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hnx : ‖x‖ = 1) (hnu : ‖u‖ = X) (hnv : ‖v‖ = Y)
    (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hπ : α+θ ≤ π)
    (ha : X*Real.cos α ≤ ⟪x,u⟫_ℝ) (hb : ⟪x,v⟫_ℝ ≤ Y*Real.cos (α+θ)) :
    X^2+Y^2-2*(X*Y)*Real.cos θ ≤ ‖v-u‖^2 := by
  have hxu := cos_angle_mul_norm_mul_norm x u
  have hxv := cos_angle_mul_norm_mul_norm x v
  rw [hnx, hnu, one_mul] at hxu
  rw [hnx, hnv, one_mul] at hxv
  have h₁ : angle x u ≤ α := by
    apply (Real.strictAntiOn_cos.le_iff_ge ⟨hα, by linarith⟩ ⟨angle_nonneg x u, angle_le_pi x u⟩).mp
    apply (mul_le_mul_iff_left₀ hX).mp
    linarith
  have h₂ : α+θ ≤ angle x v := by
    apply (Real.strictAntiOn_cos.le_iff_ge ⟨angle_nonneg x v, angle_le_pi x v⟩ ⟨by linarith, hπ⟩).mp
    apply (mul_le_mul_iff_left₀ hY).mp
    linarith
  have huv : θ ≤ angle v u := by
    have := angle_le_angle_add_angle x u v
    rw [angle_comm u v] at this
    linarith
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hθ (angle_le_pi v u) huv
  have hn := cos_angle_mul_norm_mul_norm v u
  rw [norm_sub_sq_real, hnv, hnu, ← hn, hnv, hnu]
  nlinarith only [mul_le_mul_of_nonneg_right hcos (mul_nonneg hX.le hY.le)]

/-- A nonzero vector supported on opposite circular caps gives a residual lower
bound. Spectral values outside the two supports are unrestricted. -/
theorem concentric_cap_of_support (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (s t : Finset I) (w : I × K → ℂ) (hw : w ≠ 0)
    (hin : ∀ p : I × K, p.1 ∉ s → w p = 0)
    (hout : ∀ p : I × K, p.1 ∉ t → (W.val *ᵥ w) p = 0)
    (X Y α θ : ℝ) (hX : 0 < X) (hY : 0 < Y) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hπ : α+θ ≤ π)
    (ha : ∀ i ∈ s, ‖a i‖ = X) (hb : ∀ i ∈ t, ‖b i‖ = Y)
    (hs : ∀ i ∈ s, X*Real.cos α ≤ (a i).re)
    (ht : ∀ i ∈ t, (b i).re ≤ Y*Real.cos (α+θ)) :
    X^2+Y^2-2*(X*Y)*Real.cos θ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖^2 := by
  let op := toEuclideanCLM (n := I × K) (𝕜 := ℂ)
  let z : EuclideanSpace ℂ (I × K) := toLp 2 w
  have hz : z ≠ 0 := fun h ↦ hw (congrArg ofLp h)
  let x := (‖z‖⁻¹ : ℂ) • z
  let y := op W.val x
  have hx : ‖x‖ = 1 := norm_smul_inv_norm hz
  have hu := Unitary.map_mem op W.property
  have hy : ‖y‖ = 1 := (ContinuousLinearMap.norm_map_of_mem_unitary hu _).trans hx
  let A := diagonal (a ∘ (Prod.fst : I × K → I))
  let B := diagonal (b ∘ (Prod.fst : I × K → I))
  have hix (p : I × K) (hp : p.1 ∉ s) : x p = 0 := by simp [x, z, hin p hp]
  have hiy (p : I × K) (hp : p.1 ∉ t) : y p = 0 := by
    change (W.val *ᵥ ((‖z‖⁻¹ : ℂ) • w)) p = 0
    rw [mulVec_smul]
    simp [hout p hp]
  have hAx : ‖op W.val (op A x)‖ = X := by
    rw [ContinuousLinearMap.norm_map_of_mem_unitary hu]
    simpa only [op, A, hx, mul_one] using radial_diagonal_norm (a ∘ Prod.fst) x X hX.le
      (fun p hp ↦ ha p.1 (by by_contra hn; exact hp (hix p hn)))
  have hBy : ‖op B y‖ = Y := by
    simpa only [op, B, hy, mul_one] using radial_diagonal_norm (b ∘ Prod.fst) y Y hY.le
      (fun p hp ↦ hb p.1 (by by_contra hn; exact hp (hiy p hn)))
  have sum_norm (q : EuclideanSpace ℂ (I × K)) (hq : ‖q‖ = 1) : (∑ p, ‖q p‖^2) = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hq]; norm_num
  have hleft : X*Real.cos α ≤ ⟪y, op W.val (op A x)⟫_ℝ := by
    rw [real_inner_eq_re_inner ℂ y _, show y = op W.val x from rfl, (op W.val).inner_map_map_of_mem_unitary hu,
      ← real_inner_eq_re_inner ℂ x _, show op A = toEuclideanCLM (𝕜 := ℂ) (diagonal (a ∘ Prod.fst)) from rfl,
      diagonal_real_inner]
    calc
      _ = ∑ p, (X*Real.cos α)*‖x p‖^2 := by rw [← Finset.mul_sum, sum_norm x hx, mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        by_cases h : p.1 ∈ s
        · exact mul_le_mul_of_nonneg_right (hs p.1 h) (sq_nonneg _)
        · simp [hix p h]
  have hright : ⟪y, op B y⟫_ℝ ≤ Y*Real.cos (α+θ) := by
    rw [show op B = toEuclideanCLM (𝕜 := ℂ) (diagonal (b ∘ Prod.fst)) from rfl, diagonal_real_inner]
    calc
      _ ≤ ∑ p, (Y*Real.cos (α+θ))*‖y p‖^2 := by
        apply Finset.sum_le_sum
        intro p _
        by_cases h : p.1 ∈ t
        · exact mul_le_mul_of_nonneg_right (ht p.1 h) (sq_nonneg _)
        · simp [hiy p h]
      _ = _ := by rw [← Finset.mul_sum, sum_norm y hy, mul_one]
  apply (cosine_angle_bound y _ _ hX hY hy hAx hBy hα hθ hπ hleft hright).trans
  let D := spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val
  have he : op B y - op W.val (op A x) = op D x := by
    simp only [D, spectralResidual_eq, map_sub, map_mul, _root_.sub_apply,
      mul_apply_eq_comp, y, A, B]
  rw [he]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  calc
    ‖op D x‖ ≤ ‖op D‖ * ‖x‖ := (op D).le_opNorm x
    _ = ‖D‖ := by rw [hx, mul_one]; exact (Matrix.cstar_norm_def D).symm

/-- A deficient pair of opposite circular caps obstructs every amplified fit. -/
theorem concentric_cap_rectangle [Nonempty K] (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (s t : Finset I) (hsz : Fintype.card I < s.card+t.card)
    (X Y α θ : ℝ) (hX : 0 < X) (hY : 0 < Y) (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hπ : α+θ ≤ π)
    (ha : ∀ i, ‖a i‖ = X) (hb : ∀ i, ‖b i‖ = Y)
    (hs : ∀ i ∈ s, X*Real.cos α ≤ (a i).re)
    (ht : ∀ i ∈ t, (b i).re ≤ Y*Real.cos (α+θ)) :
    X^2+Y^2-2*(X*Y)*Real.cos θ ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖^2 := by
  obtain ⟨w, hw, hin, hout⟩ := exists_vector_on_fibers W.val s t hsz
  exact concentric_cap_of_support a b W s t w hw
    (fun p hp ↦ hin p.1 hp p.2) (fun p hp ↦ hout p.1 hp p.2)
    X Y α θ hX hY hα hθ hπ (fun i _ ↦ ha i) (fun j _ ↦ hb j) hs ht

/-- A deficient finite family of equal-radius intervals contains a deficient
subfamily whose whole span is covered after enlargement by that radius. -/
private theorem interval_rectangle (a b : I → ℝ) (θ : ℝ) (hθ : 0 < θ) (S : Finset I)
    (hS : (S.biUnion fun i ↦ Finset.univ.filter fun j ↦ |a i-b j| < θ).card < S.card) :
    ∃ s t : Finset I, ∃ i ∈ s, ∃ k ∈ s, s ⊆ S ∧ Fintype.card I < s.card+t.card ∧
      (∀ q ∈ s, a i ≤ a q ∧ a q ≤ a k) ∧
      (∀ j ∈ t, b j ≤ a i-θ ∨ a k+θ ≤ b j) := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ |a i-b j| < θ
  let D := S.powerset.filter fun s ↦ (s.biUnion N).card < s.card
  have hD : S ∈ D := by simp [D, N, hS]
  obtain ⟨s, hsD, hmin⟩ := Finset.exists_min_image D Finset.card ⟨S, hD⟩
  have hs := (Finset.mem_filter.mp hsD).2
  have hsS := Finset.mem_powerset.mp (Finset.mem_filter.mp hsD).1
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hL⟩ := Finset.exists_min_image s a hne
  obtain ⟨k, hk, hU⟩ := Finset.exists_max_image s a hne
  let t := (s.biUnion N)ᶜ
  have hsz := (s.biUnion N).card_add_card_compl
  refine ⟨s,t,i,hi,k,hk,hsS,by dsimp [t]; omega,fun q hq ↦ ⟨hL _ hq,hU _ hq⟩, ?_⟩
  have prop (u : Finset I) (hsub : u ⊆ s) (hproper : u.card < s.card) : u.card ≤ (u.biUnion N).card := by
    by_contra! hf
    have hu : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hsS), hf⟩
    exact hproper.not_ge (hmin u hu)
  intro j hj
  have hfar q (hq : q ∈ s) : θ ≤ |a q-b j| := by
    by_contra! hf
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩)
  by_contra! hmid
  let l := s.filter fun q ↦ a q < b j
  let u := s.filter fun q ↦ ¬ a q < b j
  have hsides q (hq : q ∈ s) : a q ≤ b j-θ ∨ b j+θ ≤ a q := by
    have hf := hfar q hq
    rw [le_abs] at hf
    rcases hf with h | h <;> [right; left] <;> linarith
  have hil : i ∈ l := Finset.mem_filter.mpr ⟨hi, by rcases hsides i hi with h|h <;> linarith [hmid.1]⟩
  have hku : k ∈ u := Finset.mem_filter.mpr ⟨hk, by rcases hsides k hk with h|h <;> linarith [hmid.2]⟩
  have hdis : Disjoint (l.biUnion N) (u.biUnion N) := by
    apply Finset.disjoint_left.mpr
    intro q hq hqu
    obtain ⟨x, hxl, hx⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨y, hyu, hy⟩ := Finset.mem_biUnion.mp hqu
    obtain ⟨hxs, hxj⟩ := Finset.mem_filter.mp hxl
    obtain ⟨hys, hyj⟩ := Finset.mem_filter.mp hyu
    have hx' := abs_lt.mp (Finset.mem_filter.mp hx).2
    have hy' := abs_lt.mp (Finset.mem_filter.mp hy).2
    rcases hsides x hxs with h | h <;> rcases hsides y hys with g | g <;> linarith
  have hjoin : l ∪ u = s := Finset.filter_union_filter_not_eq ..
  have hcard : l.card+u.card = s.card := Finset.card_filter_add_card_filter_not ..
  have hposl := Finset.card_pos.mpr ⟨i, hil⟩
  have hposu := Finset.card_pos.mpr ⟨k, hku⟩
  have H₁ := prop l (Finset.filter_subset ..) (by omega)
  have H₂ := prop u (Finset.filter_subset ..) (by omega)
  have HH : (s.biUnion N).card = (l.biUnion N).card+(u.biUnion N).card := by
    rw [← hjoin, Finset.union_biUnion, Finset.card_union_of_disjoint hdis]
  omega

private theorem re_polar (z : ℂ) (hz : z ≠ 0) : z.re = ‖z‖ * Real.cos z.arg := by
  rw [Complex.cos_arg hz]
  field_simp

private theorem im_polar (z : ℂ) (hz : z ≠ 0) : z.im = ‖z‖ * Real.sin z.arg := by
  rw [Complex.sin_arg]
  field_simp

private theorem chord_sq (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z-w‖^2 = ‖z‖^2+‖w‖^2 - 2*(‖z‖*‖w‖)*Real.cos (z.arg-w.arg) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Real.cos_sub, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    re_polar z hz, im_polar z hz, re_polar w hw, im_polar w hw]
  ring

private noncomputable def turn (μ : ℝ) : ℂ := ⟨Real.cos μ, -Real.sin μ⟩

private theorem norm_turn (μ : ℝ) : ‖turn μ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, turn, neg_mul_neg, one_pow]
  nlinarith only [Real.sin_sq_add_cos_sq μ]

private theorem re_turn (μ : ℝ) (z : ℂ) (hz : z ≠ 0) :
    (turn μ*z).re = ‖z‖*Real.cos (z.arg-μ) := by
  rw [Complex.mul_re, re_polar z hz, im_polar z hz, Real.cos_sub]
  dsimp [turn]
  ring

private theorem cos_outside {u w : ℝ} (hw : 0 ≤ w) (h₁ : w ≤ |u|) (h₂ : |u| ≤ 2*π-w) :
    Real.cos u ≤ Real.cos w := by
  rw [← Real.cos_abs u]
  by_cases h : |u| ≤ π
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hw h h₁
  · rw [← Real.cos_two_pi_sub |u|]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hw (by linarith) (by linarith)

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
/-- A common translation and rotation act on the residual by the rotation alone. -/
theorem spectralResidual_affine (a b : I → ℂ) (V : Matrix (I × K) (I × K) ℂ) (c u : ℂ) :
    spectralResidual ((fun i ↦ u*(a i-c)) ∘ Prod.fst) ((fun j ↦ u*(b j-c)) ∘ Prod.fst) V =
      u • spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) V := by
  ext i j
  simp only [spectralResidual, Matrix.of_apply, Matrix.smul_apply, Function.comp_apply, smul_eq_mul]
  ring

private theorem strict_chord_angle {X Y r : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hl : |X-Y| < r) (hu : r < X+Y) :
    ∃ θ : ℝ, 0 < θ ∧ θ < π ∧ r^2 = X^2+Y^2-2*(X*Y)*Real.cos θ := by
  let c := (X^2+Y^2-r^2)/(2*(X*Y))
  have hr := (abs_nonneg (X-Y)).trans_lt hl
  have h₁ : -1 < c := by
    apply (lt_div_iff₀ (by positivity : 0 < 2*(X*Y))).mpr
    nlinarith only [sq_lt_sq₀ hr.le (by positivity) |>.mpr hu]
  have h₂ : c < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*(X*Y))).mpr
    have H := (sq_lt_sq₀ (abs_nonneg _) hr.le).mpr hl
    rw [sq_abs] at H
    linarith only [H]
  refine ⟨Real.arccos c, Real.arccos_pos.mpr h₂, Real.arccos_lt_pi.mpr h₁, ?_⟩
  rw [Real.cos_arccos h₁.le h₂.le]
  dsimp only [c]
  field_simp
  ring

private theorem angular_cap_witness (a b : I → ℂ)
    (S T : Finset I) (hsz : Fintype.card I < S.card+T.card)
    (X Y θ r : ℝ) (hX : 0 < X) (hY : 0 < Y) (hθ : 0 < θ) (hπ : θ < π) (hr : 0 < r)
    (hchord : r^2 = X^2+Y^2-2*(X*Y)*Real.cos θ)
    (ha : ∀ i, ‖a i‖ = X) (hb : ∀ j, ‖b j‖ = Y)
    (hfar : ∀ i ∈ S, ∀ j ∈ T, r ≤ ‖a i-b j‖) (j₀ : I) (hj₀ : j₀ ∈ T) (hcut : b j₀ = -(Y : ℂ)) :
    ∃ (s t : Finset I) (u : ℂ) (α : ℝ), Fintype.card I < s.card + t.card ∧
      ‖u‖ = 1 ∧ 0 ≤ α ∧ α + θ ≤ π ∧
      (∀ i ∈ s, X * Real.cos α ≤ (u * a i).re) ∧
      (∀ j ∈ t, (u * b j).re ≤ Y * Real.cos (α + θ)) := by
  classical
  let x i := (a i).arg
  let y j := (b j).arg
  have hna (i) : a i ≠ 0 := norm_pos_iff.mp ((ha i).symm ▸ hX)
  have hnb (j) : b j ≠ 0 := norm_pos_iff.mp ((hb j).symm ▸ hY)
  have hsq i j : ‖a i-b j‖^2 = X^2+Y^2-2*(X*Y)*Real.cos (x i-y j) := by
    simpa only [ha, hb, x, y] using chord_sq (a i) (b j) (hna i) (hnb j)
  have hc i (hi : i ∈ S) j (hj : j ∈ T) : Real.cos (x i-y j) ≤ Real.cos θ := by
    have H := (sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hfar i hi j hj)
    rw [hsq, hchord] at H
    apply (mul_le_mul_iff_right₀ (show 0 < 2*(X*Y) by positivity)).mp
    linarith
  have hjarg : y j₀ = π := by
    change (b j₀).arg = π
    rw [hcut, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (by linarith)]
  have hcutbound i (hi : i ∈ S) : |x i| ≤ π-θ := by
    have H := hc i hi j₀ hj₀
    rw [hjarg, Real.cos_sub_pi] at H
    apply (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩
      ⟨abs_nonneg (x i), Complex.abs_arg_le_pi _⟩).mp
    rw [Real.cos_abs, Real.cos_pi_sub]
    linarith
  let N (i : I) := Finset.univ.filter fun j ↦ |x i-y j| < θ
  have hN : S.biUnion N ⊆ Tᶜ := by
    intro j hj
    obtain ⟨i, hi, hh⟩ := Finset.mem_biUnion.mp hj
    apply Finset.mem_compl.mpr
    intro hjT
    have hlt := (Finset.mem_filter.mp hh).2
    have H := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg _, hlt.le.trans hπ.le⟩)
      (Set.mem_Icc.mpr ⟨hθ.le,hπ.le⟩) hlt
    rw [Real.cos_abs] at H
    exact H.not_ge (hc i hi j hjT)
  have hcN := Finset.card_le_card hN
  have hcT := T.card_add_card_compl
  obtain ⟨s,t,i,hi,k,hk,hsub,hszt,hspan,hout⟩ := interval_rectangle x y θ hθ S
    (show (S.biUnion N).card < S.card by omega)
  let μ := (x i+x k)/2
  let α := (x k-x i)/2
  have hik := (hspan i hi).2
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hL := (abs_le.mp (hcutbound i (hsub hi))).1
  have hR := (abs_le.mp (hcutbound k (hsub hk))).2
  have hαπ : α+θ ≤ π := by dsimp [α]; linarith
  let u := turn μ
  have hin (q) (hq : q ∈ s) : X*Real.cos α ≤ (u*a q).re := by
    rw [show u = turn μ from rfl, re_turn _ _ (hna q), ha, ← Real.cos_abs (x q-μ)]
    apply mul_le_mul_of_nonneg_left _ hX.le
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    apply abs_le.mpr
    have H := hspan q hq
    dsimp [μ, α]
    constructor <;> linarith
  have hex (j) (hj : j ∈ t) : (u*b j).re ≤ Y*Real.cos (α+θ) := by
    rw [show u = turn μ from rfl, re_turn _ _ (hnb j), hb]
    apply mul_le_mul_of_nonneg_left _ hY.le
    apply cos_outside (add_nonneg hα hθ.le)
    · apply le_abs.mpr
      rcases hout j hj with h | h
      · right; change α+θ ≤ -(y j-μ); dsimp [α, μ]; linarith
      · left; change α+θ ≤ y j - μ; dsimp [α, μ]; linarith
    · apply abs_le.mpr
      have h₁ : -π < y j := Complex.neg_pi_lt_arg _
      have h₂ : y j ≤ π := Complex.arg_le_pi _
      change -(2*π-(α+θ)) ≤ y j-μ ∧ y j-μ ≤ 2*π-(α+θ)
      dsimp [μ,α]
      constructor <;> linarith
  exact ⟨s, t, u, α, hszt, norm_turn μ, hα, hαπ, hin, hex⟩

/-- A deficient far rectangle on concentric circles yields another deficient
rectangle separated by circular caps at the prescribed chord length. -/
theorem exists_concentric_hall_caps (a b : I → ℂ) (S T : Finset I)
    (hsz : Fintype.card I < S.card + T.card) (c : ℂ) (X Y r : ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hlow : |X-Y| < r) (hhigh : r < X+Y)
    (ha : ∀ i, ‖a i-c‖ = X) (hb : ∀ j, ‖b j-c‖ = Y)
    (hfar : ∀ i ∈ S, ∀ j ∈ T, r ≤ ‖a i-b j‖) :
    ∃ (s t : Finset I) (u : ℂ) (α θ : ℝ), Fintype.card I < s.card + t.card ∧
      ‖u‖ = 1 ∧ 0 ≤ α ∧ 0 < θ ∧ α + θ ≤ π ∧
      r^2 = X^2+Y^2-2*(X*Y)*Real.cos θ ∧
      (∀ i ∈ s, X * Real.cos α ≤ (u * (a i-c)).re) ∧
      (∀ j ∈ t, (u * (b j-c)).re ≤ Y * Real.cos (α + θ)) := by
  obtain ⟨θ, hθ, hπ, hchord⟩ := strict_chord_angle hX hY hlow hhigh
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (show 0 < T.card by have := Finset.card_le_univ S; omega)
  let u := -(Y : ℂ)/(b j₀-c)
  have hden : b j₀-c ≠ 0 := norm_pos_iff.mp ((hb j₀).symm ▸ hY)
  have hu : ‖u‖ = 1 := by simp [u, hb, abs_of_pos hY, hY.ne']
  let A i := u*(a i-c)
  let B j := u*(b j-c)
  have hdiff (i j) : ‖A i-B j‖ = ‖a i-b j‖ := by
    rw [show A i-B j = u*(a i-b j) by dsimp [A, B]; ring, norm_mul, hu, one_mul]
  obtain ⟨s,t,v,α,hst,hv,hα,hαπ,hin,hout⟩ := angular_cap_witness A B S T hsz X Y θ r hX hY hθ hπ
    ((abs_nonneg _).trans_lt hlow) hchord
    (by intro i; change ‖u*(a i-c)‖ = X; rw [norm_mul, hu, one_mul, ha])
    (by intro j; change ‖u*(b j-c)‖ = Y; rw [norm_mul, hu, one_mul, hb])
    (fun i hi j hj ↦ (hfar i hi j hj).trans_eq (hdiff i j).symm)
    j₀ hj₀ (div_mul_cancel₀ _ hden)
  exact ⟨s,t,v*u,α,θ,hst,by rw [norm_mul,hv,hu,one_mul],hα,hθ,hαπ,hchord,
    by simpa only [A, mul_assoc] using hin, by simpa only [B, mul_assoc] using hout⟩

/-- For spectra on circles with a common center, a single permutation attains a
pointwise cost at most the optimum over all unitaries on any finite amplification. -/
theorem exists_spectral_matching_concentric [Nonempty I] (k : ℕ) [NeZero k]
    (a b : I → ℂ) (c : ℂ) (X Y : ℝ)
    (ha : ∀ i, ‖a i-c‖ = X) (hb : ∀ j, ‖b j-c‖ = Y) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  let cost (σ : Equiv.Perm I) := ‖fun i ↦ a i-b (σ i)‖
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  let D := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨W, hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hd : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ = D := by
    dsimp only [D]
    rw [hW, ← norm_intertwiner, amplify_diagonal, amplify_diagonal, ← spectralResidual_eq]
    rfl
  have hD : 0 ≤ D := hd ▸ norm_nonneg _
  refine ⟨σ, (pi_norm_le_iff_of_nonneg hD).mp ?_⟩
  change cost σ ≤ D
  by_contra! hg
  obtain ⟨r, hdr, hrd⟩ := exists_between hg
  have hr := hD.trans_lt hdr
  let i₀ := Classical.arbitrary I
  obtain ⟨j, hj⟩ := exists_near_of_amplified_fit k a b hdr i₀
  have hlow : |X-Y| < r := by
    have H := abs_norm_sub_norm_le (a i₀-c) (b j-c)
    rw [ha, hb, sub_sub_sub_cancel_right] at H
    exact H.trans_lt hj
  have hX₀ := (norm_nonneg (a i₀-c)).trans_eq (ha i₀)
  have hY₀ := (norm_nonneg (b i₀-c)).trans_eq (hb i₀)
  have hcost : cost σ ≤ X+Y := by
    apply (pi_norm_le_iff_of_nonneg (add_nonneg hX₀ hY₀)).mpr
    intro i
    simpa only [sub_sub_sub_cancel_right, ha, hb] using norm_sub_le (a i-c) (b (σ i)-c)
  have hhigh := hrd.trans_le hcost
  have hX : 0 < X := by linarith only [neg_le_abs (X-Y), hlow, hhigh]
  have hY : 0 < Y := by linarith only [le_abs_self (X-Y), hlow, hhigh]
  let N (i : I) := Finset.univ.filter fun j ↦ ‖a i-b j‖ < r
  have deficient : ∃ S : Finset I, (S.biUnion N).card < S.card := by
    by_contra! hall
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
    let τ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
    have hc : cost τ < r := (pi_norm_lt_iff hr).mpr fun i ↦ (Finset.mem_filter.mp (hm i)).2
    exact hrd.not_ge ((hσ τ (Finset.mem_univ _)).trans hc.le)
  obtain ⟨S, hS⟩ := deficient
  let T := (S.biUnion N)ᶜ
  have hsz : Fintype.card I < S.card+T.card := by
    have := (S.biUnion N).card_add_card_compl
    dsimp [T]
    omega
  have hfar (i) (hi : i ∈ S) (j) (hj : j ∈ T) : r ≤ ‖a i-b j‖ := by
    apply le_of_not_gt
    exact fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  obtain ⟨s,t,u,α,θ,hst,hu,hα,hθ,hαπ,hchord,hin,hout⟩ :=
    exists_concentric_hall_caps a b S T hsz c X Y r hX hY hlow hhigh ha hb hfar
  let A i := u*(a i-c)
  let B j := u*(b j-c)
  have H := concentric_cap_rectangle A B W s t hst X Y α θ hX hY hα hθ.le hαπ
    (by intro i; change ‖u*(a i-c)‖ = X; rw [norm_mul, hu, one_mul, ha])
    (by intro j; change ‖u*(b j-c)‖ = Y; rw [norm_mul, hu, one_mul, hb]) hin hout
  have he : spectralResidual (A ∘ Prod.fst) (B ∘ Prod.fst) W.val =
    u • spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val := spectralResidual_affine a b W.val c u
  rw [← hchord, he, norm_smul, hu, one_mul, hd] at H
  exact ((sq_lt_sq₀ hD hr.le).mpr hdr).not_ge H

/-- Finite amplification preserves the unitary-orbit distance for two diagonal
normal matrices whose spectra lie on circles with a common center. -/
theorem orbitDist_amplify_concentric [Nonempty I] (k : ℕ) [NeZero k]
    (a b : I → ℂ) (c : ℂ) (X Y : ℝ)
    (ha : ∀ i, ‖a i-c‖ = X) (hb : ∀ j, ‖b j-c‖ = Y) :
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) =
      orbitDist (diagonal a) (diagonal b) := by
  apply le_antisymm (orbitDist_amplify_le ..)
  obtain ⟨σ, hσ⟩ := exists_spectral_matching_concentric k a b c X Y ha hb
  obtain ⟨U, hU⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  rw [hU] at hσ ⊢
  exact (orbitDist_diagonal_match a b σ).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hσ)

end UnitaryOrbitAmplification
