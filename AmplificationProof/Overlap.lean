/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.OrderThree

/-! # Signed overlaps between the input and output spectral subspaces -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

section Families

variable {I J E : Type*} [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_orthogonal_sum (u : I → E)
    (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0) (i : I) :
    ⟪u i, ∑ j, u j⟫_ℂ = ⟪u i, u i⟫_ℂ := by
  rw [inner_sum]
  exact Finset.sum_eq_single i (fun j _ hj ↦ hu hj.symm) (by simp)

private theorem orthogonal_sum_sq (u : I → E) (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i, u i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  change (∑ i, ⟪u i, ∑ j, u j⟫_ℂ).re = _
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_orthogonal_sum u hu]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (u i)

private theorem weighted_sum_sq (a : I → ℂ) (u : I → E) (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i, a i • u i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 * ‖u i‖ ^ 2 := by
  rw [orthogonal_sum_sq (fun i ↦ a i • u i) (fun i j hij ↦ by simp [hu hij])]
  simp only [norm_smul, mul_pow]

private theorem overlap_row (u : I → E) (v : J → E) (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0)
    (h : ∑ i, u i = ∑ j, v j) (i : I) :
    ∑ j, (⟪u i, v j⟫_ℂ).re = ‖u i‖ ^ 2 := by
  rw [← Complex.re_sum, ← inner_sum, ← h, inner_orthogonal_sum u hu]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (u i)

private theorem overlap_col (u : I → E) (v : J → E) (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (h : ∑ i, u i = ∑ j, v j) (j : J) :
    ∑ i, (⟪u i, v j⟫_ℂ).re = ‖v j‖ ^ 2 := by
  convert overlap_row v u hv h.symm j using 1
  exact Finset.sum_congr rfl fun i _ ↦ inner_re_symm (𝕜 := ℂ) (u i) (v j)

private theorem mixed_inner (a : I → ℂ) (b : J → ℂ) (u : I → E) (v : J → E) :
    (⟪∑ i, a i • u i, ∑ j, b j • v j⟫_ℂ).re =
      ∑ i, ∑ j, (star (a i) * b j * ⟪u i, v j⟫_ℂ).re := by
  rw [sum_inner, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [inner_smul_left, inner_smul_right, mul_assoc]
  rw [mul_left_comm]
  rfl

private theorem overlap_scalar (a b z : ℂ) :
    2 * ‖a - b‖ ^ 2 * z.re =
      2 * ‖a‖ ^ 2 * z.re + 2 * ‖b‖ ^ 2 * z.re -
      2 * ((star a * b * z).re + (a * star b * z).re) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The symmetrized squared residual is the spectral transport cost against the
real overlaps of two orthogonal decompositions of the same vector. -/
theorem spectral_overlap_identity (a : I → ℂ) (b : J → ℂ) (u : I → E) (v : J → E)
    (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0) (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (h : ∑ i, u i = ∑ j, v j) :
    ‖(∑ i, a i • u i) - (∑ j, b j • v j)‖ ^ 2 +
      ‖(∑ i, star (a i) • u i) - (∑ j, star (b j) • v j)‖ ^ 2 =
      2 * ∑ i, ∑ j, ‖a i - b j‖ ^ 2 * (⟪u i, v j⟫_ℂ).re := by
  have rows : (∑ i, ∑ j, (2 * ‖a i‖ ^ 2) * (⟪u i, v j⟫_ℂ).re) =
      2 * ∑ i, ‖a i‖ ^ 2 * ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, overlap_row u v hu h, mul_assoc]
  have cols : (∑ i, ∑ j, (2 * ‖b j‖ ^ 2) * (⟪u i, v j⟫_ℂ).re) =
      2 * ∑ j, ‖b j‖ ^ 2 * ‖v j‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, overlap_col u v hv h, mul_assoc]
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  change _ - 2 * (⟪_, _⟫_ℂ).re + _ + (_ - 2 * (⟪_, _⟫_ℂ).re + _) = _
  simp only [mixed_inner, weighted_sum_sq _ u hu, weighted_sum_sq _ v hv, norm_star, star_star]
  conv_rhs =>
    simp only [Finset.mul_sum, ← mul_assoc, overlap_scalar, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [rows, cols]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Families

section Fibers

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
local notation "H" => EuclideanSpace ℂ (I × K)
local notation "op" => Matrix.toEuclideanCLM (n := I × K) (𝕜 := ℂ)

/-- Retain the coordinates at a single spectral site. -/
def sitePart (i : I) (x : H) : H :=
  toLp 2 fun p ↦ if p.1 = i then x p else 0

omit [Fintype K] [DecidableEq K] in
private theorem sum_sitePart (x : H) : ∑ i, sitePart i x = x := by
  ext p
  simp [sitePart]

omit [DecidableEq K] in
private theorem orthogonal_sitePart (x : H) :
    Pairwise fun i j ↦ ⟪sitePart i x, sitePart j x⟫_ℂ = 0 := by
  intro i j hij
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p.1 = i
  · simp [sitePart, hp, hij]
  · simp [sitePart, hp]

private theorem weighted_sitePart (a : I → ℂ) (x : H) :
    ∑ i, a i • sitePart i x = op (diagonal (a ∘ Prod.fst)) x := by
  ext p
  simp [sitePart, ofLp_toEuclideanCLM, mulVec_diagonal, mul_ite]

/-- The real overlap of an input site transported by the unitary with an output site
of the same vector. Individual overlaps may have either sign. -/
noncomputable def spectralOverlap (W : unitaryGroup (I × K) ℂ) (x : H) (i j : I) : ℝ :=
  (⟪op W.val (sitePart i x), sitePart j (op W.val x)⟫_ℂ).re

/-- The total mass of the overlap table is the squared length of the input vector. -/
theorem sum_spectralOverlap (W : unitaryGroup (I × K) ℂ) (x : H) :
    ∑ i, ∑ j, spectralOverlap W x i j = ‖x‖ ^ 2 := by
  simp only [spectralOverlap, ← Complex.re_sum, ← inner_sum, sum_sitePart, ← sum_inner,
    (op W.val).inner_map_map_of_mem_unitary (Unitary.map_mem op W.property)]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- The row sums of the overlap table are the squared lengths of the input fibers. -/
theorem spectralOverlap_row (W : unitaryGroup (I × K) ℂ) (x : H) (i : I) :
    ∑ j, spectralOverlap W x i j = ‖sitePart i x‖ ^ 2 := by
  simp only [spectralOverlap, ← Complex.re_sum, ← inner_sum, sum_sitePart,
    (op W.val).inner_map_map_of_mem_unitary (Unitary.map_mem op W.property)]
  have h := inner_orthogonal_sum (fun l ↦ sitePart l x) (orthogonal_sitePart x) i
  rw [sum_sitePart] at h
  rw [h]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The column sums of the overlap table are the squared lengths of the output fibers. -/
theorem spectralOverlap_col (W : unitaryGroup (I × K) ℂ) (x : H) (j : I) :
    ∑ i, spectralOverlap W x i j = ‖sitePart j (op W.val x)‖ ^ 2 := by
  simp only [spectralOverlap, ← Complex.re_sum, ← sum_inner, ← map_sum, sum_sitePart]
  let y := op W.val x
  have h := inner_orthogonal_sum (fun l ↦ sitePart l y) (orthogonal_sitePart y) j
  rw [sum_sitePart] at h
  exact (inner_re_symm (𝕜 := ℂ) y (sitePart j y)).trans
    ((congrArg Complex.re h).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))

private theorem norm_residual_star {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → ℂ) (W : unitaryGroup J ℂ) :
    ‖spectralResidual (fun i ↦ star (a i)) (fun i ↦ star (b i)) W.val‖ = ‖spectralResidual a b W.val‖ := by
  have hs (v : J → ℂ) : star (diagonal v) = diagonal (fun i ↦ star (v i)) := Matrix.diagonal_conjTranspose v
  have he : W.val * star (spectralResidual a b W.val) * W.val =
      spectralResidual (fun i ↦ star (a i)) (fun i ↦ star (b i)) W.val := by
    simp only [spectralResidual_eq, star_sub, star_mul, mul_sub, sub_mul, hs]
    rw [← mul_assoc W.val (star W.val), W.property.2, one_mul,
      mul_assoc W.val, mul_assoc _ (star W.val), W.property.1, mul_one]
  rw [← he, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, norm_star]

/-- The cost of the signed overlap table is bounded by the amplified residual on
every vector, in every matrix dimension and copy count. -/
theorem spectralOverlap_cost_le (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ) (x : H) :
    ∑ i, ∑ j, ‖a i - b j‖ ^ 2 * spectralOverlap W x i j ≤
      ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ ^ 2 * ‖x‖ ^ 2 := by
  let u (i : I) := op W.val (sitePart i x)
  let v (j : I) := sitePart j (op W.val x)
  have hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℂ = 0 := fun i j hij ↦ by
    simpa only [u, (op W.val).inner_map_map_of_mem_unitary (Unitary.map_mem op W.property)] using
      orthogonal_sitePart x hij
  have hsum : ∑ i, u i = ∑ j, v j := by simp only [u, v, ← map_sum, sum_sitePart]
  have h := spectral_overlap_identity a b u v hu (orthogonal_sitePart _) hsum
  have hn (s t : I → ℂ) :
      ‖(∑ i, s i • u i) - (∑ j, t j • v j)‖ ^ 2 ≤
        ‖spectralResidual (s ∘ Prod.fst) (t ∘ Prod.fst) W.val‖ ^ 2 * ‖x‖ ^ 2 := by
    let D := spectralResidual (s ∘ Prod.fst) (t ∘ Prod.fst) W.val
    have he : (∑ j, t j • v j) - (∑ i, s i • u i) = op D x := by
      simp only [u, v, ← map_smul, ← map_sum, weighted_sitePart, D, spectralResidual_eq, map_sub, map_mul]
      rfl
    rw [norm_sub_rev, he, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [l2_opNorm_toEuclideanCLM] using (op D).le_opNorm x
  have h₁ := hn a b
  have h₂ := hn (fun i ↦ star (a i)) (fun i ↦ star (b i))
  have hc := norm_residual_star (a ∘ (Prod.fst : I × K → I)) (b ∘ Prod.fst) W
  change ‖spectralResidual ((fun i ↦ star (a i)) ∘ Prod.fst) ((fun i ↦ star (b i)) ∘ Prod.fst) W.val‖ = _ at hc
  rw [hc] at h₂
  change ∑ i, ∑ j, ‖a i - b j‖ ^ 2 * (⟪u i, v j⟫_ℂ).re ≤ _
  linarith only [h, h₁, h₂]

/-- In fiber coordinates each table entry is the real part of one inner product. -/
theorem spectralOverlap_eq_block (W : unitaryGroup (I × K) ℂ) (x : H) (i j : I) :
    spectralOverlap W x i j =
      (⟪(toLp 2 ((W.val.submatrix (Prod.mk j) (Prod.mk i)) *ᵥ (fun t ↦ x (i,t))) : EuclideanSpace ℂ K),
         (toLp 2 (fun t ↦ (W.val *ᵥ x.ofLp) (j,t)) : EuclideanSpace ℂ K)⟫_ℂ).re := by
  have part (l : K) : (op W.val (sitePart i x)) (j,l) =
      ((W.val.submatrix (Prod.mk j) (Prod.mk i)) *ᵥ (fun t ↦ x (i,t))) l := by
    simp [sitePart, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite]
    rw [Finset.sum_comm]
    simp
  simp only [spectralOverlap, PiLp.inner_apply, Fintype.sum_prod_type, sitePart, RCLike.inner_apply,
    ite_mul, zero_mul]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro l _
  rw [← part]
  rfl

/-- If the close pairs have zero overlap and the unitary beats the threshold, some
spectral overlap of every such nonzero vector is strictly negative. -/
theorem exists_negative_spectralOverlap (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ) (x : H)
    (hx : x ≠ 0) {r : ℝ} (hfit : ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ < r)
    (hnear : ∀ i j, ‖a i - b j‖ < r → spectralOverlap W x i j = 0) :
    ∃ i j, spectralOverlap W x i j < 0 := by
  by_contra! hn
  have hr := (norm_nonneg _).trans hfit.le
  have hlo : r ^ 2 * ‖x‖ ^ 2 ≤ ∑ i, ∑ j, ‖a i - b j‖ ^ 2 * spectralOverlap W x i j := by
    rw [← sum_spectralOverlap W x]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : ‖a i - b j‖ < r
    · simp [hnear i j h]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (le_of_not_gt h) 2) (hn i j)
  exact (mul_lt_mul_of_pos_right (sq_lt_sq₀ (norm_nonneg _) hr |>.mpr hfit)
    (sq_pos_of_pos (norm_pos_iff.mpr hx))).not_ge (hlo.trans (spectralOverlap_cost_le a b W x))

end Fibers

end UnitaryOrbitAmplification
