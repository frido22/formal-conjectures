/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Separation
public import AmplificationProof.RankOneInertia

/-! # Transport between the spin coordinates and a three-dimensional contact plane -/

@[expose] public section

namespace UnitaryOrbitAmplification.HyperplaneCoordinates

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

abbrev Spin := Fin 2 ⊕ Fin 2
abbrev Plane := Fin 3 ⊕ Unit
local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- Express a matrix in the spin coordinates using the columns of `W` as basis vectors. -/
def lift (W : Matrix Spin Plane ℂ) (M : Mat Plane) : Mat Spin := W*M*Wᴴ

/-- Express the shifted spectral site in the coordinates of the contact plane and its normal. -/
noncomputable def site (W : Matrix Spin Plane ℂ) (S : Mat Spin) (z : ℂ) (t : ℝ) : Mat Plane :=
  Wᴴ * shiftedSite S z t * W

/-- Shift the normal coordinate while fixing all three coordinates of the contact plane. -/
def last (x : ℝ) : Mat Plane :=
  fromBlocks (0 : Mat (Fin 3)) 0 0 (diagonal fun _ : Unit ↦ (x : ℂ))

/-- The last coordinate column in the hyperplane chart. -/
def normalAxis : Matrix Plane Unit ℂ := fromRows (0 : Matrix (Fin 3) Unit ℂ) 1

/-- The normal vector in the original spin coordinates. -/
def normal (W : Matrix Spin Plane ℂ) : Matrix Spin Unit ℂ := W * normalAxis

/-- The common auxiliary matrix after a shift in the normal direction. -/
noncomputable def update (W : Matrix Spin Plane ℂ) (S : Mat Spin) (x : ℝ) : Mat Spin :=
  S + x • (normal W * (normal W)ᴴ)

theorem lift_hermitian (W : Matrix Spin Plane ℂ) {M : Mat Plane} (hM : M.IsHermitian) :
    (lift W M).IsHermitian := isHermitian_mul_mul_conjTranspose W hM

theorem site_hermitian (W : Matrix Spin Plane ℂ) {S : Mat Spin} (hS : S.IsHermitian)
    (z : ℂ) (t : ℝ) : (site W S z t).IsHermitian :=
  isHermitian_conjTranspose_mul_mul W (shiftedSite_hermitian hS z t)

theorem update_hermitian (W : Matrix Spin Plane ℂ) {S : Mat Spin} (hS : S.IsHermitian) (x : ℝ) :
    (update W S x).IsHermitian :=
  hS.add ((isHermitian_mul_conjTranspose_self _).smul (isSelfAdjoint_iff.mpr (star_trivial x)))

theorem lift_add (W : Matrix Spin Plane ℂ) (A B : Mat Plane) :
    lift W (A+B) = lift W A + lift W B := by simp [lift, Matrix.mul_add, Matrix.add_mul]

theorem lift_sub (W : Matrix Spin Plane ℂ) (A B : Mat Plane) :
    lift W (A-B) = lift W A - lift W B := by simp [lift, Matrix.mul_sub, Matrix.sub_mul]

theorem lift_charpoly (W : Matrix Spin Plane ℂ) (hW : Wᴴ*W = 1) (M : Mat Plane) :
    (lift W M).charpoly = M.charpoly := by
  have hcard : Fintype.card Plane = Fintype.card Spin := by decide
  rw [lift, charpoly_mul_comm_of_le _ _ hcard.le, hcard, Nat.sub_self, pow_zero, one_mul,
    ← Matrix.mul_assoc, hW, Matrix.one_mul]

theorem negativeCount_lift (W : Matrix Spin Plane ℂ) (hW : Wᴴ*W = 1) (M : Mat Plane) :
    negativeCount (lift W M) = negativeCount M := by rw [negativeCount, lift_charpoly W hW]; rfl

theorem nonpositiveCount_lift (W : Matrix Spin Plane ℂ) (hW : Wᴴ*W = 1) (M : Mat Plane) :
    nonpositiveCount (lift W M) = nonpositiveCount M := by rw [nonpositiveCount, lift_charpoly W hW]; rfl

private theorem conjugation_le {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (P : Matrix J K ℂ) (N : Mat K) (hp : ‖P‖ = 1) : ‖P*N*Pᴴ‖ ≤ ‖N‖ := by
  calc
    _ ≤ ‖P*N‖*‖Pᴴ‖ := l2_opNorm_mul _ _
    _ = ‖P*N‖ := by rw [l2_opNorm_conjTranspose, hp, mul_one]
    _ ≤ ‖P‖*‖N‖ := l2_opNorm_mul _ _
    _ = _ := by rw [hp, one_mul]

theorem norm_lift (W : Matrix Spin Plane ℂ) (hW : Wᴴ*W = 1) (M : Mat Plane) : ‖lift W M‖ = ‖M‖ := by
  have hw : ‖W‖ = 1 := by
    have h := l2_opNorm_conjTranspose_mul_self W
    rw [hW, norm_one] at h
    nlinarith [norm_nonneg W]
  apply le_antisymm (conjugation_le W M hw)
  have hb := conjugation_le Wᴴ (lift W M) (by rw [l2_opNorm_conjTranspose, hw])
  have he : Wᴴ*lift W M*W = M := by
    simp only [lift, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  rw [conjTranspose_conjTranspose, he] at hb
  exact hb

theorem lift_last (W : Matrix Spin Plane ℂ) (x : ℝ) :
    lift W (last x) = x • (normal W * (normal W)ᴴ) := by
  have he : last x = x • (normalAxis * normalAxisᴴ) := by
    ext (i | i) (j | j) <;> simp [last, normalAxis, conjTranspose_fromRows_eq_fromCols_conjTranspose]
  simp only [lift, he, Matrix.mul_smul, Matrix.smul_mul, normal, conjTranspose_mul, Matrix.mul_assoc]

theorem lift_site (W : Matrix Spin Plane ℂ) (hW : W*Wᴴ = 1) (S : Mat Spin) (z : ℂ) (t : ℝ) :
    lift W (site W S z t) = shiftedSite S z t := by
  simp only [lift, site, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [Matrix.mul_assoc, hW, Matrix.mul_one]

theorem lift_site_add_last (W : Matrix Spin Plane ℂ) (hW : W*Wᴴ = 1)
    (S : Mat Spin) (z : ℂ) (t x : ℝ) :
    lift W (site W S z t + last x) = shiftedSite (update W S x) z t := by
  rw [lift_add, lift_site W hW, lift_last]
  unfold shiftedSite update
  abel

/-- The norm of an independent site perturbation is unchanged by the common normal update. -/
theorem norm_lift_add_last_sub_site (W : Matrix Spin Plane ℂ) (h₁ : Wᴴ*W = 1) (h₂ : W*Wᴴ = 1)
    (S : Mat Spin) (z : ℂ) (t x : ℝ) (Q : Mat Plane) :
    ‖lift W (Q + last x) - shiftedSite (update W S x) z t‖ = ‖Q - site W S z t‖ := by
  rw [← lift_site_add_last W h₂ S z t x, ← lift_sub, add_sub_add_right_eq_sub, norm_lift W h₁]

theorem block_add_last (A : Mat (Fin 3)) (g : Matrix (Fin 3) Unit ℂ) (b x : ℝ) :
    fromBlocks A g gᴴ (diagonal fun _ : Unit ↦ (b : ℂ)) + last x =
      fromBlocks A g gᴴ (diagonal fun _ : Unit ↦ ((b+x : ℝ) : ℂ)) := by
  simp [last, fromBlocks_add, diagonal_add]

/-- In an orthonormal hyperplane chart, a nonzero protected kernel vector gives a
nonzero top-block vector annihilated by both the pivot and the border row. -/
theorem pivot_contact (W : Matrix Spin Plane ℂ) (hW : W*Wᴴ = 1) (M : Mat Spin)
    (w : Matrix Spin Unit ℂ) (hw : w ≠ 0) (hMw : M*w = 0) (hplane : (Wᴴ*w).toRows₂ = 0) :
    let C := Wᴴ*M*W
    ∃ u : Matrix (Fin 3) Unit ℂ, u ≠ 0 ∧ C.toBlocks₁₁*u = 0 ∧ C.toBlocks₂₁*u = 0 := by
  let u := (Wᴴ*w).toRows₁
  have hcol : Wᴴ*w = fromRows u 0 := by rw [← hplane]; exact (fromRows_toRows _).symm
  have hinv : W*(Wᴴ*w) = w := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hu : u ≠ 0 := by
    intro hz
    apply hw
    rw [← hinv, hcol, hz, fromRows_zero, Matrix.mul_zero]
  let C := Wᴴ*M*W
  have hker : C*(Wᴴ*w) = 0 := by
    change (Wᴴ*M)*W*(Wᴴ*w) = 0
    rw [Matrix.mul_assoc, hinv, Matrix.mul_assoc, hMw, Matrix.mul_zero]
  rw [hcol, ← fromBlocks_toBlocks C, fromBlocks_mul_fromRows] at hker
  simp only [Matrix.mul_zero, add_zero] at hker
  refine ⟨u, hu, ?_, ?_⟩
  · exact congrArg toRows₁ hker
  · exact congrArg toRows₂ hker

/-- The border row and scalar corner of a Hermitian matrix are determined by
the border column and the real diagonal entry. -/
theorem blocks (M : Mat Plane) (hM : M.IsHermitian) :
    M.toBlocks₁₁.IsHermitian ∧ M.toBlocks₂₁ = M.toBlocks₁₂ᴴ ∧
    M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ
      (diagonal fun _ : Unit ↦ ((M.toBlocks₂₂ () ()).re : ℂ)) := by
  have h : (fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).IsHermitian :=
    (fromBlocks_toBlocks M) ▸ hM
  rcases isHermitian_fromBlocks_iff.mp h with ⟨hA, hB, _, hD⟩
  have hd : M.toBlocks₂₂ = diagonal (fun _ : Unit ↦ ((M.toBlocks₂₂ () ()).re : ℂ)) := by
    obtain ⟨r, hr⟩ := RCLike.conj_eq_iff_real.mp (hD.apply () ())
    ext ⟨⟩ ⟨⟩
    simp [hr]
  exact ⟨hA, hB.symm, by rw [hB, ← hd, fromBlocks_toBlocks]⟩

theorem normal_apply (W : Matrix Spin Plane ℂ) (i : Spin) :
    normal W i () = W i (.inr ()) := by
  simp [normal, normalAxis, mul_apply, Fintype.sum_sum_type]

theorem last_row {I : Type*} (W : Matrix Spin Plane ℂ) (T : Matrix Spin I ℂ) :
    (Wᴴ*T).toRows₂ = (normal W)ᴴ*T := by
  ext ⟨⟩ j
  simp [toRows₂, mul_apply, conjTranspose_apply, normal_apply]

/-- A frame with zero last row supplies protected columns throughout its range. -/
theorem last_row_mul_of_zero {I J : Type*} [Fintype I] (W : Matrix Spin Plane ℂ)
    (T : Matrix Spin I ℂ) (V : Matrix I J ℂ) (hT : (Wᴴ*T).toRows₂ = 0) :
    (Wᴴ*(T*V)).toRows₂ = 0 := by
  rw [last_row] at hT ⊢
  rw [← Matrix.mul_assoc, hT, Matrix.zero_mul]

/-- Choose coordinates whose last basis vector is any prescribed unit normal. -/
theorem exists_chart_of_unit_normal (n : EuclideanSpace ℂ Spin) (hn : ‖n‖ = 1) :
    ∃ W : Matrix Spin Plane ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧
      normal W = of (fun i (_ : Unit) ↦ n i) := by
  classical
  let e : Plane := .inr ()
  let f (_ : Plane) := n
  have hv : Orthonormal ℂ (({e} : Set Plane).domRestrict f) :=
    orthonormal_subsingleton_iff.mpr (fun _ ↦ hn)
  have hc : Module.finrank ℂ (EuclideanSpace ℂ Spin) = Fintype.card Plane := by
    rw [finrank_euclideanSpace]
    decide
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hc hv
  let B₀ := EuclideanSpace.basisFun Spin ℂ
  refine ⟨B₀.toBasis.toMatrix B, B₀.toMatrix_orthonormalBasis_conjTranspose_mul_self B,
    B₀.toMatrix_orthonormalBasis_self_mul_conjTranspose B, ?_⟩
  ext i ⟨⟩
  rw [normal_apply, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  change (B₀.repr (B e)) i = n i
  rw [hB e (Set.mem_singleton e)]
  rfl

/-- A stationary or prescribed frame of rank at most three in four spin
dimensions always admits a chart with zero last row. -/
theorem exists_chart_of_rank_le_three {I : Type*} [Fintype I] (T : Matrix Spin I ℂ)
    (hT : T.rank ≤ 3) : ∃ W : Matrix Spin Plane ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧ (Wᴴ*T).toRows₂ = 0 := by
  classical
  have hk : LinearMap.ker Tᴴ.mulVecLin ≠ ⊥ := by
    intro hz
    have h := Tᴴ.mulVecLin.finrank_range_add_finrank_ker
    rw [hz, finrank_bot, add_zero, Module.finrank_pi] at h
    change Tᴴ.rank = Fintype.card Spin at h
    rw [rank_conjTranspose] at h
    have hd : Fintype.card Spin = 4 := by decide
    omega
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change Tᴴ *ᵥ w = 0 at hw
  let v : EuclideanSpace ℂ Spin := WithLp.toLp 2 w
  have hv : v ≠ 0 := fun hz ↦ hn (by simpa [v] using congrArg WithLp.ofLp hz)
  let n := ‖v‖⁻¹ • v
  have hnorm : ‖n‖ = 1 := by simp [n, norm_smul, hv]
  obtain ⟨W, h₁, h₂, hW⟩ := exists_chart_of_unit_normal n hnorm
  refine ⟨W, h₁, h₂, ?_⟩
  rw [last_row]
  have hm : Tᴴ * normal W = 0 := by
    rw [hW]
    ext j ⟨⟩
    change (Tᴴ *ᵥ n.ofLp) j = 0
    simp only [n, WithLp.ofLp_smul, v, mulVec_smul, hw, smul_zero, Pi.zero_apply]
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using congrArg conjTranspose hm

end UnitaryOrbitAmplification.HyperplaneCoordinates
