/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorGramForm
public import AmplificationProof.SharedTiePlane

/-! # The common invariant plane for two exterior sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped ComplexOrder MatrixOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K L : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

omit [DecidableEq J] in
private theorem top_on_eigenline (H F : Mat J) (s e : ℂ) (x : J → ℂ)
    (hH : H *ᵥ x = s • x) (hF : Fᴴ *ᵥ x = star e • x) :
    star x ⬝ᵥ ((exteriorTop H F) *ᵥ x) =
      ((2*(s*star e).re-‖s‖^2 : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
  let μ := s * star e
  let q := star x ⬝ᵥ x
  have hM : (Fᴴ*H) *ᵥ x = μ • x := by
    rw [← mulVec_mulVec, hH, mulVec_smul, hF, smul_smul]
  have h₁ : star x ⬝ᵥ ((Fᴴ*H) *ᵥ x) = μ*q := by rw [hM, dotProduct_smul]; rfl
  have h₂ : star x ⬝ᵥ ((Hᴴ*F) *ᵥ x) = star μ*q := by
    rw [show Hᴴ*F = (Fᴴ*H)ᴴ by simp, dotProduct_mulVec, ← star_mulVec, hM, star_smul, smul_dotProduct]
    rfl
  have h₃ : star x ⬝ᵥ ((Hᴴ*H) *ᵥ x) = (star s*s)*q := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hH, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hn : star s*s = ((‖s‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [exteriorTop, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, h₁, h₂, h₃,
    ← add_mul, ← sub_mul, hn, Complex.star_def, Complex.add_conj]
  push_cast
  rfl

private theorem doubled_value (A N : Mat J) (x y : J → ℂ) :
    star (Sum.elim x y) ⬝ᵥ (fromBlocks A 1 1 N *ᵥ Sum.elim x y) =
      (star x ⬝ᵥ (A *ᵥ x) + star x ⬝ᵥ y) + (star y ⬝ᵥ x + star y ⬝ᵥ (N *ᵥ y)) := by
  rw [Function.star_sumElim, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [dotProduct_add]

/-- A direction shared by the exceptional input block and an exterior adjoint
eigenvalue contradicts positivity. The test column is (x,−(‖e‖²−r²)x). -/
theorem exterior_no_common_eigenvector (r : ℝ) (b e s α β : ℂ) (H F G N : Mat J)
    (hr : 0 ≤ r) (hκ : 0 ≤ r^2 - ‖b‖^2) (hG : (1-G).PosSemidef)
    (hpos : (exteriorGramForm r b H F G N).PosDef)
    (hN : N = (α • F + β • 1)*G) (hp : α*e+β = (((‖e‖^2-r^2)⁻¹ : ℝ) : ℂ))
    (he : r < ‖e‖) (hfar : r ≤ ‖e-s‖) (x : J → ℂ) (hx : x ≠ 0)
    (hH : H *ᵥ x = s • x) : Fᴴ *ᵥ x ≠ star e • x := by
  intro hF
  let T := fromCols (exteriorCoupling b H F) (-(1 : Mat J))
  have hsub := (hG.conjTranspose_mul_mul_same T).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hκ))
  have hbase : (fromBlocks (exteriorTop H F) 1 1 N).PosDef := by
    simpa only [exteriorGramForm, T, sub_add_cancel] using hpos.add_posSemidef hsub
  let D := ‖e‖^2-r^2
  have hD : 0 < D := sub_pos.mpr ((sq_lt_sq₀ hr (norm_nonneg e)).mpr he)
  let P := α • F + β • 1
  have hP : Pᴴ *ᵥ x = star (α*e+β) • x := by
    simp only [P, conjTranspose_add, conjTranspose_smul, conjTranspose_one, add_mulVec,
      smul_mulVec, hF, one_mulVec, smul_smul, star_add, star_mul', add_smul]
  let q := star x ⬝ᵥ x
  let g := star x ⬝ᵥ (G *ᵥ x)
  have hNq : star x ⬝ᵥ (N *ᵥ x) = ((D⁻¹ : ℝ) : ℂ)*g := by
    have hdual : star x ⬝ᵥ (P *ᵥ (G *ᵥ x)) = star (Pᴴ *ᵥ x) ⬝ᵥ (G *ᵥ x) := by
      rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
    rw [hN, ← mulVec_mulVec, hdual, hP, star_smul, star_star, smul_dotProduct, hp]
    rfl
  let z := Sum.elim x ((-(D : ℂ)) • x)
  have hz : z ≠ 0 := fun h ↦ hx (funext fun i ↦ congrFun h (.inl i))
  let h := 2*(s*star e).re-‖s‖^2
  have hquad : star z ⬝ᵥ (fromBlocks (exteriorTop H F) 1 1 N *ᵥ z) =
      ((h-2*D : ℝ) : ℂ)*q + (D : ℂ)*g := by
    rw [show z = _ from rfl, doubled_value, top_on_eigenline H F s e x hH hF, mulVec_smul,
      star_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hNq]
    change (h : ℂ)*q + -(D : ℂ)*q + (star (-(D : ℂ))*q + star (-(D : ℂ))*(-(D : ℂ)*(((D⁻¹ : ℝ) : ℂ)*g))) = _
    simp only [star_neg, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr hD.ne']
    ring
  have hpos' := hbase.re_dotProduct_pos hz
  rw [hquad] at hpos'
  change 0 < (((h-2*D : ℝ) : ℂ)*q+(D : ℂ)*g).re at hpos'
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos'
  have hq : 0 ≤ q.re := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1
  have hg : g.re ≤ q.re := by
    have hdiff := hG.re_dotProduct_nonneg x
    change 0 ≤ (star x ⬝ᵥ ((1-G) *ᵥ x)).re at hdiff
    simpa only [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using hdiff
  have hdist : ‖e-s‖^2 = ‖e‖^2 + ‖s‖^2 - 2*(s*star e).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq e,
      Complex.normSq_eq_norm_sq s]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hnon : h-D ≤ 0 := by
    have hh := (sq_le_sq₀ hr (norm_nonneg _)).mpr hfar
    dsimp only [h,D]
    linarith
  nlinarith only [hpos', mul_nonpos_of_nonpos_of_nonneg hnon hq, mul_le_mul_of_nonneg_left hg hD.le]

private theorem quadratic_eigenvalue {F : Mat J} {x : J → ℂ} {u v μ : ℂ}
    (hp : (F-u • 1)*(F-v • 1)=0) (hx : x ≠ 0) (he : F *ᵥ x = μ • x) : μ = u ∨ μ = v := by
  have hz (t : ℂ) : (F-t • 1) *ᵥ x = (μ-t) • x := by
    rw [sub_mulVec, he, smul_mulVec, one_mulVec, sub_smul]
  have hh := congrArg (fun M : Mat J ↦ M *ᵥ x) hp
  change ((F-u • 1)*(F-v • 1)) *ᵥ x = _ at hh
  rw [← mulVec_mulVec, hz, mulVec_smul, hz, smul_smul, zero_mulVec] at hh
  exact ((mul_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hx)).imp sub_eq_zero.mp sub_eq_zero.mp).symm

/-- Two exterior output sites force an isometric plane reducing the input
blocks and invariant under the effective adjoint. -/
theorem exterior_adjoint_plane [Nonempty K] (r : ℝ) (b e₀ e₁ s t α β : ℂ) (F G N : Mat (K ⊕ L))
    (hr : 0 ≤ r) (hκ : 0 ≤ r^2-‖b‖^2) (hG : (1-G).PosSemidef)
    (hpos : (exteriorGramForm r b (fromBlocks (s • (1 : Mat K)) 0 0 (t • (1 : Mat L))) F G N).PosDef)
    (hN : N = (α • F + β • 1)*G) (hp₀ : α*e₀+β = (((‖e₀‖^2-r^2)⁻¹ : ℝ) : ℂ))
    (hp₁ : α*e₁+β = (((‖e₁‖^2-r^2)⁻¹ : ℝ) : ℂ))
    (hr₀ : r < ‖e₀‖) (hr₁ : r < ‖e₁‖) (hfar₀ : r ≤ ‖e₀-s‖) (hfar₁ : r ≤ ‖e₁-s‖)
    (he : e₀ ≠ e₁) (hpoly : (Fᴴ-star e₀ • 1)*(Fᴴ-star e₁ • 1) = 0) :
    ∃ (V : Matrix (K ⊕ L) (Fin 2) ℂ) (F' P : Mat (Fin 2)),
      Vᴴ*V=1 ∧ Fᴴ*V=V*F'ᴴ ∧
      fromBlocks (s • (1 : Mat K)) 0 0 (t • (1 : Mat L)) * V = V * diagonal ![s,t] ∧
      IsUnit P ∧ P*F' = diagonal ![e₀,e₁]*P := by
  apply shared_tie_adjoint_plane F e₀ e₁ s t he hpoly
  intro x hx μ hF
  let v : K ⊕ L → ℂ := Sum.elim x 0
  have hv : v ≠ 0 := fun h ↦ hx (funext fun i ↦ congrFun h (.inl i))
  let H := fromBlocks (s • (1 : Mat K)) 0 0 (t • (1 : Mat L))
  have hH : H *ᵥ v = s • v := by
    ext (i|i) <;> simp [H,v,fromBlocks_mulVec,smul_mulVec]
  rcases quadratic_eigenvalue hpoly hv hF with rfl | rfl
  · exact exterior_no_common_eigenvector r b e₀ s α β H F G N hr hκ hG hpos hN hp₀ hr₀ hfar₀ v hv hH hF
  · exact exterior_no_common_eigenvector r b e₁ s α β H F G N hr hκ hG hpos hN hp₁ hr₁ hfar₁ v hv hH hF

end UnitaryOrbitAmplification
