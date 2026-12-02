/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieForm

/-! # Eigenvectors excluded by the shared bottleneck circle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped ComplexOrder MatrixOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K L : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype L] [DecidableEq L]

private theorem circle_cross_term {d : ℝ} (hd : 0 ≤ d) (e s : ℂ) (he : ‖e‖ = 1)
    (hfar : d ≤ ‖(d : ℂ) * e - s‖) : 2*d*(s*star e).re - ‖s‖^2 ≤ 0 := by
  have hdist : ‖(d : ℂ)*e-s‖^2 = d^2 + ‖s‖^2 - 2*d*(s*star e).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq e, he, Complex.normSq_eq_norm_sq s]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hh := (sq_le_sq₀ hd (norm_nonneg _)).mpr hfar
  linarith

/-- Strict positivity forbids a shared eigenvector of H and F-adjoint when the
input eigenvalue lies outside the open bottleneck disk centered at d times e. -/
theorem shared_tie_no_common_eigenvector (d : ℝ) (b e s : ℂ) (H F G : Mat J)
    (hd : 0 ≤ d) (hκ : 0 < d^2 - ‖b‖^2) (hG : (1-G).PosSemidef)
    (hpos : (sharedTieForm d b H F G).PosDef) (he : ‖e‖ = 1) (hfar : d ≤ ‖(d : ℂ)*e-s‖)
    (x : J → ℂ) (hx : x ≠ 0) (hH : H *ᵥ x = s • x) : Fᴴ *ᵥ x ≠ star e • x := by
  intro hF
  let C := sharedTieFactor d b F * H
  have hc : ((((d^2-‖b‖^2)⁻¹ : ℝ) : ℂ) • (Cᴴ*(1-G)*C)).PosSemidef :=
    (hG.conjTranspose_mul_mul_same C).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hκ.le))
  have hbase : ((d : ℂ) • (Fᴴ * H + Hᴴ * F) - Hᴴ * H).PosDef := by
    simpa only [sharedTieForm, C, sub_add_cancel] using hpos.add_posSemidef hc
  let q := star x ⬝ᵥ x
  let μ := s * star e
  have hM : (Fᴴ * H) *ᵥ x = μ • x := by
    rw [← mulVec_mulVec, hH, mulVec_smul, hF, smul_smul]
  have h₁ : star x ⬝ᵥ ((Fᴴ * H) *ᵥ x) = μ*q := by rw [hM, dotProduct_smul]; rfl
  have h₂ : star x ⬝ᵥ ((Hᴴ * F) *ᵥ x) = star μ*q := by
    have hstar : Hᴴ*F = (Fᴴ*H)ᴴ := by simp
    rw [hstar, dotProduct_mulVec, ← star_mulVec, hM, star_smul, smul_dotProduct]
    rfl
  have h₃ : star x ⬝ᵥ ((Hᴴ * H) *ᵥ x) = (star s*s)*q := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hH, star_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hreal : (d : ℂ) * (μ*q + star μ*q) - (star s*s)*q =
      ((2*d*μ.re - ‖s‖^2 : ℝ) : ℂ) * q := by
    have hnorm : star s*s = ((‖s‖^2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← add_mul, ← mul_assoc, ← sub_mul, hnorm, Complex.star_def, Complex.add_conj]
    push_cast
    ring
  have hp := hbase.re_dotProduct_pos hx
  change 0 < (star x ⬝ᵥ (((d : ℂ) • (Fᴴ*H + Hᴴ*F) - Hᴴ*H) *ᵥ x)).re at hp
  rw [sub_mulVec, smul_mulVec, add_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add,
    h₁, h₂, h₃, smul_eq_mul, hreal, Complex.mul_re] at hp
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hp
  have hq : 0 ≤ q.re := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg x)).1
  exact (mul_nonpos_of_nonpos_of_nonneg (circle_cross_term hd e s he hfar) hq).not_gt hp

/-- Similarity to the two scalar output blocks gives the exact split quadratic
for the effective adjoint, without any normality assumption on F. -/
theorem shared_tie_quadratic_of_intertwiner (F D : Mat (K ⊕ L)) (e₀ e₁ : ℂ) (hD : IsUnit D)
    (hDF : D*Fᴴ = (fromBlocks (e₀ • (1 : Mat K)) 0 0 (e₁ • (1 : Mat L)))ᴴ * D) :
    (Fᴴ - star e₀ • 1) * (Fᴴ - star e₁ • 1) = 0 := by
  let E : Mat (K ⊕ L) := fromBlocks (e₀ • (1 : Mat K)) 0 0 (e₁ • (1 : Mat L))
  have hs (z : ℂ) : D*(Fᴴ - z • 1) = (Eᴴ - z • 1)*D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, hDF]
  have hE (z : ℂ) : Eᴴ - z • 1 =
      fromBlocks ((star e₀ - z) • (1 : Mat K)) 0 0 ((star e₁ - z) • (1 : Mat L)) := by
    ext (i|i) (j|j) <;> simp [E, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm, sub_smul]
    all_goals split <;> simp_all
  have hp : (Eᴴ - star e₀ • 1) * (Eᴴ - star e₁ • 1) = 0 := by
    rw [hE, hE]
    simp [fromBlocks_multiply]
  have hz : D * ((Fᴴ - star e₀ • 1) * (Fᴴ - star e₁ • 1)) = 0 := by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hp, Matrix.zero_mul]
  have hc := congrArg (fun X : Mat (K ⊕ L) ↦ D⁻¹ * X) hz
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hD),
    Matrix.one_mul, Matrix.mul_zero] using hc

private theorem roots_of_eigenvector {A : Mat J} {x : J → ℂ} {z w μ : ℂ}
    (h : (A-z • 1)*(A-w • 1)=0) (hx : x ≠ 0) (he : A *ᵥ x = μ • x) : μ = z ∨ μ = w := by
  have hz : (A-z • 1) *ᵥ x = (μ-z) • x := by rw [sub_mulVec, he, smul_mulVec, one_mulVec, sub_smul]
  have hw : (A-w • 1) *ᵥ x = (μ-w) • x := by rw [sub_mulVec, he, smul_mulVec, one_mulVec, sub_smul]
  have hp := congrArg (fun M : Mat J ↦ M *ᵥ x) h
  change ((A-z • 1)*(A-w • 1)) *ᵥ x = _ at hp
  rw [← mulVec_mulVec, hw, mulVec_smul, hz, smul_smul, zero_mulVec] at hp
  exact ((mul_eq_zero.mp ((smul_eq_zero.mp hp).resolve_right hx)).imp sub_eq_zero.mp sub_eq_zero.mp).symm

/-- No nonzero vector supported on the first input block can be an eigenvector
of the effective adjoint when both output sites obey the bottleneck inequalities. -/
theorem shared_tie_no_first_eigenline (d : ℝ) (b e₀ e₁ s t : ℂ) (F G : Mat (K ⊕ L))
    (hd : 0 ≤ d) (hκ : 0 < d^2 - ‖b‖^2) (hG : (1-G).PosSemidef)
    (hpos : (sharedTieForm d b (fromBlocks (s • (1 : Mat K)) 0 0 (t • (1 : Mat L))) F G).PosDef)
    (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1) (h₀ : d ≤ ‖(d : ℂ)*e₀-s‖) (h₁ : d ≤ ‖(d : ℂ)*e₁-s‖)
    (hp : (Fᴴ-star e₀ • 1)*(Fᴴ-star e₁ • 1)=0) :
    ∀ x : K → ℂ, x ≠ 0 → ∀ μ : ℂ, Fᴴ *ᵥ (Sum.elim x 0) ≠ μ • (Sum.elim x 0) := by
  intro x hx μ he
  let v : K ⊕ L → ℂ := Sum.elim x 0
  have hv : v ≠ 0 := fun h ↦ hx (funext fun i ↦ congrFun h (.inl i))
  let H := fromBlocks (s • (1 : Mat K)) 0 0 (t • (1 : Mat L))
  have hh : H *ᵥ v = s • v := by
    ext (i|i) <;> simp [H,v,fromBlocks_mulVec,smul_mulVec]
  rcases roots_of_eigenvector hp hv he with rfl | rfl
  · exact shared_tie_no_common_eigenvector d b e₀ s H F G hd hκ hG hpos he₀ h₀ v hv hh he
  · exact shared_tie_no_common_eigenvector d b e₁ s H F G hd hκ hG hpos he₁ h₁ v hv hh he

end UnitaryOrbitAmplification
