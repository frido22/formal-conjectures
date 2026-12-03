/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Stationarity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-! # A positive density at an optimal relative position -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem exists_hermitian_trace (f : Mat I →ₗ[ℝ] ℝ) :
    ∃ R : Mat I, R.IsHermitian ∧ ∀ M : Mat I, M.IsHermitian → (R*M).trace = (f M : ℂ) := by
  let g := Module.Dual.extendRCLike (𝕜 := ℂ) f
  let C : Mat I := fun i j ↦ g (single j i 1)
  have hC (M : Mat I) : (C*M).trace = g M := by
    induction M using Matrix.induction_on' with
    | h_zero => simp
    | h_add M N hm hn => simp [mul_add, hm, hn]
    | h_std_basis i j z =>
      have h := g.map_smul z (single i j (1 : ℂ))
      rw [trace_mul_single]
      change g (single i j 1) * z = _
      simpa [Matrix.smul_single, mul_comm] using h.symm
  let R := (1/2 : ℝ) • (C + Cᴴ)
  refine ⟨R, ?_, ?_⟩
  · change Rᴴ = R
    simp [R, add_comm]
  · intro M hm
    have ht : (Cᴴ*M).trace = star ((C*M).trace) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hm.eq, trace_mul_comm]
    have hre : (g M).re = f M := Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) f M
    change (((1/2 : ℝ) • (C+Cᴴ))*M).trace = _
    rw [Matrix.smul_mul, trace_smul, add_mul, trace_add, ht, hC, ← hre, Complex.re_eq_add_conj]
    simp [Complex.real_smul, div_eq_inv_mul, mul_add]

private theorem exists_density_of_unital (f : Mat I →ₗ[ℝ] ℝ) (hf : ∀ M, |f M| ≤ ‖M‖)
    (h₁ : f 1 = 1) :
    ∃ R : Mat I, R.PosSemidef ∧ R.trace = 1 ∧
      ∀ M : Mat I, M.IsHermitian → (R*M).trace = (f M : ℂ) := by
  obtain ⟨R, hR, ht⟩ := exists_hermitian_trace f
  have hpos (M : Mat I) (hm : M.PosSemidef) : 0 ≤ f M := by
    let a := algebraMap ℝ (Mat I) ‖M‖
    have hlo : 0 ≤ a-M := sub_nonneg.mpr (IsSelfAdjoint.le_algebraMap_norm_self M hm.1)
    have hup : a-M ≤ a := sub_le_self _ hm.nonneg
    have hn := (CStarAlgebra.norm_le_iff_le_algebraMap (a-M) (norm_nonneg M) hlo).mpr hup
    have hb := ((le_abs_self _).trans (hf (a-M))).trans hn
    simpa [a, Algebra.algebraMap_eq_smul_one, h₁] using hb
  refine ⟨R, .of_dotProduct_mulVec_nonneg hR (fun x ↦ ?_), ?_, ht⟩
  · have hp := posSemidef_vecMulVec_self_star x
    have hp' : (0 : ℂ) ≤ (f (vecMulVec x (star x)) : ℝ) := by exact_mod_cast hpos _ hp
    rw [← ht _ hp.1, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at hp'
    exact hp'
  · simpa [h₁] using ht 1 isHermitian_one

private theorem mul_eq_zero_of_trace_zero {R S : Mat I} (hR : R.PosSemidef)
    (hS : S.PosSemidef) (ht : (R*S).trace = 0) : S*R = 0 := by
  obtain ⟨X, hx⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hR.nonneg
  obtain ⟨Y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  change R = X*Xᴴ at hx
  change S = Yᴴ*Y at hy
  subst R S
  have hzero : Y*X = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    calc
      _ = ((Xᴴ*Yᴴ*Y)*X).trace := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (X*(Xᴴ*Yᴴ*Y)).trace := trace_mul_comm _ _
      _ = 0 := by simpa only [Matrix.mul_assoc] using ht
  calc
    _ = Yᴴ * (Y*X) * Xᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hzero, mul_zero, zero_mul]

/-- A unital functional norming a Hermitian dilation is represented on Hermitian
matrices by a density supported on its top eigenspace. -/
theorem density_of_norming_dilation (C : Mat I) (f : Mat (I ⊕ I) →ₗ[ℝ] ℝ)
    (hf : ∀ M, |f M| ≤ ‖M‖) (h₁ : f 1 = 1) (hd : f (hermitianDilation C) = ‖C‖) :
    ∃ R : Mat (I ⊕ I), R.PosSemidef ∧ R.trace = 1 ∧
      hermitianDilation C * R = ‖C‖ • R ∧
      ∀ M : Mat (I ⊕ I), M.IsHermitian → (R*M).trace = (f M : ℂ) := by
  obtain ⟨R, hR, htr, hval⟩ := exists_density_of_unital f hf h₁
  let D := hermitianDilation C
  let a := algebraMap ℝ (Mat (I ⊕ I)) ‖C‖
  have hD : D.IsHermitian := hermitianDilation_isHermitian _
  have hs : (a-D).PosSemidef := by
    apply Matrix.le_iff.mp
    simpa only [a, ← show ‖D‖ = ‖C‖ from norm_hermitianDilation _] using
      IsSelfAdjoint.le_algebraMap_norm_self D (show IsSelfAdjoint D from hD)
  have ht : (R*(a-D)).trace = 0 := by
    rw [hval _ hs.1]
    rw [map_sub, show f D = ‖C‖ from hd]
    simp [a, Algebra.algebraMap_eq_smul_one, h₁]
  have hp := mul_eq_zero_of_trace_zero hR hs ht
  rw [sub_mul, sub_eq_zero] at hp
  refine ⟨R,hR,htr,?_,hval⟩
  change D*R = ‖C‖ • R
  simpa only [a, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul] using hp.symm

/-- A positive trace-one matrix is supported on the top eigenspace of the optimal
Hermitian dilation and annihilates all infinitesimal motions of both inputs. -/
theorem orbit_minimizer_density [Nonempty I] (A B : Mat I) (hmin : orbitDist A B = ‖A-B‖) :
    ∃ R : Mat (I ⊕ I), R.PosSemidef ∧ R.trace = 1 ∧
      hermitianDilation (A-B) * R = ‖A-B‖ • R ∧
      ∀ G H : Mat I, star G = -G → star H = -H →
        (R * hermitianDilation ((G*A-A*G) - (H*B-B*H))).trace = 0 := by
  obtain ⟨f,hf,h₁,hd,hz⟩ := orbit_minimizer_dilation_functional A B hmin
  obtain ⟨R,hR,htr,htop,hval⟩ := density_of_norming_dilation (A-B) f hf h₁ hd
  refine ⟨R,hR,htr,htop,fun G H hg hh ↦ ?_⟩
  rw [hval _ (hermitianDilation_isHermitian _), hz _ _ hg hh, Complex.ofReal_zero]

end UnitaryOrbitAmplification
