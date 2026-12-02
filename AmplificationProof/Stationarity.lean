/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Group.Quotient

/-! # First-order optimality at the one-copy orbit distance -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter Set NormedSpace
open scoped Matrix.Norms.L2Operator Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem norm_le_affine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (hd : HasDerivAt f v 0) (hm : ∀ᶠ t in 𝓝 0, ‖f 0‖ ≤ ‖f t‖) :
    ‖f 0‖ ≤ ‖f 0 + v‖ := by
  by_contra! h
  let c := (‖f 0‖ - ‖f 0 + v‖) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr h)
  have he := hd.isLittleO.def hc
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f t - f 0 - t • v‖ ≤ c * ‖t‖ :=
    (show ∀ᶠ t : ℝ in 𝓝 0, ‖f t - f 0 - t • v‖ ≤ c * ‖t‖ by
      simpa only [sub_zero] using he).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds zero_lt_one
  have hsmall := hpos.and (hlt.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, herr, ⟨ht, ht'⟩, hmin⟩ := (hev.and (hsmall.and (hm.filter_mono nhdsWithin_le_nhds))).exists
  have hconv : f 0 + t • v = (1-t) • f 0 + t • (f 0 + v) := by
    rw [smul_add, sub_smul, one_smul]; abel
  have hlin : ‖f 0 + t • v‖ ≤ (1-t)*‖f 0‖ + t*‖f 0 + v‖ := by
    rw [hconv]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos (sub_pos.mpr ht')] using
      norm_add_le ((1-t) • f 0) (t • (f 0 + v))
  have htriangle : ‖f t‖ ≤ ‖f t - f 0 - t • v‖ + ‖f 0 + t • v‖ := by
    calc
      _ = ‖(f t - f 0 - t • v) + (f 0 + t • v)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  rw [Real.norm_eq_abs, abs_of_pos ht] at herr
  dsimp [c] at herr
  nlinarith [mul_pos ht (sub_pos.mpr h)]

private noncomputable def orbitPath (A G : Mat I) (t : ℝ) : Mat I :=
  exp (t • G) * A * exp (t • (-G))

private theorem orbitPath_zero (A G : Mat I) : orbitPath A G 0 = A := by simp [orbitPath]

set_option backward.isDefEq.respectTransparency.types false in
private theorem orbitPath_deriv (A G : Mat I) :
    HasDerivAt (orbitPath A G) (G*A - A*G) 0 := by
  change HasDerivAt (fun t : ℝ ↦ exp (t • G) * A * exp (t • (-G))) _ 0
  simpa only [Pi.mul_def, zero_smul, exp_zero, one_mul, mul_one, mul_neg,
    sub_eq_add_neg, add_comm] using
    (((hasDerivAt_exp_smul_const G (0 : ℝ)).mul_const A).mul
      (hasDerivAt_exp_smul_const (-G) (0 : ℝ)))

private theorem orbitPath_conj (A G : Mat I) (hg : star G = -G) (t : ℝ) :
    ∃ U : unitaryGroup I ℂ, orbitPath A G t = Unitary.conjStarAlgAut ℂ _ U A := by
  let : NormedAlgebra ℚ (Mat I) := NormedAlgebra.restrictScalars ℚ ℂ (Mat I)
  have hmem : t • G ∈ skewAdjoint (Mat I) := by
    rw [skewAdjoint.mem_iff, star_smul, hg, star_trivial, smul_neg]
  refine ⟨⟨_, exp_mem_unitary_of_mem_skewAdjoint hmem⟩, ?_⟩
  simp [orbitPath, Unitary.conjStarAlgAut_apply, star_exp, hg]

/-- At an optimal relative position, the difference minimizes the norm on the affine
space obtained by moving each input in a tangent direction to its unitary orbit. -/
theorem orbit_minimizer_tangent_bound (A B : Mat I) (hmin : orbitDist A B = ‖A-B‖)
    (G H : Mat I) (hg : star G = -G) (hh : star H = -H) :
    ‖A-B‖ ≤ ‖(A-B) + ((G*A-A*G) - (H*B-B*H))‖ := by
  let f (t : ℝ) := orbitPath A G t - orbitPath B H t
  have h₀ : f 0 = A-B := by simp [f, orbitPath_zero]
  have hm (t : ℝ) : ‖f 0‖ ≤ ‖f t‖ := by
    rw [h₀, ← hmin]
    obtain ⟨U, hu⟩ := orbitPath_conj A G hg t
    obtain ⟨V, hv⟩ := orbitPath_conj B H hh t
    dsimp only [f]
    rw [hu, hv, ← orbitDist_conj A B U V]
    simpa using orbitDist_le (Unitary.conjStarAlgAut ℂ _ U A) (Unitary.conjStarAlgAut ℂ _ V B) 1
  have hd : HasDerivAt f ((G*A-A*G) - (H*B-B*H)) 0 :=
    (orbitPath_deriv A G).sub (orbitPath_deriv B H)
  simpa only [h₀] using norm_le_affine_deriv hd (Filter.Eventually.of_forall hm)

/-- Independent variations of the two inputs can be combined with both unitary orbits
at a local minimum of their joint distance. -/
theorem orbit_local_tangent_bound (A B X Y G H : Mat I) (hg : star G = -G)
    (hh : star H = -H) (hm : ∀ᶠ t : ℝ in 𝓝 0,
      ‖A-B‖ ≤ orbitDist (A+t • X) (B+t • Y)) :
    ‖A-B‖ ≤ ‖(A-B) + (((G*A-A*G) - (H*B-B*H)) + (X-Y))‖ := by
  let f (t : ℝ) := (orbitPath A G t - orbitPath B H t) +
    t • (orbitPath X G t - orbitPath Y H t)
  have h₀ : f 0 = A-B := by simp [f, orbitPath_zero]
  have he (A X G : Mat I) (t : ℝ) :
      orbitPath (A+t • X) G t = orbitPath A G t + t • orbitPath X G t := by
    simp [orbitPath, Matrix.mul_add, Matrix.add_mul]
  have hmin : ∀ᶠ t in 𝓝 0, ‖f 0‖ ≤ ‖f t‖ := by
    filter_upwards [hm] with t ht
    obtain ⟨U, hU⟩ := orbitPath_conj (A+t • X) G hg t
    obtain ⟨V, hV⟩ := orbitPath_conj (B+t • Y) H hh t
    rw [← orbitDist_conj _ _ U V] at ht
    have hb := ht.trans (orbitDist_le _ _ 1)
    rw [← hU, ← hV] at hb
    simp at hb
    rw [h₀]
    simpa only [f, he, smul_sub, add_sub_add_comm] using hb
  have ht := (hasDerivAt_id' (0 : ℝ)).smul ((orbitPath_deriv X G).sub (orbitPath_deriv Y H))
  have hd := ((orbitPath_deriv A G).sub (orbitPath_deriv B H)).add ht
  change HasDerivAt f _ 0 at hd
  simpa only [h₀, zero_smul, one_smul, Pi.sub_apply, orbitPath_zero, zero_add, add_zero] using
    norm_le_affine_deriv hd hmin

private def orbitTangent (A B : Mat I) : Submodule ℝ (Mat I) where
  carrier := {v | ∃ G H : Mat I, star G = -G ∧ star H = -H ∧
    (G*A-A*G) - (H*B-B*H) = v}
  zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨G, H, hg, hh, rfl⟩ ⟨G', H', hg', hh', rfl⟩
    refine ⟨G+G', H+H', by simp [hg, hg', add_comm], by simp [hh, hh', add_comm], ?_⟩
    simp only [add_mul, mul_add]
    abel
  smul_mem' := by
    rintro c _ ⟨G, H, hg, hh, rfl⟩
    exact ⟨c • G, c • H, by simp [hg], by simp [hh], by simp [smul_sub]⟩

private theorem exists_norming_annihilator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℝ E) (x : E) (h : ∀ w ∈ L, ‖x‖ ≤ ‖x+w‖) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ y, |f y| ≤ ‖y‖) ∧ f x = ‖x‖ ∧ ∀ w ∈ L, f w = 0 := by
  let q : E ⧸ L := Submodule.Quotient.mk x
  have hn : ‖q‖ = ‖x‖ := by
    apply le_antisymm (Submodule.Quotient.norm_mk_le L x)
    by_contra! hlt
    obtain ⟨z, hz, hz'⟩ := Submodule.Quotient.norm_mk_lt q (sub_pos.mpr hlt)
    have hzx := h (z-x) ((Submodule.Quotient.eq L).mp hz)
    rw [add_sub_cancel] at hzx
    linarith
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ q
  refine ⟨g.toLinearMap.comp L.mkQ, ?_, hx.trans (by simpa using hn), ?_⟩
  · intro y
    change ‖g (L.mkQ y)‖ ≤ ‖y‖
    calc
      _ ≤ ‖g‖ * ‖L.mkQ y‖ := g.le_opNorm _
      _ ≤ 1 * ‖L.mkQ y‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      _ ≤ ‖y‖ := by simpa using Submodule.Quotient.norm_mk_le L y
  · intro w hw
    change g (Submodule.Quotient.mk w) = 0
    rw [(Submodule.Quotient.mk_eq_zero L).mpr hw, map_zero]

/-- A single real linear functional norms the optimal difference and vanishes on
the tangent directions of both unitary orbits, including at a multiple top singular value. -/
theorem orbit_minimizer_functional (A B : Mat I) (hmin : orbitDist A B = ‖A-B‖) :
    ∃ f : Mat I →ₗ[ℝ] ℝ, (∀ M, |f M| ≤ ‖M‖) ∧ f (A-B) = ‖A-B‖ ∧
      ∀ G H : Mat I, star G = -G → star H = -H → f ((G*A-A*G) - (H*B-B*H)) = 0 := by
  have hb (w) (hw : w ∈ orbitTangent A B) : ‖A-B‖ ≤ ‖(A-B)+w‖ := by
    obtain ⟨G, H, hg, hh, rfl⟩ := hw
    exact orbit_minimizer_tangent_bound A B hmin G H hg hh
  obtain ⟨f, hf, hx, hz⟩ := exists_norming_annihilator _ _ hb
  exact ⟨f, hf, hx, fun G H hg hh ↦ hz _ ⟨G, H, hg, hh, rfl⟩⟩

/-- The self-adjoint dilation as a real linear map. -/
def hermitianDilation : Mat I →ₗ[ℝ] Mat (I ⊕ I) where
  toFun M := fromBlocks (0 : Mat I) M Mᴴ 0
  map_add' M N := by simp [fromBlocks_add]
  map_smul' c M := by simp [fromBlocks_smul]

omit [Fintype I] [DecidableEq I] in
theorem hermitianDilation_isHermitian (M : Mat I) : (hermitianDilation M).IsHermitian := by
  change (fromBlocks (0 : Mat I) M Mᴴ 0)ᴴ = _
  simp [hermitianDilation, fromBlocks_conjTranspose]

private theorem norm_one_add_dilation [Nonempty I] (M : Mat I) :
    ‖1 + hermitianDilation M‖ = 1 + ‖M‖ := by
  let D := hermitianDilation M
  have hn : ‖D‖ = ‖M‖ := norm_hermitianDilation M
  have hs : IsSelfAdjoint D := hermitianDilation_isHermitian M
  let J : Mat (I ⊕ I) := fromBlocks (1 : Mat I) 0 0 (-1 : Mat I)
  have hJ : J ∈ unitaryGroup (I ⊕ I) ℂ := by
    constructor <;> change _ * _ = (1 : Mat (I ⊕ I)) <;>
      simp [J, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  let U : unitaryGroup (I ⊕ I) ℂ := ⟨J, hJ⟩
  have hflip : Unitary.conjStarAlgAut ℝ _ U D = -D := by
    change J * fromBlocks (0 : Mat I) M Mᴴ 0 * Jᴴ = -fromBlocks 0 M Mᴴ 0
    simp [J, fromBlocks_neg, fromBlocks_multiply, fromBlocks_conjTranspose]
  have he : ‖D‖ ∈ spectrum ℝ D := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hs with h | h
    · exact h
    · rw [← AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℝ _ U) D, hflip, ← spectrum.neg_eq]
      exact h
  have hspec := spectrum.add_mem_add_iff (s := (1 : ℝ)) |>.mpr he
  have hlo := spectrum.norm_le_norm_of_mem hspec
  simp only [map_one, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖D‖ + 1)] at hlo
  change ‖1 + D‖ = 1 + ‖M‖
  rw [← hn]
  exact le_antisymm (by simpa using norm_add_le (1 : Mat (I ⊕ I)) D)
    (by simpa only [add_comm] using hlo)

/-- A norm minimum on an affine subspace gives a unital dilation functional
annihilating the full direction space. -/
theorem dilation_functional_of_affine_min [Nonempty I] (C : Mat I) (T : Submodule ℝ (Mat I))
    (hmin : ∀ w ∈ T, ‖C‖ ≤ ‖C+w‖) :
    ∃ f : Mat (I ⊕ I) →ₗ[ℝ] ℝ, (∀ M, |f M| ≤ ‖M‖) ∧ f 1 = 1 ∧
      f (hermitianDilation C) = ‖C‖ ∧ ∀ w ∈ T, f (hermitianDilation w) = 0 := by
  let L := T.map hermitianDilation
  let x : Mat (I ⊕ I) := 1 + hermitianDilation C
  have hb (w) (hw : w ∈ L) : ‖x‖ ≤ ‖x+w‖ := by
    obtain ⟨v, hv, rfl⟩ := hw
    dsimp only [x]
    rw [add_assoc, ← map_add, norm_one_add_dilation, norm_one_add_dilation]
    exact add_le_add_right (hmin v hv) 1
  obtain ⟨f, hf, hx, hz⟩ := exists_norming_annihilator _ _ hb
  change f (1 + hermitianDilation C) = _ at hx
  rw [map_add, show ‖x‖ = 1 + ‖C‖ from norm_one_add_dilation _] at hx
  have h₁ := (le_abs_self _).trans (hf 1)
  rw [norm_one] at h₁
  have hd := (le_abs_self _).trans (hf (hermitianDilation C))
  rw [show ‖hermitianDilation C‖ = _ from norm_hermitianDilation _] at hd
  exact ⟨f, hf, by linarith, by linarith, fun w hw ↦ hz _ ⟨w,hw,rfl⟩⟩

/-- The supporting functional for the dilation is unital and annihilates the same
orbit directions. Its value on the dilation is exactly the one-copy optimum. -/
theorem orbit_minimizer_dilation_functional [Nonempty I] (A B : Mat I)
    (hmin : orbitDist A B = ‖A-B‖) :
    ∃ f : Mat (I ⊕ I) →ₗ[ℝ] ℝ, (∀ M, |f M| ≤ ‖M‖) ∧ f 1 = 1 ∧
      f (hermitianDilation (A-B)) = ‖A-B‖ ∧ ∀ G H : Mat I, star G = -G → star H = -H →
      f (hermitianDilation ((G*A-A*G) - (H*B-B*H))) = 0 := by
  obtain ⟨f,hf,h₁,hd,hz⟩ := dilation_functional_of_affine_min (A-B) (orbitTangent A B) (by
    rintro _ ⟨G,H,hg,hh,rfl⟩
    exact orbit_minimizer_tangent_bound A B hmin G H hg hh)
  exact ⟨f,hf,h₁,hd,fun G H hg hh ↦ hz _ ⟨G,H,hg,hh,rfl⟩⟩

end UnitaryOrbitAmplification
