/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.IrreducibleFourWeights
public import AmplificationProof.RadicalFourCyclic
public import AmplificationProof.RadicalFourNoMatching

/-! # A strict gap for every proper splitting of the radical four-site example -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic IrreducibleFourExample IrreducibleFourExample.PencilData
open scoped Matrix.Norms.L2Operator

private def source : Four → ℚ × ℚ := ![(107/256,7/32),(101/256,67/256),(-17/256,27/256),(1/4,127/256)]
private def target (i : Four) : ℚ × ℚ := (approxRe i,approxIm i)
private def siteOf (x : ℚ × ℚ) := qsite x.1 x.2

private theorem input_repr (i : Four) : inputSite i=siteOf (source i) := by
  fin_cases i <;> apply Complex.ext <;> norm_num [inputSite,rawSites,rat,source,siteOf,qsite,cons_val_two,cons_val_three]

private theorem target_repr (i : Four) : approxOutput i=siteOf (target i) := approxOutput_apply i

private def cutoff : ℚ := 4000039/4000000
private def pencil (s : Bool) := seed s - diagonal (fun _ ↦ (883/200000000 : ℚ))
private def sqDist (x y : ℚ × ℚ) : ℚ := (x.1-y.1)^2+(x.2-y.2)^2

private theorem sqDist_eq (x y : ℚ × ℚ) : ‖siteOf x-siteOf y‖^2 = (sqDist x y : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [siteOf,qsite,sqDist,pow_two]

private theorem dist_ge {x y : ℚ × ℚ} {r : ℚ} (pos : 0 ≤ r) (h : r^2 ≤ sqDist x y) :
    (r : ℝ) ≤ ‖siteOf x-siteOf y‖ := by
  apply (sq_le_sq₀ (by exact_mod_cast pos) (norm_nonneg _)).mp
  rw [sqDist_eq]
  exact_mod_cast h

private theorem dist_le {x y : ℚ × ℚ} {r : ℚ} (pos : 0 ≤ r) (h : sqDist x y ≤ r^2) :
    ‖siteOf x-siteOf y‖ ≤ (r : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast pos)).mp
  rw [sqDist_eq]
  exact_mod_cast h

private def center (u : Four) : ℚ × ℚ := if u=1 then (-7/8,-3/8) else (-7/5,-5/8)
private def diskRadius (u : Four) : ℚ := if u=1 then 211/500 else 2003/2000

private theorem bounds : MultiplicityBounds inputSite approxOutput (cutoff : ℝ) where
  far i hi j hj := by
    have check : ∀ i j : Four, i=2 ∨ 2≤j ∨ cutoff^2 ≤ sqDist (source i) (target j) := by decide +kernel
    rw [input_repr,target_repr]
    exact dist_ge (by decide +kernel) (((check i j).resolve_left hi).resolve_left hj.not_ge)
  disks u hu := by
    have check : ∀ u : Four, (0 ≤ diskRadius u ∧
        sqDist (target 0) (center u) ≤ (diskRadius u)^2 ∧ sqDist (target 1) (center u) ≤ (diskRadius u)^2) ∧
      (u=1 ∨ u=3 → ∀ i : Four, i=2 ∨ i=u ∨ (diskRadius u+cutoff)^2 ≤ sqDist (source i) (center u)) := by
      decide +kernel
    obtain ⟨⟨pos,first,second⟩,outside⟩ := check u
    refine ⟨siteOf (center u),diskRadius u,by exact_mod_cast pos,?_,?_,?_⟩
    · rw [target_repr]; exact dist_le pos first
    · rw [target_repr]; exact dist_le pos second
    · intro i hi hj
      rw [input_repr,← Rat.cast_add]
      exact dist_ge (add_nonneg pos (by decide +kernel)) (((outside hu i).resolve_left hi).resolve_left hj)
  pencils f g fit s := by
    apply multiplicity_pencils_of_pivots pencil (fun s ↦ by simp [pencil,seed_symmetric]) inputSite approxOutput source target cutoff input_repr target_repr _ f g fit s
    intro s i
    cases s <;> fin_cases i <;> decide +kernel

/-- Four spectral sites in a unitary diagonalization of the concrete matrix, ordered
by their isolating disks. -/
theorem exists_ordered_diagonalization :
    ∃ (b : Four → ℂ) (U : unitaryGroup Four ℂ), B=Unitary.conjStarAlgAut ℂ _ U (diagonal b) ∧
      ∀ i, ‖b i-approxOutput i‖ < (1/10^10 : ℝ) := by
  obtain ⟨b,U,hb⟩ := Matrix.exists_unitary_diagonal_of_normal B B_normal
  obtain ⟨σ,hσ⟩ := output_disk_order b U hb
  let V := reindexUnitaryTrial (Equiv.refl _) σ U
  refine ⟨b ∘ σ,V,hb.trans ?_,hσ⟩
  change U.val*diagonal b*U.valᴴ=V.val*diagonal (b ∘ σ)*V.valᴴ
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [mul_diagonal,conjTranspose_apply]
  exact (Equiv.sum_comp σ (fun l ↦ U.val i l*b l*star (U.val j l))).symm

/-- The verified proper-block gap after subtracting the spectral enclosure radius. -/
noncomputable def blockCutoff : ℝ := 10000097499/10000000000

private theorem center_trial {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℂ) (g : I → Four)
    (b : Four → ℂ) (close : ∀ i, ‖b i-approxOutput i‖ < (1/10^10 : ℝ)) (U : unitaryGroup I ℂ) :
    ‖spectralResidual a (approxOutput ∘ g) U.val‖ < ‖spectralResidual a (b ∘ g) U.val‖ + 1/10^10 := by
  have err : ‖approxOutput ∘ g - b ∘ g‖ < (1/10^10 : ℝ) :=
    (pi_norm_lt_iff (by norm_num)).mpr fun i ↦ (norm_sub_rev _ _).trans_lt (close (g i))
  have form : spectralResidual a (approxOutput ∘ g) U.val =
      spectralResidual a (b ∘ g) U.val + (diagonal (approxOutput ∘ g)-diagonal (b ∘ g))*U.val := by
    simp only [spectralResidual_eq,Matrix.sub_mul]
    abel
  have tri := norm_add_le (spectralResidual a (b ∘ g) U.val) ((diagonal (approxOutput ∘ g)-diagonal (b ∘ g))*U.val)
  rw [← form,CStarRing.norm_mul_coe_unitary,diagonal_sub,l2_opNorm_diagonal] at tri
  exact tri.trans_lt (add_lt_add_of_le_of_lt (le_refl _) err)

/-- Uniform strict lower bound for every reducible one-copy alignment in the ordered eigenbases. -/
theorem block_gap (b : Four → ℂ) (close : ∀ i, ‖b i-approxOutput i‖ < (1/10^10 : ℝ))
    (U : unitaryGroup Four ℂ) (cut : HasProperSiteBlock U) : blockCutoff < ‖spectralResidual inputSite b U.val‖ := by
  have tri : ‖spectralResidual inputSite approxOutput U.val‖ < ‖spectralResidual inputSite b U.val‖+1/10^10 :=
    center_trial inputSite id b close U
  linarith only [bounds.block_lower U cut,tri,show blockCutoff+(1/10^10 : ℝ)=(cutoff:ℝ) by norm_num [blockCutoff,cutoff]]

/-- Every alignment of the actual pair costing at most 1.0000097499 has scalar
joint commutant. In particular this holds for every minimizing alignment. -/
theorem all_near_minimizers_irreducible (V : unitaryGroup Four ℂ)
    (fit : ‖A-V.valᴴ*B*V.val‖ ≤ blockCutoff) (M : Mat) (ha : Commute M A)
    (hb : Commute M (V.valᴴ*B*V.val)) : ∃ c : ℂ, M=c • 1 := by
  obtain ⟨b,U,diagonalizes,close⟩ := exists_ordered_diagonalization
  let W := star U*V
  have form : W.valᴴ * diagonal b * W.val=V.valᴴ*B*V.val := by
    change (U.valᴴ*V.val)ᴴ * diagonal b * (U.valᴴ*V.val)=V.valᴴ*B*V.val
    rw [diagonalizes,Unitary.conjStarAlgAut_apply,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
  have trial : ‖spectralResidual inputSite b W.val‖ ≤ blockCutoff := by
    rw [spectralResidual_eq,norm_intertwiner,Matrix.star_eq_conjTranspose,form,← A_eq_diagonal_inputSite]
    exact fit
  have simple : Function.Injective inputSite := by
    intro i j he
    have re := congrArg Complex.re he
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [inputSite,rawSites,rat,cons_val_two,cons_val_three] at re
  apply four_site_scalar_commutant inputSite b simple (output_sites_injective b U diagonalizes) W
    (fun cut ↦ trial.not_gt (block_gap b close W cut)) M
  · rwa [← A_eq_diagonal_inputSite]
  · rwa [form]

end UnitaryOrbitAmplification.RadicalFourExample
