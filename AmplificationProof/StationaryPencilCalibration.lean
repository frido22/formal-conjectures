/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import AmplificationProof.LBorderInertia

/-! # Calibration of a stationary pencil near simple site contacts -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Module Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology

local notation "Mat" J:arg => Matrix J J ℂ

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- If no nonzero reference eigenvalue can cross zero and the perturbed
rank cannot increase, the two inertia counts are unchanged. -/
theorem inertia_eq_of_nonzero_gap_of_rank_le [Nonempty J] (X Y : Mat J)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hr : Y.rank≤X.rank)
    (gap : ∀ j, hX.eigenvalues j≠0 → ‖Y-X‖ < |hX.eigenvalues j|) :
    negativeCount Y=negativeCount X ∧ nonpositiveCount Y=nonpositiveCount X := by
  classical
  let x := hX.eigenvalues
  let y := hY.eigenvalues
  have clos (j : J) : |y j-x j| ≤ ‖Y-X‖ := by
    have h := abs_eigenvalue_sub_le_orbitDist Y X hY hX
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card J))).symm j)
    exact h.trans (by simpa using orbitDist_le Y X 1)
  have signs (j : J) : (x j<0 → y j<0) ∧ (0<x j → 0<y j) := by
    constructor
    · intro neg
      have g := gap j neg.ne
      change ‖Y-X‖ < |x j| at g
      rw [abs_of_neg neg] at g
      linarith [(abs_le.mp (clos j)).2]
    · intro pos
      have g := gap j pos.ne'
      change ‖Y-X‖ < |x j| at g
      rw [abs_of_pos pos] at g
      linarith [(abs_le.mp (clos j)).1]
  let s := Finset.univ.filter fun j ↦ x j≠0
  let t := Finset.univ.filter fun j ↦ y j≠0
  have sub : s⊆t := by
    intro j hj
    have nz := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne nz with hn|hp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((signs j).1 hn).ne⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((signs j).2 hp).ne'⟩
  have same : s=t := Finset.eq_of_subset_of_card_le sub (by
    simpa only [s,t,hX.rank_eq_card_non_zero_eigs,hY.rank_eq_card_non_zero_eigs,Fintype.card_subtype] using hr)
  have strict (j : J) : y j<0 ↔ x j<0 := by
    refine ⟨fun hy ↦ ?_,(signs j).1⟩
    have ht : j∈t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.ne⟩
    have hx := (Finset.mem_filter.mp (same ▸ ht : j∈s)).2
    exact lt_of_not_ge (fun hp ↦ ((signs j).2 (lt_of_le_of_ne hp (Ne.symm hx))).asymm hy)
  have weak (j : J) : y j≤0 ↔ x j≤0 := by
    refine ⟨fun hy ↦ le_of_not_gt (fun hp ↦ hy.not_gt ((signs j).2 hp)),fun hx ↦ ?_⟩
    rcases lt_or_eq_of_le hx with hn|hz
    · exact ((signs j).1 hn).le
    · have hs : j∉s := by simp [s,hz]
      rw [same] at hs
      have z : y j=0 := by simpa [t] using hs
      exact z.le
  constructor
  · simp only [negativeCount,hY.roots_charpoly_eq_eigenvalues,hX.roots_charpoly_eq_eigenvalues,
      Multiset.countP_map,Function.comp_apply]
    change (Finset.univ.filter fun j ↦ y j<0).card=(Finset.univ.filter fun j ↦ x j<0).card
    simp only [strict]
  · simp only [nonpositiveCount,hY.roots_charpoly_eq_eigenvalues,hX.roots_charpoly_eq_eigenvalues,
      Multiset.countP_map,Function.comp_apply]
    change (Finset.univ.filter fun j ↦ y j≤0).card=(Finset.univ.filter fun j ↦ x j≤0).card
    simp only [weak]

/-- The negative and nonpositive counts are locally constant on matrices of
rank at most the reference rank, in every finite dimension. -/
theorem exists_inertia_radius [Nonempty J] (X : Mat J) (hX : X.IsHermitian) :
    ∃ ε : ℝ, 0<ε ∧ ∀ Y : Mat J, Y.IsHermitian → Y.rank≤X.rank → ‖Y-X‖<ε →
      negativeCount Y=negativeCount X ∧ nonpositiveCount Y=nonpositiveCount X := by
  classical
  let f (j : J) := if hX.eigenvalues j=0 then 1 else |hX.eigenvalues j|
  have pos (j : J) : 0<f j := by
    by_cases e : hX.eigenvalues j=0 <;> simp [f,e,abs_pos]
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f j,pos j,fun Y hY hr h ↦ inertia_eq_of_nonzero_gap_of_rank_le X Y hX hY hr ?_⟩
  intro i ne
  simpa only [f,ite_eq_right ne] using h.trans_le (least i (Finset.mem_univ i))

/-- A monotone pair can have a strict-to-weak count surplus no greater than
the dimension of its common kernel. -/
theorem monotone_inertia_common_kernel_bound [Nonempty J] (X Y : Mat J)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (ordered : (Y-X).PosSemidef) :
    nonpositiveCount Y ≤ negativeCount X+
      finrank ℂ (X.mulVecLin.ker ⊓ Y.mulVecLin.ker : Submodule ℂ (J → ℂ)) := by
  obtain ⟨ε,hε,stable⟩ := exists_inertia_radius X hX
  let E := Xᴴ*X
  let t := ε/(‖E‖+1)
  have ht : 0<t := div_pos hε (by positivity)
  let Z := X - t • E
  have hE : E.PosSemidef := posSemidef_conjTranspose_mul_self X
  have hF : (t • E).PosSemidef := hE.smul ht.le
  have hZ : Z.IsHermitian := hX.sub hF.isHermitian
  have zr : Z.rank≤X.rank := by
    have f : Z=(1-t • Xᴴ)*X := by simp [Z,E,Matrix.sub_mul]
    rw [f]
    exact rank_mul_le_right ..
  have zn : ‖Z-X‖<ε := by
    rw [show Z-X=-(t • E) by dsimp only [Z]; abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    change ε/(‖E‖+1)*‖E‖<ε
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have same := (stable Z hZ zr zn).1
  let D := Y-Z
  have ds : D=(Y-X)+t • E := by dsimp only [D,Z]; abel
  have hD : D.PosSemidef := ds ▸ ordered.add hF
  have ker : D.mulVecLin.ker ≤ X.mulVecLin.ker ⊓ Y.mulVecLin.ker := by
    intro v hv
    change D*ᵥv=0 at hv
    have sum := congrArg (star v ⬝ᵥ ·) hv
    simp only [ds,add_mulVec,dotProduct_add,dotProduct_zero] at sum
    obtain ⟨hd,hf⟩ := (add_eq_zero_iff_of_nonneg (ordered.dotProduct_mulVec_nonneg v)
      (hF.dotProduct_mulVec_nonneg v)).mp sum
    have hex := hF.dotProduct_mulVec_zero_iff.mp hf
    rw [smul_mulVec,smul_eq_zero] at hex
    have xz := (conjTranspose_mul_self_mulVec_eq_zero X v).mp (hex.resolve_left ht.ne')
    have yz := ordered.dotProduct_mulVec_zero_iff.mp hd
    simp only [sub_mulVec,xz,sub_zero] at yz
    exact ⟨xz,yz⟩
  have dk := Submodule.finrank_mono ker
  have dneg : negativeCount D=0 := by
    rw [negativeCount,hD.isHermitian.roots_charpoly_eq_eigenvalues,Multiset.countP_map]
    change (Finset.univ.filter fun j ↦ hD.isHermitian.eigenvalues j<0).card=0
    simp [fun j ↦ not_lt.mpr (hD.eigenvalues_nonneg j)]
  have dt := negativeCount_neg_add_nonpositiveCount D hD.isHermitian
  have wk := weak_count_add_nullity D hD.isHermitian
  have hb := nonpositiveCount_le_negativeCount_add Y Z hY hZ
  rw [show Z-Y= -D by dsimp only [D]; abel,same] at hb
  omega

end UnitaryOrbitAmplification
