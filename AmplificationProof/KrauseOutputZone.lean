/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Krause
public import AmplificationProof.Separation

/-! # Output sites for the sharp Krause pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.Krause

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

private abbrev ZoneSpin := Fin 2 ⊕ Fin 2

private def outputVector : ZoneSpin → ℂ :=
  Sum.elim ![1,-Complex.I] ![1,Complex.I]

private theorem seed_blocks :
    S = fromBlocks
      !![6, -4*(Real.sqrt 3 : ℂ)-6*Complex.I; -4*(Real.sqrt 3 : ℂ)+6*Complex.I,-18]
      !![-24,12*Complex.I;12*Complex.I,0]
      !![-24,-12*Complex.I;-12*Complex.I,0]
      !![6,-4*(Real.sqrt 3 : ℂ)+6*Complex.I; -4*(Real.sqrt 3 : ℂ)-6*Complex.I,-18] := by
  rw [seed_coordinates]
  ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl

private theorem outputVector_action (y : ℂ) :
    shiftedSite S y (-36) *ᵥ outputVector =
      Sum.elim ![y+sites 2,Complex.I*(y+sites 2)]
        ![star (y+sites 2),-Complex.I*star (y+sites 2)] := by
  rw [show sites 2=4*(Real.sqrt 3 : ℂ)*Complex.I from rfl]
  ext (i|i) <;> fin_cases i <;>
    norm_num [shiftedSite,seed_blocks,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,
      Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,outputVector,spinUpper,
      Matrix.conjTranspose_apply,Complex.star_def,if_neg Sum.inl_ne_inr,if_neg Sum.inr_ne_inl] <;>
    ring_nf <;> (try simp only [Complex.I_sq]; ring)

private theorem outputVector_zero_form (y : ℂ) :
    star outputVector ⬝ᵥ (shiftedSite S y (-36) *ᵥ outputVector) = 0 := by
  rw [outputVector_action]
  simp [dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,outputVector]
  ring_nf
  simp [Complex.I_sq]

private theorem no_nonpositive_eigenvalues {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots.countP (fun w ↦ w.re≤0)=0 ↔ A.PosDef := by
  rw [hA.posDef_iff_eigenvalues_pos,hA.roots_charpoly_eq_eigenvalues,Multiset.countP_eq_zero]
  simp

private theorem no_negative_eigenvalues {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℂ} (hA : A.IsHermitian) :
    A.charpoly.roots.countP (fun w ↦ w.re<0)=0 ↔ A.PosSemidef := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg,hA.roots_charpoly_eq_eigenvalues,Multiset.countP_eq_zero]
  simp
  rfl

private theorem output_count_zero (y : ℂ) :
    (siteCount S y (· ≤ (-36 : ℝ))=0 ↔ (shiftedSite S y (-36)).PosDef) ∧
    (siteCount S y (· < (-36 : ℝ))=0 ↔ (shiftedSite S y (-36)).PosSemidef) := by
  have hH := shiftedSite_hermitian hS y (-36)
  have shift (p : ℝ → Prop) [DecidablePred p] :
      (shiftedSite S y (-36)).charpoly.roots.countP (fun w ↦ p w.re) =
        siteCount S y (fun x ↦ p (x-(-36))) := by
    rw [shiftedSite,charpoly_sub_scalar]
    have h (f : Polynomial ℂ) := Polynomial.roots_comp_C_mul_X_add_C f 1 ((-36 : ℝ) : ℂ) isUnit_one
    simp only [map_one,one_mul,Ring.inverse_one] at h
    rw [h,Multiset.countP_map]
    simp [siteCount,Multiset.countP_eq_card_filter]
  have hp := shift (· ≤ 0)
  have hn := shift (· < 0)
  simp only [sub_nonpos,sub_neg] at hp hn
  rw [← hp,← hn]
  exact ⟨no_nonpositive_eigenvalues hH,no_negative_eigenvalues hH⟩

/-- Every output site contributes an eigenvalue at most `-36` to the Krause pencil. -/
theorem output_site_count_one_le (y : ℂ) : 1 ≤ siteCount S y (· ≤ (-36 : ℝ)) := by
  by_contra! h
  have hpd := (output_count_zero y).1.mp (by omega)
  have hv : outputVector ≠ 0 := fun h ↦ by
    have he := congrFun h (.inl 0)
    norm_num [outputVector] at he
  have hpos := hpd.dotProduct_mulVec_pos hv
  rw [outputVector_zero_form] at hpos
  exact lt_irrefl _ hpos

/-- Unless the fixed isotropic vector is in the kernel, the output eigenvalue is strictly below `-36`. -/
theorem output_strict_count_of_ne (y : ℂ) (hy : y≠-sites 2) :
    1 ≤ siteCount S y (· < (-36 : ℝ)) := by
  by_contra! h
  have hps := (output_count_zero y).2.mp (by omega)
  have hv := (hps.dotProduct_mulVec_zero_iff outputVector).mp (outputVector_zero_form y)
  have he := congrFun hv (.inl 0)
  rw [outputVector_action] at he
  exact hy (eq_neg_of_add_eq_zero_left he)

end UnitaryOrbitAmplification.Krause
