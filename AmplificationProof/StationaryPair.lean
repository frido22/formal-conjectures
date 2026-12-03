/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.TwoDimensionalContact
public import AmplificationProof.Interpolation

/-! # Amplification invariance from one full-support stationary singular-vector pair -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
private abbrev Spin := Fin 1 ⊕ Fin 1
private abbrev l : Spin := .inl 0
private abbrev v : Spin := .inr 0

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
/-- The image of a joint eigenvector satisfies the site kernel equation at the prescribed cutoff. -/
theorem frame_contact_mulVec_eq_zero {m : ℕ} (M : Mat I) (T : Matrix (Fin m ⊕ Fin m) I ℂ)
    (S : Mat (Fin m ⊕ Fin m)) (t : ℝ) (ht : S*T + frameAction M T = t • T)
    (z : ℂ) (u : I → ℂ) (hu : M *ᵥ u = z • u) (hu' : Mᴴ *ᵥ u = star z • u) :
    (shiftedSite S z t) *ᵥ (T *ᵥ u) = 0 := by
  have hp : z • spinUpper m + (z • spinUpper m)ᴴ = hermitianDilation (z • (1 : Mat (Fin m))) := by
    ext (i | i) (j | j) <;> simp [spinUpper, hermitianDilation, Matrix.conjTranspose_apply, Matrix.one_apply]
    split_ifs <;> simp_all
  have he := congrArg (fun W : Matrix (Fin m ⊕ Fin m) I ℂ ↦ W *ᵥ u) ht
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, smul_mulVec,
    frameAction_eigenvector M T hu hu'] at he
  rw [shiftedSite, hp, sub_mulVec, add_mulVec, he]
  apply sub_eq_zero.mpr
  ext i
  rw [scalar_apply, mulVec_diagonal]
  rfl

omit [DecidableEq I] [Nonempty I] in
/-- A nonzero frame image of a joint eigenvector gives a genuine root at the cutoff. -/
theorem det_of_frame_contact {m : ℕ} (M : Mat I) (T : Matrix (Fin m ⊕ Fin m) I ℂ)
    (S : Mat (Fin m ⊕ Fin m)) (t : ℝ) (ht : S*T + frameAction M T = t • T)
    (z : ℂ) (u : I → ℂ) (hu : M *ᵥ u = z • u) (hu' : Mᴴ *ᵥ u = star z • u) (hn : T *ᵥ u ≠ 0) :
    (shiftedSite S z t).det = 0 := by
  have hz := frame_contact_mulVec_eq_zero M T S t ht z u hu hu'
  by_contra hd
  exact hn ((mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)))
    (hz.trans (mulVec_zero _).symm))

omit [Nonempty I] in
/-- Either two rows span the auxiliary space or the singular-vector columns are proportional. -/
theorem right_inverse_or_proportional (X Y : Matrix I (Fin 1) ℂ) (i : I) (hi : Y i 0 ≠ 0) :
    (∃ R : Matrix I (Fin 1 ⊕ Fin 1) ℂ, fromRows Yᴴ Xᴴ * R = 1) ∨ ∃ c : ℂ, X = c • Y := by
  classical
  let c := X i 0 / Y i 0
  by_cases he : X = c • Y
  · exact Or.inr ⟨c, he⟩
  obtain ⟨j, hj⟩ : ∃ j, X j 0 ≠ c * Y j 0 := by
    by_contra! h
    apply he
    ext j k
    fin_cases k
    exact h j
  let T := fromRows Yᴴ Xᴴ
  let f : Spin → I := Sum.elim (fun _ ↦ i) (fun _ ↦ j)
  let W : Matrix I Spin ℂ := of fun k p ↦ if f p = k then 1 else 0
  have hW (p q) : (T*W) p q = T p (f q) := by simp [W, Matrix.mul_apply]
  have hd : (T*W).det ≠ 0 := by
    rw [← det_submatrix_equiv_self finSumFinEquiv.symm (T*W), det_fin_two]
    change (T*W) l l * (T*W) v v - (T*W) l v * (T*W) v l ≠ 0
    simp only [hW]
    change star (Y i 0) * star (X j 0) - star (Y j 0) * star (X i 0) ≠ 0
    have hn : Y i 0 * X j 0 - Y j 0 * X i 0 ≠ 0 := by
      intro h
      apply hj
      dsimp [c]
      field_simp [hi]
      linear_combination h
    simpa [map_sub, map_mul] using (map_ne_zero (starRingEnd ℂ)).mpr hn
  exact Or.inl ⟨W*(T*W)⁻¹, by
    change T*(W*(T*W)⁻¹) = 1
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]⟩

end UnitaryOrbitAmplification
