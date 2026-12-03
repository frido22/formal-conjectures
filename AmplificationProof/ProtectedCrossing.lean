/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ProtectedPivot

/-! # A controlled eigenvalue crossing perpendicular to a protected hyperplane -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Perturb only the top block of a site, keeping a prescribed kernel vector
in the hyperplane. In the remaining scalar coordinate both counts have one
explicit jump. The perturbation is uniformly small for every scalar change. -/
theorem exists_protected_crossing (M : Mat (J ⊕ Unit)) (hM : M.IsHermitian)
    (v : Matrix J Unit ℂ) (hv : v ≠ 0) (hker : M * fromRows v (0 : Mat Unit) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Mat (J ⊕ Unit)) (h : ℕ) (r : ℝ), E.IsHermitian ∧ ‖E‖ < ε ∧ ∀ x : ℝ,
      let Z := M + E + fromBlocks (0 : Mat J) 0 0 (diagonal fun _ : Unit ↦ (x : ℂ))
      negativeCount Z = h + (if x < r then 1 else 0) ∧
      nonpositiveCount Z = h + 1 + (if x ≤ r then 1 else 0) := by
  let A := M.toBlocks₁₁
  let g := M.toBlocks₁₂
  let b := (M.toBlocks₂₂ () ()).re
  have ha : A.IsHermitian := hM.submatrix Sum.inl
  have he : M.toBlocks₂₂ = diagonal fun _ : Unit ↦ (b : ℂ) := by
    have hh : M.toBlocks₂₂.IsHermitian := hM.submatrix Sum.inr
    obtain ⟨s, hs⟩ := RCLike.conj_eq_iff_real.mp (hh.apply () ())
    ext ⟨⟩ ⟨⟩
    simp [b, hs]
  have hM' : M = fromBlocks A g gᴴ (diagonal fun _ : Unit ↦ (b : ℂ)) := by
    rw [← he]
    ext (i | i) (j | j) <;> first | rfl | exact (hM.apply _ _).symm
  rw [hM', fromBlocks_mul_fromRows] at hker
  have hA : A*v = 0 := by
    simpa only [toRows₁_fromRows, Matrix.mul_zero, add_zero, show (0 : Matrix (J ⊕ Unit) Unit ℂ).toRows₁ = 0 from rfl] using congrArg toRows₁ hker
  have hg : vᴴ*g = 0 := by
    have h : gᴴ*v = 0 := by
      simpa only [toRows₂_fromRows, Matrix.mul_zero, add_zero, show (0 : Matrix (J ⊕ Unit) Unit ℂ).toRows₂ = 0 from rfl] using congrArg toRows₂ hker
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using congrArg conjTranspose h
  obtain ⟨C, L, hC, _, hL, hk, hdist⟩ := exists_protected_pivot A ha v g hv hA hg hε
  let E := fromBlocks (C-A) (0 : Matrix J Unit ℂ) 0 (0 : Mat Unit)
  have hE : E.IsHermitian := (hC.sub ha).fromBlocks (by simp) isHermitian_zero
  refine ⟨E, negativeCount C, ((Lᴴ*C*L) () ()).re - b, hE, hdist, fun x ↦ ?_⟩
  have hZ : M + E + fromBlocks (0 : Mat J) 0 0 (diagonal fun _ : Unit ↦ (x : ℂ)) =
      fromBlocks C g gᴴ (diagonal fun _ : Unit ↦ ((b+x : ℝ) : ℂ)) := by
    rw [hM']
    simp only [E, fromBlocks_add, add_zero, Complex.ofReal_add, diagonal_add]
    congr 1
    abel
  dsimp only
  rw [hZ]
  obtain ⟨h₁, h₂⟩ := hyperplane_pivot_counts C hC g L hL b x
  exact ⟨h₁, by simpa only [nonpositiveCount_of_protected_kernel C hC v hv hk] using h₂⟩

end UnitaryOrbitAmplification
