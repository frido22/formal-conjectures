/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Pencil
public import Mathlib.Algebra.Order.Group.Multiset

/-! # A site-by-site criterion for a pencil to separate a radius -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Count the eigenvalues of the small Hermitian matrix at a single spectral site,
with multiplicities. -/
noncomputable def siteCount {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (z : ℂ)
    (p : ℝ → Prop) [DecidablePred p] : ℕ :=
  (S + (z • spinUpper m + (z • spinUpper m)ᴴ)).charpoly.roots.countP (fun w ↦ p w.re)

/-- The site matrix shifted by the cutoff at which negative inertia is measured. -/
noncomputable def shiftedSite {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (z : ℂ) (t : ℝ) :=
  S + (z • spinUpper m + (z • spinUpper m)ᴴ) - scalar _ (t : ℂ)

/-- A real cutoff shift preserves Hermiticity of the site. -/
theorem shiftedSite_hermitian {m : ℕ} {S : Mat (Fin m ⊕ Fin m)} (hS : S.IsHermitian)
    (z : ℂ) (t : ℝ) : (shiftedSite S z t).IsHermitian := by
  apply (hS.add (isHermitian_add_transpose_self _)).sub
  rw [scalar_apply, isHermitian_diagonal_iff]
  simp [IsSelfAdjoint]

private theorem eigenvalue_count {A : Mat I} (hA : A.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i ↦ p (hA.eigenvalues₀ i)).card =
      A.charpoly.roots.countP (fun w ↦ p w.re) := by
  rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.countP_map]
  rfl

/-- A count on the entire diagonal-input pencil is the sum of its site counts. -/
theorem pencil_site_counts {m : ℕ} (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S)
    (a : I → ℂ) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i ↦ p ((IsHermitian.eigenvalues₀ (hermitianPencil_selfAdjoint S hS (diagonal a))) i)).card =
      ∑ j, siteCount S (a j) p := by
  refine (eigenvalue_count (A := hermitianPencil S (diagonal a))
    (hermitianPencil_selfAdjoint S hS _) p).trans ?_
  rw [charpoly_hermitianPencil_diagonal, Polynomial.roots_prod]
  · exact map_sum (Multiset.countPAddMonoidHom (fun w : ℂ ↦ p w.re)) _ _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Matrix.charpoly_monic _ |>.ne_zero

end UnitaryOrbitAmplification
