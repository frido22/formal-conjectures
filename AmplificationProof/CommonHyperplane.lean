/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ProtectedCrossing
public import AmplificationProof.HyperplaneCoordinates
public import AmplificationProof.FourDimensionalContact
public import AmplificationProof.SpinInertia
public import AmplificationProof.PerturbedSiteBound

/-! # An all-copy lower bound from contacts in a common three-plane -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix HyperplaneCoordinates
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- A shared hyperplane contact admits a perturbation with one moving eigenvalue. -/
theorem site_crossing_in_plane (W : Matrix Spin Plane ℂ) (h₁ : Wᴴ*W = 1) (h₂ : W*Wᴴ = 1)
    (S : Mat Spin) (hS : S.IsHermitian) (z : ℂ) (t : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hc : ∃ v : Matrix Spin Unit ℂ, v ≠ 0 ∧ shiftedSite S z t * v = 0 ∧ (Wᴴ*v).toRows₂ = 0) :
    ∃ (F : Mat Spin) (k : ℕ) (r : ℝ), F.IsHermitian ∧ ‖F‖ < ε ∧ ∀ x : ℝ,
      let Z := shiftedSite (update W S x) z t + F
      negativeCount Z = k + (if x < r then 1 else 0) ∧
      nonpositiveCount Z = k + 1 + (if x ≤ r then 1 else 0) := by
  let C := site W S z t
  obtain ⟨v, hv, hm, hp⟩ := hc
  obtain ⟨u, hu, ha, hg⟩ := pivot_contact W h₂ _ v hv hm hp
  change C.toBlocks₁₁*u = 0 at ha
  change C.toBlocks₂₁*u = 0 at hg
  have hker : C * fromRows u (0 : Mat Unit) = 0 := by
    conv_lhs => rw [← C.fromBlocks_toBlocks, fromBlocks_mul_fromRows]
    change fromRows (C.toBlocks₁₁*u + C.toBlocks₁₂*0) (C.toBlocks₂₁*u + C.toBlocks₂₂*0) = _
    simpa only [Matrix.mul_zero, add_zero, ha, hg] using
      (show fromRows (0 : Matrix (Fin 3) Unit ℂ) (0 : Mat Unit) = 0 by ext (i|i) j <;> rfl)
  obtain ⟨E, k, r, hE, he, hprofile⟩ := exists_protected_crossing C (site_hermitian W hS z t) u hu hker hε
  refine ⟨lift W E, k, r, lift_hermitian W hE, (norm_lift W h₁ E).trans_lt he, fun x ↦ ?_⟩
  have hZ : shiftedSite (update W S x) z t + lift W E = lift W (C+E+last x) := by
    rw [show C+E+last x = (C+last x)+E by abel, lift_add, lift_site_add_last W h₂]
  dsimp only
  rw [hZ, negativeCount_lift W h₁, nonpositiveCount_lift W h₁]
  exact hprofile x

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- If all sites have a kernel vector in the same three-plane of a four-dimensional
auxiliary space, a strictly far deficient rectangle gives the cutoff gap as a
lower bound for every amplification. Repeated crossing parameters are allowed. -/
theorem four_dimensional_contact_rectangle (a b : I → ℂ) (s t : Finset I)
    (hsz : Fintype.card I < s.card+t.card) (ha : Function.Injective a) (hb : Function.Injective b)
    (lo hi : ℝ) (hfar : ∀ i ∈ s, ∀ j ∈ t, |hi-lo| < ‖a i-b j‖)
    (S : Mat Spin) (hS : S.IsHermitian) (W : Matrix Spin Plane ℂ) (h₁ : Wᴴ*W = 1) (h₂ : W*Wᴴ = 1)
    (hA : ∀ i, ∃ v : Matrix Spin Unit ℂ, v ≠ 0 ∧ shiftedSite S (a i) hi*v = 0 ∧ (Wᴴ*v).toRows₂ = 0)
    (hB : ∀ j, ∃ v : Matrix Spin Unit ℂ, v ≠ 0 ∧ shiftedSite S (b j) lo*v = 0 ∧ (Wᴴ*v).toRows₂ = 0)
    (k : ℕ) [NeZero k] :
    hi-lo ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  apply amplified_lower_bound_of_vanishing_site_errors a b lo hi _ k
  intro ε hε
  obtain ⟨η, hη, hAA, hBB, hAB⟩ := exists_uniform_spin_margin a b s t lo hi ha hb hfar
  let δ := min η ε
  have hδ : 0 < δ := lt_min hη hε
  choose E p r hE hnE hx using fun i ↦ site_crossing_in_plane W h₁ h₂ S hS (a i) hi δ hδ (hA i)
  choose F q u hF hnF hy using fun j ↦ site_crossing_in_plane W h₁ h₂ S hS (b j) lo δ hδ (hB j)
  let A i x := shiftedSite (update W S x) (a i) hi + E i
  let B j x := shiftedSite (update W S x) (b j) lo + F j
  have hermA i x : (A i x).IsHermitian := (shiftedSite_hermitian (update_hermitian W hS x) _ _).add (hE i)
  have hermB j x : (B j x).IsHermitian := (shiftedSite_hermitian (update_hermitian W hS x) _ _).add (hF j)
  have he i := (hnE i).trans_le (min_le_left η ε)
  have hf j := (hnF j).trans_le (min_le_left η ε)
  have same (f : I → ℂ) (Z : I → Mat Spin) (hZ : ∀ i, (Z i).IsHermitian) (hn : ∀ i, ‖Z i‖ < η)
      (w : ℝ) (hh : ∀ i j, i ≠ j → 2*η < ‖f i-f j‖) (i j : I) (hij : i ≠ j) (x : ℝ) :
      negativeCount ((shiftedSite (update W S x) (f j) w + Z j) -
        (shiftedSite (update W S x) (f i) w + Z i)) = 2 := by
    apply perturbed_shiftedSite_negativeCount _ _ _ _ _ _ _ (hZ j) (hZ i)
    rw [sub_self, abs_zero]
    linarith [hh j i hij.symm, hn i, hn j]
  obtain ⟨x, hgap⟩ := fourDimensional_surplus_of_balanced_differences A B (by decide) hermA hermB
    p q r u s t hsz (fun i x ↦ (hx i x).1) (fun j x ↦ (hy j x).1)
    (fun i x ↦ (hx i x).2.ge) (fun j x ↦ (hy j x).2.ge) (same a E hE he hi hAA)
    (same b F hF hf lo hBB) (fun i hi' j hj' x ↦ by
      apply perturbed_shiftedSite_negativeCount _ _ _ _ _ _ _ (hF j) (hE i)
      rw [abs_sub_comm lo hi, norm_sub_rev (b j) (a i)]
      linarith [hAB i hi' j hj', he i, hf j]) (fun j hj' i hi' x ↦ by
      apply perturbed_shiftedSite_negativeCount _ _ _ _ _ _ _ (hE i) (hF j)
      linarith [hAB i hi' j hj', he i, hf j])
  refine ⟨2, inferInstance, update W S x, fun i ↦ A i x, fun j ↦ B j x,
    update_hermitian W hS x, fun i ↦ hermA i x, fun j ↦ hermB j x, ?_, ?_, hgap⟩
  · intro i
    simpa only [A, add_sub_cancel_left] using ((hnE i).le.trans (min_le_right η ε))
  · intro j
    simpa only [B, add_sub_cancel_left] using ((hnF j).le.trans (min_le_right η ε))

end UnitaryOrbitAmplification
