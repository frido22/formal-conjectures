/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.CommonHyperplane
public import AmplificationProof.StationaryPair

/-! # Amplification bounds from a two-column stationary frame in order three -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix HyperplaneCoordinates
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- A left inverse of the stationary frame gives exact contacts without padding. -/
theorem exact_contacts_of_left_inverse {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A B : Mat I) (X Y : Matrix I J ℂ) (d : ℝ)
    (hx : (A-B)*Y = d • X) (hy : (A-B)ᴴ*X = d • Y)
    (hc : ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian)
    (L : Matrix I (J ⊕ J) ℂ) (hL : L*fromRows Yᴴ Xᴴ = 1) :
    let T := fromRows Yᴴ Xᴴ
    ∃ S : Mat (J ⊕ J), S.IsHermitian ∧ S*T+frameAction A T = 0 ∧ S*T+frameAction B T = (-d) • T := by
  let T := fromRows Yᴴ Xᴴ
  have hcomp : (Tᴴ*frameAction A T).IsHermitian := by
    simpa only [T, frameAction, toRows₁_fromRows, toRows₂_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc] using hc
  obtain ⟨K, hK, hT⟩ := exists_hermitian_interpolant T (frameAction A T) L hL hcomp
  refine ⟨-K, hK.neg, by rw [Matrix.neg_mul, hT, neg_add_cancel], ?_⟩
  have h₁ := congrArg conjTranspose hy
  have h₂ := congrArg conjTranspose hx
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, conjTranspose_smul,
    star_trivial, Matrix.mul_sub] at h₁ h₂
  rw [Matrix.neg_mul, hT]
  ext (i | i) j <;> simp only [T, frameAction, toRows₁_fromRows, toRows₂_fromRows, Matrix.add_apply,
    fromRows_apply_inl, fromRows_apply_inr, Matrix.neg_apply, Matrix.smul_apply, neg_smul]
  · have he := congrFun (congrFun h₁ i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at he
    linear_combination -he
  · have he := congrFun (congrFun h₂ i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at he
    linear_combination -he

private def asColumn {I : Type*} (u : I → ℂ) : Matrix I Unit ℂ := of fun i _ ↦ u i

private theorem mul_asColumn {I J : Type*} [Fintype I] (M : Matrix J I ℂ) (u : I → ℂ) :
    M * asColumn u = asColumn (M *ᵥ u) := rfl

/-- A nonzero physical eigenvector gives a protected contact in the common frame plane. -/
theorem frame_site_witness {I : Type*} [Fintype I] [DecidableEq I]
    (M : Mat I) (T : Matrix Spin I ℂ) (L : Matrix I Spin ℂ) (hL : L*T = 1)
    (W : Matrix Spin Plane ℂ) (hplane : (Wᴴ*T).toRows₂ = 0)
    (S : Mat Spin) (t : ℝ) (ht : S*T+frameAction M T = t • T)
    (z : ℂ) (u : I → ℂ) (hu : M *ᵥ u = z • u) (hu' : Mᴴ *ᵥ u = star z • u) (hn : u ≠ 0) :
    ∃ v : Matrix Spin Unit ℂ, v ≠ 0 ∧ shiftedSite S z t * v = 0 ∧ (Wᴴ*v).toRows₂ = 0 := by
  refine ⟨T*asColumn u, ?_, ?_, last_row_mul_of_zero W T _ hplane⟩
  · intro hz
    have he := congrArg (L * ·) hz
    rw [← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_zero] at he
    apply hn
    funext i
    exact congrFun (congrFun he i) ()
  · rw [mul_asColumn, mul_asColumn, frame_contact_mulVec_eq_zero M T S t ht z u hu hu']
    rfl

/-- A two-column stationary pair with a full-column-rank physical frame in order
three gives an all-copy lower bound on every strictly far deficient rectangle. -/
theorem rank_two_stationary_rectangle (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (U : unitaryGroup (Fin 3) ℂ) (X Y : Matrix (Fin 3) (Fin 2) ℂ)
    (L : Matrix (Fin 3) Spin ℂ) (d : ℝ) (hd : 0 ≤ d)
    (s t : Finset (Fin 3)) (hsz : 3 < s.card+t.card)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hfar : ∀ i ∈ s, ∀ j ∈ t, d < ‖a i-b j‖) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    let T := fromRows Yᴴ Xᴴ
    (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y → ((Y*Xᴴ)*A+(Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    L*T = 1 → d ≤ orbitDist (amplify k A) (amplify k (diagonal b)) := by
  intro A B T hx hy hc hL
  obtain ⟨W, hW₁, hW₂, hplane⟩ := exists_chart_of_rank_le_three T (by simpa using T.rank_le_card_width)
  obtain ⟨S, hS, hsA, hsB⟩ := exact_contacts_of_left_inverse A B X Y d hx hy hc L hL
  change S*T+frameAction A T = 0 at hsA
  change S*T+frameAction B T = (-d) • T at hsB
  have he (f : Fin 3 → ℂ) (i : Fin 3) : diagonal f *ᵥ Pi.single i 1 = f i • Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [mulVec_diagonal, h]
  have hn (i : Fin 3) : (Pi.single i 1 : Fin 3 → ℂ) ≠ 0 := by
    intro h
    simpa using congrFun h i
  have hfar' : ∀ i ∈ s, ∀ j ∈ t, |0-(-d)| < ‖a i-b j‖ := by simpa [abs_of_nonneg hd] using hfar
  have hU : U.valᴴ*U.val = 1 := U.property.1
  suffices h : 0-(-d) ≤ orbitDist (amplify k A) (amplify k (diagonal b)) by simpa using h
  apply four_dimensional_contact_rectangle a b s t (by simpa using hsz) ha hb (-d) 0 hfar' S hS W hW₁ hW₂ _ _ k
  · intro i
    apply frame_site_witness A T L hL W hplane S 0 (by simpa using hsA) (a i) (Pi.single i 1) (he a i) _ (hn i)
    change (diagonal a)ᴴ *ᵥ _ = _
    rw [diagonal_conjTranspose]
    exact he (star a) i
  · intro j
    let u := U.val *ᵥ Pi.single j 1
    have eig (f : Fin 3 → ℂ) : (U.val * diagonal f * U.valᴴ) *ᵥ u = f j • u := by
      rw [show (U.val * diagonal f * U.valᴴ) *ᵥ u = U.val *ᵥ (diagonal f *ᵥ Pi.single j 1) by
        simp only [u, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]]
      rw [he, mulVec_smul]
    apply frame_site_witness B T L hL W hplane S (-d) hsB (b j) u (eig b)
    · simpa only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
        Matrix.mul_assoc] using
        (show (U.val * diagonal (star b) * U.valᴴ) *ᵥ u = star (b j) • u from eig (star b))
    · intro h
      have hu := congrArg (fun v : Fin 3 → ℂ ↦ U.valᴴ *ᵥ v) h
      simp only [u, mulVec_mulVec, hU, one_mulVec, mulVec_zero] at hu
      exact hn j hu

/-- A frame of rank three has a left inverse on all three physical coordinates. -/
theorem exists_left_inverse_of_rank_three (T : Matrix Spin (Fin 3) ℂ) (hr : T.rank = 3) :
    ∃ L : Matrix (Fin 3) Spin ℂ, L*T = 1 := by
  have h := T.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  change T.rank + Module.finrank ℂ (LinearMap.ker T.mulVecLin) = 3 at h
  have hk : LinearMap.ker T.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨g, hg⟩ := T.mulVecLin.exists_leftInverse_of_injective hk
  refine ⟨g.toMatrix', ?_⟩
  have hm := congrArg LinearMap.toMatrix' hg
  change LinearMap.toMatrix' (g.comp (Matrix.toLin' T)) = _ at hm
  simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using hm

/-- At the one-copy distance, a full-rank two-column stationary frame and a
strictly far deficient rectangle imply equality for every amplification. -/
theorem orbitDist_amplify_of_rank_three_frame_rectangle (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (U : unitaryGroup (Fin 3) ℂ) (X Y : Matrix (Fin 3) (Fin 2) ℂ)
    (s t : Finset (Fin 3)) (hsz : 3 < s.card+t.card)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    let d := orbitDist A (diagonal b)
    (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y → ((Y*Xᴴ)*A+(Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    (fromRows Yᴴ Xᴴ).rank = 3 → (∀ i ∈ s, ∀ j ∈ t, d < ‖a i-b j‖) →
    orbitDist (amplify k A) (amplify k (diagonal b)) = d := by
  intro A B d hx hy hc hr hfar
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank_three _ hr
  obtain ⟨V, hV⟩ := exists_orbitDist_eq A (diagonal b)
  exact le_antisymm (orbitDist_amplify_le ..)
    (rank_two_stationary_rectangle k a b U X Y L d (by change 0 ≤ orbitDist A (diagonal b); rw [hV]; exact norm_nonneg _)
      s t hsz ha hb hfar hx hy hc hL)

end UnitaryOrbitAmplification
