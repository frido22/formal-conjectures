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

/-- A single stationary pair of singular vectors suffices when its two-row frame
has a right inverse and every spectral site on both sides has a nonzero frame
column in its own eigenbasis. The contact matrix is constructed from the frame. -/
theorem orbitDist_amplify_of_surjective_stationary_frame (k : ℕ) [NeZero k] (a b : I → ℂ)
    (U : unitaryGroup I ℂ) (X Y : Matrix I (Fin 1) ℂ) (R : Matrix I (Fin 1 ⊕ Fin 1) ℂ) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    let d := orbitDist A (diagonal b)
    let T := fromRows Yᴴ Xᴴ
    (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y → ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    T*R = 1 → (∀ i, T.col i ≠ 0) → (∀ j, (T*U.val).col j ≠ 0) →
    orbitDist (amplify k A) (amplify k (diagonal b)) = d := by
  intro A B d T h₁ h₂ hc hR hleft hright
  obtain ⟨S, hS, hsA, hsB⟩ := exact_contacts_of_right_inverse A B X Y d h₁ h₂ hc R hR
  change S*T+frameAction A T = 0 at hsA
  change S*T+frameAction B T = (-d) • T at hsB
  have he (f : I → ℂ) (i : I) : diagonal f *ᵥ Pi.single i 1 = f i • Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [mulVec_diagonal, h]
  apply orbitDist_amplify_of_two_dimensional_contacts k a b S hS (-d) 0 (by simp [d, A])
  · intro i
    apply det_of_frame_contact A T S 0 (by simpa using hsA) (a i) (Pi.single i 1) (he a i)
    · change (diagonal a)ᴴ *ᵥ _ = _
      rw [diagonal_conjTranspose]
      exact he (star a) i
    · simpa only [mulVec_single_one] using hleft i
  · intro j
    let u := U.val *ᵥ Pi.single j 1
    have hU : U.valᴴ*U.val = 1 := U.property.1
    have eig (f : I → ℂ) (e : diagonal f *ᵥ Pi.single j 1 = f j • Pi.single j 1) :
        (U.val * diagonal f * U.valᴴ) *ᵥ u = f j • u := by
      rw [show (U.val * diagonal f * U.valᴴ) *ᵥ u = U.val *ᵥ (diagonal f *ᵥ Pi.single j 1) by
        simp only [u, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]]
      rw [e, mulVec_smul]
    apply det_of_frame_contact B T S (-d) hsB (b j) u (eig b (he b j))
    · simpa only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc] using
        (show (U.val * diagonal (star b) * U.valᴴ) *ᵥ u = star (b j) • u from eig (star b) (he _ j))
    · change T *ᵥ (U.val *ᵥ Pi.single j 1) ≠ 0
      rw [mulVec_mulVec, mulVec_single_one]
      exact hright j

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

private theorem collinear_stationary_lower (k : ℕ) [NeZero k] (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (hd : 0 < d)
    (hy : ∀ i, Y i 0 ≠ 0) (hv : ∀ j, (U.valᴴ*Y) j 0 ≠ 0) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    (A-B)*Y = d • (c • Y) → (A-B)ᴴ*(c • Y) = d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    d ≤ orbitDist (amplify k A) (amplify k (diagonal b)) := by
  intro A B h₁ h₂ hc
  let H (M : Mat I) := star c • M + c • Mᴴ
  let p (z : ℂ) := star c*z + c*star z
  let P := Y*Yᴴ
  have hH (M : Mat I) : (H M).IsHermitian := by
    change (H M)ᴴ = _
    simp [H, add_comm]
  have hdiag (f : I → ℂ) : H (diagonal f) = diagonal (p ∘ f) := by
    ext i j
    by_cases h : i=j <;> simp [H, p, h]
  have hPH : (P * H A).IsHermitian := by
    simpa only [P, H, conjTranspose_smul, Matrix.mul_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, star_star, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_assoc] using hc
  have hcomm : H A*P = P*H A := by
    have hp : P.IsHermitian := isHermitian_mul_conjTranspose_self Y
    simpa only [conjTranspose_mul, (hH A).eq, hp.eq] using hPH.eq
  let i₀ := Classical.arbitrary I
  have hconst (i) : p (a i) = p (a i₀) := by
    have he := congrFun (congrFun hcomm i) i₀
    change (H (diagonal a)*P) i i₀ = (P*H (diagonal a)) i i₀ at he
    rw [hdiag, diagonal_mul, mul_diagonal, mul_comm (P i i₀)] at he
    apply mul_right_cancel₀ _ he
    simpa [P, Matrix.mul_apply] using mul_ne_zero (hy i) (map_ne_zero (starRingEnd ℂ) |>.mpr (hy i₀))
  have hAY : H A * Y = p (a i₀) • Y := by
    rw [show H A = diagonal (p ∘ a) from hdiag a]
    ext i j
    simp [diagonal_mul, hconst]
  let D := ((d : ℂ) * (star c*c+1))
  have hdiff : (H A-H B)*Y = D • Y := by
    have he : H A-H B = star c • (A-B) + c • (A-B)ᴴ := by
      simp only [H, conjTranspose_sub, smul_sub]; abel
    rw [he, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h₁]
    rw [Matrix.mul_smul] at h₂
    rw [h₂]
    ext i j
    simp [D, Complex.real_smul]
    ring
  have hBY : H B * Y = (p (a i₀)-D) • Y := by
    rw [Matrix.sub_mul, hAY] at hdiff
    rw [sub_smul]
    calc
      _ = p (a i₀) • Y - (p (a i₀) • Y - H B * Y) := by abel
      _ = _ := by rw [hdiff]
  have hu : U.valᴴ*U.val = 1 := U.property.1
  have hconj : U.valᴴ*H B = diagonal (p ∘ b)*U.valᴴ := by
    rw [← hdiag]
    simp only [H, B, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hsite (j) : p (b j) = p (a i₀) - D := by
    have he := congrArg (U.valᴴ * ·) hBY
    rw [← Matrix.mul_assoc, hconj, Matrix.mul_assoc, Matrix.mul_smul] at he
    have hh := congrFun (congrFun he j) 0
    exact mul_right_cancel₀ (hv j) (show p (b j) * (U.valᴴ*Y) j 0 = (p (a i₀)-D) * (U.valᴴ*Y) j 0 by
      simpa only [diagonal_mul, Function.comp_apply, Matrix.smul_apply, smul_eq_mul] using hh)
  by_contra! hfit
  obtain ⟨j, hj⟩ := exists_near_of_amplified_fit k a b hfit i₀
  have hr : D = p (a i₀ - b j) := by
    have hp (x y : ℂ) : p (x-y) = p x - p y := by simp only [p, star_sub, mul_sub]; ring
    rw [hp, hsite j]
    abel
  have hb : ‖D‖ ≤ 2*‖c‖*‖a i₀-b j‖ := by
    rw [hr]
    change ‖star c*(a i₀-b j)+c*star (a i₀-b j)‖ ≤ _
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_star, norm_star]; ring)
  have hn : ‖D‖ = d*(‖c‖^2+1) := by
    have hz : star c*c+1 = ((‖c‖^2+1 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
      simp
    change ‖(d : ℂ)*(star c*c+1)‖ = _
    rw [norm_mul, hz, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hd, abs_of_nonneg (by positivity)]
  rw [hn] at hb
  by_cases hz : c = 0
  · simp [hz] at hb
    linarith
  · have hp := norm_pos_iff.mpr hz
    have hh := mul_lt_mul_of_pos_left hj (show 0 < 2*‖c‖ by positivity)
    nlinarith only [hb, hh, mul_nonneg hd.le (sq_nonneg (‖c‖-1))]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem nonzero_of_proportional_column (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (i : I)
    (hn : (fromRows Yᴴ (c • Y)ᴴ).col i ≠ 0) : Y i 0 ≠ 0 := by
  intro h
  apply hn
  ext (j | j) <;> fin_cases j <;> simp [Matrix.col, conjTranspose_apply, h]

/-- A full-support stationary singular-vector pair at the one-copy distance
proves equality at every copy count. Full support means that the two components
are not both zero at any site, in the spectral basis for each matrix. -/
theorem orbitDist_amplify_of_full_support_stationary_pair (k : ℕ) [NeZero k] (a b : I → ℂ)
    (U : unitaryGroup I ℂ) (X Y : Matrix I (Fin 1) ℂ) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    let d := orbitDist A (diagonal b)
    let T := fromRows Yᴴ Xᴴ
    (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y → ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    (∀ i, T.col i ≠ 0) → (∀ j, (T*U.val).col j ≠ 0) →
    orbitDist (amplify k A) (amplify k (diagonal b)) = d := by
  intro A B d T hx hy hc hleft hright
  by_cases hd : 0 < d
  · obtain ⟨i, hi⟩ : ∃ i, Y i 0 ≠ 0 := by
      by_contra! H
      have hY : Y = 0 := by ext i j; fin_cases j; exact H i
      rw [hY, Matrix.mul_zero] at hx
      have hX := (smul_eq_zero.mp hx.symm).resolve_left hd.ne'
      apply hleft (Classical.arbitrary I)
      ext (j | j) <;> simp [T, hX, hY, Matrix.col]
    rcases right_inverse_or_proportional X Y i hi with ⟨R, hR⟩ | ⟨c, hprop⟩
    · exact orbitDist_amplify_of_surjective_stationary_frame k a b U X Y R hx hy hc hR hleft hright
    · have hl (j) : Y j 0 ≠ 0 := nonzero_of_proportional_column Y c j (by simpa only [T, hprop] using hleft j)
      have hr (j) : (U.valᴴ*Y) j 0 ≠ 0 := by
        apply nonzero_of_proportional_column _ c j
        have he : T*U.val = fromRows (U.valᴴ*Y)ᴴ (c • (U.valᴴ*Y))ᴴ := by
          simp only [T, hprop, ← Matrix.mul_smul, conjTranspose_mul, conjTranspose_conjTranspose, fromRows_mul]
        rw [← he]
        exact hright j
      apply le_antisymm (orbitDist_amplify_le ..)
      rw [hprop] at hx hy hc
      exact collinear_stationary_lower k a b U Y c d hd hl hr hx hy hc
  · apply le_antisymm (orbitDist_amplify_le ..)
    obtain ⟨V, hV⟩ := exists_orbitDist_eq (amplify k A) (amplify k (diagonal b))
    rw [hV]
    exact (le_of_not_gt hd).trans (norm_nonneg _)

end UnitaryOrbitAmplification
