/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.StationaryPair

/-! # Spectral supports of stationary singular-vector pairs -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private def realProjection (c : ℂ) (D : Mat I) := star c • D + c • Dᴴ

omit [Fintype I] [Nonempty I] in
private theorem projection_diag (c : ℂ) (a : I → ℂ) :
    realProjection c (diagonal a) = diagonal fun i ↦ star c*a i+c*star (a i) := by
  ext i j
  by_cases h : i=j <;> simp [realProjection, h]

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem projection_sub (c : ℂ) (A B : Mat I) :
    realProjection c (A-B) = realProjection c A - realProjection c B := by
  simp only [realProjection, conjTranspose_sub, smul_sub]
  abel

omit [Nonempty I] in
/-- Equality in the supporting real-part inequality forces the complex residual
itself to be scalar on that vector. -/
private theorem residual_on_level (D : Mat I) (d : ℝ) (c : ℂ) (hn : ‖D‖ = d)
    (x : I → ℂ) (he : realProjection c D *ᵥ x = ((d : ℂ)*(star c*c+1)) • x) :
    D *ᵥ x = ((d : ℂ)*c) • x := by
  let N := D - ((d : ℂ)*c) • 1
  let E := (d^2 : ℝ) • (1 : Mat I) - Dᴴ*D
  have hE : E.PosSemidef := by
    simpa only [E, ← Matrix.le_iff, ← hn, ← Algebra.algebraMap_eq_smul_one, ← star_eq_conjTranspose] using
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := D))
  have sumId : Nᴴ*N + E =
      ((d : ℂ)^2*(star c*c+1)) • (1 : Mat I) - (d : ℂ) • realProjection c D := by
    have hout : (d^2 : ℝ) • (1 : Mat I) = ((d : ℂ)^2) • (1 : Mat I) := by
      ext i j
      simp [Complex.real_smul]
    dsimp only [N, E, realProjection]
    rw [hout]
    simp only [conjTranspose_sub, conjTranspose_smul, star_mul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
    module
  have hz : (Nᴴ*N + E) *ᵥ x = 0 := by
    rw [sumId, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, he, smul_smul]
    rw [show (d : ℂ)^2*(star c*c+1) = d*(d*(star c*c+1)) by ring, sub_self]
  have hz' := congrArg (star x ⬝ᵥ ·) hz
  simp only [add_mulVec, dotProduct_add, dotProduct_zero] at hz'
  have heq : star x ⬝ᵥ ((Nᴴ*N) *ᵥ x) = 0 := by
    apply le_antisymm _ ((posSemidef_conjTranspose_mul_self N).dotProduct_mulVec_nonneg x)
    exact (le_add_of_nonneg_right (hE.dotProduct_mulVec_nonneg x)).trans_eq hz'
  have hN : N *ᵥ x = 0 := by
    simpa only [← mulVec_mulVec, dotProduct_mulVec (star x) Nᴴ, vecMul_conjTranspose,
      star_star, dotProduct_star_self_eq_zero] using heq
  simpa only [N, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] using hN

omit [Nonempty I] in
private theorem stationary_levels (a : I → ℂ) (B : Mat I) (Y : Matrix I (Fin 1) ℂ)
    (c : ℂ) (d : ℝ) (i₀ : I) (hy : Y i₀ 0 ≠ 0)
    (h₁ : (diagonal a-B)*Y = d • (c • Y)) (h₂ : (diagonal a-B)ᴴ*(c • Y) = d • Y)
    (hc : ((Y*(c • Y)ᴴ)*diagonal a + (Y*(c • Y)ᴴ)ᴴ*(diagonal a)ᴴ).IsHermitian) :
    let α := star c*a i₀ + c*star (a i₀)
    let δ := (d : ℂ)*(star c*c+1)
    realProjection c (diagonal a) * Y = α • Y ∧ realProjection c B * Y = (α-δ) • Y := by
  let A := diagonal a
  let p (z : ℂ) := star c*z+c*star z
  let P := Y*Yᴴ
  have hPA : (P*realProjection c A).IsHermitian := by
    simpa only [P, A, realProjection, conjTranspose_smul, Matrix.mul_smul, conjTranspose_mul,
      conjTranspose_conjTranspose, star_star, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_assoc] using hc
  have hH : (realProjection c A).IsHermitian := by
    change (realProjection c A)ᴴ = _
    simp [realProjection, add_comm]
  have hp : P.IsHermitian := isHermitian_mul_conjTranspose_self Y
  have hcomm : realProjection c A * P = P*realProjection c A := by
    simpa only [conjTranspose_mul, hH.eq, hp.eq] using hPA.eq
  have hconst (i) (hi : Y i 0 ≠ 0) : p (a i) = p (a i₀) := by
    have hh := congrFun (congrFun hcomm i) i₀
    simp only [A, projection_diag, diagonal_mul, mul_diagonal] at hh
    rw [mul_comm (P i i₀)] at hh
    apply mul_right_cancel₀ _ hh
    simpa [P, Matrix.mul_apply] using mul_ne_zero hi (map_ne_zero (starRingEnd ℂ) |>.mpr hy)
  have hAY : realProjection c A * Y = p (a i₀) • Y := by
    rw [show realProjection c A = diagonal (p ∘ a) from projection_diag c a]
    ext i j
    fin_cases j
    by_cases hi : Y i 0 = 0
    · simp [diagonal_mul, hi]
    · simp [diagonal_mul, hconst i hi]
  refine ⟨hAY, ?_⟩
  have hD : (realProjection c A - realProjection c B)*Y = ((d : ℂ)*(star c*c+1)) • Y := by
    rw [← projection_sub, realProjection, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
    change (star c • ((diagonal a-B)*Y) + c • ((diagonal a-B)ᴴ*Y)) = _
    rw [Matrix.mul_smul] at h₂
    rw [h₁, h₂]
    ext i j
    simp [Complex.real_smul]; ring
  rw [Matrix.sub_mul, hAY] at hD
  change realProjection c B * Y = (p (a i₀) - _) • Y
  rw [sub_smul]
  calc
    _ = p (a i₀) • Y - (p (a i₀) • Y - realProjection c B * Y) := by abel
    _ = _ := by rw [hD]

omit [DecidableEq I] [Nonempty I] in
private theorem projection_commute (c : ℂ) (M : Mat I) (hM : Mᴴ*M = M*Mᴴ) :
    realProjection c M * M = M*realProjection c M ∧ realProjection c M * Mᴴ = Mᴴ*realProjection c M := by
  simp only [realProjection, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hM, and_self]

omit [Nonempty I] in
/-- For a proportional stationary pair at an attained norm the left and right
normal matrices have a common reducing subspace containing the singular vector.
Their restrictions to this subspace differ by the scalar `d*c`. No support
size hypothesis is required. -/
theorem proportional_stationary_reducing_subspace (a : I → ℂ) (B : Mat I)
    (hB : Bᴴ*B = B*Bᴴ) (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (i₀ : I) (hy : Y i₀ 0 ≠ 0)
    (hn : ‖diagonal a-B‖ = d)
    (h₁ : (diagonal a-B)*Y = d • (c • Y)) (h₂ : (diagonal a-B)ᴴ*(c • Y) = d • Y)
    (hc : ((Y*(c • Y)ᴴ)*diagonal a + (Y*(c • Y)ᴴ)ᴴ*(diagonal a)ᴴ).IsHermitian) :
    ∃ L : Submodule ℂ (I → ℂ), Y.col 0 ∈ L ∧
      ∀ x ∈ L, diagonal a *ᵥ x ∈ L ∧ B *ᵥ x ∈ L ∧ (diagonal a)ᴴ *ᵥ x ∈ L ∧ Bᴴ *ᵥ x ∈ L ∧
        (diagonal a-B) *ᵥ x = ((d : ℂ)*c) • x := by
  let A := diagonal a
  let α := star c*a i₀+c*star (a i₀)
  let e := (d : ℂ)*(star c*c+1)
  let H := realProjection c A
  let K := realProjection c B
  let L := (Module.End.eigenspace H.mulVecLin α) ⊓ (Module.End.eigenspace K.mulVecLin (α-e))
  have mem (x) : x ∈ L ↔ H *ᵥ x = α • x ∧ K *ᵥ x = (α-e) • x := by
    simp only [L, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  obtain ⟨hY, hY'⟩ := stationary_levels a B Y c d i₀ hy h₁ h₂ hc
  refine ⟨L, (mem _).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← mulVec_single_one Y 0, mulVec_mulVec, show H*Y = α • Y from hY, smul_mulVec]
  · rw [← mulVec_single_one Y 0, mulVec_mulVec, show K*Y = (α-e) • Y from hY', smul_mulVec]
  intro x hx
  obtain ⟨hax, hbx⟩ := (mem x).mp hx
  have hlevel : realProjection c (A-B) *ᵥ x = e • x := by
    rw [projection_sub, sub_mulVec, hax, hbx, ← sub_smul]
    congr 1
    abel
  have hres := residual_on_level (A-B) d c hn x hlevel
  have hstar : (Aᴴ-Bᴴ) *ᵥ x = ((d : ℂ)*star c) • x := by
    apply residual_on_level (Aᴴ-Bᴴ) d (star c)
    · simpa only [← conjTranspose_sub, l2_opNorm_conjTranspose] using hn
    · simpa only [realProjection, ← conjTranspose_sub, conjTranspose_conjTranspose, star_star,
        add_comm, mul_comm c (star c), e] using hlevel
  have hA : Aᴴ*A = A*Aᴴ := by simp [A, diagonal_mul_diagonal, mul_comm]
  have both (M N : Mat I) (ρ : ℂ) (hM : H*M = M*H) (hN : K*N=N*K)
      (h : (M-N) *ᵥ x = ρ • x) : M *ᵥ x ∈ L ∧ N *ᵥ x ∈ L := by
    rw [sub_mulVec] at h
    have he := sub_eq_iff_eq_add.mp h
    have hm : M *ᵥ x ∈ L := by
      apply (mem _).mpr
      constructor
      · rw [mulVec_mulVec, hM, ← mulVec_mulVec, hax, mulVec_smul]
      · rw [he, mulVec_add, mulVec_smul, mulVec_mulVec, hN, ← mulVec_mulVec, hbx,
          mulVec_smul, smul_add, smul_comm ρ]
    exact ⟨hm, by rw [show N *ᵥ x = M *ᵥ x - ρ • x by rw [he]; abel]; exact L.sub_mem hm (L.smul_mem _ hx)⟩
  obtain ⟨ha, hb⟩ := both A B _ (projection_commute c A hA).1 (projection_commute c B hB).1 hres
  obtain ⟨ha', hb'⟩ := both Aᴴ Bᴴ _ (projection_commute c A hA).2 (projection_commute c B hB).2 hstar
  exact ⟨ha, hb, ha', hb', hres⟩

omit [Nonempty I] in
private theorem fiber_of_restriction (a b : I → ℂ) (U : unitaryGroup I ℂ) (δ : ℂ)
    (L : Submodule ℂ (I → ℂ)) (y : I → ℂ) (hy : y ∈ L) (hA : ∀ x ∈ L, diagonal a *ᵥ x ∈ L)
    (hres : ∀ x ∈ L, (diagonal a - U.val * diagonal b * U.valᴴ) *ᵥ x = δ • x) (z : ℂ) :
    U.valᴴ *ᵥ (fun i ↦ if a i = z then y i else 0) =
      fun j ↦ if b j + δ = z then (U.valᴴ *ᵥ y) j else 0 := by
  classical
  let f (s : Finset ℂ) (w : ℂ) := ∏ u ∈ s, (w-u)
  let v (s : Finset ℂ) (i : I) := f s (a i) * y i
  let B := U.val*diagonal b*U.valᴴ
  have hu : U.valᴴ*U.val = 1 := U.property.1
  have hB : U.valᴴ*B = diagonal b*U.valᴴ := by
    simp [B, ← Matrix.mul_assoc, hu]
  have hv (s : Finset ℂ) : v s ∈ L ∧ U.valᴴ *ᵥ v s = fun j ↦ f s (b j+δ) * (U.valᴴ *ᵥ y) j := by
    induction s using Finset.induction_on with
    | empty => simpa [v, f] using hy
    | @insert w s hw ih =>
      have hstep : v (insert w s) = diagonal a *ᵥ v s - w • v s := by
        ext i
        simp [v, f, hw, mulVec_diagonal]
        ring
      have hb : diagonal a *ᵥ v s = δ • v s + B *ᵥ v s :=
        sub_eq_iff_eq_add.mp (by simpa only [sub_mulVec, B] using hres (v s) ih.1)
      refine ⟨hstep ▸ L.sub_mem (hA (v s) ih.1) (L.smul_mem w ih.1), ?_⟩
      rw [hstep, hb, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hB,
        ← mulVec_mulVec, ih.2]
      ext j
      simp [f, hw, mulVec_diagonal]
      ring
  let E := Finset.univ.image a ∪ Finset.univ.image (fun i ↦ b i+δ)
  let s := E.erase z
  have hz : f s z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w hw ↦
    sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm
  have hzero (w : ℂ) (h : w ∈ E) (hne : w ≠ z) : f s w = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,h⟩) (sub_self w)
  have hp : v s = f s z • (fun i ↦ if a i = z then y i else 0) := by
    ext i
    by_cases he : a i = z
    · simp [v, he]
    · have ha : a i ∈ E := by simp [E]
      simp [v, he, hzero _ ha he]
  have hq : (fun j ↦ f s (b j+δ) * (U.valᴴ *ᵥ y) j) =
      f s z • (fun j ↦ if b j+δ=z then (U.valᴴ *ᵥ y) j else 0) := by
    ext j
    by_cases he : b j+δ = z
    · simp [he]
    · have hb : b j + δ ∈ E := by simp [E]
      simp [he, hzero _ hb he]
  have H := (hv s).2
  rw [hp, mulVec_smul, hq] at H
  ext j
  exact mul_left_cancel₀ hz (congrFun H j)

omit [Nonempty I] in
/-- The unitary carries the singular vector's spectral component at `z` to its
component at the translated right eigenvalue `z - d*c`, including repeated
eigenvalues and zero coordinates. -/
theorem proportional_stationary_spectral_fiber (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (i₀ : I) (hy : Y i₀ 0 ≠ 0) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    ‖A-B‖ = d → (A-B)*Y = d • (c • Y) → (A-B)ᴴ*(c • Y) = d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    ∀ z : ℂ, U.valᴴ *ᵥ (fun i ↦ if a i = z then Y i 0 else 0) =
      fun j ↦ if b j + d*c = z then (U.valᴴ*Y) j 0 else 0 := by
  intro A B hn h₁ h₂ hC z
  have hu : U.valᴴ*U.val = 1 := U.property.1
  have hB : Bᴴ*B = B*Bᴴ := by
    have h : (diagonal b)ᴴ*diagonal b = diagonal b*(diagonal b)ᴴ := by
      simp [diagonal_mul_diagonal, mul_comm]
    have H := congrArg (fun M ↦ U.val*M*U.valᴴ) h
    simp only [B, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      show ∀ (C : Mat I), U.valᴴ*(U.val*C) = C from fun C ↦ by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]]
    simpa only [Matrix.mul_assoc] using H
  obtain ⟨L, hY, H⟩ := proportional_stationary_reducing_subspace a B hB Y c d i₀ hy hn h₁ h₂ hC
  exact fiber_of_restriction a b U _ L (Y.col 0) hY (fun x hx ↦ (H x hx).1)
    (fun x hx ↦ (H x hx).2.2.2.2) z

omit [Nonempty I] in
/-- Every active left eigenvalue of a proportional pair is exactly a translate
of an active right eigenvalue, and conversely. -/
theorem proportional_stationary_active_matches (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (i₀ : I) (hy : Y i₀ 0 ≠ 0) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    ‖A-B‖ = d → (A-B)*Y = d • (c • Y) → (A-B)ᴴ*(c • Y) = d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    (∀ i, Y i 0 ≠ 0 → ∃ j, (U.valᴴ*Y) j 0 ≠ 0 ∧ a i = b j + d*c) ∧
    (∀ j, (U.valᴴ*Y) j 0 ≠ 0 → ∃ i, Y i 0 ≠ 0 ∧ a i = b j + d*c) := by
  classical
  intro A B hn h₁ h₂ hC
  have hf := proportional_stationary_spectral_fiber a b U Y c d i₀ hy hn h₁ h₂ hC
  constructor
  · intro i hi
    by_contra! h
    have hz : (fun j ↦ if b j+ d*c = a i then (U.valᴴ*Y) j 0 else 0) = 0 := by
      ext j
      by_cases he : b j+d*c = a i <;> simp only [he, ↓reduceIte, Pi.zero_apply]
      exact not_ne_iff.mp (fun hj ↦ h j hj he.symm)
    have H := (hf (a i)).trans hz
    have hu : U.val*U.valᴴ = 1 := U.property.2
    have hv := congrArg (U.val *ᵥ ·) H
    simp only [mulVec_mulVec, hu, one_mulVec, mulVec_zero] at hv
    exact hi (by simpa using congrFun hv i)
  · intro j hj
    by_contra! h
    have hv : (fun i ↦ if a i = b j + d*c then Y i 0 else 0) = 0 := by
      ext i
      by_cases he : a i = b j + d*c <;> simp only [he, ↓reduceIte, Pi.zero_apply]
      exact not_ne_iff.mp (fun hi ↦ h i hi he)
    have H := hf (b j+d*c)
    rw [hv, mulVec_zero] at H
    exact hj (by simpa using (congrFun H j).symm)

omit [Nonempty I] in
private theorem phase_norm_of_proportional_pair (D : Mat I) (Y : Matrix I (Fin 1) ℂ)
    {c : ℂ} {d : ℝ} (hd : 0 < d) (hn : ‖D‖ = d) (hy : Y ≠ 0)
    (h₁ : D*Y = d • (c • Y)) (h₂ : Dᴴ*(c • Y) = d • Y) : ‖c‖ = 1 := by
  have hy' := norm_pos_iff.mpr hy
  have h := D.l2_opNorm_mul Y
  have h' := Dᴴ.l2_opNorm_mul (c • Y)
  rw [h₁, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd, hn] at h
  rw [h₂, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hd, l2_opNorm_conjTranspose, hn] at h'
  have hc : ‖c‖*‖Y‖ = ‖Y‖ := le_antisymm (le_of_mul_le_mul_left h hd) (le_of_mul_le_mul_left h' hd)
  exact (mul_right_cancel₀ hy'.ne' (hc.trans (one_mul _).symm))

omit [Nonempty I] in
/-- At positive attained distance a proportional pair forces a cross-distance
equal to that distance at each active left site. -/
theorem proportional_stationary_active_distance (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (hd : 0 < d) (i : I) (hy : Y i 0 ≠ 0) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    ‖A-B‖ = d → (A-B)*Y = d • (c • Y) → (A-B)ᴴ*(c • Y) = d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    ∃ j, (U.valᴴ*Y) j 0 ≠ 0 ∧ a i - b j = d*c ∧ ‖a i - b j‖ = d := by
  intro A B hn h₁ h₂ hC
  obtain ⟨j, hj, hab⟩ := (proportional_stationary_active_matches a b U Y c d i hy hn h₁ h₂ hC).1 i hy
  have hp := phase_norm_of_proportional_pair (A-B) Y hd hn (fun hz ↦ hy (by rw [hz]; rfl)) h₁ h₂
  have h : a i-b j = d*c := by rw [hab]; abel
  refine ⟨j, hj, h, ?_⟩
  rw [h, norm_mul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]

private theorem projected_orbitDist_le (A B : Mat I) (c : ℂ) :
    orbitDist (realProjection c A) (realProjection c B) ≤ 2*‖c‖*orbitDist A B := by
  obtain ⟨W, hW⟩ := exists_orbitDist_eq A B
  have he : realProjection c (star W.val * B * W.val) = star W.val * realProjection c B * W.val := by
    simp [realProjection, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  apply (orbitDist_le _ _ W).trans
  rw [← he, ← projection_sub, hW]
  let D := A-star W.val*B*W.val
  change ‖star c • D+c • Dᴴ‖ ≤ 2*‖c‖*‖D‖
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, norm_star, l2_opNorm_conjTranspose]; ring)

/-- If the two active sets of a proportional stationary singular-vector pair
have more than `n` sites in total, the one-copy value is a lower bound at
every copy count. Either set may omit sites. -/
theorem proportional_stationary_support_lower (k : ℕ) [NeZero k] (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (hd : 0 < d) (s t : Finset I)
    (hsize : Fintype.card I < s.card + t.card)
    (hs : ∀ i ∈ s, Y i 0 ≠ 0) (ht : ∀ j ∈ t, (U.valᴴ*Y) j 0 ≠ 0) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    (A-B)*Y = d • (c • Y) → (A-B)ᴴ*(c • Y) = d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    d ≤ orbitDist (amplify k A) (amplify k (diagonal b)) := by
  classical
  intro A B h₁ h₂ hC
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < s.card by have := Finset.card_le_univ t; omega)
  let p (z : ℂ) := star c*z+c*star z
  let α := p (a i₀)
  let e := (d : ℂ)*(star c*c+1)
  obtain ⟨hA, hB⟩ := stationary_levels a B Y c d i₀ (hs i₀ hi₀) h₁ h₂ hC
  have hl (i) (hi : i ∈ s) : p (a i) = α := by
    have H := congrFun (congrFun hA i) 0
    exact mul_right_cancel₀ (hs i hi) (by simpa only [projection_diag, diagonal_mul, Matrix.smul_apply, smul_eq_mul] using H)
  have hu : U.valᴴ*U.val = 1 := U.property.1
  have hconj : U.valᴴ*realProjection c B = diagonal (p ∘ b)*U.valᴴ := by
    rw [show diagonal (p ∘ b) = realProjection c (diagonal b) from (projection_diag c b).symm]
    simp only [realProjection, B, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hr (j) (hj : j ∈ t) : p (b j) = α - e := by
    have H := congrArg (U.valᴴ*·) hB
    rw [← Matrix.mul_assoc, hconj, Matrix.mul_assoc, Matrix.mul_smul] at H
    exact mul_right_cancel₀ (ht j hj) (by simpa only [diagonal_mul, Function.comp_apply, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun H j) 0)
  let DA := amplify k (diagonal (p ∘ a))
  let DB := amplify k (diagonal (p ∘ b))
  have hlevel : ‖e‖ ≤ orbitDist DA DB := by
    by_contra! hfit
    have hh := diagonal_disk_count k (p ∘ a) (p ∘ b) s tᶜ α (R := 0) (by simp)
      (fun i hi ↦ by simp [hl i hi]) (fun j hj ↦ by
        have hmem : j ∈ t := by simpa using hj
        simp [hr j hmem]) hfit
    have := t.card_add_card_compl
    omega
  have hbound : orbitDist DA DB ≤ 2*‖c‖*orbitDist (amplify k A) (amplify k (diagonal b)) := by
    simpa only [DA, DB, A, amplify_diagonal, projection_diag, Function.comp_def] using
      projected_orbitDist_le (amplify k A) (amplify k (diagonal b)) c
  have he : ‖e‖ = d*(‖c‖^2+1) := by
    have hz : star c*c+1 = ((‖c‖^2+1 : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
      simp
    change ‖(d : ℂ)*(star c*c+1)‖ = _
    rw [norm_mul, hz, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hd, abs_of_nonneg (by positivity)]
  have H := hlevel.trans hbound
  rw [he] at H
  by_contra! hfit
  by_cases hz : c=0
  · simp [hz] at H
    linarith
  · have hp := norm_pos_iff.mpr hz
    have hh := mul_lt_mul_of_pos_left hfit (show 0 < 2*‖c‖ by positivity)
    nlinarith only [H, hh, mul_nonneg hd.le (sq_nonneg (‖c‖-1))]

private theorem strict_forbidden_square (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (d : ℝ)
    (hfit : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < d)
    (hgap : ∀ σ : Equiv.Perm (Fin 3), ∃ i, d < ‖a i-b (σ i)‖) :
    ∃ i₀ j₀ : Fin 3, (∀ i ≠ i₀, ∀ j ≠ j₀, d < ‖a i-b j‖) ∧
      (∀ i ≠ i₀, ‖a i-b j₀‖ < d) ∧ (∀ j ≠ j₀, ‖a i₀-b j‖ < d) := by
  classical
  let N (i : Fin 3) := Finset.univ.filter fun j ↦ ‖a i-b j‖ ≤ d
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin 3), (s.biUnion N).card < s.card := by
    by_contra! hh
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hh
    let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
    obtain ⟨i, hi⟩ := hgap σ
    exact hi.not_ge ((Finset.mem_filter.mp (hm i)).2)
  let t := (s.biUnion N)ᶜ
  have hsize : 3 < s.card+t.card := by
    have H := (s.biUnion N).card_add_card_compl
    change _ + t.card = _ at H
    simp only [Fintype.card_fin] at H
    omega
  have far {i j} (hi : i ∈ s) (hj : j ∈ t) : d < ‖a i-b j‖ := by
    by_contra! h
    exact (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  have hleft i := exists_near_of_amplified_fit k a b hfit i
  have hright j := exists_near_of_amplified_fit k b a (by simpa only [orbitDist_comm] using hfit) j
  have hs' : s.card < 3 := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < t.card by have H := Finset.card_le_univ s; simp at H; omega)
    obtain ⟨i, h⟩ := hright j
    rw [norm_sub_rev] at h
    exact Finset.card_lt_univ_of_notMem (fun hi ↦ (far hi hj).not_gt h)
  have ht' : t.card < 3 := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < s.card by have H := Finset.card_le_univ t; simp at H; omega)
    obtain ⟨j, h⟩ := hleft i
    exact Finset.card_lt_univ_of_notMem (fun hj ↦ (far hi hj).not_gt h)
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (show sᶜ.card = 1 by rw [Finset.card_compl]; simp; omega)
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (show tᶜ.card = 1 by rw [Finset.card_compl]; simp; omega)
  have sm (i) : i ∈ s ↔ i ≠ i₀ := by simpa using not_congr (Finset.ext_iff.mp hi₀ i)
  have tm (j) : j ∈ t ↔ j ≠ j₀ := by simpa using not_congr (Finset.ext_iff.mp hj₀ j)
  refine ⟨i₀,j₀, fun i hi j hj ↦ far ((sm i).mpr hi) ((tm j).mpr hj), ?_, ?_⟩
  · intro i hi
    obtain ⟨j, h⟩ := hleft i
    obtain rfl : j = j₀ := by by_contra hn; exact (far ((sm i).mpr hi) ((tm j).mpr hn)).not_gt h
    exact h
  · intro j hj
    obtain ⟨i, h⟩ := hright j
    rw [norm_sub_rev] at h
    obtain rfl : i = i₀ := by by_contra hn; exact (far ((sm i).mpr hn) ((tm j).mpr hj)).not_gt h
    exact h

private abbrev SiteSpin := Fin 1 ⊕ Fin 1

omit [Fintype I] [DecidableEq I] [Nonempty I] in
/-- A single strictly far pair of contacts forces every cross distance between
the two sets of contacts to be at least their cutoff difference. -/
theorem two_dimensional_contact_distances_of_one_far (a b : I → ℂ) (s t : Finset I)
    (S : Mat (Fin 1 ⊕ Fin 1)) (hS : S.IsHermitian) (lo hi : ℝ)
    (ha : ∀ i ∈ s, (shiftedSite S (a i) hi).det = 0)
    (hb : ∀ j ∈ t, (shiftedSite S (b j) lo).det = 0)
    (hfar : ∃ i ∈ s, ∃ j ∈ t, hi-lo < ‖a i-b j‖) :
    ∀ i ∈ s, ∀ j ∈ t, hi-lo ≤ ‖a i-b j‖ := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hstrict⟩ := hfar
  let l : SiteSpin := .inl 0
  let v : SiteSpin := .inr 0
  let z := -S l v
  let x := ‖a i₀-z‖
  let y := ‖b j₀-z‖
  let g := ((S l l).re-(S v v).re)/2
  let o := ((S l l).re+(S v v).re)/2
  have h₁ (i) (h : i ∈ s) : ‖a i-z‖^2+g^2=(hi-o)^2 := two_dimensional_contact_radius S hS _ _ (ha i h)
  have h₂ (j) (h : j ∈ t) : ‖b j-z‖^2+g^2=(lo-o)^2 := two_dimensional_contact_radius S hS _ _ (hb j h)
  have hx : x^2+g^2=(hi-o)^2 := h₁ i₀ hi₀
  have hy : y^2+g^2=(lo-o)^2 := h₂ j₀ hj₀
  have hgap : hi-lo ≤ |x-y| := by
    rcases contact_radii_dichotomy (norm_nonneg _) (norm_nonneg _) hx hy with h|h
    · linarith
    · have H : ‖a i₀-b j₀‖ ≤ x+y := by simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a i₀-z) (b j₀-z)
      linarith
  intro i hi' j hj'
  have hx' : ‖a i-z‖ = x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [h₁ i hi'])
  have hy' : ‖b j-z‖ = y := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [h₂ j hj'])
  exact hgap.trans (by simpa only [hx',hy',sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (a i-z) (b j-z))

/-- On deficient sets of contacts a single strictly far pair yields an amplified
lower bound at the full cutoff difference. -/
theorem two_dimensional_one_far_contact_rectangle (k : ℕ) [NeZero k] (a b : I → ℂ)
    (s t : Finset I) (hsize : Fintype.card I < s.card + t.card)
    (S : Mat (Fin 1 ⊕ Fin 1)) (hS : S.IsHermitian) (lo hi : ℝ)
    (ha : ∀ i ∈ s, (shiftedSite S (a i) hi).det = 0)
    (hb : ∀ j ∈ t, (shiftedSite S (b j) lo).det = 0)
    (hfar : ∃ i ∈ s, ∃ j ∈ t, hi-lo < ‖a i-b j‖) :
    hi-lo ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) :=
  two_dimensional_contact_rectangle k a b s t hsize S hS lo hi ha hb
    (two_dimensional_contact_distances_of_one_far a b s t S hS lo hi ha hb hfar)

omit [DecidableEq I] [Nonempty I] in
/-- A two-row frame with a right inverse has at least two nonzero columns. -/
theorem frame_support_card (T : Matrix (Fin 1 ⊕ Fin 1) I ℂ) (R : Matrix I (Fin 1 ⊕ Fin 1) ℂ)
    (h : T*R=1) :
    2 ≤ (Finset.univ.filter fun i ↦ T.col i ≠ 0).card := by
  classical
  let s := Finset.univ.filter fun i ↦ T.col i ≠ 0
  have hs : Function.support Tᵀ.row ⊆ (s : Set I) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  have hr := Tᵀ.rank_le_card_of_support_subset s hs
  have hl := T.rank_mul_le_left R
  rw [Matrix.rank_transpose] at hr
  rw [h, Matrix.rank_one] at hl
  exact (show 2 ≤ T.rank by simpa [SiteSpin] using hl).trans hr

omit [Nonempty I] in
/-- Every nonzero column in either eigenbasis gives a contact of the same
two-dimensional pencil. -/
theorem stationary_active_contacts (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (X Y : Matrix I (Fin 1) ℂ) (R : Matrix I (Fin 1 ⊕ Fin 1) ℂ) (d : ℝ) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    let T := fromRows Yᴴ Xᴴ
    (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y → ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    T*R=1 → ∃ S : Mat (Fin 1 ⊕ Fin 1), S.IsHermitian ∧
      (∀ i, T.col i ≠ 0 → (shiftedSite S (a i) 0).det = 0) ∧
      (∀ j, (T*U.val).col j ≠ 0 → (shiftedSite S (b j) (-d)).det = 0) := by
  intro A B T h₁ h₂ hc hR
  obtain ⟨S, hS, hsA, hsB⟩ := exact_contacts_of_right_inverse A B X Y d h₁ h₂ hc R hR
  change S*T+frameAction A T = 0 at hsA
  change S*T+frameAction B T = (-d) • T at hsB
  have he (f : I → ℂ) (i : I) : diagonal f *ᵥ Pi.single i 1 = f i • Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [mulVec_diagonal, h]
  refine ⟨S, hS, ?_, ?_⟩
  · intro i hi
    apply det_of_frame_contact A T S 0 (by simpa using hsA) (a i) (Pi.single i 1) (he a i)
    · change (diagonal a)ᴴ *ᵥ _ = _
      rw [diagonal_conjTranspose]
      exact he (star a) i
    · simpa only [mulVec_single_one] using hi
  · intro j hj
    let u := U.val *ᵥ Pi.single j 1
    have hU : U.valᴴ*U.val = 1 := U.property.1
    have eig (f : I → ℂ) : (U.val * diagonal f * U.valᴴ) *ᵥ u = f j • u := by
      rw [show (U.val * diagonal f * U.valᴴ) *ᵥ u = U.val *ᵥ (diagonal f *ᵥ Pi.single j 1) by
        simp only [u, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]]
      rw [he f j, mulVec_smul]
    apply det_of_frame_contact B T S (-d) hsB (b j) u (eig b)
    · simpa only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc] using (show (U.val * diagonal (star b) * U.valᴴ) *ᵥ u = star (b j) • u from eig (star b))
    · change T *ᵥ (U.val *ᵥ Pi.single j 1) ≠ 0
      rw [mulVec_mulVec, mulVec_single_one]
      exact hj

omit [Nonempty I] in
/-- Every row of the comparing unitary contains a nonzero entry joining sites
whose distance is at most the operator norm of the residual. -/
theorem near_pair_in_unitary_row (a b : I → ℂ) (U : unitaryGroup I ℂ) (i : I) :
    ∃ j, U.val i j ≠ 0 ∧ ‖a i-b j‖ ≤ ‖diagonal a-U.val*diagonal b*U.valᴴ‖ := by
  classical
  let s := Finset.univ.filter fun j ↦ U.val i j ≠ 0
  have hs : s.Nonempty := by
    by_contra hn
    have hz (j) : U.val i j = 0 := by
      by_contra h
      exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have H := congrFun (congrFun (show U.val*U.valᴴ=1 from U.property.2) i) i
    simp [Matrix.mul_apply,hz] at H
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun j ↦ ‖a i-b j‖) hs
  refine ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
  by_contra! hfar
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 (Pi.single i 1)
  have ha (q) (h : x q ≠ 0) : ‖a q-a i‖ ≤ 0 := by
    by_cases he : q=i
    · simp [he]
    · exact False.elim (h (by simp [x,he]))
  have hb (q) (h : ((star U).val *ᵥ x.ofLp) q ≠ 0) : 0+‖a i-b j‖ ≤ ‖b q-a i‖ := by
    have hq : U.val i q ≠ 0 := by
      intro hz
      apply h
      change (U.valᴴ *ᵥ Pi.single i 1) q = 0
      simp [Matrix.conjTranspose_apply,hz,Matrix.col]
    rw [zero_add,norm_sub_rev (b q) (a i)]
    exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)
  have hn : ‖diagonal b*(star U).val-(star U).val*diagonal a‖ < ‖a i-b j‖ := by
    change ‖diagonal b*U.valᴴ-U.valᴴ*diagonal a‖ < _
    calc ‖diagonal b*U.valᴴ-U.valᴴ*diagonal a‖ = ‖diagonal a-U.val*diagonal b*U.valᴴ‖ := by
           have H := norm_intertwiner (diagonal a) (diagonal b) (star U)
           change ‖diagonal b*U.valᴴ-U.valᴴ*diagonal a‖ = ‖diagonal a-U.valᴴᴴ*diagonal b*U.valᴴ‖ at H
           rwa [conjTranspose_conjTranspose] at H
         _ < _ := hfar
  have hx := Matrix.zero_of_disk_separation a b (star U) (a i) (le_refl 0) x ha hb hn
  have := congrArg (fun y : EuclideanSpace ℂ I ↦ y i) hx
  simp [x] at this

private theorem independent_order_three_no_gain (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (U : unitaryGroup (Fin 3) ℂ) (X Y : Matrix (Fin 3) (Fin 1) ℂ) (R : Matrix (Fin 3) SiteSpin ℂ)
    (d : ℝ) (i₀ j₀ : Fin 3) (far : ∀ i ≠ i₀, ∀ j ≠ j₀, d < ‖a i-b j‖) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    let T := fromRows Yᴴ Xᴴ
    (A-B)*Y = d • X → (A-B)ᴴ*X = d • Y → ((Y*Xᴴ)*A + (Y*Xᴴ)ᴴ*Aᴴ).IsHermitian → T*R=1 →
    d ≤ orbitDist (amplify k A) (amplify k (diagonal b)) := by
  classical
  intro A B T h₁ h₂ hc hR
  let s := Finset.univ.filter fun i ↦ T.col i ≠ 0
  let t := Finset.univ.filter fun j ↦ (T*U.val).col j ≠ 0
  have hs : 2 ≤ s.card := frame_support_card T R hR
  have hU : U.val*U.valᴴ=1 := U.property.2
  have ht : 2 ≤ t.card := frame_support_card (T*U.val) (U.valᴴ*R) (by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.val, hU, Matrix.one_mul, hR])
  have other (f : Finset (Fin 3)) (w : Fin 3) (h : 2 ≤ f.card) : ∃ q ∈ f, q ≠ w := by
    by_contra! hh
    have hl : f ⊆ {w} := fun q hq ↦ Finset.mem_singleton.mpr (hh q hq)
    have H := Finset.card_le_card hl
    simp at H
    omega
  obtain ⟨i,hi,hni⟩ := other s i₀ hs
  obtain ⟨j,hj,hnj⟩ := other t j₀ ht
  obtain ⟨S,hS,ha,hb⟩ := stationary_active_contacts a b U X Y R d h₁ h₂ hc hR
  simpa using two_dimensional_one_far_contact_rectangle k a b s t (by simp only [Fintype.card_fin]; omega) S hS (-d) 0
    (fun q hq ↦ ha q (Finset.mem_filter.mp hq).2) (fun q hq ↦ hb q (Finset.mem_filter.mp hq).2)
    ⟨i,hi,j,hj,by simpa using far i hni j hnj⟩

/-- Strictly far retained pairs and strictly near arms rule out a proportional
stationary pair at the scalar residual norm. -/
theorem proportional_order_three_no_corner (a b : Fin 3 → ℂ) (U : unitaryGroup (Fin 3) ℂ)
    (Y : Matrix (Fin 3) (Fin 1) ℂ) (c : ℂ) (d : ℝ) (hd : 0 < d)
    (q : Fin 3) (hq : Y q 0 ≠ 0) (i₀ j₀ : Fin 3)
    (far : ∀ i ≠ i₀, ∀ j ≠ j₀, d < ‖a i-b j‖)
    (ha : ∀ i ≠ i₀, ‖a i-b j₀‖ < d) (hb : ∀ j ≠ j₀, ‖a i₀-b j‖ < d) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    ‖A-B‖=d → (A-B)*Y=d • (c • Y) → (A-B)ᴴ*(c • Y)=d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian → False := by
  classical
  intro A B hn h₁ h₂ hc
  let V := U.valᴴ*Y
  have corner {i j} (h : ‖a i-b j‖ = d) : i=i₀ ∧ j=j₀ := by
    by_cases hi : i=i₀ <;> by_cases hj : j=j₀
    · exact ⟨hi,hj⟩
    · exact False.elim ((hb j hj).ne (hi ▸ h))
    · exact False.elim ((ha i hi).ne (hj ▸ h))
    · exact False.elim ((far i hi j hj).ne' h)
  have hp := phase_norm_of_proportional_pair (A-B) Y hd hn (fun hz ↦ hq (by rw [hz]; rfl)) h₁ h₂
  have active {i j} (h : a i = b j+d*c) : i=i₀ ∧ j=j₀ := by
    apply corner
    rw [h,add_sub_cancel_left, norm_mul,hp,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  obtain ⟨left,right⟩ := proportional_stationary_active_matches a b U Y c d q hq hn h₁ h₂ hc
  have left_zero (i) (hi : i ≠ i₀) : Y i 0 = 0 := by
    by_contra hn'
    obtain ⟨j,_,he⟩ := left i hn'
    exact hi (active he).1
  have right_zero (j) (hj : j ≠ j₀) : V j 0 = 0 := by
    by_contra hn'
    obtain ⟨i,_,he⟩ := right j hn'
    exact hj (active he).2
  obtain ⟨j,hj,he⟩ := left q hq
  have hV : V j₀ 0 ≠ 0 := (active he).2 ▸ hj
  have hU : U.val*U.valᴴ=1 := U.property.2
  have hmap : U.val*V=Y := by rw [show V=U.valᴴ*Y from rfl, ← Matrix.mul_assoc,hU,Matrix.one_mul]
  obtain ⟨i,hi⟩ := exists_ne i₀
  have hentry := congrFun (congrFun hmap i) 0
  rw [Matrix.mul_apply, Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [right_zero j hj,mul_zero]) (by simp),left_zero i hi] at hentry
  have hu : U.val i j₀ = 0 := (mul_eq_zero.mp hentry).resolve_right hV
  obtain ⟨l,hl,hdist⟩ := near_pair_in_unitary_row a b U i
  change ‖a i-b l‖ ≤ ‖A-B‖ at hdist
  rw [hn] at hdist
  by_cases eq : l=j₀
  · exact hl (eq ▸ hu)
  · exact (far i hi l eq).not_ge hdist

/-- For three spectral sites, a strict scalar matching gap and a single stationary
singular-vector pair at an attained one-copy optimum imply amplification invariance.
The pair may have zero coordinates in either eigenbasis. -/
theorem orbitDist_amplify_order_three_of_stationary_pair_matching_gap (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (U : unitaryGroup (Fin 3) ℂ) (X Y : Matrix (Fin 3) (Fin 1) ℂ)
    (q : Fin 3) (hq : Y q 0 ≠ 0) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    let d := orbitDist A (diagonal b)
    ‖A-B‖=d → (A-B)*Y=d • X → (A-B)ᴴ*X=d • Y →
    ((Y*Xᴴ)*A+(Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    (∀ σ : Equiv.Perm (Fin 3), ∃ i, d < ‖a i-b (σ i)‖) →
    orbitDist (amplify k A) (amplify k (diagonal b))=d := by
  intro A B d hn h₁ h₂ hc hgap
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! hfit
  obtain ⟨i₀,j₀,far,ha,hb⟩ := strict_forbidden_square k a b d hfit hgap
  rcases right_inverse_or_proportional X Y q hq with ⟨R,hR⟩|⟨c,rfl⟩
  · exact hfit.not_ge (independent_order_three_no_gain k a b U X Y R d i₀ j₀ far h₁ h₂ hc hR)
  · obtain ⟨W,hw⟩ := exists_orbitDist_eq (amplify k A) (amplify k (diagonal b))
    have hd : 0 < d := (norm_nonneg _).trans_lt (hw ▸ hfit)
    exact proportional_order_three_no_corner a b U Y c d hd q hq i₀ j₀ far ha hb hn h₁ h₂ hc

/-- In order three, inactive columns in the two eigenbases determine the same
one-dimensional kernel of a surjective two-row frame. -/
theorem column_proportional_of_inactive_lines (U : unitaryGroup (Fin 3) ℂ)
    (T : Matrix (Fin 1 ⊕ Fin 1) (Fin 3) ℂ) (R : Matrix (Fin 3) (Fin 1 ⊕ Fin 1) ℂ) (hR : T*R=1)
    (i j : Fin 3) (hi : T.col i=0) (hj : (T*U.val).col j=0) :
    ∃ c : ℂ, c • Pi.single i 1 = U.val *ᵥ Pi.single j 1 := by
  have h₂ := T.rank_mul_le_left R
  rw [hR,rank_one] at h₂
  have hr : T.rank=2 := le_antisymm (by simpa [SiteSpin] using T.rank_le_card_height)
    (by simpa [SiteSpin] using h₂)
  have hk := T.mulVecLin.finrank_range_add_finrank_ker
  change T.rank + Module.finrank ℂ (LinearMap.ker T.mulVecLin) = Module.finrank ℂ (Fin 3 → ℂ) at hk
  rw [hr,show Module.finrank ℂ (Fin 3 → ℂ) = 3 by simp] at hk
  have hk' : Module.finrank ℂ (LinearMap.ker T.mulVecLin) = 1 := by omega
  have he : (Pi.single i 1 : Fin 3 → ℂ) ∈ LinearMap.ker T.mulVecLin := by
    simpa only [LinearMap.mem_ker,Matrix.mulVecLin_apply,mulVec_single_one] using hi
  have hne : (Pi.single i 1 : Fin 3 → ℂ) ≠ 0 := by intro h; simpa using congrFun h i
  have hu : U.val*ᵥPi.single j 1 ∈ LinearMap.ker T.mulVecLin := by
    change T *ᵥ (U.val *ᵥ Pi.single j 1) = 0
    rw [mulVec_mulVec,mulVec_single_one,hj]
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hk' he hne,Submodule.mem_span_singleton] at hu
  exact hu

private theorem inactive_lines_distance (a b : Fin 3 → ℂ) (U : unitaryGroup (Fin 3) ℂ)
    (T : Matrix SiteSpin (Fin 3) ℂ) (R : Matrix (Fin 3) SiteSpin ℂ) (hR : T*R=1)
    (i j : Fin 3) (hi : T.col i=0) (hj : (T*U.val).col j=0) :
    ‖a i-b j‖ ≤ ‖diagonal a-U.val*diagonal b*U.valᴴ‖ := by
  obtain ⟨c,hc⟩ := column_proportional_of_inactive_lines U T R hR i j hi hj
  have hU : U.valᴴ*U.val=1 := U.property.1
  have H := congrArg (U.valᴴ*ᵥ·) hc
  change U.valᴴ *ᵥ (c • Pi.single i 1) = U.valᴴ *ᵥ (U.val *ᵥ Pi.single j 1) at H
  rw [mulVec_smul,mulVec_mulVec,hU,one_mulVec,mulVec_single_one] at H
  have hc' (p) : c * star (U.val i p) = (Pi.single j (1:ℂ) : Fin 3 → ℂ) p := congrFun H p
  have hn : c ≠ 0 := by intro z; have := hc' j; simp [z] at this
  obtain ⟨p,hp,hcost⟩ := near_pair_in_unitary_row a b U i
  have heq : p=j := by
    by_contra z
    have h := hc' p
    simp [z,hn,hp] at h
  rwa [heq] at hcost

private theorem overlap_of_large_triples : ∀ (s t : Finset (Fin 3)), 2 ≤ s.card → 2 ≤ t.card →
    ∃ q ∈ s, q ∈ t := by decide

private theorem different_in_large_triple : ∀ (s : Finset (Fin 3)) (v : Fin 3), 2 ≤ s.card →
    ∃ q ∈ s, q ≠ v := by decide

/-- If at most one scalar edge attains the one-copy distance in order three,
a stationary pair with independent columns implies amplification invariance.
All spectral sites may have arbitrary support in either singular vector. -/
theorem orbitDist_amplify_order_three_of_independent_pair_unique_saturation (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (U : unitaryGroup (Fin 3) ℂ) (X Y : Matrix (Fin 3) (Fin 1) ℂ)
    (R : Matrix (Fin 3) (Fin 1 ⊕ Fin 1) ℂ) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    let d := orbitDist A (diagonal b)
    let T := fromRows Yᴴ Xᴴ
    ‖A-B‖=d → (A-B)*Y=d • X → (A-B)ᴴ*X=d • Y →
    ((Y*Xᴴ)*A+(Y*Xᴴ)ᴴ*Aᴴ).IsHermitian → T*R=1 →
    (∀ p q : Fin 3 × Fin 3, ‖a p.1-b p.2‖=d → ‖a q.1-b q.2‖=d → p=q) →
    orbitDist (amplify k A) (amplify k (diagonal b))=d := by
  classical
  intro A B d T hn h₁ h₂ hc hR unique
  apply le_antisymm (orbitDist_amplify_le ..)
  by_contra! hfit
  obtain ⟨u,v,hsize,far,_,_,hu,hv⟩ := hall_rectangle_of_strict_fit k a b hfit (le_refl d)
  simp only [Fintype.card_fin] at hsize hu hv
  let s := Finset.univ.filter fun i ↦ T.col i ≠ 0
  let t := Finset.univ.filter fun j ↦ (T*U.val).col j ≠ 0
  have hs : 2 ≤ s.card := frame_support_card T R hR
  have hU : U.val*U.valᴴ=1 := U.property.2
  have ht : 2 ≤ t.card := frame_support_card (T*U.val) (U.valᴴ*R) (by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.val, hU, Matrix.one_mul, hR])
  obtain ⟨S,hS,ha,hb⟩ := stationary_active_contacts a b U X Y R d h₁ h₂ hc hR
  have widths (i) (hi : i ∈ s) (j) (hj : j ∈ t) : ‖a i-b j‖ ≤ d := by
    by_contra! H
    have h := two_dimensional_one_far_contact_rectangle k a b s t (by simp only [Fintype.card_fin]; omega) S hS (-d) 0
      (fun q hq ↦ ha q (Finset.mem_filter.mp hq).2) (fun q hq ↦ hb q (Finset.mem_filter.mp hq).2)
      ⟨i,hi,j,hj,by simpa using H⟩
    exact hfit.not_ge (by simpa only [zero_sub,neg_neg] using h)
  obtain ⟨i,hi,hi'⟩ := overlap_of_large_triples u s (by omega) hs
  obtain ⟨j,hj,hj'⟩ := overlap_of_large_triples v t (by omega) ht
  have cost : ‖a i-b j‖ = d := le_antisymm (widths i hi' j hj') (far i hi j hj)
  obtain ⟨p,hp,hpi⟩ := different_in_large_triple u i (by omega)
  obtain ⟨q,hq,hqj⟩ := different_in_large_triple v j (by omega)
  have hz : T.col p = 0 := by
    by_contra h
    have hp' : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact hpi (congrArg Prod.fst (unique (p,j) (i,j) (le_antisymm (widths p hp' j hj') (far p hp j hj)) cost))
  have hz' : (T*U.val).col q = 0 := by
    by_contra h
    have hq' : q ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    exact hqj (congrArg Prod.snd (unique (i,q) (i,j) (le_antisymm (widths i hi' q hq') (far i hi q hq)) cost))
  have H := inactive_lines_distance a b U T R hR p q hz hz'
  change ‖a p-b q‖ ≤ ‖A-B‖ at H
  rw [hn] at H
  exact hpi (congrArg Prod.fst (unique (p,q) (i,j) (le_antisymm H (far p hp q hq)) cost))

omit [DecidableEq I] [Nonempty I] in
private theorem single_active_entry (M : Mat I) (V : Matrix I (Fin 1) ℂ) (p : I)
    (hv : ∀ l ≠ p, V l 0=0) (i : I) : (M*V) i 0 = M i p*V p 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single p (fun l _ hl ↦ by rw [hv l hl,mul_zero]) (by simp)]

omit [Nonempty I] in
/-- For a positive attained radius, if only one scalar cross edge can saturate
that radius, a proportional stationary pair forces the unitary to map the
corresponding right coordinate eigenline onto the left one. -/
theorem proportional_stationary_single_saturation (a b : I → ℂ) (U : unitaryGroup I ℂ)
    (Y : Matrix I (Fin 1) ℂ) (c : ℂ) (d : ℝ) (hd : 0<d) (q : I) (hq : Y q 0 ≠ 0) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    ‖A-B‖=d → (A-B)*Y=d • (c • Y) → (A-B)ᴴ*(c • Y)=d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    (∀ p r : I × I, ‖a p.1-b p.2‖=d → ‖a r.1-b r.2‖=d → p=r) →
    ∃ j, ‖a q-b j‖=d ∧ ‖U.val q j‖=1 ∧
      (∀ i ≠ q, U.val i j=0) ∧ (∀ l ≠ j, U.val q l=0) := by
  intro A B hn h₁ h₂ hc unique
  let V := U.valᴴ*Y
  obtain ⟨j,hj,hdiff,hcost⟩ := proportional_stationary_active_distance a b U Y c d hd q hq hn h₁ h₂ hc
  obtain ⟨left,right⟩ := proportional_stationary_active_matches a b U Y c d q hq hn h₁ h₂ hc
  have exact_pair {i l} (h : a i=b l+d*c) : (i,l)=(q,j) := by
    apply unique _ _ _ hcost
    rw [h,add_sub_cancel_left,← hdiff,hcost]
  have left_zero (i) (hi : i≠q) : Y i 0=0 := by
    by_contra hz
    obtain ⟨l,_,h⟩ := left i hz
    exact hi (congrArg Prod.fst (exact_pair h))
  have right_zero (l) (hl : l≠j) : V l 0=0 := by
    by_contra hz
    obtain ⟨i,_,h⟩ := right l hz
    exact hl (congrArg Prod.snd (exact_pair h))
  have hU : U.val*U.valᴴ=1 := U.property.2
  have hmap : U.val*V=Y := by rw [show V=U.valᴴ*Y from rfl, ← Matrix.mul_assoc,hU,Matrix.one_mul]
  have hu (i) (hi : i≠q) : U.val i j=0 := by
    have H := single_active_entry U.val V j right_zero i
    rw [hmap,left_zero i hi] at H
    exact (mul_eq_zero.mp H.symm).resolve_right hj
  have hv (l) (hl : l≠j) : U.val q l=0 := by
    have H := single_active_entry U.valᴴ Y q left_zero l
    change V l 0 = star (U.val q l)*Y q 0 at H
    rw [right_zero l hl] at H
    exact (map_eq_zero (starRingEnd ℂ)).mp ((mul_eq_zero.mp H.symm).resolve_right hq)
  refine ⟨j,hcost,?_,hu,hv⟩
  have hU' : U.valᴴ*U.val=1 := U.property.1
  have H := congrFun (congrFun hU' j) j
  rw [Matrix.mul_apply,Finset.sum_eq_single q (fun i _ hi ↦ by simp [hu i hi]) (by simp),Matrix.one_apply_eq] at H
  change star (U.val q j)*U.val q j=1 at H
  have h := congrArg norm H
  rw [norm_mul,norm_star,norm_one] at h
  nlinarith only [h,norm_nonneg (U.val q j)]

/-- A strict order-three gain with a proportional pair and a unique saturation
would put the matched coordinate eigenlines at the sole equality in the Hall
square. Its other three entries are strictly far and all four arms are strictly near. -/
theorem order_three_gain_proportional_unique_saturation (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (U : unitaryGroup (Fin 3) ℂ) (Y : Matrix (Fin 3) (Fin 1) ℂ) (c : ℂ)
    (q : Fin 3) (hq : Y q 0≠0) :
    let A := diagonal a
    let B := U.val*diagonal b*U.valᴴ
    let d := orbitDist A (diagonal b)
    ‖A-B‖=d → (A-B)*Y=d • (c • Y) → (A-B)ᴴ*(c • Y)=d • Y →
    ((Y*(c • Y)ᴴ)*A + (Y*(c • Y)ᴴ)ᴴ*Aᴴ).IsHermitian →
    (∀ p r : Fin 3 × Fin 3, ‖a p.1-b p.2‖=d → ‖a r.1-b r.2‖=d → p=r) →
    orbitDist (amplify k A) (amplify k (diagonal b))<d →
    ∃ i₀ j₀ j : Fin 3, q≠i₀ ∧ j≠j₀ ∧ ‖a q-b j‖=d ∧ ‖U.val q j‖=1 ∧
      (∀ i ≠ q, U.val i j=0) ∧ (∀ l ≠ j, U.val q l=0) ∧
      (∀ i ≠ i₀, ∀ l ≠ j₀, (i,l)≠(q,j) → d<‖a i-b l‖) ∧
      (∀ i ≠ i₀, ‖a i-b j₀‖<d) ∧ (∀ l ≠ j₀, ‖a i₀-b l‖<d) := by
  intro A B d hn h₁ h₂ hc unique hfit
  obtain ⟨W,hw⟩ := exists_orbitDist_eq (amplify k A) (amplify k (diagonal b))
  have hd : 0<d := (norm_nonneg _).trans_lt (hw ▸ hfit)
  obtain ⟨j,hcost,hu,hcol,hrow⟩ := proportional_stationary_single_saturation a b U Y c d hd q hq hn h₁ h₂ hc unique
  obtain ⟨i₀,j₀,far,ha,hb⟩ := order_three_hall_shape_at k a b hfit (le_refl d)
  have hi : q≠i₀ := by
    rintro rfl
    have hj : j=j₀ := by by_contra h; exact (hb j h).ne hcost
    subst j₀
    obtain ⟨p,hp⟩ := exists_ne q
    obtain ⟨l,hl,hclose⟩ := near_pair_in_unitary_row a b U p
    change ‖a p-b l‖ ≤ ‖A-B‖ at hclose
    rw [hn] at hclose
    by_cases eq : l=j
    · exact hl (eq ▸ hcol p hp)
    · exact hp (congrArg Prod.fst (unique (p,l) (q,j) (le_antisymm hclose (far p hp l eq)) hcost))
  have hj : j≠j₀ := by rintro rfl; exact (ha q hi).ne hcost
  refine ⟨i₀,j₀,j,hi,hj,hcost,hu,hcol,hrow,?_,ha,hb⟩
  intro i hip l hlp hne
  exact (far i hip l hlp).lt_of_ne (fun eq ↦ hne (unique (i,l) (q,j) eq.symm hcost))

end UnitaryOrbitAmplification
