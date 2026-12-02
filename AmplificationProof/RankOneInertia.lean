/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.PencilUpdate

/-! # Signed inertia of a rank-one Hermitian update -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- Strict negative eigenvalue count, including multiplicities. -/
noncomputable def negativeCount (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ z.re < 0)

/-- Nonpositive eigenvalue count, including multiplicities at zero. -/
noncomputable def nonpositiveCount (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ z.re ≤ 0)

private noncomputable def cutoffCount (closed : Bool) (A : Mat J) : ℕ :=
  A.charpoly.roots.countP (fun z ↦ if closed then z.re ≤ 0 else z.re < 0)

private theorem cutoffCount_eq (closed : Bool) {A : Mat J} (hA : A.IsHermitian) :
    cutoffCount closed A =
      (Finset.univ.filter fun i ↦ if closed then hA.eigenvalues i ≤ 0 else hA.eigenvalues i < 0).card := by
  rw [cutoffCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
  cases closed <;> rfl

private theorem cutoffCount_constant_of_rank [Nonempty J] (closed : Bool) (F : ℝ → Mat J)
    (hF : ∀ t, (F t).IsHermitian) (hc : Continuous F) (hr : ∀ t, (F t).rank = (F 0).rank)
    (s t : ℝ) : cutoffCount closed (F s) = cutoffCount closed (F t) := by
  classical
  let f t i := (hF t).eigenvalues i
  let support t := Finset.univ.filter fun i ↦ f t i ≠ 0
  have hcard t : (support t).card = (F t).rank := by
    rw [(hF t).rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hl : IsLocallyConstant (fun w ↦ cutoffCount closed (F w)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    have hs : ∀ᶠ v in nhds w, ∀ i, (f w i < 0 → f v i < 0) ∧ (0 < f w i → 0 < f v i) := by
      apply Filter.eventually_all.mpr
      intro i
      have hci : Continuous (fun v ↦ f v i) := continuous_ordered_eigenvalue F hF hc _
      rcases lt_trichotomy (f w i) 0 with h | h | h
      · filter_upwards [hci.continuousAt.eventually_lt continuousAt_const h] with v hv
        exact ⟨fun _ ↦ hv, fun hp ↦ (h.asymm hp).elim⟩
      · simp [h]
      · filter_upwards [continuousAt_const.eventually_lt hci.continuousAt h] with v hv
        exact ⟨fun hn ↦ (h.asymm hn).elim, fun _ ↦ hv⟩
    filter_upwards [hs] with v hv
    have hsub : support w ⊆ support v := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.lt_or_gt.elim
        (fun hn ↦ ((hv i).1 hn).ne) (fun hp ↦ ((hv i).2 hp).ne'))⟩
    have he := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard, hr w, hr v])
    rw [cutoffCount_eq closed (hF v), cutoffCount_eq closed (hF w)]
    congr 1
    apply Finset.filter_congr
    intro i _
    change (if closed then f v i ≤ 0 else f v i < 0) ↔ (if closed then f w i ≤ 0 else f w i < 0)
    rcases lt_trichotomy (f w i) 0 with hn | hz | hp
    · cases closed <;> simp [hn, hn.le, (hv i).1 hn, ((hv i).1 hn).le]
    · have hi : i ∉ support w := by simp [support, hz]
      rw [he] at hi
      have hvz : f v i = 0 := by simpa [support] using hi
      simp [hvz, hz]
    · cases closed <;> simp [hp.not_ge, hp.not_gt, ((hv i).2 hp).not_ge, ((hv i).2 hp).not_gt]
  exact hl.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ s) (Set.mem_univ t)

private theorem cutoffCount_square [Nonempty K] (closed : Bool) (A : Mat J) (L : Matrix J K ℂ) (E : Mat K)
    (hA : A.IsHermitian) (hE : E.IsHermitian) :
    cutoffCount closed (fromBlocks A (A*L) (Lᴴ*A) (E + Lᴴ*A*L)) = cutoffCount closed A + cutoffCount closed E := by
  classical
  let V (t : ℝ) := t • L
  let F (t : ℝ) := fromBlocks A (A*V t) ((V t)ᴴ*A) (E + (V t)ᴴ*A*V t)
  have hv (t) : (F t).IsHermitian := hA.fromBlocks (by rw [conjTranspose_mul, hA.eq])
    (hE.add (isHermitian_conjTranspose_mul_mul (V t) hA))
  have hc : Continuous F := by
    apply continuous_matrix
    rintro (i | i) (j | j) <;> simp only [F, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, V] <;> fun_prop
  have h₀ : F 0 = fromBlocks A 0 0 E := by simp [F, V]
  have hr (t : ℝ) : (F t).rank = (F 0).rank := by
    have he : F t = fromBlocks (1 : Mat J) 0 (V t)ᴴ (1 : Mat K) * fromBlocks A 0 0 E *
        fromBlocks (1 : Mat J) (V t) 0 (1 : Mat K) := by
      simp [F, fromBlocks_multiply, add_comm]
    rw [he, h₀, rank_mul_eq_left_of_det_ne_zero _ _ (by simp),
      rank_mul_eq_right_of_det_ne_zero _ _ (by simp)]
  have h₁ : F 1 = fromBlocks A (A*L) (Lᴴ*A) (E+Lᴴ*A*L) := by simp [F, V]
  rw [← h₁, cutoffCount_constant_of_rank closed F hv hc hr 1 0, h₀, cutoffCount,
    charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero E.charpoly_monic.ne_zero),
    Multiset.countP_add]
  rfl

private theorem cutoffCount_schur [Nonempty K] (closed : Bool) (A : Mat J) (B : Matrix J K ℂ) (D : Mat K)
    (hA : A.IsHermitian) (hD : D.IsHermitian) (ha : A.det ≠ 0) :
    cutoffCount closed (fromBlocks A B Bᴴ D) =
      cutoffCount closed A + cutoffCount closed (D - Bᴴ * A⁻¹ * B) := by
  let L := A⁻¹*B
  have hL : A*L = B := by rw [show A*L = (A*A⁻¹)*B from (Matrix.mul_assoc ..).symm,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha), Matrix.one_mul]
  have hstar : Lᴴ*A = Bᴴ := by simpa only [conjTranspose_mul, hA.eq] using congrArg conjTranspose hL
  have h := cutoffCount_square closed A L (D - Bᴴ*A⁻¹*B) hA
    (hD.sub (isHermitian_conjTranspose_mul_mul B hA.inv))
  simpa only [hL, hstar, L, ← Matrix.mul_assoc, sub_add_cancel] using h

/-- Negative inertia adds under Schur complementation at an invertible Hermitian
pivot, including when the Schur complement is singular. -/
theorem negativeCount_schur [Nonempty K] (A : Mat J) (B : Matrix J K ℂ) (D : Mat K)
    (hA : A.IsHermitian) (hD : D.IsHermitian) (ha : A.det ≠ 0) :
    negativeCount (fromBlocks A B Bᴴ D) = negativeCount A + negativeCount (D - Bᴴ * A⁻¹ * B) :=
  cutoffCount_schur false A B D hA hD ha

private noncomputable def realBlock (c : ℝ) : Mat Unit := diagonal fun _ ↦ (c : ℂ)

private theorem det_realBlock (c : ℝ) : (realBlock c).det = (c : ℂ) := by simp [realBlock]

private theorem cutoffCount_realBlock (closed : Bool) (c : ℝ) :
    cutoffCount closed (realBlock c) = if (if closed then c ≤ 0 else c < 0) then 1 else 0 := by
  cases closed <;> simp [cutoffCount, realBlock, charpoly_diagonal, ← Multiset.cons_zero, Multiset.countP_cons]

/-- The scalar resolvent in a proposed update direction. -/
noncomputable def resolventValue (A : Mat J) (u : Matrix J Unit ℂ) : ℝ :=
  ((uᴴ * A⁻¹ * u) () ()).re

private theorem resolvent_block {A : Mat J} (hA : A.IsHermitian) (u : Matrix J Unit ℂ) :
    uᴴ * A⁻¹ * u = realBlock (resolventValue A u) := by
  have h := (isHermitian_conjTranspose_mul_mul u hA.inv).apply () ()
  obtain ⟨x, hx⟩ := RCLike.conj_eq_iff_real.mp h
  ext ⟨⟩ ⟨⟩
  simp [realBlock, resolventValue, hx]

private theorem realBlock_sub (x y : ℝ) : realBlock x - realBlock y = realBlock (x-y) := by
  ext ⟨⟩ ⟨⟩
  simp [realBlock]

private theorem realBlock_hermitian (x : ℝ) : (realBlock x).IsHermitian := by
  rw [IsHermitian, realBlock, diagonal_conjTranspose]
  simp

/-- A border in the range of a possibly singular pivot has one jump. Both
endpoint conventions are explicit, even when the pivot has several zero modes. -/
theorem hyperplane_pivot_counts (A : Mat J) (hA : A.IsHermitian) (g L : Matrix J Unit ℂ)
    (hg : A*L = g) (b x : ℝ) :
    let t := ((Lᴴ*A*L) () ()).re - b
    let M := fromBlocks A g gᴴ (diagonal (fun _ : Unit ↦ ((b+x : ℝ) : ℂ)))
    negativeCount M = negativeCount A + (if x < t then 1 else 0) ∧
    nonpositiveCount M = nonpositiveCount A + (if x ≤ t then 1 else 0) := by
  let q := ((Lᴴ*A*L) () ()).re
  have hreal : Lᴴ*A*L = realBlock q := by
    obtain ⟨s, hs⟩ := RCLike.conj_eq_iff_real.mp ((isHermitian_conjTranspose_mul_mul L hA).apply () ())
    ext ⟨⟩ ⟨⟩
    simp [q, realBlock, hs]
  have hstar : Lᴴ*A = gᴴ := by simpa only [conjTranspose_mul, hA.eq] using congrArg conjTranspose hg
  have hsum : realBlock (b+x-q) + Lᴴ*A*L = realBlock (b+x) := by
    rw [hreal, ← realBlock_sub, sub_add_cancel]
  have h (closed : Bool) := cutoffCount_square closed A L (realBlock (b+x-q)) hA (realBlock_hermitian _)
  simp only [hsum] at h
  simp only [hg, hstar, cutoffCount_realBlock] at h
  have h₁ : b+x-q < 0 ↔ x < q-b := by constructor <;> intro h' <;> linarith
  have h₂ : b+x-q ≤ 0 ↔ x ≤ q-b := by constructor <;> intro h' <;> linarith
  change (cutoffCount false (fromBlocks A g gᴴ (realBlock (b+x))) = cutoffCount false A + (if x < q-b then 1 else 0)) ∧
    (cutoffCount true (fromBlocks A g gᴴ (realBlock (b+x))) = cutoffCount true A + (if x ≤ q-b then 1 else 0))
  exact ⟨by simpa only [Bool.false_eq_true, ↓reduceIte, h₁] using h false,
    by simpa only [↓reduceIte, h₂] using h true⟩

omit [Fintype J] [DecidableEq J] in
private theorem scalar_schur_term (u : Matrix J Unit ℂ) (c : ℝ) :
    u * (realBlock c)⁻¹ * uᴴ = c⁻¹ • (u*uᴴ) := by
  ext i j
  simp [realBlock, Matrix.mul_apply, Ring.inverse_eq_inv, Complex.real_smul]
  ring

private theorem cutoffCount_regular (closed : Bool) {A : Mat J} (hA : A.IsHermitian) (ha : A.det ≠ 0) :
    cutoffCount closed A = negativeCount A := by
  change cutoffCount closed A = cutoffCount false A
  rw [cutoffCount_eq closed hA, cutoffCount_eq false hA]
  rw [hA.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff] at ha
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hne : hA.eigenvalues i ≠ 0 := fun hz ↦ ha i hi (by simp [hz])
  cases closed <;> simp [le_iff_lt_or_eq, hne]

/-- The updated site is regular precisely away from its scalar resolvent. -/
theorem rankOne_regular_iff (A : Mat J) (hA : A.IsHermitian) (ha : A.det ≠ 0)
    (u : Matrix J Unit ℂ) (c : ℝ) (hc : c ≠ 0) :
    (A-c⁻¹ • (u*uᴴ)).det ≠ 0 ↔ c ≠ resolventValue A u := by
  let D := realBlock c
  let Z := fromBlocks A u uᴴ D
  have hd : D.det ≠ 0 := by
    change (realBlock c).det ≠ 0
    rw [det_realBlock]
    exact_mod_cast hc
  let _ := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha)
  let _ := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)
  have htop : Z.det = A.det * ((c-resolventValue A u : ℝ) : ℂ) := by
    rw [show Z = fromBlocks A u uᴴ (realBlock c) from rfl, det_fromBlocks₁₁,
      invOf_eq_nonsing_inv, resolvent_block hA, realBlock_sub, det_realBlock]
  have hbot : Z.det = D.det * (A-c⁻¹ • (u*uᴴ)).det := by
    simp only [Z, det_fromBlocks₂₂, invOf_eq_nonsing_inv, D, scalar_schur_term]
  calc
    _ ↔ D.det * (A-c⁻¹ • (u*uᴴ)).det ≠ 0 := ⟨mul_ne_zero hd, right_ne_zero_of_mul⟩
    _ ↔ _ := by rw [← hbot, htop, mul_ne_zero_iff, and_iff_right ha, Complex.ofReal_ne_zero, sub_ne_zero]

private theorem rankOne_crossing_count [Nonempty J] (closed : Bool) (A : Mat J)
    (hA : A.IsHermitian) (ha : A.det ≠ 0) (u : Matrix J Unit ℂ) (c : ℝ) (hc : c ≠ 0) :
    cutoffCount closed (A-c⁻¹ • (u*uᴴ)) + (if c < 0 then 1 else 0) =
      negativeCount A + (if (if closed then c ≤ resolventValue A u else c < resolventValue A u) then 1 else 0) := by
  let D := realBlock c
  let Z := fromBlocks A u uᴴ D
  have hd : D.det ≠ 0 := by
    change (realBlock c).det ≠ 0
    rw [det_realBlock]
    exact_mod_cast hc
  have htop := cutoffCount_schur closed A u D hA (realBlock_hermitian c) ha
  have hbot := cutoffCount_schur closed D uᴴ A (realBlock_hermitian c) hA hd
  have hswap : fromBlocks D uᴴ u A = reindex (Equiv.sumComm J Unit) (Equiv.sumComm J Unit) Z := by
    ext (i | i) (j | j) <;> rfl
  have hsame : cutoffCount closed (fromBlocks D uᴴ u A) = cutoffCount closed Z := by
    rw [hswap, cutoffCount, charpoly_reindex]; rfl
  simp only [conjTranspose_conjTranspose, hsame, D, scalar_schur_term, cutoffCount_realBlock] at hbot
  change cutoffCount closed Z = _ at htop
  simp only [D, resolvent_block hA, realBlock_sub, cutoffCount_realBlock, sub_neg, sub_nonpos,
    cutoffCount_regular closed hA ha] at htop
  have hlt : c ≤ 0 ↔ c < 0 := le_iff_lt_or_eq.trans (or_iff_left hc)
  cases closed <;> simp only [Bool.false_eq_true, ↓reduceIte, hlt] at htop hbot ⊢ <;> omega

/-- The original strict left count and weak right count have different endpoint
conventions. At a singular crossing the weak count gains exactly one over the strict count. -/
theorem rankOne_cutoff_counts [Nonempty J] (A : Mat J) (hA : A.IsHermitian) (ha : A.det ≠ 0)
    (u : Matrix J Unit ℂ) (c : ℝ) (hc : c ≠ 0) :
    (negativeCount (A-c⁻¹ • (u*uᴴ)) + (if c < 0 then 1 else 0) =
      negativeCount A + (if c < resolventValue A u then 1 else 0)) ∧
    (nonpositiveCount (A-c⁻¹ • (u*uᴴ)) + (if c < 0 then 1 else 0) =
      negativeCount A + (if c ≤ resolventValue A u then 1 else 0)) :=
  ⟨rankOne_crossing_count false A hA ha u c hc, rankOne_crossing_count true A hA ha u c hc⟩


end UnitaryOrbitAmplification
