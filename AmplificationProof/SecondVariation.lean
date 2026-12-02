/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Second variation at a common contact subspace -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J K I : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

/-- The second-order Schur complement for a contact with positive transverse gap. -/
noncomputable def contactCurvature (A B : Mat J) : Mat J :=
  (B-A) - (B+A)*(B-A)⁻¹*(B+A)

theorem contactCurvature_isHermitian {X Y : Mat J} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (contactCurvature X Y).IsHermitian := by
  apply (hY.sub hX).sub
  simpa only [(hY.add hX).eq] using isHermitian_conjTranspose_mul_mul (Y+X) (hY.sub hX).inv

/-- A continuous Hermitian path through a positive definite matrix stays positive near zero. -/
theorem eventually_posDef [Nonempty J] (F : ℝ → Mat J) (hF : ∀ t, (F t).IsHermitian)
    (hcont : Continuous F) (h₀ : (F 0).PosDef) : ∀ᶠ t in 𝓝 (0 : ℝ), (F t).PosDef := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < (hF t).eigenvalues i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t ↦ (hF t).eigenvalues i) := continuous_ordered_eigenvalue F hF hcont _
    exact continuousAt_const.eventually_lt hc.continuousAt (h₀.eigenvalues_pos i)
  filter_upwards [he] with t ht using (hF t).posDef_iff_eigenvalues_pos.mpr ht

private theorem posDef_schur {A : Mat J} (B : Matrix J K ℂ) (D : Mat K)
    (hA : A.PosDef) (hD : (D-Bᴴ*A⁻¹*B).PosDef) : (fromBlocks A B Bᴴ D).PosDef := by
  let _ := A.invertibleOfIsUnitDet (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hp := (PosDef.fromBlocks₁₁ B D hA).mpr hD.posSemidef
  apply hp.posDef_iff_det_ne_zero.mpr
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact mul_ne_zero (ne_of_gt hA.det_pos) (ne_of_gt hD.det_pos)

private def liftZero (A : Mat J) : Mat (J ⊕ K) := fromBlocks A 0 0 0

/-- A positive compression of the curvature gives a strict Cayley variation. The
lower block is the common kernel and may have arbitrary positive dimension.
Clearing the Cayley denominator keeps the path polynomial in its parameter. -/
theorem cayley_contact_improvement [Nonempty K] (A B : Mat J) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : (B-A).PosDef) (G : Mat (J ⊕ K))
    (hg : (G.toBlocks₁₂ᴴ * contactCurvature A B * G.toBlocks₁₂).PosDef) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      let P := (1 : Mat (J ⊕ K)) + (t : ℂ) • G
      let M := (1 : Mat (J ⊕ K)) - (t : ℂ) • G
      (Pᴴ * fromBlocks B 0 0 (0 : Mat K) * P - Mᴴ * fromBlocks A 0 0 (0 : Mat K) * M).PosDef := by
  let g := G.toBlocks₁₂
  let T (t : ℝ) := fromBlocks (1 : Mat J) 0 0 ((t : ℂ) • (1 : Mat K))
  let V (s t : ℝ) := fromCols ((1 : Mat J) + ((s*t : ℝ) : ℂ) • G.toBlocks₁₁) ((s : ℂ) • g)
  let F (t : ℝ) := (V 1 t)ᴴ * B * V 1 t - (V (-1) t)ᴴ * A * V (-1) t
  have hF (t : ℝ) : (F t).IsHermitian :=
    (isHermitian_conjTranspose_mul_mul _ hB).sub (isHermitian_conjTranspose_mul_mul _ hA)
  have hcV (s) : Continuous (V s) := by
    apply continuous_matrix
    rintro i (j | j) <;> simp only [V, fromCols_apply_inl, fromCols_apply_inr] <;> fun_prop
  have hcF : Continuous F := by dsimp only [F]; fun_prop
  have h₀ : F 0 = fromBlocks (B-A) ((B+A)*g) (((B+A)*g)ᴴ) (gᴴ*(B-A)*g) := by
    simp only [F, V, mul_zero, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one,
      Complex.ofReal_neg, one_smul, neg_smul, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_one, conjTranspose_neg, conjTranspose_mul, conjTranspose_add, hB.eq, hA.eq,
      fromRows_mul, Matrix.neg_mul]
    ext (i | i) (j | j) <;>
      simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hpos : (F 0).PosDef := by
    rw [h₀]
    apply posDef_schur _ _ hd
    simpa only [contactCurvature, g, conjTranspose_mul, conjTranspose_add, hB.eq, hA.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using hg
  let R := fromCols (1 : Mat J) (0 : Matrix J K ℂ)
  have hR (C : Mat J) : Rᴴ * C * R = liftZero (K := K) C := by
    simp [R, liftZero, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul]
    ext (i | i) (j | j) <;> rfl
  have he (s t : ℝ) : R*((1 : Mat (J ⊕ K))+((s*t : ℝ) : ℂ) • G) = V s t*T t := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    simp only [V, T, fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_smul, smul_smul]
    ext i (j | j) <;> simp [R, g, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, mul_comm]
  have hT {t : ℝ} (ht : t ≠ 0) : IsUnit (T t) := by
    apply (isUnit_iff_isUnit_det _).mpr
    simp [T, ht]
  filter_upwards [(eventually_posDef F hF hcF hpos).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t hpos' ht
  have hp := ((hT (ne_of_gt ht)).posDef_star_left_conjugate_iff (x := F t)).mpr hpos'
  have he₁ := he 1 t
  have he₂ := he (-1) t
  simp only [one_mul, neg_one_mul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at he₁ he₂
  change Matrix.PosDef (_ * liftZero (K := K) B * _ - _ * liftZero (K := K) A * _)
  rw [← hR, ← hR]
  have hform (P : Mat (J ⊕ K)) (C : Mat J) : Pᴴ * (Rᴴ*C*R) * P = (R*P)ᴴ*C*(R*P) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hform, hform, he₁, he₂]
  simpa only [F, star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_assoc] using hp

/-- A physical unitary orbit that never gives strict domination has no positive
curvature compression. The representation may include amplification and a fixed
change of basis isolating the common kernel. -/
theorem physical_contact_second_variation [Nonempty K] (A B : Mat J) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : (B-A).PosDef) (ρ : Mat I →⋆ₐ[ℂ] Mat (J ⊕ K))
    (hn : ∀ U : unitaryGroup I ℂ,
      ¬ ((ρ U.val)ᴴ * fromBlocks B 0 0 (0 : Mat K) * ρ U.val -
        fromBlocks A 0 0 (0 : Mat K)).PosDef)
    (H : Mat I) (hH : Hᴴ = -H) :
    ¬ ((ρ H).toBlocks₁₂ᴴ * contactCurvature A B * (ρ H).toBlocks₁₂).PosDef := by
  intro hpos
  have hgain := cayley_contact_improvement A B hA hB hd (ρ H) hpos
  let P (t : ℝ) := (1 : Mat I)+(t : ℂ) • H
  let M (t : ℝ) := (1 : Mat I)-(t : ℂ) • H
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).det ≠ 0 := by
    have hc : Continuous fun t ↦ (M t).det := by dsimp [M]; fun_prop
    exact hc.continuousAt.eventually_ne (by simp [M])
  obtain ⟨t, ht, hdet⟩ := (hgain.and (hm.filter_mono nhdsWithin_le_nhds)).exists
  have hMu := isUnit_iff_ne_zero.mpr hdet
  let W := P t * (M t)⁻¹
  have hWM : W*M t = P t := by simp only [W, Matrix.mul_assoc, nonsing_inv_mul _ hMu, Matrix.mul_one]
  have hgram : (P t)ᴴ*P t = (M t)ᴴ*M t := by
    simp only [P, M, conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      hH, Complex.star_def, Complex.conj_ofReal, smul_neg]
    generalize (t : ℂ) • H = V
    noncomm_ring
  have hW : W ∈ unitaryGroup I ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    change Wᴴ * W = 1
    have hinv : (M t)⁻¹ᴴ * (M t)ᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hMu, conjTranspose_one]
    calc
      _ = (M t)⁻¹ᴴ * ((P t)ᴴ*P t) * (M t)⁻¹ := by simp only [W, conjTranspose_mul, Matrix.mul_assoc]
      _ = ((M t)⁻¹ᴴ*(M t)ᴴ) * (M t*(M t)⁻¹) := by rw [hgram]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv, mul_nonsing_inv _ hMu, Matrix.one_mul]
  apply hn ⟨W, hW⟩
  have hunit := (M t).isUnit_iff_isUnit_det.mpr hMu
  apply ((hunit.map ρ).posDef_star_left_conjugate_iff (x :=
    (ρ W)ᴴ * liftZero (K := K) B * ρ W - liftZero (K := K) A)).mp
  have he : (ρ (M t))ᴴ * ((ρ W)ᴴ*liftZero (K := K) B*ρ W) * ρ (M t) =
      (ρ (P t))ᴴ*liftZero (K := K) B*ρ (P t) := by
    have he' : ρ W * ρ (M t) = ρ (P t) := by rw [← map_mul, hWM]
    calc
      _ = (ρ W * ρ (M t))ᴴ * liftZero B * (ρ W * ρ (M t)) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [he']
  change ((ρ (M t))ᴴ * ((ρ W)ᴴ*liftZero B*ρ W-liftZero A) * (ρ (M t))).PosDef
  rw [Matrix.mul_sub, Matrix.sub_mul, he]
  simpa only [M, P, map_add, map_sub, map_one, map_smul, liftZero] using ht

/-- Strict positivity above a Hermitian dilation gives a strict operator norm bound. -/
theorem norm_lt_of_posDef_dilation [Nonempty I] (M : Mat I) (d : ℝ)
    (hp : (d • (1 : Mat (I ⊕ I)) - hermitianDilation M).PosDef) : ‖M‖ < d := by
  have hmin : orbitDist M 0 = ‖M-0‖ := by
    obtain ⟨U, hU⟩ := exists_orbitDist_eq M 0
    simpa using hU
  obtain ⟨R, _, htr, he, _⟩ := orbit_minimizer_density M 0 hmin
  simp only [sub_zero] at he
  obtain ⟨i, hi⟩ : ∃ i, R.col i ≠ 0 := by
    by_contra! h
    have hzero : R = 0 := by ext j i; exact congrFun (h i) j
    simp [hzero] at htr
  let v := R.col i
  have h₁ : 0 < (star v ⬝ᵥ v).re := by
    simpa using (PosDef.one (R := ℂ)).re_dotProduct_pos (show v ≠ 0 from hi)
  have he' : hermitianDilation M *ᵥ v = ‖M‖ • v := by
    change hermitianDilation M *ᵥ R.col i = _
    rw [← mulVec_single_one R i, mulVec_mulVec, he, smul_mulVec, mulVec_single_one]
  have hv : (d • (1 : Mat (I ⊕ I)) - hermitianDilation M) *ᵥ v = (d-‖M‖) • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, he', sub_smul]
  have h₂ := hp.re_dotProduct_pos (show v ≠ 0 from hi)
  rw [hv, dotProduct_smul] at h₂
  change 0 < ((d-‖M‖) • (star v ⬝ᵥ v)).re at h₂
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h₂
  exact sub_pos.mp ((mul_pos_iff_of_pos_right h₁).mp h₂)

/-- Physical operators act identically on the two spin components. -/
def twoSpinPhysical : Mat I →⋆ₐ[ℂ] Mat (I ⊕ I) where
  toFun X := fromBlocks X 0 0 X
  map_one' := fromBlocks_one
  map_zero' := fromBlocks_zero
  map_add' _ _ := by simp [fromBlocks_add]
  map_mul' _ _ := by simp [fromBlocks_multiply]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    simpa only [fromBlocks_smul, smul_zero] using congrArg (c • ·) (fromBlocks_one (l := I) (m := I) (α := ℂ))
  map_star' X := by change _ = (fromBlocks X 0 0 X)ᴴ; simp [fromBlocks_conjTranspose, star_eq_conjTranspose]

private theorem spin_conjugate (M H : Mat I) :
    (twoSpinPhysical H)ᴴ * hermitianDilation M * twoSpinPhysical H = hermitianDilation (Hᴴ*M*H) := by
  simp [twoSpinPhysical, hermitianDilation, fromBlocks_multiply, fromBlocks_conjTranspose,
    Matrix.mul_assoc]

/-- At a one-copy optimum, apply a common spin term, then use any unitary
coordinate change that puts its shared contact space last. Every physical skew
direction fails the positive-curvature test on that space. -/
theorem orbit_contact_second_variation [Nonempty I] [Nonempty K] (A B : Mat I) (d : ℝ)
    (hmin : d ≤ orbitDist A B) (C : Mat (I ⊕ I))
    (hC : ∀ U : unitaryGroup I ℂ, (twoSpinPhysical U.val)ᴴ * C * twoSpinPhysical U.val = C)
    (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ K)) (X Y : Mat J) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hx : φ (C+hermitianDilation A) = fromBlocks X 0 0 (0 : Mat K))
    (hy : φ (C+hermitianDilation B+d • 1) = fromBlocks Y 0 0 (0 : Mat K))
    (hd : (Y-X).PosDef) (H : Mat I) (hH : Hᴴ = -H) :
    let g := (φ (twoSpinPhysical H)).toBlocks₁₂
    ¬ (gᴴ * contactCurvature X Y * g).PosDef := by
  let ρ := φ.toStarAlgHom.comp (twoSpinPhysical (I := I))
  apply physical_contact_second_variation X Y hX hY hd ρ _ H hH
  intro U hpos
  let V := twoSpinPhysical U.val
  have hv : Vᴴ*V = 1 := by
    change (star (twoSpinPhysical U.val))*_ = _
    rw [← map_star, ← map_mul, U.property.1, map_one]
  have hbase : (Vᴴ*(C+hermitianDilation B+d • 1)*V - (C+hermitianDilation A)).PosDef := by
    let Z := Vᴴ*(C+hermitianDilation B+d • 1)*V-(C+hermitianDilation A)
    have hz : (φ Z).PosDef := by
      change (φ (Vᴴ*(C+hermitianDilation B+d • 1)*V-(C+hermitianDilation A))).PosDef
      rw [map_sub, map_mul, map_mul, ← star_eq_conjTranspose, map_star, hx, hy]
      exact hpos
    obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hz.posSemidef.nonneg
    have hZ : Z = (φ.symm W)ᴴ * φ.symm W := by
      change Z = star (φ.symm W) * φ.symm W
      rw [← map_star, ← map_mul, ← hW, φ.symm_apply_apply]
    have hu := hz.isUnit.map φ.symm
    apply (show Z.PosSemidef from hZ ▸ posSemidef_conjTranspose_mul_self _).posDef_iff_isUnit.mpr
    simpa using hu
  have hdil : (d • (1 : Mat (I ⊕ I)) - hermitianDilation (A-U.valᴴ*B*U.val)).PosDef := by
    have hsc : Vᴴ*(d • 1)*V = d • (1 : Mat (I ⊕ I)) := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hv]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hsc, hC U, spin_conjugate] at hbase
    rwa [map_sub, show d • (1 : Mat (I ⊕ I)) - (hermitianDilation A - hermitianDilation (U.valᴴ*B*U.val)) =
      (C+hermitianDilation (U.valᴴ*B*U.val)+d • 1) - (C+hermitianDilation A) by abel]
  exact (hmin.trans (orbitDist_le A B U)).not_gt (norm_lt_of_posDef_dilation _ _ hdil)

private theorem negativeCount_smul {A : Mat J} (hA : A.IsHermitian) (c : ℝ) :
    negativeCount (c • A) = (Finset.univ.filter fun i ↦ c * hA.eigenvalues i < 0).card := by
  let U := hA.eigenvectorUnitary
  let a (i : J) : ℂ := (c*hA.eigenvalues i : ℝ)
  have hu : (U.val)ᴴ*U.val = 1 := U.property.1
  have he : c • A = U.val * diagonal a * U.valᴴ := by
    have hl := congrArg (fun X : Mat J ↦ c • X) hA.spectral_theorem
    have ha : c • diagonal (RCLike.ofReal ∘ hA.eigenvalues : J → ℂ) = diagonal a := by
      ext i j
      by_cases h : i = j <;> simp [a, h, Complex.real_smul]
    rw [← ha, Matrix.mul_smul, Matrix.smul_mul]
    simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hl
  rw [negativeCount, he, charpoly_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul, charpoly_diagonal,
    Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.countP_map]
    rfl
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _

private theorem count_balanced (P Q : Mat J) :
    negativeCount (fromBlocks P Q Q P) = negativeCount (P+Q) + negativeCount (P-Q) := by
  let U : Mat (J ⊕ J) := fromBlocks (1 : Mat J) 0 1 1
  let V := fromBlocks P Q (Q-P) (P-Q)
  have h₁ : U*V = fromBlocks P Q Q P := by simp [U, V, fromBlocks_multiply]
  have h₂ : V*U = fromBlocks (P+Q) Q 0 (P-Q) := by simp [U, V, fromBlocks_multiply]
  rw [negativeCount, ← h₁, charpoly_mul_comm, h₂, charpoly_fromBlocks_zero₂₁,
    Polynomial.roots_mul (mul_ne_zero (P+Q).charpoly_monic.ne_zero (P-Q).charpoly_monic.ne_zero),
    Multiset.countP_add]
  rfl

/-- The positive index of the contact curvature is exactly the difference
between the strict left count and the weak right count on the transverse
space. The negative count of the negated curvature counts its positive eigenvalues. -/
theorem contactCurvature_inertia [Nonempty J] (A B : Mat J) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hd : (B-A).PosDef) :
    negativeCount (-contactCurvature A B) + nonpositiveCount B = negativeCount A := by
  let D := B-A
  let E := B+A
  have hE : E.IsHermitian := hB.add hA
  have hne : (-D).det ≠ 0 := by
    rw [det_neg]
    exact mul_ne_zero (by simp) (ne_of_gt hd.det_pos)
  have hs := negativeCount_schur (-D) (-E) (-D) hd.isHermitian.neg hd.isHermitian.neg hne
  have he : -D - (-E)ᴴ*(-D)⁻¹*(-E) = -contactCurvature A B := by
    have hi : (-D)⁻¹ = -D⁻¹ := Matrix.inv_eq_right_inv (by
      simp only [neg_mul_neg, Matrix.mul_nonsing_inv D (D.isUnit_iff_isUnit_det.mp hd.isUnit)])
    change _ = -(D-E*D⁻¹*E)
    simp only [conjTranspose_neg, hE.eq, hi, neg_mul_neg, Matrix.mul_neg]
    abel
  rw [he] at hs
  simp only [conjTranspose_neg, hE.eq] at hs
  rw [count_balanced] at hs
  have h₁ : -D + -E = (-2 : ℝ) • B := by simp only [D, E, neg_smul, two_smul]; abel
  have h₂ : -D - -E = (2 : ℝ) • A := by simp only [D, E, two_smul]; abel
  have h₃ : -D = (-1 : ℝ) • D := by simp
  rw [h₁, h₂, h₃, negativeCount_smul hB, negativeCount_smul hA, negativeCount_smul hd.isHermitian] at hs
  have h₀ : ∀ i, 0 < hd.isHermitian.eigenvalues i := hd.eigenvalues_pos
  simp only [neg_one_mul, neg_lt_zero, h₀, Finset.filter_true, Finset.card_univ] at hs
  have heA : negativeCount A = (Finset.univ.filter fun i ↦ hA.eigenvalues i < 0).card := by
    rw [negativeCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map]; rfl
  have heB : nonpositiveCount B = (Finset.univ.filter fun i ↦ hB.eigenvalues i ≤ 0).card := by
    rw [nonpositiveCount, hB.roots_charpoly_eq_eigenvalues, Multiset.countP_map]; rfl
  rw [heA, heB]
  have aux₁ (x : ℝ) : -2*x < 0 ↔ 0 < x := by constructor <;> intro h <;> linarith
  have aux₂ (x : ℝ) : 2*x < 0 ↔ x < 0 := by constructor <;> intro h <;> linarith
  simp only [aux₁, aux₂] at hs
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ hB.eigenvalues i ≤ 0)
  simp only [not_le, Finset.card_univ] at hcard
  omega

/-- The three real constraints for a trace-orthogonal two-spin frame to be
the image of a physical skew generator. -/
def spinCompatibility (T : Matrix I (Fin 2) ℂ) : Matrix I (Fin 2) ℂ →ₗ[ℝ] (ℝ × ℂ) where
  toFun W := (((Tᴴ*W) 0 0).re, (Tᴴ*W) 0 1 + star ((Tᴴ*W) 1 0))
  map_add' W V := by
    ext <;> simp [Matrix.mul_add]
    ring
  map_smul' c W := by
    ext <;> simp [Matrix.mul_smul, Complex.real_smul]

omit [DecidableEq I] in
private theorem skew_interpolant (T : Matrix I (Fin 2) ℂ) (L : Matrix (Fin 2) I ℂ) (hL : L*T = 1)
    (W : Matrix I (Fin 2) ℂ) (hortho : (Tᴴ*W).trace = 0) (hw' : spinCompatibility T W = 0) :
    ∃ G : Mat I, Gᴴ = -G ∧ G*T = W := by
  classical
  let Q := Tᴴ*W
  have hz : (Q 0 0).re = 0 := congrArg Prod.fst hw'
  have he : Q 0 1 + star (Q 1 0) = 0 := congrArg Prod.snd hw'
  have ht : Q 0 0 + Q 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two, Q] using hortho
  have hz' : (Q 1 1).re = 0 := by
    have h := congrArg Complex.re ht
    simpa [hz] using h
  have diag (z : ℂ) (h : z.re = 0) : star z = -z := by
    apply Complex.ext <;> simp [h]
  have hoff : star (Q 1 0) = -(Q 0 1) := by linear_combination he
  have hoff' : star (Q 0 1) = -(Q 1 0) := by
    have h := congrArg star hoff
    simp only [star_star, star_neg] at h
    rw [h, neg_neg]
  have hQ : Qᴴ = -Q := by
    ext i j : 1
    change star (Q j i) = -(Q i j)
    fin_cases i <;> fin_cases j
    · exact diag _ hz
    · exact hoff
    · exact hoff'
    · exact diag _ hz'
  have hWT : Wᴴ*T = -Q := by simpa only [Q, conjTranspose_mul, conjTranspose_conjTranspose] using hQ
  let G := W*L - (W*L)ᴴ - Lᴴ*Q*L
  refine ⟨G, ?_, ?_⟩
  · simp only [G, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hQ,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [G, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_assoc, hL, hWT,
      Matrix.mul_one, Matrix.mul_neg]
    abel

omit [DecidableEq I] in
/-- In a two-component physical spin space, every complex plane
perpendicular to a full-column-rank contact frame contains a nonzero physical
unitary tangent. Orthogonality removes the trace of the two-by-two Hermitian
compatibility matrix, leaving three real constraints on a four-real-dimensional plane. -/
theorem two_spin_plane_has_physical_tangent (T : Matrix I (Fin 2) ℂ) (L : Matrix (Fin 2) I ℂ)
    (hL : L*T = 1) (E : Submodule ℂ (Matrix I (Fin 2) ℂ)) (hdim : 2 ≤ Module.finrank ℂ E)
    (hortho : ∀ W ∈ E, (Tᴴ*W).trace = 0) :
    ∃ W ∈ E, W ≠ 0 ∧ ∃ G : Mat I, Gᴴ = -G ∧ G*T = W := by
  classical
  let f := (spinCompatibility T).comp (E.subtype.restrictScalars ℝ)
  have hd : Module.finrank ℝ (ℝ × ℂ) < Module.finrank ℝ E := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E]
    simpa using (show 1+2 < 2*Module.finrank ℂ E by omega)
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hd (f := f))
  exact ⟨w.val, w.property, fun h ↦ hn (Subtype.ext h),
    skew_interpolant T L hL w.val (hortho w.val w.property) (LinearMap.mem_ker.mp hw)⟩

omit [DecidableEq J] in
private theorem single_column_injective {v : Matrix J Unit ℂ} (hv : v ≠ 0) :
    Function.Injective v.mulVec := by
  obtain ⟨i, hi⟩ : ∃ i, v i () ≠ 0 := by
    by_contra! h
    exact hv (by ext i j; exact h i)
  intro x y h
  funext j
  apply mul_left_cancel₀ hi
  simpa [Matrix.mulVec, dotProduct] using congrFun h i

/-- The number of positive eigenvalues is the dimension of a subspace on
which every nonzero column gives a positive scalar compression. -/
private theorem positive_column_space (A : Mat J) (hA : A.IsHermitian) :
    ∃ E : Submodule ℂ (Matrix J Unit ℂ), Module.finrank ℂ E = negativeCount (-A) ∧
      ∀ v ∈ E, v ≠ 0 → (vᴴ*A*v).PosDef := by
  classical
  let S := {i : J // 0 < hA.eigenvalues i}
  let U := hA.eigenvectorUnitary.val
  let D : Matrix J S ℂ := U.submatrix id Subtype.val
  let f := mulLeftLinearMap Unit ℂ D
  have hU : Uᴴ*U = 1 := hA.eigenvectorUnitary.property.1
  have hDD : Dᴴ*D = 1 := by
    change (U.submatrix id Subtype.val)ᴴ * U.submatrix id Subtype.val = _
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hU]
    exact submatrix_one _ Subtype.val_injective
  have hinj : Function.Injective f := by
    intro x y h
    change D*x=D*y at h
    simpa only [← Matrix.mul_assoc, hDD, Matrix.one_mul] using congrArg (Dᴴ * ·) h
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_matrix, show -A=(-1 : ℝ) • A by simp,
      negativeCount_smul hA]
    simp [S, Fintype.card_subtype]
  rintro v ⟨w, rfl⟩ hv
  have hw : w ≠ 0 := by rintro rfl; exact hv (map_zero f)
  have he : Uᴴ*A*U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues : J → ℂ) := by
    simpa only [U, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hcomp : Dᴴ*A*D = diagonal (fun i : S ↦ (hA.eigenvalues i.val : ℂ)) := by
    change (U.submatrix id Subtype.val)ᴴ * A * U.submatrix id Subtype.val = _
    rw [conjTranspose_submatrix]
    change Uᴴ.submatrix Subtype.val id * A.submatrix id id * U.submatrix id Subtype.val = _
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id,
      ← submatrix_mul _ _ _ id _ Function.bijective_id, he,
      submatrix_diagonal _ _ Subtype.val_injective]
    rfl
  have hpos : (Dᴴ*A*D).PosDef := by
    rw [hcomp, posDef_diagonal_iff]
    intro i
    exact_mod_cast i.property
  change ((D*w)ᴴ*A*(D*w)).PosDef
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using hpos.conjTranspose_mul_mul_same
    (single_column_injective hw)

/-- Reshape a vector on the doubled physical space into its two spin columns. -/
def contactSpinFrame : Matrix (I ⊕ I) Unit ℂ →ₗ[ℂ] Matrix I (Fin 2) ℂ where
  toFun v i := ![v (Sum.inl i) (), v (Sum.inr i) ()]
  map_add' v w := by ext i j : 1; fin_cases j <;> rfl
  map_smul' c v := by ext i j : 1; fin_cases j <;> rfl

omit [Fintype I] [DecidableEq I] in
private theorem contactSpinFrame_zero (p : Matrix (I ⊕ I) Unit ℂ) (i : I) :
    contactSpinFrame p i 0 = p (Sum.inl i) () := rfl

omit [Fintype I] [DecidableEq I] in
private theorem contactSpinFrame_one (p : Matrix (I ⊕ I) Unit ℂ) (i : I) :
    contactSpinFrame p i 1 = p (Sum.inr i) () := rfl

omit [Fintype I] [DecidableEq I] in
private theorem contactSpinFrame_injective : Function.Injective (contactSpinFrame (I := I)) := by
  intro x y h
  ext (i | i) j : 1
  · exact congrFun (congrFun h i) 0
  · exact congrFun (congrFun h i) 1

omit [DecidableEq I] in
theorem contactSpinFrame_trace (p v : Matrix (I ⊕ I) Unit ℂ) :
    ((contactSpinFrame p)ᴴ * contactSpinFrame v).trace = (pᴴ*v) () () := by
  simp [contactSpinFrame_zero, contactSpinFrame_one, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Fintype.sum_sum_type]

theorem contactSpinFrame_physical (G : Mat I) (p : Matrix (I ⊕ I) Unit ℂ) :
    contactSpinFrame (twoSpinPhysical G * p) = G * contactSpinFrame p := by
  ext i j : 1
  fin_cases j <;> simp [contactSpinFrame_zero, contactSpinFrame_one, twoSpinPhysical, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Lift a transverse column back to its physical two-spin frame. -/
def simpleContactLift (Q : Matrix (I ⊕ I) J ℂ) : Matrix J Unit ℂ →ₗ[ℂ] Matrix I (Fin 2) ℂ :=
  contactSpinFrame.comp (mulLeftLinearMap Unit ℂ Q)

private theorem contact_frame_gram (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ Unit))
    (Q : Matrix (I ⊕ I) J ℂ) (p : Matrix (I ⊕ I) Unit ℂ)
    (hφ : ∀ Z, φ Z = (fromCols Q p)ᴴ * Z * fromCols Q p) :
    Qᴴ*Q=1 ∧ pᴴ*Q=0 := by
  have hgram : fromBlocks (Qᴴ*Q) (Qᴴ*p) (pᴴ*Q) (pᴴ*p) =
      fromBlocks (1 : Mat J) 0 0 (1 : Mat Unit) := by
    simpa only [map_one, Matrix.mul_one, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols, fromBlocks_one] using (hφ 1).symm
  obtain ⟨hQ, _, horth, _⟩ := fromBlocks_inj.mp hgram
  exact ⟨hQ,horth⟩

private theorem contact_frame_column (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ Unit))
    (Q : Matrix (I ⊕ I) J ℂ) (p : Matrix (I ⊕ I) Unit ℂ)
    (hφ : ∀ Z, φ Z = (fromCols Q p)ᴴ * Z * fromCols Q p)
    (G : Mat I) (z : Matrix J Unit ℂ)
    (ht : G*contactSpinFrame p = simpleContactLift Q z) :
    (φ (twoSpinPhysical G)).toBlocks₁₂ = z := by
  have hphysical : twoSpinPhysical G * p = Q*z := by
    apply contactSpinFrame_injective
    rwa [contactSpinFrame_physical]
  rw [hφ, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
  change Qᴴ * twoSpinPhysical G * p = _
  rw [Matrix.mul_assoc, hphysical, ← Matrix.mul_assoc, (contact_frame_gram φ Q p hφ).1, Matrix.one_mul]

/-- At a one-copy optimizer with a simple common contact and independent spin
columns, the strict left count on the transverse space exceeds the weak right
count by at most one. The common null line itself adds one to the weak right
count on the full space. -/
theorem full_rank_simple_contact_count_bound [Nonempty I] [Nonempty J] (A B : Mat I) (d : ℝ)
    (hmin : d ≤ orbitDist A B) (C : Mat (I ⊕ I))
    (hC : ∀ U : unitaryGroup I ℂ, (twoSpinPhysical U.val)ᴴ * C * twoSpinPhysical U.val = C)
    (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ Unit))
    (Q : Matrix (I ⊕ I) J ℂ) (p : Matrix (I ⊕ I) Unit ℂ)
    (hφ : ∀ Z, φ Z = (fromCols Q p)ᴴ * Z * fromCols Q p)
    (L : Matrix (Fin 2) I ℂ) (hL : L*contactSpinFrame p = 1)
    (X Y : Mat J) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hx : φ (C+hermitianDilation A) = fromBlocks X 0 0 (0 : Mat Unit))
    (hy : φ (C+hermitianDilation B+d • 1) = fromBlocks Y 0 0 (0 : Mat Unit))
    (hd : (Y-X).PosDef) :
    negativeCount X ≤ nonpositiveCount Y + 1 := by
  classical
  obtain ⟨hQ, horth⟩ := contact_frame_gram φ Q p hφ
  obtain ⟨E, hdim, hpositive⟩ := positive_column_space _ (contactCurvature_isHermitian hX hY)
  let F := contactSpinFrame.comp ((mulLeftLinearMap Unit ℂ Q).comp E.subtype)
  have hinj : Function.Injective F := by
    intro v w h
    have he : Q*v.val = Q*w.val := contactSpinFrame_injective h
    apply Subtype.ext
    simpa only [← Matrix.mul_assoc, hQ, Matrix.one_mul] using congrArg (Qᴴ * ·) he
  by_contra! hcount
  have hdim' : 2 ≤ Module.finrank ℂ (LinearMap.range F) := by
    rw [LinearMap.finrank_range_of_inj hinj, hdim]
    have hi := contactCurvature_inertia X Y hX hY hd
    omega
  have horth' : ∀ W ∈ LinearMap.range F, ((contactSpinFrame p)ᴴ*W).trace = 0 := by
    rintro _ ⟨w, rfl⟩
    change ((contactSpinFrame p)ᴴ*contactSpinFrame (Q*w.val)).trace = 0
    rw [contactSpinFrame_trace, ← Matrix.mul_assoc, horth, Matrix.zero_mul]
    rfl
  obtain ⟨_, ⟨w, rfl⟩, hn, G, hG, hGT⟩ :=
    two_spin_plane_has_physical_tangent (contactSpinFrame p) L hL (LinearMap.range F) hdim' horth'
  have hg := contact_frame_column φ Q p hφ G w.val hGT
  have hnonzero : w.val ≠ 0 := by
    intro hw
    apply hn
    change contactSpinFrame (Q*w.val) = 0
    rw [hw, Matrix.mul_zero, map_zero]
  have hno := orbit_contact_second_variation A B d hmin C hC φ X Y hX hY hx hy hd G hG
  dsimp only at hno
  rw [hg] at hno
  exact hno (hpositive w.val w.property hnonzero)

private theorem real_nonpos_of_scalar_compression {M : Mat Unit} (hM : M.IsHermitian)
    (hn : ¬M.PosDef) : (M () ()).re ≤ 0 := by
  by_contra! h
  apply hn
  have he : M = Matrix.diagonal (fun i ↦ M i i) := by ext i j : 1; cases i; cases j; simp
  rw [he, posDef_diagonal_iff]
  rintro ⟨⟩
  apply Complex.pos_iff.mpr ⟨h, ?_⟩
  have hh := congrArg Complex.im (congrFun (congrFun hM.eq ()) ())
  simp [conjTranspose_apply] at hh
  linarith

omit [DecidableEq J] [Fintype I] [DecidableEq I] in
/-- Repeating a simple contact cannot acquire a strictly positive second
variation from inter-copy mixing. Blocks paired by skew-adjointness contribute
the sum of two one-copy physical curvatures to the trace. -/
theorem amplified_simple_contact_second_variation {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] (C : Mat J) (hC : C.IsHermitian) (f : Mat I →ₗ[ℂ] Matrix J Unit ℂ)
    (hn : ∀ H : Mat I, Hᴴ = -H → ¬ ((f H)ᴴ*C*(f H)).PosDef)
    (G : Mat (I × N)) (hG : Gᴴ = -G) :
    let V : Matrix (J × N) N ℂ := Matrix.of fun ji k ↦ f (G.submatrix (·,ji.2) (·,k)) ji.1 ()
    ¬ (Vᴴ * blockDiagonal (fun _ : N ↦ C) * V).PosDef := by
  classical
  let q (Z : Mat I) := (((f Z)ᴴ*C*f Z) () ()).re
  have hnonpos (H : Mat I) (h : Hᴴ = -H) : q H ≤ 0 :=
    real_nonpos_of_scalar_compression (isHermitian_conjTranspose_mul_mul _ hC) (hn H h)
  have hi (Z : Mat I) : q (Complex.I • Z) = q Z := by
    simp only [q, map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hneg (Z : Mat I) : q (-Z) = q Z := by
    simp only [q, map_neg, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hpara (Z W : Mat I) : q (Z+W)+q (Z-W) = 2*(q Z+q W) := by
    simp only [q, map_add, map_sub, conjTranspose_add, conjTranspose_sub, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.sub_re]
    ring
  let g (a b : N) := G.submatrix (·,a) (·,b)
  have hsk (a b : N) : (g a b)ᴴ = -g b a := by
    ext i j : 1
    exact congrFun (congrFun hG (i,b)) (j,a)
  have hpair (a b : N) : q (g a b)+q (g b a) ≤ 0 := by
    let Z := g a b
    have h₁ : (Z-Zᴴ)ᴴ = -(Z-Zᴴ) := by simp only [conjTranspose_sub, conjTranspose_conjTranspose]; abel
    have h₂ : (Complex.I • (Z+Zᴴ))ᴴ = -(Complex.I • (Z+Zᴴ)) := by
      simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, add_comm]
    have hx := hnonpos _ h₁
    have hy := hnonpos _ h₂
    rw [hi] at hy
    have he := hpara Z Zᴴ
    change q (g a b+_) + q (g a b-_) = 2*(q (g a b)+q (g a b)ᴴ) at he
    dsimp only [Z] at hx hy he
    rw [hsk, hneg] at he
    rw [hsk] at hx hy
    linarith only [hx, hy, he]
  have hsum : (∑ a, ∑ b, (q (g a b)+q (g b a))) ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ hpair a b
  simp only [Finset.sum_add_distrib] at hsum
  have hs : (∑ a, ∑ b, q (g b a)) ≤ 0 := by
    have he : (∑ a, ∑ b, q (g a b)) = ∑ a, ∑ b, q (g b a) := Finset.sum_comm
    linarith
  let V : Matrix (J × N) N ℂ := Matrix.of fun ji k ↦ f (g ji.2 k) ji.1 ()
  change ¬ (Vᴴ * blockDiagonal (fun _ : N ↦ C) * V).PosDef
  intro hpos
  have htr := (Complex.pos_iff.mp hpos.trace_pos).1
  have he : (Vᴴ*blockDiagonal (fun _ : N ↦ C)*V).trace =
      ∑ a, ∑ b, ((f (g b a))ᴴ*C*(f (g b a))) () () := by
    simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type_right, blockDiagonal_apply, V,
      Finset.sum_mul, mul_ite]
  rw [he] at htr
  exact hs.not_gt (by simpa [q] using htr)

/-- The physical tangent column in a fixed simple-contact coordinate frame. -/
def simpleContactColumn (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ Unit)) :
    Mat I →ₗ[ℂ] Matrix J Unit ℂ where
  toFun H := (φ (twoSpinPhysical H)).toBlocks₁₂
  map_add' H G := by rw [map_add, map_add]; rfl
  map_smul' c H := by rw [map_smul, map_smul]; rfl

/-- At a repeated one-copy optimizer, every amplified physical skew generator
fails to strictly improve the simple-contact curvature, including generators
with off-diagonal blocks between different copies. -/
theorem orbit_amplified_simple_contact_second_variation {N : Type*} [Fintype N] [DecidableEq N]
    [Nonempty N] [Nonempty I] (A B : Mat I) (d : ℝ) (hmin : d ≤ orbitDist A B)
    (C : Mat (I ⊕ I))
    (hC : ∀ U : unitaryGroup I ℂ, (twoSpinPhysical U.val)ᴴ * C * twoSpinPhysical U.val = C)
    (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ Unit)) (X Y : Mat J) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hx : φ (C+hermitianDilation A) = fromBlocks X 0 0 (0 : Mat Unit))
    (hy : φ (C+hermitianDilation B+d • 1) = fromBlocks Y 0 0 (0 : Mat Unit))
    (hd : (Y-X).PosDef) (G : Mat (I × N)) (hG : Gᴴ = -G) :
    let V : Matrix (J × N) N ℂ := Matrix.of fun ji k ↦
      simpleContactColumn φ (G.submatrix (·,ji.2) (·,k)) ji.1 ()
    ¬ (Vᴴ * blockDiagonal (fun _ : N ↦ contactCurvature X Y) * V).PosDef :=
  amplified_simple_contact_second_variation _ (contactCurvature_isHermitian hX hY)
    (simpleContactColumn φ) (orbit_contact_second_variation A B d hmin C hC φ X Y hX hY hx hy hd) G hG

private theorem shifted_hermitian_counts (A : Mat I) (hA : A.IsHermitian) (t : ℝ) :
    negativeCount (A - scalar I (t : ℂ)) = (Finset.univ.filter (fun i ↦ hA.eigenvalues₀ i < t)).card ∧
    nonpositiveCount (A - scalar I (t : ℂ)) = (Finset.univ.filter (fun i ↦ hA.eigenvalues₀ i ≤ t)).card := by
  have h (p : Polynomial ℂ) := Polynomial.roots_comp_C_mul_X_add_C p 1 (t : ℂ) isUnit_one
  simp only [map_one, one_mul, Ring.inverse_one] at h
  simp only [negativeCount, nonpositiveCount, charpoly_sub_scalar, h, hA.roots_charpoly_eq_eigenvalues₀,
    Multiset.countP_map]
  simp only [Function.comp_apply, Complex.sub_re, Complex.ofReal_re, sub_lt_zero, sub_nonpos,
    Multiset.filter_map, Multiset.card_map, Function.comp_def]
  exact ⟨rfl, rfl⟩

/-- For a common null space of dimension r, strict cutoff separation is
equivalent to having fewer than r positive curvature eigenvalues. -/
theorem contact_cutoff_separation_iff [Nonempty J] (X Y : Mat J)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hd : (Y-X).PosDef) :
    negativeCount (fromBlocks X 0 0 (0 : Mat K)) <
      nonpositiveCount (fromBlocks Y 0 0 (0 : Mat K)) ↔
      negativeCount (-contactCurvature X Y) < Fintype.card K := by
  have hx := X.charpoly_monic.ne_zero
  have hy := Y.charpoly_monic.ne_zero
  have hz := (0 : Mat K).charpoly_monic.ne_zero
  have ha : negativeCount (fromBlocks X 0 0 (0 : Mat K)) = negativeCount X := by
    rw [negativeCount, charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul (mul_ne_zero hx hz),
      Multiset.countP_add, charpoly_zero, Polynomial.roots_X_pow, Multiset.countP_nsmul, negativeCount]
    simp [← Multiset.cons_zero]
  have hb : nonpositiveCount (fromBlocks Y 0 0 (0 : Mat K)) = nonpositiveCount Y + Fintype.card K := by
    rw [nonpositiveCount, charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul (mul_ne_zero hy hz),
      Multiset.countP_add, charpoly_zero, Polynomial.roots_X_pow, Multiset.countP_nsmul, nonpositiveCount]
    simp [← Multiset.cons_zero]
  have hi := contactCurvature_inertia X Y hX hY hd
  rw [ha, hb]
  omega

/-- A cutoff pair with the characteristic polynomials of the two bordered
contact matrices certifies the cutoff width at every copy count. -/
theorem amplified_lower_bound_of_contact_charpolys [Nonempty J] [Nonempty I] {m : ℕ} [NeZero m]
    (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S) (A B : Mat I) (lo hi : ℝ)
    (X Y : Mat J) (hX : X.IsHermitian) (hY : Y.IsHermitian) (hd : (Y-X).PosDef)
    (hx : (hermitianPencil S A - scalar _ (hi : ℂ)).charpoly = (fromBlocks X 0 0 (0 : Mat K)).charpoly)
    (hy : (hermitianPencil S B - scalar _ (lo : ℂ)).charpoly = (fromBlocks Y 0 0 (0 : Mat K)).charpoly)
    (hindex : negativeCount (-contactCurvature X Y) < Fintype.card K) (k : ℕ) [NeZero k] :
    hi-lo ≤ orbitDist (amplify k A) (amplify k B) := by
  have hc := (contact_cutoff_separation_iff (K := K) X Y hX hY hd).mpr hindex
  have hc' : negativeCount (hermitianPencil S A-scalar _ (hi : ℂ)) <
      nonpositiveCount (hermitianPencil S B-scalar _ (lo : ℂ)) := by
    simpa only [negativeCount, nonpositiveCount, hx, hy] using hc
  rw [(shifted_hermitian_counts _ (hermitianPencil_selfAdjoint S hS A) _).1,
    (shifted_hermitian_counts _ (hermitianPencil_selfAdjoint S hS B) _).2] at hc'
  exact pencil_inertia_lower_bound S hS k A B lo hi hc'

/-- A contact curvature whose positive index is smaller than the common
kernel dimension certifies the original cutoff width at every amplification. -/
theorem amplified_lower_bound_of_contact_index [Nonempty J] [Nonempty I] {m : ℕ} [NeZero m]
    (S : Mat (Fin m ⊕ Fin m)) (hS : IsSelfAdjoint S) (A B : Mat I) (lo hi : ℝ)
    (e : ((Fin m ⊕ Fin m) × I) ≃ (J ⊕ K)) (U : unitaryGroup (J ⊕ K) ℂ)
    (X Y : Mat J) (hX : X.IsHermitian) (hY : Y.IsHermitian) (hd : (Y-X).PosDef)
    (hx : U.valᴴ * reindex e e (hermitianPencil S A - scalar _ (hi : ℂ)) * U.val =
      fromBlocks X 0 0 (0 : Mat K))
    (hy : U.valᴴ * reindex e e (hermitianPencil S B - scalar _ (lo : ℂ)) * U.val =
      fromBlocks Y 0 0 (0 : Mat K))
    (hindex : negativeCount (-contactCurvature X Y) < Fintype.card K) (k : ℕ) [NeZero k] :
    hi-lo ≤ orbitDist (amplify k A) (amplify k B) := by
  have hpoly (M : Mat ((Fin m ⊕ Fin m) × I)) :
      (U.valᴴ*reindex e e M*U.val).charpoly = M.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, show U.val*U.valᴴ=1 from U.property.2,
      Matrix.one_mul, charpoly_reindex]
  apply amplified_lower_bound_of_contact_charpolys S hS A B lo hi X Y hX hY hd _ _ hindex k
  · rw [← hx, hpoly]
  · rw [← hy, hpoly]

omit [Fintype K] [DecidableEq K] in
/-- Either endpoint's transverse kernel supplies zero-curvature directions. -/
theorem contactCurvature_kills_endpoint_kernel (X Y : Mat J) (hd : (Y-X).PosDef)
    (z : Matrix J K ℂ) (hz : X*z=0 ∨ Y*z=0) : contactCurvature X Y*z = 0 := by
  let D := Y-X
  have hinv : D⁻¹*(D*z)=z := by
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ (D.isUnit_iff_isUnit_det.mp hd.isUnit), Matrix.one_mul]
  have hcurv : contactCurvature X Y*z = D*z-(Y+X)*(D⁻¹*((Y+X)*z)) := by
    simp only [contactCurvature, D, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hcurv]
  rcases hz with hx | hy
  · have he : (Y+X)*z = D*z := by simp [D, Matrix.add_mul, Matrix.sub_mul, hx]
    rw [he, hinv, he, sub_self]
  · have he : (Y+X)*z = -(D*z) := by simp [D, Matrix.add_mul, Matrix.sub_mul, hy]
    rw [he, Matrix.mul_neg, hinv, Matrix.mul_neg, he, neg_neg, sub_self]

omit [DecidableEq J] [DecidableEq I] in
/-- Two linearly independent compatibility images of zero-curvature columns
let any positive complex line be adjusted to a positive physical tangent. -/
theorem positive_tangent_of_independent_null_images (T : Matrix I (Fin 2) ℂ)
    (L : Matrix (Fin 2) I ℂ) (hL : L*T=1)
    (F : Matrix J Unit ℂ →ₗ[ℂ] Matrix I (Fin 2) ℂ)
    (ho : ∀ z, (Tᴴ*F z).trace=0) (C : Mat J) (hC : C.IsHermitian) (u v w : Matrix J Unit ℂ)
    (hu : C*u=0) (hv : C*v=0) (hw : (wᴴ*C*w).PosDef)
    (hsep : ∀ a b : ℝ, a • spinCompatibility T (F u)+b • spinCompatibility T (F v)=0 → a=0 ∧ b=0) :
    ∃ z : Matrix J Unit ℂ, (zᴴ*C*z).PosDef ∧ ∃ G : Mat I, Gᴴ=-G ∧ G*T=F z := by
  classical
  let mix : (ℂ × ℝ × ℝ) →ₗ[ℝ] Matrix J Unit ℂ :=
    { toFun := fun x ↦ x.1 • w + x.2.1 • u + x.2.2 • v
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro t x; simp [smul_add, smul_smul, ← smul_assoc] }
  let f := (spinCompatibility T).comp ((F.restrictScalars ℝ).comp mix)
  have hd : Module.finrank ℝ (ℝ × ℂ) < Module.finrank ℝ (ℂ × ℝ × ℝ) := by simp
  obtain ⟨x, hker, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hd (f := f))
  have hk : spinCompatibility T (F (mix x)) = 0 := LinearMap.mem_ker.mp hker
  have hc : x.1 ≠ 0 := by
    intro h
    have he : x.2.1 • spinCompatibility T (F u) + x.2.2 • spinCompatibility T (F v) = 0 := by
      change spinCompatibility T (F (x.1 • w + x.2.1 • u + x.2.2 • v)) = 0 at hk
      simpa only [h, zero_smul, zero_add, map_add, LinearMap.map_smul_of_tower, map_smul] using hk
    obtain ⟨h₁,h₂⟩ := hsep _ _ he
    exact hn (Prod.ext h (Prod.ext h₁ h₂))
  have hU : uᴴ*C = 0 := by simpa only [conjTranspose_mul, hC.eq, conjTranspose_zero] using congrArg conjTranspose hu
  have hV : vᴴ*C = 0 := by simpa only [conjTranspose_mul, hC.eq, conjTranspose_zero] using congrArg conjTranspose hv
  refine ⟨mix x, ?_, skew_interpolant T L hL _ (ho _) hk⟩
  change ((x.1 • w + x.2.1 • u + x.2.2 • v)ᴴ*C*(x.1 • w + x.2.1 • u + x.2.2 • v)).PosDef
  have h₁ : wᴴ*C*u = 0 := by rw [Matrix.mul_assoc, hu, Matrix.mul_zero]
  have h₂ : wᴴ*C*v = 0 := by rw [Matrix.mul_assoc, hv, Matrix.mul_zero]
  simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.smul_mul, hU, hV,
    smul_zero, add_zero, Matrix.mul_add, Matrix.mul_smul, h₁, h₂, smul_smul]
  apply hw.smul
  rw [Complex.star_def, Complex.mul_conj']
  exact_mod_cast pow_pos (norm_pos_iff.mpr hc) 2

/-- At a simple contact with full-rank spin frame, two independent null
images force zero positive curvature index. The physical obstruction is
supplied at an orbit optimizer by `orbit_contact_second_variation`. -/
theorem simple_contact_index_zero_of_independent_null_images
    (φ : Mat (I ⊕ I) ≃⋆ₐ[ℂ] Mat (J ⊕ Unit)) (Q : Matrix (I ⊕ I) J ℂ)
    (p : Matrix (I ⊕ I) Unit ℂ) (hφ : ∀ Z, φ Z = (fromCols Q p)ᴴ * Z * fromCols Q p)
    (L : Matrix (Fin 2) I ℂ) (hL : L*contactSpinFrame p=1) (C : Mat J) (hC : C.IsHermitian)
    (hn : ∀ H : Mat I, Hᴴ=-H → ¬ ((simpleContactColumn φ H)ᴴ*C*simpleContactColumn φ H).PosDef)
    (u v : Matrix J Unit ℂ) (hu : C*u=0) (hv : C*v=0)
    (hsep : ∀ a b : ℝ, a • spinCompatibility (contactSpinFrame p) (simpleContactLift Q u) +
      b • spinCompatibility (contactSpinFrame p) (simpleContactLift Q v)=0 → a=0 ∧ b=0) :
    negativeCount (-C) = 0 := by
  classical
  by_contra hnz
  obtain ⟨E, hdim, he⟩ := positive_column_space C hC
  have hne : E ≠ ⊥ := by
    rintro rfl
    exact hnz (by simpa using hdim.symm)
  obtain ⟨w, hw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have horth (z : Matrix J Unit ℂ) : ((contactSpinFrame p)ᴴ*simpleContactLift Q z).trace = 0 := by
    change ((contactSpinFrame p)ᴴ*contactSpinFrame (Q*z)).trace = 0
    rw [contactSpinFrame_trace, ← Matrix.mul_assoc, (contact_frame_gram φ Q p hφ).2, Matrix.zero_mul]
    rfl
  obtain ⟨z, hz, G, hG, ht⟩ := positive_tangent_of_independent_null_images (contactSpinFrame p) L hL
    (simpleContactLift Q) horth C hC u v w hu hv (he w hw hne) hsep
  have hcol : simpleContactColumn φ G = z := contact_frame_column φ Q p hφ G z ht
  exact hn G hG (hcol ▸ hz)

/-- Change basis by the columns of a rectangular two-sided unitary frame. -/
def contactFrameChange (W : Matrix I J ℂ) (h₁ : Wᴴ*W=1) (h₂ : W*Wᴴ=1) :
    Mat I ≃⋆ₐ[ℂ] Mat J where
  toFun A := Wᴴ*A*W
  invFun A := W*A*Wᴴ
  left_inv A := by
    calc
      _ = (W*Wᴴ)*A*(W*Wᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₂, Matrix.one_mul, Matrix.mul_one]
  right_inv A := by
    calc
      _ = (Wᴴ*W)*A*(Wᴴ*W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h₁, Matrix.one_mul, Matrix.mul_one]
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    calc
      _ = Wᴴ*A*(W*Wᴴ)*B*W := by rw [h₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_smul' c A := by simp only [Matrix.mul_smul, Matrix.smul_mul]
  map_star' A := by simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- In a unitary frame whose last column is killed by a Hermitian matrix, its
full coordinate matrix is the transverse compression bordered by zeros. -/
theorem contactFrameChange_blocks (Q : Matrix I J ℂ) (p : Matrix I Unit ℂ)
    (h₁ : (fromCols Q p)ᴴ * fromCols Q p = 1) (h₂ : fromCols Q p * (fromCols Q p)ᴴ = 1)
    (A : Mat I) (hA : A.IsHermitian) (hp : A*p=0) :
    contactFrameChange (fromCols Q p) h₁ h₂ A = fromBlocks (Qᴴ*A*Q) 0 0 (0 : Mat Unit) := by
  have hf : pᴴ*A=0 := by simpa only [conjTranspose_mul, hA.eq, conjTranspose_zero] using congrArg conjTranspose hp
  change (fromCols Q p)ᴴ*A*fromCols Q p = _
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    hf, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_assoc _ A p, hp, Matrix.mul_zero]

/-- A positive semidefinite gap with a single kernel line is positive
definite after compression to its orthogonal complement. -/
theorem simpleContact_transverse_posDef (Q : Matrix I J ℂ) (p : Matrix I Unit ℂ)
    (hQ : Qᴴ*Q=1) (hp : Qᴴ*p=0) (D : Mat I) (hD : D.PosSemidef)
    (hker : ∀ x : I → ℂ, D *ᵥ x=0 → ∃ c : ℂ, x=c • p.col ()) : (Qᴴ*D*Q).PosDef := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  change D=Rᴴ*R at hR
  have hp' : Qᴴ *ᵥ p.col () = 0 := by
    rw [← mulVec_single_one p (), mulVec_mulVec, hp, zero_mulVec]
  have hinj : Function.Injective (R*Q).mulVec := by
    change Function.Injective ((R*Q).mulVecLin : (J → ℂ) →ₗ[ℂ] I → ℂ)
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    change (R*Q) *ᵥ x = 0 at hx
    have hd : D *ᵥ (Q *ᵥ x) = 0 := by
      rw [← mulVec_mulVec] at hx
      rw [hR, ← mulVec_mulVec, hx, mulVec_zero]
    obtain ⟨c,hc⟩ := hker _ hd
    have hv := congrArg (Qᴴ *ᵥ ·) hc
    simpa only [mulVec_mulVec, hQ, one_mulVec, mulVec_smul, hp', smul_zero] using hv
  simpa only [hR, conjTranspose_mul, Matrix.mul_assoc] using PosDef.conjTranspose_mul_self _ hinj

/-- The shifted norming dilation is positive semidefinite. -/
theorem norm_dilation_gap_posSemidef (M : Mat I) (d : ℝ) (hd : ‖M‖ ≤ d) :
    (d • (1 : Mat (I ⊕ I)) - hermitianDilation M).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  apply sub_nonneg.mpr
  have h := (hermitianDilation_isHermitian M).isSelfAdjoint.le_algebraMap_norm_self
  rw [show ‖hermitianDilation M‖ = ‖M‖ from norm_hermitianDilation _, Algebra.algebraMap_eq_smul_one] at h
  exact h.trans (smul_le_smul_of_nonneg_right hd zero_le_one)

/-- For a simple top dilation eigenvalue every kernel vector of the shifted
gap is a multiple of any normalized null column. -/
theorem simple_dilation_gap_kernel (M : Mat I) (d : ℝ) (p : Matrix (I ⊕ I) Unit ℂ)
    (hp : pᴴ*p=1) (hkernel : (d • (1 : Mat (I ⊕ I))-hermitianDilation M)*p=0)
    (hcount : Module.finrank ℂ (Module.End.eigenspace (hermitianDilation M).mulVecLin (d : ℂ)) = 1)
    (x : (I ⊕ I) → ℂ) (hx : (d • (1 : Mat (I ⊕ I))-hermitianDilation M) *ᵥ x=0) :
    ∃ c : ℂ, x = c • p.col () := by
  let E := Module.End.eigenspace (hermitianDilation M).mulVecLin (d : ℂ)
  have hm (v : (I ⊕ I) → ℂ) (hv : (d • (1 : Mat (I ⊕ I))-hermitianDilation M) *ᵥ v=0) : v ∈ E := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    change v ∈ Module.End.eigenspace (hermitianDilation M).mulVecLin (d : ℂ)
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply]
    exact hv.symm
  have hpc : (d • (1 : Mat (I ⊕ I))-hermitianDilation M) *ᵥ p.col ()=0 := by
    rw [← mulVec_single_one p (), mulVec_mulVec, hkernel, zero_mulVec]
  have hp' : p.col () ≠ 0 := by
    intro h
    have he : p=0 := by ext i j : 1; exact congrFun h i
    simp [he] at hp
  have he := eq_span_singleton_of_mem_of_finrank_eq_one (S := E) hcount (hm _ hpc) hp'
  have hmem := hm x hx
  rw [he, Submodule.mem_span_singleton] at hmem
  obtain ⟨c,hc⟩ := hmem
  exact ⟨c,hc.symm⟩

/-- Characteristic polynomials are unchanged in rectangular unitary frame
coordinates of the same cardinality. -/
theorem contactFrameChange_charpoly (e : I ≃ J) (W : Matrix I J ℂ)
    (h₁ : Wᴴ*W=1) (h₂ : W*Wᴴ=1) (M : Mat I) : (contactFrameChange W h₁ h₂ M).charpoly = M.charpoly := by
  change (Wᴴ*M*W).charpoly = M.charpoly
  have hcard := Fintype.card_congr e
  rw [charpoly_mul_comm_of_le _ _ hcard.le, ← hcard, Nat.sub_self, pow_zero, one_mul,
    ← Matrix.mul_assoc, h₂, Matrix.one_mul]

end UnitaryOrbitAmplification
