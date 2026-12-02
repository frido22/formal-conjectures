/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Small perturbations preserving a protected pivot kernel -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J : Type*} [Fintype J] [DecidableEq J]

private theorem regular_shift_between (A : Mat J) {e : ℝ} (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ t < e ∧ (A-t • (1 : Mat J)).det ≠ 0 := by
  classical
  obtain ⟨t, ht, havoid⟩ := (Set.Ioo_infinite he).exists_notMem_finset
    (A.charpoly.roots.toFinset.image Complex.re)
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro hz
  have hsc : scalar J (t : ℂ) = t • (1 : Mat J) := by
    ext i j
    by_cases hij : i = j <;> simp [scalar_apply, hij]
  apply havoid
  apply Finset.mem_image.mpr
  refine ⟨(t : ℂ), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr ?_), rfl⟩
  rw [Polynomial.IsRoot, eval_charpoly, hsc, ← neg_sub, det_neg, hz, mul_zero]

/-- Perturb a Hermitian pivot while keeping a prescribed nonzero column in its
kernel and a perpendicular column in its range. The norm is measured on the
full bordered matrix, uniformly in its unchanged border and final diagonal. -/
theorem exists_protected_pivot (A : Mat J) (hA : A.IsHermitian)
    (v g : Matrix J Unit ℂ) (hv : v ≠ 0) (hAv : A*v = 0) (hg : vᴴ*g = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A' : Mat J) (L : Matrix J Unit ℂ), A'.IsHermitian ∧ A'*v = 0 ∧ A'*L = g ∧
      (∀ x : Matrix J Unit ℂ, A'*x = 0 ↔ ∃ c : ℂ, x = c • v) ∧
      ‖fromBlocks (A'-A) (0 : Matrix J Unit ℂ) 0 (0 : Mat Unit)‖ < ε := by
  classical
  let G := vᴴ*v
  have hG : IsUnit G.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hv
    apply conjTranspose_mul_self_eq_zero.mp
    rw [det_unique] at hz
    ext ⟨⟩ ⟨⟩
    exact hz
  let P := v*G⁻¹*vᴴ
  have hP : P.IsHermitian := isHermitian_mul_mul_conjTranspose v (isHermitian_conjTranspose_mul_self v).inv
  have hPv : P*v = v := by
    change v*G⁻¹*vᴴ*v = v
    rw [Matrix.mul_assoc _ vᴴ v, Matrix.mul_assoc]
    change v*(G⁻¹*G) = v
    rw [nonsing_inv_mul _ hG, Matrix.mul_one]
  have hAP : A*P = 0 := by simp [P, ← Matrix.mul_assoc, hAv]
  have hPA : P*A = 0 := by
    simpa only [conjTranspose_mul, hA.eq, hP.eq, conjTranspose_zero] using congrArg conjTranspose hAP
  let Q := 1-P
  let E := fromBlocks Q (0 : Matrix J Unit ℂ) 0 (0 : Mat Unit)
  obtain ⟨t, ht, he, hreg⟩ := regular_shift_between A (div_pos hε (show 0 < ‖E‖ + 1 by positivity))
  let C := A-t • (1 : Mat J)
  let A' := A-t • Q
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr hreg
  have hr : A' = C*Q := by
    simp [C, A', Matrix.sub_mul, Q, Matrix.mul_sub, hAP, smul_sub]
    abel
  have hl : A' = Q*C := by simp [C, A', Matrix.mul_sub, Q, Matrix.sub_mul, hPA]
  have hQv : Q*v = 0 := by simp [Q, Matrix.sub_mul, hPv]
  have hzero : A'*v = 0 := by rw [hr, Matrix.mul_assoc, hQv, Matrix.mul_zero]
  refine ⟨A', C⁻¹*g, hA.sub ((isHermitian_one.sub hP).smul (isSelfAdjoint_iff.mpr (star_trivial t))),
    hzero, ?_, ?_, ?_⟩
  · rw [hl, Matrix.mul_assoc, ← Matrix.mul_assoc C, mul_nonsing_inv _ hC, Matrix.one_mul]
    simp [Q, P, Matrix.sub_mul, Matrix.mul_assoc, hg]
  · intro x
    constructor
    · intro hx
      rw [hr, Matrix.mul_assoc] at hx
      have hx' := congrArg (C⁻¹ * ·) hx
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.one_mul, Matrix.mul_zero,
        show Q = 1-P from rfl, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hx'
      let s := G⁻¹ * (vᴴ*x)
      refine ⟨s () (), hx'.trans ?_⟩
      change v*G⁻¹*vᴴ*x = _
      simp only [Matrix.mul_assoc]
      change v*s = s () () • v
      ext i ⟨⟩
      simp [Matrix.mul_apply, mul_comm]
    · rintro ⟨c, rfl⟩
      simp [Matrix.mul_smul, hzero]
  · have H : fromBlocks (A'-A) (0 : Matrix J Unit ℂ) 0 (0 : Mat Unit) = (-t) • E := by
      rw [show A'-A = (-t) • Q by simp [A'], show E = fromBlocks Q 0 0 0 from rfl, fromBlocks_smul]
      simp
    rw [H, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
    exact (show t*‖E‖ < t*(‖E‖+1) by linarith).trans ((lt_div_iff₀ (by positivity)).mp he)

/-- A protected one-dimensional kernel contributes exactly one to the weak count. -/
theorem nonpositiveCount_of_protected_kernel (A : Mat J) (hA : A.IsHermitian)
    (v : Matrix J Unit ℂ) (hv : v ≠ 0)
    (hk : ∀ x : Matrix J Unit ℂ, A*x = 0 ↔ ∃ c : ℂ, x = c • v) :
    nonpositiveCount A = negativeCount A + 1 := by
  classical
  let w := v.col ()
  have he : replicateCol Unit w = v := by ext i ⟨⟩; rfl
  have hw : w ≠ 0 := by
    intro hz
    exact hv (by rw [← he, hz]; rfl)
  have hker : LinearMap.ker A.mulVecLin = ℂ ∙ w := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := (hk (replicateCol Unit x)).mp (by rw [← replicateCol_mulVec, hx]; rfl)
      refine ⟨c, replicateCol_injective (ι := Unit) ?_⟩
      simpa only [replicateCol_smul, he] using hc.symm
    · rintro ⟨c, rfl⟩
      have hx := (hk (c • v)).mpr ⟨c, rfl⟩
      rw [← he, ← replicateCol_smul, ← replicateCol_mulVec, replicateCol_eq_zero] at hx
      exact hx
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton hw, Module.finrank_pi] at hr
  change A.rank + 1 = Fintype.card J at hr
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hr
  let f := hA.eigenvalues
  have hz : (Finset.univ.filter fun i ↦ f i = 0).card = 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ f i ≠ 0)
    simp only [not_not, Finset.card_univ] at h
    change (Finset.univ.filter fun i ↦ f i ≠ 0).card + 1 = Fintype.card J at hr
    omega
  rw [nonpositiveCount, negativeCount, hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Multiset.countP_map]
  change (Finset.univ.filter fun i ↦ f i ≤ 0).card = (Finset.univ.filter fun i ↦ f i < 0).card + 1
  rw [← hz, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> grind

end UnitaryOrbitAmplification
