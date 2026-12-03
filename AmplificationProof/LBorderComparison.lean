/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.DeficientBorder

/-! # Strict inertia comparison with a shared Hermitian border -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped ComplexOrder Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {J N K : Type*} [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]

private theorem exists_square_shift (A : Mat J) (hA : A.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ nonpositiveCount (A+(t:ℂ) • (Aᴴ*A))=nonpositiveCount A := by
  classical
  let f := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ (Mat J) U
  let D (g : J → ℝ) := diagonal fun i ↦ (g i : ℂ)
  have ha : A = C (D f) := hA.spectral_theorem
  have count (g : J → ℝ) : nonpositiveCount (C (D g)) = (Finset.univ.filter fun i ↦ g i ≤ 0).card := by
    change (U.val*D g*U.valᴴ).charpoly.roots.countP (fun z ↦ z.re ≤ 0) = _
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, show U.valᴴ*U.val=1 from U.property.1, Matrix.one_mul]
    have hroots : (D g).charpoly.roots = Finset.univ.val.map (fun i ↦ (g i : ℂ)) := by
      change (diagonal fun i ↦ (g i : ℂ)).charpoly.roots = _
      rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hroots, Multiset.countP_map]
    rfl
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < 1+t*f i := by
    apply eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (show ContinuousAt (fun t : ℝ ↦ 1+t*f i) 0 by fun_prop) (by simp)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hs⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  let g i := f i*(1+t*f i)
  have he : A+(t:ℂ) • (Aᴴ*A) = C (D g) := by
    rw [hA.eq, ha, ← map_mul, ← map_smul, ← map_add]
    congr 1
    ext i j : 1
    by_cases hij : i=j
    · subst j
      simp [D,g,diagonal_mul_diagonal]
      ring
    · simp [D, diagonal_mul_diagonal, hij]
  refine ⟨t,ht,?_⟩
  rw [he, ha, count, count]
  congr 1
  apply Finset.filter_congr
  intro i _
  change f i * (1+t*f i) ≤ 0 ↔ f i ≤ 0
  simpa only [zero_mul] using (mul_le_mul_iff_left₀ (hs i) : f i * _ ≤ 0 * _ ↔ f i ≤ 0)

omit [DecidableEq J] in
private theorem posDef_sum_of_disjoint_kernels (A B : Mat J) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hk : ∀ x : J → ℂ, A *ᵥ x=0 → B *ᵥ x=0 → x=0) : (A+B).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (hA.isHermitian.add hB.isHermitian)
  intro x hx
  rw [add_mulVec, dotProduct_add]
  have ha := hA.dotProduct_mulVec_nonneg x
  have hb := hB.dotProduct_mulVec_nonneg x
  apply lt_of_le_of_ne (add_nonneg ha hb)
  intro h
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp h.symm
  exact hx (hk x ((hA.dotProduct_mulVec_zero_iff (x := x)).mp h₁) ((hB.dotProduct_mulVec_zero_iff (x := x)).mp h₂))

/-- A positive semidefinite difference gives strict separation of the inertia
counts at zero whenever its kernel contains no null vector of the upper form. -/
theorem nonpositiveCount_le_negativeCount_of_disjoint_kernels (A B : Mat J)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hsub : (A-B).PosSemidef)
    (hk : ∀ x : J → ℂ, (A-B) *ᵥ x=0 → A *ᵥ x=0 → x=0) :
    nonpositiveCount A ≤ negativeCount B := by
  obtain ⟨t, ht, hcount⟩ := exists_square_shift A hA
  let E := (t:ℂ) • (Aᴴ*A)
  have ht' : (0:ℂ) < t := Complex.zero_lt_real.mpr ht
  have hE : E.PosSemidef := (posSemidef_conjTranspose_mul_self A).smul ht'.le
  have hpos : ((A+E)-B).PosDef := by
    rw [show (A+E)-B=(A-B)+E by abel]
    apply posDef_sum_of_disjoint_kernels _ _ hsub hE
    intro x hx he
    change ((t:ℂ) • (Aᴴ*A)) *ᵥ x=0 at he
    rw [smul_mulVec, smul_eq_zero] at he
    exact hk x hx ((conjTranspose_mul_self_mulVec_eq_zero A x).mp (he.resolve_left ht'.ne'))
  have hw := (nonpositiveCount_eq_zero_iff_posDef hpos.isHermitian).mpr hpos
  have hn := negativeCount_neg_add_nonpositiveCount _ hpos.isHermitian
  simp only [neg_sub, hw, Nat.add_zero] at hn
  have H := nonpositiveCount_le_negativeCount_add (A+E) B (hA.add hE.isHermitian) hB
  rw [hn, Nat.sub_self, Nat.add_zero] at H
  exact hcount ▸ H

/-- Keeping a common injective border and its Hermitian corner preserves
strict comparison of the weak upper and strict lower inertia counts. -/
theorem nonpositiveCount_bordered_le_negativeCount (Z W : Mat N) (hZ : Z.IsHermitian) (hW : W.IsHermitian)
    (hgap : (W-Z).PosDef) (U : Matrix N K ℂ) (hU : Function.Injective U.mulVec)
    (D : Mat K) (hD : D.IsHermitian) :
    nonpositiveCount (fromBlocks W U Uᴴ D) ≤ negativeCount (fromBlocks Z U Uᴴ D) := by
  let A := fromBlocks W U Uᴴ D
  let B := fromBlocks Z U Uᴴ D
  have he : A-B = fromBlocks (W-Z) (0 : Matrix N K ℂ) 0 (0 : Mat K) := by
    ext (i|i) (j|j) : 1 <;> simp [A,B]
  have hsub : (A-B).PosSemidef := by
    rw [he]
    let _ := (W-Z).invertibleOfIsUnitDet ((W-Z).isUnit_iff_isUnit_det.mp hgap.isUnit)
    have H := (PosDef.fromBlocks₁₁ (0 : Matrix N K ℂ) (0 : Mat K) hgap).mpr (by simpa using (PosSemidef.zero : (0 : Mat K).PosSemidef))
    simpa only [conjTranspose_zero] using H
  apply nonpositiveCount_le_negativeCount_of_disjoint_kernels A B (hW.fromBlocks rfl hD) (hZ.fromBlocks rfl hD) hsub
  intro x hx ha
  have hl : (W-Z) *ᵥ (x ∘ Sum.inl) = 0 := by
    funext i
    simpa only [he, fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl, Pi.zero_apply] using congrFun hx (.inl i)
  have hx₁ : x ∘ Sum.inl = 0 := mulVec_injective_iff_isUnit.mpr hgap.isUnit (hl.trans (mulVec_zero _).symm)
  have hr : U *ᵥ (x ∘ Sum.inr) = 0 := by
    funext i
    simpa only [A, fromBlocks_mulVec, hx₁, mulVec_zero, zero_add, Sum.elim_inl, Pi.zero_apply] using congrFun ha (.inl i)
  have hx₂ := hU (hr.trans (mulVec_zero U).symm)
  funext s
  cases s with
  | inl i => exact congrFun hx₁ i
  | inr i => exact congrFun hx₂ i

end UnitaryOrbitAmplification
