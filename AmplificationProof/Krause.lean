/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent
public import AmplificationProof.Separation
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Tactic

/-! # A four-dimensional Hermitian certificate for the three-point pair -/

@[expose] public section

namespace UnitaryOrbitAmplification.Krause

open Matrix Polynomial Complex
open scoped Matrix.Norms.L2Operator Polynomial

private abbrev Spin := Fin 2 ⊕ Fin 2

noncomputable def t : ℂ := (Real.sqrt 3 : ℝ)

private theorem t_sq : t ^ 2 = 3 := by
  change (↑(Real.sqrt 3) : ℂ) ^ 2 = 3
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The scaled and rotated three-point Krause spectrum. The second spectrum is its negative. -/
noncomputable def sites : Fin 3 → ℂ := ![24 - 4*(Real.sqrt 3 : ℂ)*I, 12 + 8*(Real.sqrt 3 : ℂ)*I, 4*(Real.sqrt 3 : ℂ)*I]

/-- The auxiliary Hermitian matrix in four consecutive coordinates. -/
noncomputable def K : Matrix (Fin 4) (Fin 4) ℂ :=
  !![6, -4*t - 6*I, -24, 12*I;
    -4*t + 6*I, -18, 12*I, 0;
    -24, -12*I, 6, -4*t + 6*I;
    -12*I, 0, -4*t - 6*I, -18]

private def e : Spin ≃ Fin 4 := finSumFinEquiv

/-- The four-dimensional auxiliary Hermitian matrix for the Krause pair. -/
noncomputable def S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := K.submatrix finSumFinEquiv finSumFinEquiv

theorem hS : S.IsHermitian := by
  have h : K.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [K, t, Complex.star_def] <;> ring
  exact h.submatrix e

private noncomputable def siteMatrix (z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  K + !![0,0,z,0; 0,0,0,z; star z,0,0,0; 0,star z,0,0]

private theorem site_charpoly (z : ℂ) :
    (S + (z • spinUpper 2 + (z • spinUpper 2)ᴴ)).charpoly = (siteMatrix z).charpoly := by
  have he : S + (z • spinUpper 2 + (z • spinUpper 2)ᴴ) =
      Matrix.reindex e.symm e.symm (siteMatrix z) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [S, K, siteMatrix, spinUpper, e, Matrix.conjTranspose_apply,
        finSumFinEquiv, Matrix.reindex_apply]
  rw [he, Matrix.charpoly_reindex]

private def leftSite (i : Fin 3) (x : ℂ) : ℂ :=
  x ^ 4 - 24*x^3 - 1200*x^2 + (![0,0,18432] : Fin 3 → ℂ) i * x

private def rightSite (i : Fin 3) (x : ℂ) : ℂ :=
  x^4 - 120*x^3 + (![1680,2832,3984] : Fin 3 → ℂ) i * x^2 +
    (![85248,16128,-34560] : Fin 3 → ℂ) i * x

private def detExpr (a b c d e f g h i j k l m n o p : ℂ) : ℂ :=
  (a*f-b*e)*(k*p-l*o) - (a*g-c*e)*(j*p-l*n) + (a*h-d*e)*(j*o-k*n) +
    (b*g-c*f)*(i*p-l*m) - (b*h-d*f)*(i*o-k*m) + (c*h-d*g)*(i*n-j*m)

private theorem det_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = detExpr (M 0 0) (M 0 1) (M 0 2) (M 0 3) (M 1 0) (M 1 1) (M 1 2) (M 1 3)
      (M 2 0) (M 2 1) (M 2 2) (M 2 3) (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [detExpr, Matrix.det_fin_three, Fin.succAbove, Fin.succ, Matrix.submatrix_apply]
  ring

private noncomputable def detAt (x z : ℂ) : ℂ :=
  detExpr (x-6) (4*t+6*I) (24-z) (-12*I)
    (4*t-6*I) (x+18) (-12*I) (-z) (24-star z) (12*I) (x-6) (4*t-6*I)
    (12*I) (-star z) (4*t+6*I) (x+18)

private theorem eval_site (x z : ℂ) : (siteMatrix z).charpoly.eval x = detAt x z := by
  rw [Matrix.eval_charpoly]
  have he : Matrix.scalar (Fin 4) x - siteMatrix z =
      !![x-6,4*t+6*I,24-z,-12*I; 4*t-6*I,x+18,-12*I,-z;
         24-star z,12*I,x-6,4*t-6*I; 12*I,-star z,4*t+6*I,x+18] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.scalar_apply, Matrix.diagonal_apply, siteMatrix, K] <;> ring
  rw [he]
  exact det_four _

private theorem site_evaluations (i : Fin 3) (x : ℂ) :
    (siteMatrix (sites i)).charpoly.eval (-x) = leftSite i x ∧
    (siteMatrix (-sites i)).charpoly.eval (x - 36) = rightSite i x := by
  have h₃ : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := t_sq
  have hi := Complex.I_sq
  have h₄ : ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = 9 := by rw [show 4 = 2 * 2 by decide, pow_mul, h₃]; norm_num
  have hi₄ : I ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hi]; norm_num
  constructor <;> rw [eval_site] <;> fin_cases i <;>
    norm_num [detAt, detExpr, sites, t, Complex.star_def, leftSite, rightSite] <;>
    ring_nf <;> simp only [h₃, hi, h₄, hi₄] <;> ring

private noncomputable def leftSitePolynomial (i : Fin 3) : ℝ[X] :=
  X^4-C 24*X^3-C 1200*X^2+C ((![0,0,18432] : Fin 3 → ℝ) i)*X

private noncomputable def rightSitePolynomial (i : Fin 3) : ℝ[X] :=
  X^4-C 120*X^3+C ((![1680,2832,3984] : Fin 3 → ℝ) i)*X^2+
    C ((![85248,16128,-34560] : Fin 3 → ℝ) i)*X

private theorem site_variations (i : Fin 3) :
    (leftSitePolynomial i).signVariations = (![1,1,2] : Fin 3 → ℕ) i ∧
    (rightSitePolynomial i).signVariations = (![2,2,3] : Fin 3 → ℕ) i := by
  have hl : (leftSitePolynomial i).natDegree=4 := by unfold leftSitePolynomial; compute_degree!
  have hr : (rightSitePolynomial i).natDegree=4 := by unfold rightSitePolynomial; compute_degree!
  have hL : leftSitePolynomial i ≠ 0 := fun h ↦ by simp [h] at hl
  have hR : rightSitePolynomial i ≠ 0 := fun h ↦ by simp [h] at hr
  simp only [signVariations, coeffList_of_ne_zero hL, coeffList_of_ne_zero hR, hl, hr]
  fin_cases i <;> norm_num [leftSitePolynomial, rightSitePolynomial, List.range_succ,
    coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, List.signVariations, List.destutter, List.destutter']

private theorem positive_factor_count (f : Spin → ℝ) (P : ℝ[X])
    (h : ∀ x : ℝ, ((P.eval x : ℝ) : ℂ) = ∏ j, ((x : ℂ)-(f j : ℂ))) :
    (Finset.univ.filter fun j ↦ 0 < f j).card ≤ P.signVariations := by
  have hp : P = ∏ j, (X-C (f j)) := Polynomial.funext fun x ↦
    Complex.ofReal_injective (by simpa [eval_prod] using h x)
  have hroots : P.roots = Finset.univ.val.map f := by
    rw [hp, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero _
  have hb := P.roots_countP_pos_le_signVariations
  rw [hroots,Multiset.countP_map] at hb
  exact hb

/-- Sitewise bounds for the two inertia counts at the Krause cutoffs. -/
theorem site_count_bounds (i : Fin 3) :
    siteCount S (sites i) (· < (0 : ℝ)) ≤ (![1,1,2] : Fin 3 → ℕ) i ∧
    (![2,2,1] : Fin 3 → ℕ) i ≤ siteCount S (-sites i) (· ≤ (-36 : ℝ)) := by
  let A (z : ℂ) := S + (z • spinUpper 2 + (z • spinUpper 2)ᴴ)
  have herm z : (A z).IsHermitian := hS.add (isHermitian_add_transpose_self _)
  let ev z := (herm z).eigenvalues
  have heval (z x : ℂ) : (A z).charpoly.eval x = ∏ j, (x-(ev z j : ℂ)) := by
    rw [(herm z).charpoly_eq, eval_prod]
    simp [ev]
  have hcount (z : ℂ) (p : ℝ → Prop) [DecidablePred p] :
      siteCount S z p = (Finset.univ.filter fun j ↦ p (ev z j)).card := by
    change (A z).charpoly.roots.countP _ = _
    rw [(herm z).roots_charpoly_eq_eigenvalues,Multiset.countP_map]
    rfl
  have h₁ := positive_factor_count (fun j ↦ -(ev (sites i) j)) (leftSitePolynomial i) (fun x ↦ by
    calc
      _ = leftSite i (x : ℂ) := by
        fin_cases i <;> simp [leftSitePolynomial,leftSite]
      _ = (A (sites i)).charpoly.eval (-(x:ℂ)) := by
        change _ = (S+_).charpoly.eval _
        rw [site_charpoly]
        exact (site_evaluations i x).1.symm
      _ = _ := by
        rw [heval]
        simp_rw [show ∀ y : ℝ, -(x:ℂ)-(y:ℂ) = -((x:ℂ)-((-y:ℝ):ℂ)) by intro y; push_cast; ring]
        rw [Finset.prod_neg]
        norm_num [Spin])
  have h₂ := positive_factor_count (fun j ↦ ev (-sites i) j+36) (rightSitePolynomial i) (fun x ↦ by
    calc
      _ = rightSite i (x : ℂ) := by
        fin_cases i <;> simp [rightSitePolynomial,rightSite]
      _ = (A (-sites i)).charpoly.eval ((x:ℂ)-36) := by
        change _ = (S+_).charpoly.eval _
        rw [site_charpoly]
        exact (site_evaluations i x).2.symm
      _ = _ := by
        rw [heval]
        apply Finset.prod_congr rfl
        intro j _
        push_cast
        ring)
  rw [(site_variations i).1] at h₁
  simp only [neg_pos] at h₁
  rw [(site_variations i).2] at h₂
  let q (j : Spin) := ev (-sites i) j ≤ -36
  let s := Finset.univ.filter q
  let sp := Finset.univ.filter fun j ↦ ¬ q j
  have hsum : s.card+sp.card=4 :=
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) q).trans (by decide)
  have hsub : sp ⊆ Finset.univ.filter (fun j ↦ 0 < ev (-sites i) j + 36) := by
    intro j hj
    have hq : ¬ ev (-sites i) j ≤ -36 := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hsp := (Finset.card_le_card hsub).trans h₂
  rw [hcount,hcount]
  refine ⟨h₁, ?_⟩
  have ht : ∀ j : Fin 3, (![2,2,1] : Fin 3 → ℕ) j = 4-(![2,2,3] : Fin 3 → ℕ) j := by decide
  rw [ht]
  change 4-(![2,2,3] : Fin 3 → ℕ) i ≤ s.card
  omega

/-- The three base sites leave a strict count gap between the cutoffs zero and minus 36. -/
theorem base_site_counts :
    (∑ i, siteCount S (sites i) (· < (0 : ℝ))) ≤ 4 ∧
    5 ≤ ∑ j, siteCount S (-sites j) (· ≤ (-36 : ℝ)) := by
  have h₀ := site_count_bounds 0
  have h₁ := site_count_bounds 1
  have h₂ := site_count_bounds 2
  simp only [Fin.sum_univ_three]
  change siteCount S (sites 0) _ ≤ 1 ∧ 2 ≤ siteCount S (-sites 0) _ at h₀
  change siteCount S (sites 1) _ ≤ 1 ∧ 2 ≤ siteCount S (-sites 1) _ at h₁
  change siteCount S (sites 2) _ ≤ 2 ∧ 1 ≤ siteCount S (-sites 2) _ at h₂
  omega

local notation "r₂" => ((Real.sqrt 2 : ℝ) : ℂ)
local notation "r₃" => ((Real.sqrt 3 : ℝ) : ℂ)
local notation "r₅" => ((Real.sqrt 5 : ℝ) : ℂ)

private noncomputable def reflection : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-1/4, -r₂*r₅/4, -r₅/4; -r₂*r₅/4, 1/2, -r₂/4; -r₅/4, -r₂/4, 3/4]

private noncomputable def residual : Matrix (Fin 3) (Fin 3) ℂ :=
  !![12-2*r₃*I, r₂*r₅*(9+r₃*I), 6*r₅;
     r₂*r₅*(9+r₃*I), -12-8*r₃*I, 3*r₂*(1+r₃*I);
     6*r₅, 3*r₂*(1+r₃*I), -6*r₃*I]

private noncomputable def defectRow : Matrix (Fin 1) (Fin 3) ℂ :=
  Matrix.of fun _ ↦ ![2*r₂*r₃*r₅, 2*r₃+6*I, -12*r₂*r₃-6*r₂*I]

private theorem cast_sqrt_sq (n : ℕ) : (((Real.sqrt n : ℝ) : ℂ)) ^ 2 = n := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

private theorem reflection_unitary : reflection ∈ unitaryGroup (Fin 3) ℂ := by
  have h₂ : r₂ ^ 2 = 2 := cast_sqrt_sq 2
  have h₅ : r₅ ^ 2 = 5 := cast_sqrt_sq 5
  have he : reflectionᴴ = reflection := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [reflection, conjTranspose_apply]
  have hh : reflection * reflection = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [reflection, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      ring_nf <;> (try simp only [h₂, h₅]; ring)
  change reflectionᴴ * reflection = 1 ∧ reflection * reflectionᴴ = 1
  rw [he]
  exact ⟨hh, hh⟩

private theorem residual_eq : spectralResidual sites (-sites) reflection = residual := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spectralResidual, sites, reflection, residual] <;> ring

/-- The classical reflection realizes an error of at most 36 in one copy. -/
theorem upper_bound : orbitDist (diagonal sites) (diagonal (-sites)) ≤ (36 : ℝ) := by
  have h₂ : r₂ ^ 2 = 2 := cast_sqrt_sq 2
  have h₅ : r₅ ^ 2 = 5 := cast_sqrt_sq 5
  have h₃ : r₃ ^ 2 = 3 := t_sq
  have hi := Complex.I_sq
  have hg : algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℂ) ((36 : ℝ)^2) - residualᴴ * residual =
      defectRowᴴ * defectRow := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, residual, defectRow,
        Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      ring_nf <;> simp only [h₂, h₃, h₅, hi, Complex.conj_ofNat] <;> ring
  apply (diagonal_fit_iff sites (-sites) 36).mpr
  refine ⟨⟨reflection, reflection_unitary⟩, ?_⟩
  change gramFit sites (-sites) 36 reflection
  unfold gramFit
  rw [residual_eq, show ((36 : ℕ) : ℝ) = 36 by norm_num, hg]
  open scoped ComplexOrder in exact Matrix.posSemidef_conjTranspose_mul_self _

end UnitaryOrbitAmplification.Krause
