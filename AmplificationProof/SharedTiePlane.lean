/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.GramDescentStep
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # A common two-dimensional invariant subspace for two operators with two spectral values -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped InnerProductSpace

variable {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

omit [DecidableEq K] in
private theorem eigenvector_with_unit_norm [Nonempty K] (A : Matrix K K ℂ) :
    ∃ (v : EuclideanSpace ℂ K) (μ : ℂ), ‖v‖ = 1 ∧ A *ᵥ v.ofLp = μ • v.ofLp := by
  obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨x, hx, hne⟩ := hμ.exists_hasEigenvector
  let v := (toLp 2 x : EuclideanSpace ℂ K)
  have hn : v ≠ 0 := (WithLp.toLp_eq_zero 2).ne.mpr hne
  have he : A *ᵥ x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  refine ⟨(‖v‖⁻¹ : ℂ) • v, μ, norm_smul_inv_norm hn, ?_⟩
  change A *ᵥ ((‖v‖⁻¹ : ℂ) • x) = μ • ((‖v‖⁻¹ : ℂ) • x)
  rw [mulVec_smul, he, smul_comm]

omit [DecidableEq K] in
private theorem unit_column_sum (x : EuclideanSpace ℂ K) (hx : ‖x‖ = 1) :
    ∑ i, star (x i)*x i = 1 := by
  have h : ∑ i, ‖x i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hx, one_pow]
  exact (show (∑ i, star (x i)*x i) = ((∑ i, ‖x i‖^2 : ℝ) : ℂ) by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_pow, Complex.sq_norm]).trans (by exact_mod_cast h)

/-- An operator annihilated by a split quadratic and a scalar-on-blocks
operator have a common invariant isometric plane, provided the first block
has no eigenline of the quadratic operator. The compressed quadratic
operator has one eigenvector for each of the two prescribed roots. -/
theorem shared_tie_invariant_plane [Nonempty K] (E : Matrix (K ⊕ L) (K ⊕ L) ℂ)
    (z₀ z₁ s t : ℂ) (hz : z₀ ≠ z₁)
    (hpoly : (E - z₀ • 1)*(E - z₁ • 1) = 0)
    (hno : ∀ x : K → ℂ, x ≠ 0 → ∀ μ : ℂ, E *ᵥ (Sum.elim x 0) ≠ μ • (Sum.elim x 0)) :
    ∃ (J : Matrix (K ⊕ L) (Fin 2) ℂ) (G P : Matrix (Fin 2) (Fin 2) ℂ),
      Jᴴ*J=1 ∧ E*J=J*G ∧
      diagonal (Sum.elim (fun _ : K ↦ s) (fun _ : L ↦ t)) * J = J * diagonal ![s,t] ∧
      IsUnit P ∧ G*P=P*diagonal ![z₀,z₁] := by
  obtain ⟨x, μ, hx, hμ⟩ := eigenvector_with_unit_norm E.toBlocks₁₁
  let X : K ⊕ L → ℂ := Sum.elim x.ofLp 0
  let y : EuclideanSpace ℂ L := toLp 2 fun j ↦ (E *ᵥ X) (.inr j)
  have hfirst (i : K) : (E *ᵥ X) (.inl i) = μ*x i := by
    simpa [X, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁] using congrFun hμ i
  have hy : y ≠ 0 := by
    intro hz'
    have hxne : x.ofLp ≠ 0 := by
      intro hxz
      have : x=0 := (WithLp.ofLp_injective 2) hxz
      simp [this] at hx
    apply hno x.ofLp hxne μ
    funext i
    rcases i with i | j
    · exact hfirst i
    · simpa [X, y] using congrFun (congrArg WithLp.ofLp hz') j
  let c : ℂ := (‖y‖ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy)
  let w : EuclideanSpace ℂ L := c⁻¹ • y
  have hw : ‖w‖=1 := norm_smul_inv_norm hy
  let Y : K ⊕ L → ℂ := Sum.elim 0 w.ofLp
  have hEX : E *ᵥ X = μ • X + c • Y := by
    funext i
    rcases i with i | j
    · simpa [X,Y] using hfirst i
    · change y j = μ*0 + c*(c⁻¹*y j)
      simp [hc]
  have hE2 : E*E = (z₀+z₁) • E - (z₀*z₁) • 1 := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul] at hpoly
    linear_combination (norm := module) hpoly
  have hEY : E *ᵥ Y = (-((μ-z₀)*(μ-z₁))/c) • X + (z₀+z₁-μ) • Y := by
    have h := congrArg (· *ᵥ X) hE2
    simp only [← mulVec_mulVec, hEX, mulVec_add, mulVec_smul, sub_mulVec, smul_mulVec,
      one_mulVec] at h
    apply (smul_right_injective (M := (K ⊕ L) → ℂ) hc)
    dsimp only
    rw [smul_add, smul_smul, smul_smul, show c * (-((μ-z₀)*(μ-z₁))/c) = -((μ-z₀)*(μ-z₁)) by field_simp]
    linear_combination (norm := module) h
  let J : Matrix (K ⊕ L) (Fin 2) ℂ := fun i ↦ ![X i,Y i]
  let G : Matrix (Fin 2) (Fin 2) ℂ := !![μ,-((μ-z₀)*(μ-z₁))/c; c,z₀+z₁-μ]
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![μ-z₁,μ-z₀; c,c]
  refine ⟨J,G,P,?_,?_,?_,?_,?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hx' := unit_column_sum x hx
    have hw' := unit_column_sum w hw
    simp only [Complex.star_def] at hx' hw'
    fin_cases i <;> fin_cases j <;>
      simp [J, Fintype.sum_sum_type, X, Y, hx', hw']
  · ext i j
    simp only [Matrix.mul_apply]
    fin_cases j
    · have h := congrFun hEX i
      simpa [J,G,Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm μ, mul_comm c] using h
    · have h := congrFun hEY i
      simpa [J,G,Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm _ (X i),
        mul_comm _ (Y i)] using h
  · ext i j
    rw [diagonal_mul, mul_diagonal]
    rcases i with i | i <;> fin_cases j <;> simp [J,X,Y,mul_comm]
  · apply (Matrix.isUnit_iff_isUnit_det P).mpr
    rw [show P.det = (z₀-z₁)*c by simp [P, Matrix.det_fin_two]; ring]
    exact (mul_ne_zero (sub_ne_zero.mpr hz) hc).isUnit
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G,P,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals (field_simp; ring)

/-- Adjoint orientation of the invariant plane, ready for compression of an
invariant metric and scalar reconstruction. -/
theorem shared_tie_adjoint_plane [Nonempty K] (F : Matrix (K ⊕ L) (K ⊕ L) ℂ)
    (e₀ e₁ s t : ℂ) (he : e₀ ≠ e₁)
    (hpoly : (Fᴴ - (star e₀) • 1)*(Fᴴ - (star e₁) • 1) = 0)
    (hno : ∀ x : K → ℂ, x ≠ 0 → ∀ μ : ℂ, Fᴴ *ᵥ (Sum.elim x 0) ≠ μ • (Sum.elim x 0)) :
    ∃ (J : Matrix (K ⊕ L) (Fin 2) ℂ) (F' P : Matrix (Fin 2) (Fin 2) ℂ),
      Jᴴ*J=1 ∧ Fᴴ*J=J*F'ᴴ ∧
      fromBlocks (s • (1 : Matrix K K ℂ)) 0 0 (t • (1 : Matrix L L ℂ)) * J = J * diagonal ![s,t] ∧
      IsUnit P ∧ P*F'=diagonal ![e₀,e₁]*P := by
  obtain ⟨J,G,P,hJ,hG,hH,hP,hGP⟩ := shared_tie_invariant_plane Fᴴ (star e₀) (star e₁) s t
    (star_injective.ne he) hpoly hno
  have hD : (diagonal (![star e₀,star e₁] : Fin 2 → ℂ))ᴴ = diagonal ![e₀,e₁] := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  have hblocks : fromBlocks (s • (1 : Matrix K K ℂ)) 0 0 (t • (1 : Matrix L L ℂ)) =
      diagonal (Sum.elim (fun _ : K ↦ s) (fun _ : L ↦ t)) := by
    rw [← fromBlocks_diagonal]
    congr 1 <;> ext i j <;> by_cases hij : i=j <;> simp [one_apply, hij]
  refine ⟨J,Gᴴ,Pᴴ,hJ,by simpa using hG,by rwa [hblocks],hP.star,?_⟩
  simpa only [Matrix.conjTranspose_mul, hD] using congrArg Matrix.conjTranspose hGP

end UnitaryOrbitAmplification
