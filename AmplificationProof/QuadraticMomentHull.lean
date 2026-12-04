/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Separation
public import AmplificationProof.Stationarity
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Vandermonde

/-! # Equal Gram matrices and unitary equivalence -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

open WithLp
open scoped InnerProductSpace

/-- A unitary carries one family of columns to another having the same Gram matrix. -/
theorem unitary_of_equal_gram {J : Type*} [Fintype J] [DecidableEq J]
    (X Y : Matrix I J ℂ) (hgram : Xᴴ*X=Yᴴ*Y) :
    ∃ U : unitaryGroup I ℂ, U.val*X=Y := by
  classical
  let f := Matrix.toLpLin 2 2 X
  let g := Matrix.toLpLin 2 2 Y
  have norms (x : EuclideanSpace ℂ J) : ‖f x‖=‖g x‖ := by
    have eq : ⟪f x, f x⟫_ℂ=⟪g x, g x⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      change (X *ᵥ ofLp x) ⬝ᵥ star (X *ᵥ ofLp x) = (Y *ᵥ ofLp x) ⬝ᵥ star (Y *ᵥ ofLp x)
      rw [dotProduct_comm (X *ᵥ _),dotProduct_comm (Y *ᵥ _),dotProduct_mulVec,dotProduct_mulVec,
        star_mulVec,star_mulVec,vecMul_vecMul,vecMul_vecMul,hgram]
    have h := congrArg Complex.re eq
    simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at h
    nlinarith [norm_nonneg (f x),norm_nonneg (g x)]
  have ker : f.ker ≤ g.ker := by
    intro x hx
    apply norm_eq_zero.mp
    rw [← norms,show f x=0 from hx,norm_zero]
  let h := (f.ker.liftQ g ker).comp f.quotKerEquivRange.symm.toLinearMap
  have factor (x : EuclideanSpace ℂ J) : h (f.rangeRestrict x)=g x := by
    change (f.ker.liftQ g ker) (f.quotKerEquivRange.symm ⟨f x,_⟩)=g x
    simp
  let L : f.range →ₗᵢ[ℂ] EuclideanSpace ℂ I :=
    { toLinearMap := h
      norm_map' := by
        intro y
        obtain ⟨x,hx⟩ := y.property
        have eq : f.rangeRestrict x=y := Subtype.ext hx
        rw [← eq,factor]
        exact (norms x).symm }
  let E := LinearIsometryEquiv.ofSurjective L.extend
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp L.extend.injective)
  let B := EuclideanSpace.basisFun I ℂ
  let U : unitaryGroup I ℂ := ⟨E.toMatrix B.toBasis B.toBasis,E.toMatrix_mem_unitaryGroup B B⟩
  have on (x : EuclideanSpace ℂ J) : E (f x)=g x := by
    change L.extend ((f.rangeRestrict x : f.range) : EuclideanSpace ℂ I)=g x
    rw [L.extend_apply]
    exact factor x
  have hm (x : EuclideanSpace ℂ I) : U.val *ᵥ ofLp x=ofLp (E x) := by
    exact LinearMap.toMatrix_mulVec_repr B.toBasis B.toBasis E.toLinearEquiv.toLinearMap x
  refine ⟨U,?_⟩
  ext i j
  let x : EuclideanSpace ℂ J := toLp 2 (Pi.single j 1)
  have eq := (hm (f x)).trans (congrArg ofLp (on x))
  change U.val *ᵥ (X *ᵥ Pi.single j 1) = Y *ᵥ Pi.single j 1 at eq
  rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one] at eq
  exact congrFun eq i

end UnitaryOrbitAmplification
