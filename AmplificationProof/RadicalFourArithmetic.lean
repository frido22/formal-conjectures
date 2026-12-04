/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

/-! # Exact rational arithmetic at a selected square root -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourArithmetic

abbrev Quad (m n : ℚ) := QuadraticAlgebra ℚ m n
abbrev CQuad (m n : ℚ) := QuadraticAlgebra (Quad m n) (-1) 0

/-- Evaluate the generator at a selected real root of its defining polynomial. -/
noncomputable def eval {m n : ℚ} (η : ℝ) (hη : η^2=(m:ℝ)+(n:ℝ)*η) :
    Quad m n →+* ℝ :=
  (QuadraticAlgebra.lift ⟨η,by simpa [pow_two,Algebra.smul_def] using hη⟩).toRingHom

@[simp] theorem eval_mk {m n : ℚ} (η : ℝ) (hη : η^2=(m:ℝ)+(n:ℝ)*η) (s t : ℚ) :
    eval η hη ⟨s,t⟩=(s:ℝ)+(t:ℝ)*η := by
  simp [eval,QuadraticAlgebra.lift,Algebra.smul_def]

/-- The outer imaginary coordinate evaluates to the complex imaginary unit. -/
noncomputable def complexify {R : Type*} [CommRing R] (f : R →+* ℝ) :
    QuadraticAlgebra R (-1) 0 →+* ℂ where
  toFun x := ⟨f x.re,f x.im⟩
  map_one' := Complex.ext (map_one f) (map_zero f)
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp
  map_mul' x y := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg]

@[simp] theorem complexify_star {R : Type*} [CommRing R] (f : R →+* ℝ)
    (x : QuadraticAlgebra R (-1) 0) : complexify f (star x) = star (complexify f x) := by
  apply Complex.ext <;> simp [complexify]

/-- The positive real square-root evaluation used by the certificate. -/
noncomputable def atSqrt (d : ℕ) : Quad (d:ℚ) 0 →+* ℝ :=
  eval (Real.sqrt (d:ℝ)) (by simp)

theorem atSqrt_apply (d : ℕ) (x : Quad (d:ℚ) 0) :
    atSqrt d x = (x.re:ℝ)+(x.im:ℝ)*Real.sqrt (d:ℝ) := by
  cases x
  simp [atSqrt]

@[simp] theorem atSqrt_mk (d : ℕ) (s t : ℚ) :
    atSqrt d ⟨s,t⟩ = (s:ℝ)+(t:ℝ)*Real.sqrt (d:ℝ) := atSqrt_apply d _

noncomputable def catSqrt (d : ℕ) : CQuad (d:ℚ) 0 →+* ℂ := complexify (atSqrt d)

@[simp] theorem catSqrt_re (d : ℕ) (x : CQuad (d:ℚ) 0) :
    (catSqrt d x).re = atSqrt d x.re := rfl

@[simp] theorem catSqrt_im (d : ℕ) (x : CQuad (d:ℚ) 0) :
    (catSqrt d x).im = atSqrt d x.im := rfl

@[simp] theorem catSqrt_star (d : ℕ) (x : CQuad (d:ℚ) 0) :
    catSqrt d (star x) = star (catSqrt d x) := complexify_star _ _

theorem catSqrt_conjTranspose {I J : Type*} (d : ℕ) (A : Matrix I J (CQuad (d:ℚ) 0)) :
    A.conjTranspose.map (catSqrt d) = (A.map (catSqrt d)).conjTranspose := by
  ext i j
  exact catSqrt_star d (A j i)

/-- Rational strict sign test for s+t√d, including d=0 and rational squares. -/
def Positive (d : ℕ) (x : Quad (d:ℚ) 0) : Prop :=
  if 0<x.re then 0≤x.im ∨ x.im^2*(d:ℚ)<x.re^2
  else 0≤x.im ∧ x.re^2<x.im^2*(d:ℚ)

instance (d : ℕ) (x : Quad (d:ℚ) 0) : Decidable (Positive d x) := by
  unfold Positive
  infer_instance

private theorem affine_pos (s t q : ℝ) (hq : 0≤q) :
    0<s+t*q ↔ if 0<s then 0≤t ∨ t^2*q^2<s^2 else 0≤t ∧ s^2<t^2*q^2 := by
  by_cases hs : 0<s
  · rw [ite_eq_left hs]
    by_cases ht : 0≤t
    · simp [ht,add_pos_of_pos_of_nonneg hs (mul_nonneg ht hq)]
    · rw [or_iff_right ht]
      have hn : 0≤-(t*q) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hq)
      calc 0<s+t*q ↔ -(t*q)<s := by constructor <;> intro h <;> linarith only [h]
           _ ↔ (-(t*q))^2<s^2 := (sq_lt_sq₀ hn hs.le).symm
           _ ↔ t^2*q^2<s^2 := by ring_nf
  · rw [ite_eq_right hs]
    by_cases ht : 0≤t
    · rw [and_iff_right ht]
      calc 0<s+t*q ↔ -s<t*q := by constructor <;> intro h <;> linarith only [h]
           _ ↔ (-s)^2<(t*q)^2 := (sq_lt_sq₀ (neg_nonneg.mpr (le_of_not_gt hs)) (mul_nonneg ht hq)).symm
           _ ↔ s^2<t^2*q^2 := by ring_nf
    · have h := add_nonpos (le_of_not_gt hs) (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hq)
      simp [ht,not_lt.mpr h]

theorem atSqrt_pos_iff (d : ℕ) (x : Quad (d:ℚ) 0) : 0<atSqrt d x ↔ Positive d x := by
  rw [atSqrt_apply,affine_pos _ _ _ (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
  unfold Positive
  by_cases h : 0<x.re
  · have h' : 0<(x.re:ℝ) := by exact_mod_cast h
    rw [ite_eq_left h,ite_eq_left h']
    norm_cast
  · have h' : ¬0<(x.re:ℝ) := by exact_mod_cast h
    rw [ite_eq_right h,ite_eq_right h']
    norm_cast

theorem atSqrt_nonneg_iff (d : ℕ) (x : Quad (d:ℚ) 0) :
    0≤atSqrt d x ↔ ¬Positive d (-x) := by
  rw [←atSqrt_pos_iff,map_neg,not_lt,neg_nonpos]

theorem atSqrt_eq_zero_iff (d : ℕ) (x : Quad (d:ℚ) 0) :
    atSqrt d x=0 ↔ ¬Positive d x ∧ ¬Positive d (-x) := by
  rw [←atSqrt_pos_iff,←atSqrt_nonneg_iff,not_lt]
  exact le_antisymm_iff

theorem atSqrt_lt_iff (d : ℕ) (x y : Quad (d:ℚ) 0) :
    atSqrt d x<atSqrt d y ↔ Positive d (y-x) := by
  rw [←atSqrt_pos_iff,map_sub,sub_pos]

end UnitaryOrbitAmplification.RadicalFourArithmetic
