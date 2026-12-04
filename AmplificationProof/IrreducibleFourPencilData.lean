/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankOneInertia

/-! # Exact rational pivots for the three-site pencil certificates -/

@[expose] public section

namespace UnitaryOrbitAmplification.IrreducibleFourExample.PencilData

open Matrix
open scoped Matrix.Norms.L2Operator

abbrev QMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def liftQ {n : ℕ} (M : QMat n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ (M i j : ℂ)

def schur {n : ℕ} (M : QMat (n+1)) : QMat n :=
  fun i j ↦ M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ

/-- A zero pivot can be counted on the last row. Earlier zero pivots stop elimination. -/
def pivots : (d : ℕ) → QMat (d+1) → Option ℕ
  | 0, M => some (if M 0 0 < 0 then 1 else 0)
  | d+1, M => if M 0 0 = 0 then none else
      (pivots d (schur M)).map fun c ↦ (if M 0 0 < 0 then 1 else 0) + c

private def splitIndex (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv := by
    rintro (i|i)
    · fin_cases i; rfl
    · simp
  right_inv := Fin.cases rfl (fun _ ↦ rfl)

private def pivot (q : ℚ) : Matrix (Fin 1) (Fin 1) ℂ := diagonal fun _ ↦ (q : ℂ)

private theorem pivot_count (q : ℚ) :
    negativeCount (pivot q) = if q < 0 then 1 else 0 := by
  by_cases h : q < 0
  · have h' : (q : ℝ) < 0 := by exact_mod_cast h
    simp [negativeCount, pivot, charpoly_diagonal, ← Multiset.cons_zero, h, h']
  · have h' : ¬(q : ℝ) < 0 := by exact_mod_cast h
    simp [negativeCount, pivot, charpoly_diagonal, ← Multiset.cons_zero, h, h']

private theorem step {n : ℕ} [NeZero n] (M : QMat (n+1))
    (hs : Mᵀ = M) (hp : M 0 0 ≠ 0) :
    negativeCount (liftQ M) = (if M 0 0 < 0 then 1 else 0) + negativeCount (liftQ (schur M)) := by
  let B : Matrix (Fin 1) (Fin n) ℂ := fun _ j ↦ (M 0 j.succ : ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ (M i.succ j.succ : ℂ)
  have sym (i j) : M j i = M i j := congrFun (congrFun hs i) j
  have hA : (pivot (M 0 0)).IsHermitian := isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]
  have hD : D.IsHermitian := by
    apply IsHermitian.ext
    intro i j
    simpa [D] using congrArg (fun q : ℚ ↦ (q : ℂ)) (sym i.succ j.succ)
  have ha : (pivot (M 0 0)).det ≠ 0 := by simpa [pivot, Fin.prod_univ_one] using hp
  have hb : (liftQ M).reindex (splitIndex n).symm (splitIndex n).symm =
      fromBlocks (pivot (M 0 0)) B Bᴴ D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [pivot, reindex_apply, splitIndex, liftQ, Subsingleton.elim i j]
    · rfl
    · change (M i.succ 0 : ℂ) = star (M 0 i.succ : ℂ)
      simp [sym 0 i.succ]
    · rfl
  have hz : D - Bᴴ * (pivot (M 0 0))⁻¹ * B = liftQ (schur M) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      Matrix.inv_subsingleton, pivot, Matrix.diagonal_apply, Ring.inverse_eq_inv]
    simp [D, B, liftQ, schur, sym 0 i.succ]
  have hc := negativeCount_schur (pivot (M 0 0)) B D hA hD ha
  rw [← hb, hz, pivot_count] at hc
  simpa only [negativeCount, Matrix.charpoly_reindex] using hc

/-- Successful elimination over the rationals computes the strict negative inertia
of the corresponding complex Hermitian matrix. -/
theorem pivots_sound (d : ℕ) (M : QMat (d+1)) (hs : Mᵀ = M) (c : ℕ)
    (hc : pivots d M = some c) : negativeCount (liftQ M) = c := by
  induction d generalizing c with
  | zero =>
    have he : liftQ M = pivot (M 0 0) := by
      ext i j
      change Fin 1 at i j
      fin_cases i; fin_cases j; rfl
    rw [he, pivot_count]
    exact Option.some.inj hc
  | succ d ih =>
    by_cases hp : M 0 0 = 0
    · simp [pivots, hp] at hc
    rw [pivots, if_neg hp] at hc
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hc
    rw [step M hs hp, ih (schur M) _ u hu]
    ext i j
    have sym (k l) : M l k = M k l := congrFun (congrFun hs k) l
    simp only [transpose_apply, schur, sym i.succ j.succ, sym 0 j.succ, sym 0 i.succ]
    ring

/-- Two rational symmetric auxiliary matrices in the real spin basis. -/
def seed (second : Bool) : QMat 4 := fun i j ↦
  ((if second then
    !![5572275889727,-25526897373188,-10531816013849,38231224359470;
      -25526897373188,106495442116579,44258135743578,-160696315850042;
      -10531816013849,44258135743578,18307152852258,-67295695781595;
      38231224359470,-160696315850042,-67295695781595,240867304709029]
   else
    !![-1104424387793,2685082286240,-4681420190108,11147955646333;
       2685082286240,-12745276513171,20807887772707,-49521104116659;
       -4681420190108,20807887772707,-36592111696065,84301275881878;
       11147955646333,-49521104116659,84301275881878,-197466112201473]
    : Matrix (Fin 4) (Fin 4) ℤ) i j : ℚ) / 1099511627776

theorem seed_symmetric (second : Bool) : (seed second)ᵀ = seed second := by
  cases second <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

def realSpin (x y : ℚ) : QMat 4 := !![x,y,0,0; y,-x,0,0; 0,0,x,y; 0,0,y,-x]

def siteMatrix (M : QMat 4) (x y t : ℚ) : QMat 4 :=
  M + realSpin x y - diagonal (fun _ ↦ t)

theorem siteMatrix_symmetric (M : QMat 4) (hM : Mᵀ = M) (x y t : ℚ) :
    (siteMatrix M x y t)ᵀ = siteMatrix M x y t := by
  have h : (realSpin x y)ᵀ = realSpin x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp [siteMatrix, hM, h]

end UnitaryOrbitAmplification.IrreducibleFourExample.PencilData
