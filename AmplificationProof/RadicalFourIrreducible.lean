/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourData
public import AmplificationProof.IrreducibleFourBlocks

/-! # Irreducibility of the radical four-site alignment -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic

private noncomputable def sites (i : Four) : ℂ := catSqrt radicand (rawSites i)

private theorem input_diagonal : A = diagonal sites := by
  ext i j
  by_cases h : i = j <;> simp [A,evaluated,rawA,sites,h]

private theorem simple_input : Function.Injective sites := by
  intro i j h
  have he := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;> first | rfl |
    norm_num [sites, rawSites, rat, cons_val_two, cons_val_three] at he

/-- All four input sites are distinct. -/
theorem input_spectrum_card : (spectrum ℂ A).ncard = 4 := by
  rw [input_diagonal, spectrum_diagonal, Set.ncard_range_of_injective simple_input]
  simp

private theorem edge (i : Fin 3) : B 0 i.succ ≠ 0 := by
  have nn : N 0 i.succ ≠ 0 := by
    have literal : ¬ (¬ Positive radicand (rawN 0 i.succ).re ∧
        ¬ Positive radicand (-(rawN 0 i.succ).re)) := by
      fin_cases i <;> decide +kernel
    intro h
    apply literal
    apply (atSqrt_eq_zero_iff ..).mp
    simpa only [N,evaluated,Matrix.map_apply,catSqrt_re,Complex.zero_re] using congrArg Complex.re h
  have pos (j : Four) : (0 : ℝ) < weights j := by
    exact_mod_cast (show (0 : ℚ) < weights j by fin_cases j <;> decide +kernel)
  have nz (j : Four) : (Real.sqrt (weights j : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pos j)).ne'
  rw [B, Matrix.sub_apply, input_diagonal, diagonal_apply_ne _ (Ne.symm i.succ_ne_zero),
    J, mul_diagonal, diagonal_mul, zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (nz _) nn) (nz _))

/-- The exhibited identity alignment has scalar commutant, hence has no
nontrivial common reducing projection. Three verified entries of the second
matrix connect the four one-dimensional eigenspaces of the first. -/
theorem scalar_commutant (M : Mat) (ha : Commute M A) (hb : Commute M B) :
    ∃ c : ℂ, M = c • 1 := by
  rw [input_diagonal] at ha
  have em := diagonal_of_commute_simple sites simple_input M ha
  have h : diagonal M.diag * B = B * diagonal M.diag := by simpa only [em] using hb.eq
  have link (i : Fin 3) : M.diag i.succ = M.diag 0 := by
    have he := congrFun (congrFun h 0) i.succ
    simp only [diagonal_mul,mul_diagonal] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (M.diag i.succ-M.diag 0)*B 0 i.succ = 0 by linear_combination -he)).resolve_right (edge i))
  have all (j : Four) : M.diag j = M.diag 0 := Fin.cases rfl link j
  refine ⟨M.diag 0,?_⟩
  rw [← em]
  ext i j
  by_cases hij : i=j
  · subst j
    simpa using all i
  · simp [hij]

end UnitaryOrbitAmplification.RadicalFourExample
