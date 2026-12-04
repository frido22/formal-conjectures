/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AmplificationProof.SharpSpectralInversion
public import AmplificationProof.WeightedSharedTie

/-! # A sharp mixed rectangle after spectral inversion -/

@[expose] public section

namespace UnitaryOrbitAmplification.MixedFourInversionExample

open Matrix SharpSpectralInversion
open scoped Matrix.Norms.L2Operator

local notation "Site" => Fin 4
local notation "Pair" => (Site → ℂ) × (Site → ℂ)

def inputs : Fin 4 → ℂ := ![0,0,⟨-3,7⟩,⟨15,-1⟩]
def outputs : Fin 4 → ℂ := ![⟨7,7⟩,⟨-4,-9⟩,⟨1,-9⟩,⟨6,3⟩]
def pole : ℂ := ⟨26,59⟩

theorem input_pole_sq (i : Fin 4) : ‖inputs i-pole‖^2 = ![4157,4157,3545,3721] i := by
  fin_cases i <;> norm_num [inputs,pole,cons_val_two,cons_val_three,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]

theorem output_pole_sq (j : Fin 4) : ‖outputs j-pole‖^2 = ![3065,5524,5249,3536] j := by
  fin_cases j <;> norm_num [outputs,pole,cons_val_two,cons_val_three,Complex.sq_norm,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]

theorem dist_sq (i j : Fin 4) : ‖inputs i-outputs j‖^2 =
    !![98,97,82,45; 98,97,82,45; 100,257,272,97; 128,425,260,97] i j := by
  fin_cases i <;> fin_cases j <;> norm_num [inputs,outputs,cons_val_two,cons_val_three,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]

theorem certificate : Certificate pole (inputs,outputs) := by
  let x : Pair := (inputs,outputs)
  have a i : nearInput pole x i = ![4157,4157,3545,3721] i := input_pole_sq i
  have b j : nearOutput pole x j = ![3065,5524,5249,3536] j := output_pole_sq j
  have e i j : edge x i j = !![98,97,82,45;98,97,82,45;100,257,272,97;128,425,260,97] i j := dist_sq i j
  change Certificate pole x
  constructor
  · rw [a]; norm_num [cons_val_two]
  · rw [b]; norm_num
  · intro i hi; rw [a,a]; fin_cases i <;> norm_num [cons_val_two,cons_val_three] at *
    exact (hi (by decide)).elim
  · intro j hj; rw [b,b]; fin_cases j <;> norm_num [cons_val_two,cons_val_three] at *
  · intro i hi
    have perm : Equiv.swap (0 : Site) 2 i = ![2,1,0,3] i := by fin_cases i <;> decide
    rw [perm,e,e]; fin_cases i <;> norm_num [cons_val_two,cons_val_three] at *
    exact (hi (by decide)).elim
  · norm_num [excess,a,b,e,cons_val_two,cons_val_three]
  all_goals
    intro j hj
    rcases (show j=1 ∨ j=2 by simpa using hj) with rfl|rfl <;>
      norm_num [discriminant,excess,a,b,e,cons_val_two,cons_val_three]

end UnitaryOrbitAmplification.MixedFourInversionExample
