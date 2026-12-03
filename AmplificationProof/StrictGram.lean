/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Descent

/-! # Strict Gram bounds for the matrix operator norm -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- At a positive radius, positive definiteness of the Gram slack is equivalent to a strict fit. -/
theorem norm_lt_iff_posDef_gram (M : Matrix I I ℂ) (d : ℝ) (hd : 0 < d) :
    ‖M‖ < d ↔ ((d ^ 2) • (1 : Matrix I I ℂ) - Mᴴ * M).PosDef := by
  let G := Mᴴ * M
  have hG : 0 ≤ G := (posSemidef_conjTranspose_mul_self M).nonneg
  have hnorm : ‖G‖ = ‖M‖ ^ 2 := by simp only [G, l2_opNorm_conjTranspose_mul_self, sq]
  have hbound := CStarAlgebra.norm_le_iff_le_algebraMap G (sq_nonneg d) hG
  rw [Algebra.algebraMap_eq_smul_one] at hbound
  rw [← sq_lt_sq₀ (norm_nonneg M) hd.le, ← hnorm]
  constructor
  · intro h
    have hps := (Matrix.le_iff.mp (hbound.mp h.le))
    apply hps.posDef_iff_isUnit.mpr
    have hnot : d ^ 2 ∉ spectrum ℝ G := fun hm ↦
      h.not_ge ((Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem hm))
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, G] using hnot
  · intro hp
    apply (hbound.mpr (Matrix.le_iff.mpr hp.posSemidef)).lt_of_ne
    intro he
    have hm := CStarAlgebra.norm_mem_spectrum_of_nonneg G hG
    rw [he, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hm
    exact hm hp.isUnit

/-- The same criterion with a complex scalar multiplying the identity. -/
theorem norm_lt_iff_posDef_complex_gram (M : Matrix I I ℂ) (d : ℝ) (hd : 0 < d) :
    ‖M‖ < d ↔ ((d : ℂ) ^ 2 • (1 : Matrix I I ℂ) - Mᴴ * M).PosDef := by
  rw [← Complex.ofReal_pow]
  change ‖M‖ < d ↔ (algebraMap ℝ ℂ (d ^ 2) • (1 : Matrix I I ℂ) - Mᴴ * M).PosDef
  rw [IsScalarTower.algebraMap_smul]
  exact norm_lt_iff_posDef_gram M d hd

end UnitaryOrbitAmplification
