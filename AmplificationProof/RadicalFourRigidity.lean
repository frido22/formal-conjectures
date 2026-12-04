/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourSolution
public import AmplificationProof.RadicalFourCommonFrame
public import AmplificationProof.RadicalFourDense
public import AmplificationProof.RadicalFourOutputRank
public import AmplificationProof.RealFourSpinRigidity
public import AmplificationProof.RealFourSpinSpectralSites
public import AmplificationProof.PhysicalFiberOrbit

/-! # Every optimal finite amplification of the explicit four-site pair -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-- In spectral coordinates, the optimal unitaries at every copy count are precisely
the amplified scalar optimizer with independent changes of basis in each eigenspace. -/
theorem optimal_fiber_orbit (k : ℕ) [NeZero k] (b : Four → ℂ) (O : unitaryGroup Four ℂ)
    (hb : B=O.valᴴ*diagonal b*O.val) (W : unitaryGroup (Four × Fin k) ℂ) :
    ‖diagonal (inputSite ∘ Prod.fst) - W.valᴴ * diagonal (b ∘ Prod.fst) * W.val‖ ≤ 1 ↔
      ∃ U D : Four → unitaryGroup (Fin k) ℂ,
        W.val = rigidityFiberMatrix (fun i ↦ (U i).val) * (O.val ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *
          (rigidityFiberMatrix (fun j ↦ (D j).val))ᴴ := by
  have ha : A = (1 : unitaryGroup Four ℂ).valᴴ * diagonal inputSite * (1 : unitaryGroup Four ℂ).val := by
    simpa using A_eq_diagonal_inputSite
  have inputCount := (RealFourSpin.spectral_site_counts K inputSite 0 1).1
  have outputCount := (RealFourSpin.spectral_site_counts K b 1 O).2
  rw [← ha] at inputCount
  rw [← hb] at outputCount
  have inputCount' : negativeCount (RealFourSpin.pencil K A) =
      ∑ i, negativeCount (RealFourSpin.site K (inputSite i) 0) := by simpa using inputCount
  have outputCount' : nonpositiveCount (RealFourSpin.pencil K B + 1) =
      ∑ j, nonpositiveCount (RealFourSpin.site K (b j) 1) := by simpa using outputCount
  have dense : ∀ i j, O.val i j ≠ 0 := by
    have hab : B = (star O).val * diagonal b * (star O).valᴴ := by
      simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_conjTranspose] using hb
    intro i j
    have h := output_eigenbasis_dense b (star O) hab j i
    simpa only [Unitary.coe_star,star_eq_conjTranspose,conjTranspose_apply,ne_eq,star_eq_zero] using h
  apply RealFourSpin.real_calibrated_fit_iff_fiber_orbit K K_hermitian inputSite b 1 _
    physicalContactFrame (mulVec_injective_of_isUnit physicalContactFrame_unit) O dense _ _ _ W
  · rw [← inputCount', ← outputCount', source_physical_negative]
    exact output_physical_nonpositive
  · intro i
    refine ⟨?_,(radical_site_nullity_le_one _).1⟩
    have contact := RealFourSpin.spectral_contact_columns K inputSite 0 1 physicalContactFrame
      (by rw [← ha]; simpa using physicalContactFrame_source) i
    simpa using contact
  · intro j
    refine ⟨?_,(radical_site_nullity_le_one _).2⟩
    apply RealFourSpin.spectral_contact_columns K b 1 O
    rw [← hb]
    simpa using physicalContactFrame_output
  · rw [← A_eq_diagonal_inputSite, ← hb]
    exact physical_upper

/-- A unitary attains the orbit distance exactly when it is a product of a symmetry
of the amplified output and a symmetry of the amplified input, in that order. -/
theorem minimizer_iff_commuting_factors (k : ℕ) [NeZero k] (W : unitaryGroup (Four × Fin k) ℂ) :
    ‖amplify k A - W.valᴴ * amplify k B * W.val‖ = orbitDist (amplify k A) (amplify k B) ↔
      ∃ U V : unitaryGroup (Four × Fin k) ℂ, Commute U.val (amplify k B) ∧
        Commute V.val (amplify k A) ∧ W = U*V := by
  obtain ⟨b,Q,hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B B_normal
  let O : unitaryGroup Four ℂ := star Q
  have hb : B = O.valᴴ * diagonal b * O.val := by
    change B = Q.val * diagonal b * Q.valᴴ at hQ
    simpa only [O,Unitary.coe_star,star_eq_conjTranspose,conjTranspose_conjTranspose] using hQ
  have fits := physical_fit_iff_commuting_factors k A B inputSite b O A_eq_diagonal_inputSite hb
    1 physical_upper (optimal_fiber_orbit k b O hb) W
  have lower := orbitDist_le (amplify k A) (amplify k B) W
  rw [amplified_distance] at lower ⊢
  exact ⟨fun h ↦ fits.mp h.le, fun h ↦ le_antisymm (fits.mpr h) lower⟩

end UnitaryOrbitAmplification.RadicalFourExample
