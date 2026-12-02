/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.TwoSpectralValues
public import AmplificationProof.PerpendicularLines
public import AmplificationProof.ConcentricCircles

/-! # Amplification invariance from the spectral hypotheses -/

@[expose] public section

namespace UnitaryOrbitAmplification

open scoped Matrix.Norms.L2Operator

/-- Finite repetition preserves the orbit distance when either spectrum has at most two values. -/
theorem unitary_orbit_amplification.variants.two_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (h : (spectrum ℂ A).ncard ≤ 2 ∨ (spectrum ℂ B).ncard ≤ 2) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  change orbitDist (amplify k A) (amplify k B) = orbitDist A B
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  rcases h with ha | hb
  · exact orbitDist_amplify_normal_of_spectrum_ncard_le_two k A B hA hB ha
  · rw [orbitDist_comm (amplify k A), orbitDist_comm A]
    exact orbitDist_amplify_normal_of_spectrum_ncard_le_two k B A hB hA hb

/-- Finite repetition preserves the orbit distance for spectra on concentric circles. -/
theorem unitary_orbit_amplification.variants.concentric_circles {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c : ℂ) (r s : ℝ) (ha : spectrum ℂ A ⊆ Metric.sphere c r)
    (hb : spectrum ℂ B ⊆ Metric.sphere c s) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  change orbitDist (amplify k A) (amplify k B) = orbitDist A B
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
  change A = Unitary.conjStarAlgAut ℂ _ P (Matrix.diagonal a) at hP
  obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change B = Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal b) at hQ
  rw [hP, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P), spectrum_diagonal] at ha
  rw [hQ, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ Q), spectrum_diagonal] at hb
  rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
  exact orbitDist_amplify_concentric k a b c r s
    (fun i ↦ by simpa only [Metric.mem_sphere, dist_eq_norm] using ha ⟨i, rfl⟩)
    (fun j ↦ by simpa only [Metric.mem_sphere, dist_eq_norm] using hb ⟨j, rfl⟩)

/-- Finite repetition preserves the orbit distance for spectra on perpendicular lines. -/
theorem unitary_orbit_amplification.variants.perpendicular_lines {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c u : ℂ) (ha : spectrum ℂ A ⊆ Set.range (fun t : ℝ ↦ c + u * t))
    (hb : spectrum ℂ B ⊆ Set.range (fun t : ℝ ↦ c + u * (Complex.I * t))) :
    orbitDist (Matrix.blockDiagonal fun _ : Fin k ↦ A) (Matrix.blockDiagonal fun _ : Fin k ↦ B) =
      orbitDist A B := by
  change orbitDist (amplify k A) (amplify k B) = orbitDist A B
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨a, P, hP⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
  change A = Unitary.conjStarAlgAut ℂ _ P (Matrix.diagonal a) at hP
  obtain ⟨b, Q, hQ⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change B = Unitary.conjStarAlgAut ℂ _ Q (Matrix.diagonal b) at hQ
  rw [hP, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P), spectrum_diagonal] at ha
  rw [hQ, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ Q), spectrum_diagonal] at hb
  choose x hx using fun i ↦ ha (Set.mem_range_self i)
  choose y hy using fun j ↦ hb (Set.mem_range_self j)
  rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
  simpa only [funext hx, funext hy] using orbitDist_amplify_perpendicular_lines k c u x y

end UnitaryOrbitAmplification
