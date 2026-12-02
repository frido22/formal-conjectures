module

public import AmplificationProof.ThreeSiteSolution
public import AmplificationProof.OrderDescentStep
public import AmplificationProof.RectangleMatching
public import AmplificationProof.TwoSiteSchurDisks

/-! Proofs of the declarations in the SP-09 pull request proposals. -/

@[expose] public section

namespace UnitaryOrbitAmplification.PRReview

open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- Holden, Corollary 2. Finite repetition preserves the orbit distance of normal matrices
when either matrix has at most two distinct eigenvalues. -/
theorem two_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (h : (spectrum ℂ A).ncard ≤ 2 ∨ (spectrum ℂ B).ncard ≤ 2) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  rcases h with ha | hb
  · exact orbitDist_amplify_normal_of_spectrum_ncard_le_two k A B hA hB ha
  · rw [orbitDist_comm (amplify k A), orbitDist_comm A]
    exact orbitDist_amplify_normal_of_spectrum_ncard_le_two k B A hB hA hb

/-- Finite repetition preserves the orbit distance of two normal matrices when each has at most
three distinct eigenvalues, with arbitrary multiplicities. -/
theorem three_spectral_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (ha : (spectrum ℂ A).ncard ≤ 3) (hb : (spectrum ℂ B).ncard ≤ 3) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  exact orbitDist_amplify_normal_three_values k A B hA hB ha hb

/-- Finite repetition preserves the orbit distance when the spectra of two normal matrices lie
on circles with a common center. -/
theorem concentric_circles {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c : ℂ) (r s : ℝ) (ha : spectrum ℂ A ⊆ Metric.sphere c r)
    (hb : spectrum ℂ B ⊆ Metric.sphere c s) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨a, P, hP⟩ := finite_normal_diagonalization A hA
  obtain ⟨b, Q, hQ⟩ := finite_normal_diagonalization B hB
  rw [hP, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P), spectrum_diagonal] at ha
  rw [hQ, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ Q), spectrum_diagonal] at hb
  rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
  exact orbitDist_amplify_concentric k a b c r s
    (fun i ↦ by simpa only [Metric.mem_sphere, dist_eq_norm] using ha ⟨i, rfl⟩)
    (fun j ↦ by simpa only [Metric.mem_sphere, dist_eq_norm] using hb ⟨j, rfl⟩)

/-- Finite repetition preserves the orbit distance when the spectra of two normal matrices lie
on perpendicular lines through $c$. -/
theorem perpendicular_lines {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A B : Mat (Fin n)) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c u : ℂ) (ha : spectrum ℂ A ⊆ Set.range (fun t : ℝ ↦ c + u * t))
    (hb : spectrum ℂ B ⊆ Set.range (fun t : ℝ ↦ c + u * (Complex.I * t))) :
    orbitDist (amplify k A) (amplify k B) = orbitDist A B := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨a, P, hP⟩ := finite_normal_diagonalization A hA
  obtain ⟨b, Q, hQ⟩ := finite_normal_diagonalization B hB
  rw [hP, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P), spectrum_diagonal] at ha
  rw [hQ, AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ Q), spectrum_diagonal] at hb
  choose x hx using fun i ↦ ha (Set.mem_range_self i)
  choose y hy using fun j ↦ hb (Set.mem_range_self j)
  rw [hP, hQ, orbitDist_amplify_conj, orbitDist_conj]
  simpa only [funext hx, funext hy] using orbitDist_amplify_perpendicular_lines k c u x y

/-- The orbit distance of two normal matrices of order four is at most $\sqrt{2}$ times their
orbit distance after any positive number of repetitions. -/
theorem order_four_bound (k : ℕ) (hk : 0 < k)
    (A B : Mat (Fin 4)) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B ≤ Real.sqrt 2 * orbitDist (amplify k A) (amplify k B) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  exact order_four_normal_orbitDist_le_sqrt_two_amplified k A B hA hB

end UnitaryOrbitAmplification.PRReview
