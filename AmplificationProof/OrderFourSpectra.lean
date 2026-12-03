/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieForm
public import AmplificationProof.SharedTieSpectra
public import AmplificationProof.ClusterIsolation

/-! # Block coordinates for diagonal triples with multiplicities two, one, one -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {I K : Type*} [Fintype I] [DecidableEq I]

private theorem diagonal_permutation (a : I → ℂ) (p : Equiv.Perm I) :
    ∃ U : unitaryGroup I ℂ, Unitary.conjStarAlgAut ℂ _ U (diagonal a) = diagonal (a ∘ p) := by
  have hp : p.permMatrix ℂ ∈ unitaryGroup I ℂ := by
    change (p.permMatrix ℂ)ᴴ * _ = 1 ∧ _ * (p.permMatrix ℂ)ᴴ = 1
    simp [← Matrix.permMatrix_mul]
  refine ⟨⟨p.permMatrix ℂ,hp⟩, ?_⟩
  change p.permMatrix ℂ * diagonal a * (p.permMatrix ℂ)ᴴ = _
  rw [Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.diagonal_apply, Equiv.Perm.inv_def]

/-- Relabeling the input and output spectra independently preserves the one-copy distance. -/
theorem orbitDist_diagonal_independent_reindex (a b : I → ℂ) (p q : Equiv.Perm I) :
    orbitDist (diagonal (a ∘ p)) (diagonal (b ∘ q)) = orbitDist (diagonal a) (diagonal b) := by
  obtain ⟨P,hP⟩ := diagonal_permutation a p
  obtain ⟨Q,hQ⟩ := diagonal_permutation b q
  rw [← hP, ← hQ, orbitDist_conj]

/-- Independent relabelings also preserve the distance at every copy count. -/
theorem orbitDist_amplify_diagonal_independent_reindex (k : ℕ) (a b : I → ℂ) (p q : Equiv.Perm I) :
    orbitDist (amplify k (diagonal (a ∘ p))) (amplify k (diagonal (b ∘ q))) =
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  simp only [amplify_diagonal]
  exact orbitDist_diagonal_independent_reindex (a ∘ Prod.fst) (b ∘ Prod.fst)
    (p.prodCongr (Equiv.refl (Fin k))) (q.prodCongr (Equiv.refl (Fin k)))

end UnitaryOrbitAmplification
