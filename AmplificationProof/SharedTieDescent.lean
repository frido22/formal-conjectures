/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieCompression
public import AmplificationProof.SharedTieGeometry
public import AmplificationProof.SharedTieGram
public import AmplificationProof.SharedTiePlane
public import AmplificationProof.SharedTieReconstruction
public import AmplificationProof.SharedTieSpectra
public import AmplificationProof.StrictGram

/-! # Compression of a strict fit when two output sites share a bottleneck -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

omit [Fintype I] in
private theorem scalar_block_diagonal (s t : ℂ) :
    diagonal (Sum.elim (fun _ : I ↦ s) (fun _ : I ↦ t)) =
    fromBlocks (s • (1 : Mat I)) 0 0 (t • 1) := by
  ext (i|i) (j|j) <;> simp [diagonal_apply, Matrix.one_apply]

private theorem phase_diagonal_unitary (e : I → ℂ) (h : ∀ i, ‖e i‖ = 1) :
    diagonal e ∈ unitaryGroup I ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  change (diagonal e)ᴴ * diagonal e = _
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  · simp [hij]

private theorem exists_effective_output (D E : Mat I) (hD : IsUnit D) (hE : E*Eᴴ = 1) :
    ∃ F : Mat I, D*Fᴴ=Eᴴ*D ∧ F*(Dᴴ*D)*Fᴴ=Dᴴ*D := by
  let F := (D⁻¹*(Eᴴ*D))ᴴ
  have h : D*Fᴴ=Eᴴ*D := by
    dsimp only [F]
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hD),
      Matrix.one_mul]
  have hh : F*Dᴴ = Dᴴ*E := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h
  refine ⟨F, h, ?_⟩
  calc
    _ = (F*Dᴴ)*(D*Fᴴ) := by simp only [Matrix.mul_assoc]
    _ = (Dᴴ*E)*(Eᴴ*D) := by rw [hh,h]
    _ = Dᴴ*(E*Eᴴ)*D := by simp only [Matrix.mul_assoc]
    _ = Dᴴ*D := by rw [hE, Matrix.mul_one]

/-- When the two outer output sites lie on the bottleneck circle, a fit on any
number of equal copies gives a strict fit on three scalar sites. -/
theorem shared_tie_block_descent [Nonempty K] (d : ℝ) (b e₀ e₁ s t : ℂ)
    (hd : 0 < d) (hb : ‖b‖ < d) (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1) (hne : e₀ ≠ e₁)
    (h₀ : d ≤ ‖(d : ℂ)*e₀-s‖) (h₁ : d ≤ ‖(d : ℂ)*e₁-s‖)
    (W : unitaryGroup (K ⊕ (K ⊕ K)) ℂ) (hw : ‖sharedTieResidual d b e₀ e₁ s t W.val‖ < d) :
    ∃ V : unitaryGroup (Unit ⊕ Fin 2) ℂ,
      ‖sharedTieBlockResidual d b (diagonal ![s,t]) (diagonal ![e₀,e₁]) V.val‖ < d := by
  let H := sharedTieDiagonal (K := K) s t
  let E := sharedTieDiagonal (K := K) e₀ e₁
  let D := W.val.toBlocks₂₂
  let G := Dᴴ*D
  have hunit : E ∈ unitaryGroup (K ⊕ K) ℂ := by
    change fromBlocks _ _ _ _ ∈ _
    rw [← scalar_block_diagonal]
    exact phase_diagonal_unitary _ (fun i ↦ by cases i <;> assumption)
  have hκ : 0 < d^2-‖b‖^2 := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hd.le).mpr hb)
  have hgram : (((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ (K ⊕ K))) -
      (sharedTieBlockResidual d b H E W.val)ᴴ*(sharedTieBlockResidual d b H E W.val)).PosDef := by
    simpa only [Complex.ofReal_pow] using
      (norm_lt_iff_posDef_complex_gram (sharedTieBlockResidual d b H E W.val) d hd).mp hw
  have hC := shared_tie_corner_isUnit d b H E W hunit.1 hgram
  have hD := (isUnit_block_iff_of_unitary W).mp hC
  obtain ⟨F,hDF,hmetric⟩ := exists_effective_output D E hD hunit.2
  have hpos := (shared_tie_gram_iff d b H E F W hunit.1 hκ hDF hC).mp hgram
  have hg : (1-G).PosSemidef := Matrix.le_iff.mp (unitary_block_gram_le_one W)
  have hpoly := shared_tie_quadratic_of_intertwiner F D e₀ e₁ hD hDF
  have hno := shared_tie_no_first_eigenline d b e₀ e₁ s t F G hd.le hκ hg hpos he₀ he₁ h₀ h₁ hpoly
  obtain ⟨J,F',P,hJ,hF,hH,hP,hdiag⟩ := shared_tie_adjoint_plane F e₀ e₁ s t hne hpoly hno
  obtain ⟨Y,hY,hYle,hYn,hYF,hsmall⟩ := sharedTie_compress_normalize d b H F G J (diagonal ![s,t])
    F' hJ hH hF (unitary_block_gram_posDef W hD) hg hmetric hκ.le hpos
  obtain ⟨V,hVC,hVG,hVF⟩ := shared_tie_scalar_reconstruction F' Y P e₀ e₁ hne he₀ he₁ hY hYle
    (rank_one_sub_metric_le_one Y hY hYn) hYF hP hdiag
  have hE' : diagonal (![e₀,e₁] : Fin 2 → ℂ) ∈ unitaryGroup (Fin 2) ℂ :=
    phase_diagonal_unitary _ (fun i ↦ by fin_cases i <;> assumption)
  rw [← hVG] at hsmall
  have hv := (shared_tie_gram_iff d b (diagonal ![s,t]) (diagonal ![e₀,e₁]) F' V
    hE'.1 hκ hVF hVC).mpr hsmall
  refine ⟨V, (norm_lt_iff_posDef_complex_gram _ d hd).mpr ?_⟩
  simpa only [Complex.ofReal_pow] using hv

end UnitaryOrbitAmplification
