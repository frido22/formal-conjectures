/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorCompression
public import AmplificationProof.ExteriorGram
public import AmplificationProof.ExteriorMetric
public import AmplificationProof.ExteriorPlane

/-! # Descent for a balanced corner with two exterior spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ

private theorem effective_exterior_output {I : Type*} [Fintype I] [DecidableEq I]
    (D : Mat I) (hD : IsUnit D) (e : I → ℂ) (e₀ e₁ : ℂ) (hp : ∀ i, e i=e₀ ∨ e i=e₁) :
    ∃ F : Mat I, F*Dᴴ=Dᴴ*diagonal e ∧ (Fᴴ-star e₀ • 1)*(Fᴴ-star e₁ • 1)=0 := by
  let E := diagonal e
  let F := (D⁻¹*(Eᴴ*D))ᴴ
  have h : D*Fᴴ=Eᴴ*D := by
    dsimp only [F]
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hD), Matrix.one_mul]
  refine ⟨F, ?_, ?_⟩
  · simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h
  have hs (a : ℂ) : D*(Fᴴ-a • 1)=(Eᴴ-a • 1)*D := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, h]
  have he (z : ℂ) : Eᴴ-star z • 1 = diagonal (fun i ↦ star (e i)-star z) := by
    ext i j
    by_cases hij : i=j <;> simp [E,hij]
  have heq : (Eᴴ-star e₀ • 1)*(Eᴴ-star e₁ • 1)=0 := by
    rw [he, he, diagonal_mul_diagonal]
    have hz : (fun i ↦ (star (e i)-star e₀)*(star (e i)-star e₁))=0 := by
      funext i
      rcases hp i with h | h <;> simp [h]
    rw [hz]
    exact diagonal_zero
  apply hD.mul_left_cancel
  rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, heq, Matrix.zero_mul,
    Matrix.mul_zero]

variable {K M N : Type*} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N]

/-- A strict fit into three output sites, two outside the threshold circle,
gives a strict scalar fit. The zero input and the short output have equal
multiplicities. The four other spectral multiplicities may differ. -/
theorem exterior_block_descent [Nonempty M] (r : ℝ) (b e₀ e₁ s t : ℂ)
    (e : M ⊕ N → ℂ) (hp : ∀ i, e i=e₀ ∨ e i=e₁) (hr : 0<r) (hb : ‖b‖<r)
    (hr₀ : r<‖e₀‖) (hr₁ : r<‖e₁‖) (hne : e₀≠e₁)
    (hfar₀ : r≤‖e₀-s‖) (hfar₁ : r≤‖e₁-s‖)
    (W : unitaryGroup (K ⊕ (M ⊕ N)) ℂ)
    (hw : ‖exteriorBlockResidual b (fromBlocks (s • (1 : Mat M)) 0 0 (t • (1 : Mat N)))
      (diagonal e) W.val‖<r) :
    ∃ V : unitaryGroup (Unit ⊕ Fin 2) ℂ,
      ‖exteriorBlockResidual b (diagonal ![s,t]) (diagonal ![e₀,e₁]) V.val‖<r := by
  let H := fromBlocks (s • (1 : Mat M)) 0 0 (t • (1 : Mat N))
  let E := diagonal e
  let D := W.val.toBlocks₂₂
  let G := Dᴴ*D
  let B := Eᴴ*E-((r^2 : ℝ) : ℂ) • 1
  let Z := Dᴴ*B⁻¹*D
  let w := exteriorWeight r
  have he₀ := (sq_lt_sq₀ hr.le (norm_nonneg e₀)).mpr hr₀
  have he₁ := (sq_lt_sq₀ hr.le (norm_nonneg e₁)).mpr hr₁
  have hrads (i) : r^2<‖e i‖^2 := (hp i).elim (fun h ↦ h ▸ he₀) (fun h ↦ h ▸ he₁)
  have hB : B.PosDef := (exterior_diagonal_weight r e hrads).1
  have hC := exterior_corner_isUnit r b H E W hr hB.posSemidef hw
  have hD := (isUnit_block_iff_of_unitary W).mp hC
  obtain ⟨F,hF,hpoly⟩ := effective_exterior_output D hD e e₀ e₁ hp
  have hκ : 0 < r^2-‖b‖^2 := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hb)
  obtain ⟨hZ,hBZ⟩ := exterior_congruence_inverse B D hB hD
  have hpos := (exterior_gram_iff r b H E F Z W hr hκ hC hZ hF hBZ).mp hw
  have hg : (1-G).PosSemidef := Matrix.le_iff.mp (unitary_block_gram_le_one W)
  have hN := exterior_diagonal_metric r e₀ e₁ e hne hp hrads F D hF
  obtain ⟨hp₀,hp₁⟩ := twoSiteAffine_at e₀ e₁ (w e₀) (w e₁) hne
  obtain ⟨J,F',P,hJ,hF',hH,hP,hdiag⟩ := exterior_adjoint_plane r b e₀ e₁ s t _ _ F G Z
    hr.le hκ.le hg hpos hN hp₀ hp₁ hr₀ hr₁ hfar₀ hfar₁ hne hpoly
  obtain ⟨c,_,hY,hdef,hYn,hsmall⟩ := exteriorGram_compress_normalize r b H F G Z J
    (diagonal ![s,t]) F' hJ hH hF' (unitary_block_gram_posDef W hD) hg hZ.posSemidef hκ.le hpos
  let Y := c • (Jᴴ*G*J)
  let Z' := c • (Jᴴ*Z*J)
  have hphase := exterior_phase_compress e₀ e₁ F G J F' c hF'
    (exterior_physical_phase e₀ e₁ e hne hp F D hF)
  have hmetric := exterior_metric_compress e₀ e₁ (w e₀) (w e₁) F G Z J F' c hF' hN
  obtain ⟨V,hVC,hVG,hVF,hVN,hVE⟩ := exterior_scalar_reconstruction r F' Y Z' P e₀ e₁ hne
    he₀ he₁ hY hdef (rank_one_sub_metric_le_one Y hY hYn) hphase hmetric hP hdiag
  refine ⟨V,(exterior_gram_iff r b (diagonal ![s,t]) (diagonal ![e₀,e₁]) F' Z' V
    hr hκ hVC hVN hVF hVE).mpr ?_⟩
  rw [hVG]
  exact hsmall

end UnitaryOrbitAmplification
