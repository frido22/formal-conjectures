/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorGramForm
public import AmplificationProof.SharedTieReconstruction

/-! # Two-site interpolation and reconstruction of exterior metrics -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The affine polynomial taking prescribed values at two distinct sites. -/
noncomputable def twoSiteAffine (e₀ e₁ v₀ v₁ : ℂ) (F : Mat I) : Mat I :=
  ((v₀-v₁)/(e₀-e₁)) • F + ((e₀*v₁-e₁*v₀)/(e₀-e₁)) • 1

theorem twoSiteAffine_at (e₀ e₁ v₀ v₁ : ℂ) (hne : e₀ ≠ e₁) :
    let α := (v₀-v₁)/(e₀-e₁)
    let β := (e₀*v₁-e₁*v₀)/(e₀-e₁)
    α*e₀+β=v₀ ∧ α*e₁+β=v₁ := by
  dsimp only
  constructor <;> field_simp [sub_ne_zero.mpr hne] <;> ring

/-- The inverse exterior weight of a spectral point. -/
noncomputable def exteriorWeight (r : ℝ) (e : ℂ) : ℂ :=
  (((‖e‖^2-r^2)⁻¹ : ℝ) : ℂ)

/-- Every intertwining equation propagates to the two-site affine polynomial. -/
theorem twoSiteAffine_intertwine (e₀ e₁ v₀ v₁ : ℂ) (A : Mat I) (B : Mat J) (T : Matrix I J ℂ)
    (h : A*T=T*B) :
    twoSiteAffine e₀ e₁ v₀ v₁ A * T = T * twoSiteAffine e₀ e₁ v₀ v₁ B := by
  simp only [twoSiteAffine, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]

omit [Fintype I] in
/-- Evaluate the interpolant directly on a diagonal with two spectral values. -/
theorem twoSiteAffine_diagonal (e₀ e₁ v₀ v₁ : ℂ) (hne : e₀ ≠ e₁) (x f : I → ℂ)
    (h : ∀ i, x i=e₀ ∧ f i=v₀ ∨ x i=e₁ ∧ f i=v₁) :
    twoSiteAffine e₀ e₁ v₀ v₁ (diagonal x) = diagonal f := by
  obtain ⟨h₀,h₁⟩ := twoSiteAffine_at e₀ e₁ v₀ v₁ hne
  ext i j
  by_cases hij : i=j
  · subst j
    rcases h i with ⟨hx,hf⟩ | ⟨hx,hf⟩
    · simpa [twoSiteAffine,hx,hf] using h₀
    · simpa [twoSiteAffine,hx,hf] using h₁
  · simp [twoSiteAffine, hij]

/-- Compress and rescale both metrics together. The affine relation between
the second metric and the first is preserved. -/
theorem exterior_metric_compress (e₀ e₁ v₀ v₁ : ℂ) (F G N : Mat I) (V : Matrix I J ℂ)
    (F' : Mat J) (c : ℝ) (hf : Fᴴ*V=V*F'ᴴ) (hN : N=twoSiteAffine e₀ e₁ v₀ v₁ F*G) :
    c • (Vᴴ*N*V) = twoSiteAffine e₀ e₁ v₀ v₁ F' * (c • (Vᴴ*G*V)) := by
  have h := (twoSiteAffine_intertwine e₀ e₁ v₀ v₁ F' F Vᴴ (by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using (congrArg conjTranspose hf).symm))
  rw [hN, ← Matrix.mul_assoc Vᴴ, ← h]
  simp only [Matrix.mul_assoc,Matrix.mul_smul]

/-- The isometric compression and a common real scaling preserve the
invariance equation for the two-phase transform. -/
theorem exterior_phase_compress (e₀ e₁ : ℂ) (F G : Mat I) (V : Matrix I J ℂ)
    (F' : Mat J) (c : ℝ) (hf : Fᴴ*V=V*F'ᴴ)
    (hG : let U := twoSiteAffine e₀ e₁ 1 (-1) F; U*G*Uᴴ=G) :
    let U' := twoSiteAffine e₀ e₁ 1 (-1) F'
    U'*(c • (Vᴴ*G*V))*U'ᴴ = c • (Vᴴ*G*V) := by
  let U := twoSiteAffine e₀ e₁ 1 (-1) F
  let U' := twoSiteAffine e₀ e₁ 1 (-1) F'
  have h : U'*Vᴴ=Vᴴ*U := twoSiteAffine_intertwine _ _ _ _ F' F Vᴴ (by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using (congrArg conjTranspose hf).symm)
  have h' : V*U'ᴴ=Uᴴ*V := by simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose h
  change U'*(c • (Vᴴ*G*V))*U'ᴴ = _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc
    _ = (U'*Vᴴ)*G*(V*U'ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Vᴴ*(U*G*Uᴴ)*V := by rw [h,h']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [show U*G*Uᴴ=G from hG]

/-- The inverse radial defect on a diagonal is the diagonal of reciprocal
exterior weights. -/
theorem exterior_diagonal_weight (r : ℝ) (x : I → ℂ) (hr : ∀ i, r^2 < ‖x i‖^2) :
    let E := diagonal x
    let B := Eᴴ*E-((r^2 : ℝ) : ℂ) • 1
    B.PosDef ∧ B⁻¹=diagonal (exteriorWeight r ∘ x) := by
  intro E B
  let w i : ℂ := ((‖x i‖^2-r^2 : ℝ) : ℂ)
  have hB : B=diagonal w := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [B,E,w,Complex.normSq_eq_conj_mul_self,Complex.sq_norm]
    · simp [B,E,w,hij]
  constructor
  · rw [hB,posDef_diagonal_iff]
    intro i
    change (0:ℂ) < ((‖x i‖^2-r^2 : ℝ) : ℂ)
    exact_mod_cast (sub_pos.mpr (hr i))
  · apply Matrix.inv_eq_right_inv
    rw [hB,diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      have hh := (sub_pos.mpr (hr i)).ne'
      simp only [diagonal_apply_eq,one_apply_eq,Function.comp_apply,w,exteriorWeight,← Complex.ofReal_mul,mul_inv_cancel₀ hh,Complex.ofReal_one]
    · simp [hij]

/-- An invertible change of basis gives a positive reciprocal metric and
recovers the radial defect from its inverse. -/
theorem exterior_congruence_inverse (B D : Mat I) (hB : B.PosDef) (hD : IsUnit D) :
    let N := Dᴴ*B⁻¹*D
    N.PosDef ∧ B=D*N⁻¹*Dᴴ := by
  intro N
  have hd := D.isUnit_iff_isUnit_det.mp hD
  have hds := Dᴴ.isUnit_iff_isUnit_det.mp (show IsUnit Dᴴ from hD.star)
  have hb := B.isUnit_iff_isUnit_det.mp hB.isUnit
  refine ⟨hB.inv.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hD), ?_⟩
  have hn : N⁻¹=D⁻¹*B*(Dᴴ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp only [N,Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
      Matrix.nonsing_inv_mul_cancel_left _ _ hb,Matrix.mul_nonsing_inv _ hds]
  rw [hn]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
    Matrix.nonsing_inv_mul _ hds,Matrix.mul_one]

/-- The physical reciprocal metric is obtained by evaluating the interpolated
radial weights at the effective output and multiplying the ordinary metric. -/
theorem exterior_diagonal_metric (r : ℝ) (e₀ e₁ : ℂ) (x : I → ℂ) (hne : e₀≠e₁)
    (hx : ∀ i, x i=e₀ ∨ x i=e₁) (hr : ∀ i, r^2 < ‖x i‖^2) (F D : Mat I)
    (hF : F*Dᴴ=Dᴴ*diagonal x) :
    let E := diagonal x
    let N := Dᴴ*(Eᴴ*E-((r^2 : ℝ) : ℂ) • 1)⁻¹*D
    N=twoSiteAffine e₀ e₁ (exteriorWeight r e₀) (exteriorWeight r e₁) F*(Dᴴ*D) := by
  intro E N
  let w := exteriorWeight r
  have hw : twoSiteAffine e₀ e₁ (w e₀) (w e₁) E = diagonal (w ∘ x) :=
    twoSiteAffine_diagonal _ _ _ _ hne _ _ fun i ↦ (hx i).imp
      (fun h ↦ ⟨h,congrArg w h⟩) (fun h ↦ ⟨h,congrArg w h⟩)
  have h := twoSiteAffine_intertwine e₀ e₁ (w e₀) (w e₁) F E Dᴴ hF
  dsimp only [N]
  rw [(exterior_diagonal_weight r x hr).2, ← Matrix.mul_assoc _ Dᴴ D]
  rw [h,hw]

/-- Affinely sending the two sites to opposite unit phases makes the ordinary
physical metric invariant, even when the original moduli differ. -/
theorem exterior_physical_phase (e₀ e₁ : ℂ) (x : I → ℂ) (hne : e₀≠e₁)
    (hx : ∀ i, x i=e₀ ∨ x i=e₁) (F D : Mat I) (hF : F*Dᴴ=Dᴴ*diagonal x) :
    let U := twoSiteAffine e₀ e₁ 1 (-1) F
    U*(Dᴴ*D)*Uᴴ=Dᴴ*D := by
  intro U
  let E := diagonal x
  let S := twoSiteAffine e₀ e₁ 1 (-1) E
  let z (i : I) : ℂ := if x i=e₀ then 1 else -1
  have hS : S=diagonal z := twoSiteAffine_diagonal _ _ _ _ hne _ _ fun i ↦ (hx i).imp
    (fun h ↦ ⟨h,by simp [z,h]⟩) (fun h ↦ ⟨h,by simp [z,h,hne.symm]⟩)
  have hz : S*Sᴴ=1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases H : x i=e₀ <;> simp [hS,z,H]
    · simp [hS,hij]
  have hint : U*Dᴴ=Dᴴ*S := twoSiteAffine_intertwine _ _ _ _ _ _ _ hF
  calc
    _ = (U*Dᴴ)*(U*Dᴴ)ᴴ := by simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = Dᴴ*(S*Sᴴ)*D := by rw [hint]; simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    _ = _ := by rw [hz,Matrix.mul_one]

/-- The converse to polynomial intertwining holds when the two interpolated
values differ. -/
theorem twoSiteAffine_intertwine_iff (e₀ e₁ v₀ v₁ : ℂ) (he : e₀≠e₁) (hv : v₀≠v₁)
    (A : Mat I) (B : Mat J) (T : Matrix I J ℂ) :
    twoSiteAffine e₀ e₁ v₀ v₁ A * T = T * twoSiteAffine e₀ e₁ v₀ v₁ B ↔ A*T=T*B := by
  refine ⟨?_,twoSiteAffine_intertwine e₀ e₁ v₀ v₁ A B T⟩
  intro h
  simp only [twoSiteAffine,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,add_left_inj] at h
  exact (smul_right_inj (div_ne_zero (sub_ne_zero.mpr hv) (sub_ne_zero.mpr he))).mp h

/-- Reconstruct the physical scalar unitary and both effective metrics even
when the exterior sites have different moduli. -/
theorem exterior_scalar_reconstruction (r : ℝ) (F G N P : Mat (Fin 2)) (e₀ e₁ : ℂ)
    (hne : e₀≠e₁) (h₀ : r^2<‖e₀‖^2) (h₁ : r^2<‖e₁‖^2)
    (hG : G.PosDef) (hdef : (1-G).PosSemidef) (hr : (1-G).rank≤1)
    (hψ : let U := twoSiteAffine e₀ e₁ 1 (-1) F; U*G*Uᴴ=G)
    (hN : N=twoSiteAffine e₀ e₁ (exteriorWeight r e₀) (exteriorWeight r e₁) F*G)
    (hP : IsUnit P) (hPF : P*F=diagonal ![e₀,e₁]*P) :
    let E := diagonal ![e₀,e₁]
    ∃ W : unitaryGroup (Unit ⊕ Fin 2) ℂ, let D := W.val.toBlocks₂₂
      IsUnit W.val.toBlocks₁₁ ∧ Dᴴ*D=G ∧ F*Dᴴ=Dᴴ*E ∧ N.PosDef ∧
        Eᴴ*E-((r^2 : ℝ) : ℂ) • 1=D*N⁻¹*Dᴴ := by
  intro E
  let x : Fin 2 → ℂ := ![e₀,e₁]
  let U := twoSiteAffine e₀ e₁ 1 (-1) F
  have hx (i : Fin 2) : x i=e₀ ∨ x i=e₁ := by fin_cases i <;> simp [x]
  have hrad (i : Fin 2) : r^2<‖x i‖^2 := by fin_cases i <;> assumption
  have hsign : twoSiteAffine e₀ e₁ 1 (-1) E = diagonal ![(1:ℂ),-1] := by
    apply twoSiteAffine_diagonal _ _ _ _ hne
    intro i
    fin_cases i <;> simp
  have hU : P*U=diagonal ![(1:ℂ),-1]*P := by
    rw [← hsign]
    exact (twoSiteAffine_intertwine _ _ _ _ E F P hPF.symm).symm
  obtain ⟨W,hWC,hWG,hWU⟩ := shared_tie_scalar_reconstruction U G P 1 (-1) (by norm_num)
    (by simp) (by simp) hG hdef hr hψ hP hU
  let D := W.val.toBlocks₂₂
  have hint : F*Dᴴ=Dᴴ*E := by
    apply (twoSiteAffine_intertwine_iff e₀ e₁ 1 (-1) hne (by norm_num) F E Dᴴ).mp
    rw [hsign]
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose hWU
  have hphys := exterior_diagonal_metric r e₀ e₁ x hne hx hrad F D hint
  change Dᴴ*(Eᴴ*E-((r^2 : ℝ) : ℂ) • 1)⁻¹*D=_ at hphys
  rw [show Dᴴ*D=G from hWG,← hN] at hphys
  have hc := exterior_congruence_inverse _ D (exterior_diagonal_weight r x hrad).1
    ((isUnit_block_iff_of_unitary W).mp hWC)
  change (Dᴴ*(Eᴴ*E-((r^2 : ℝ) : ℂ) • 1)⁻¹*D).PosDef ∧ _ at hc
  rw [hphys] at hc
  exact ⟨W,hWC,hWG,hint,hc⟩

end UnitaryOrbitAmplification
