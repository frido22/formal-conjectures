/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedRadialScalarTie
public import AmplificationProof.WeightedTiedRows
public import AmplificationProof.WeightedScalarTieReduction

/-! # Reducing gains on three spectral sites to three tight retained pairs -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator Topology

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem normalized_row_has_radial_fit (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {p // f p=2}+Fintype.card {p // g p=0}<Fintype.card I)
    {d : ℝ} (H : WeightedScalarHallGap k a b f g d)
    (ha : a 0=0) (h₁ : ‖b 1‖=d) (h₂ : ‖b 2‖=d) :
    ∃ T : ℝ, 0 ≤ T ∧ orbitDist (diagonal a) (diagonal (radialTiedOutputs b d T)) < d+T := by
  have hd : 0<d := (norm_nonneg _).trans_lt (H.left 0 (by decide))
  have hdz : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  let e (j : Fin 3) := (d:ℂ)⁻¹*b j
  have unit (j : Fin 3) (hj : ‖b j‖=d) : ‖e j‖=1 := by
    rw [show e j = (d:ℂ)⁻¹*b j from rfl,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hd,hj,inv_mul_cancel₀ hd.ne']
  have rays (j : Fin 3) : (d:ℂ)*e j=b j := by
    rw [show e j = (d:ℂ)⁻¹*b j from rfl,← mul_assoc,mul_inv_cancel₀ hdz,one_mul]
  have hA : a=![0,a 1,a 2] := by funext i; fin_cases i <;> simp [ha]
  have hB : b=![b 0,(d:ℂ)*e 1,(d:ℂ)*e 2] := by funext i; fin_cases i <;> simp [rays]
  have hfit : orbitDist (amplify k (diagonal (![0,a 1,a 2] ∘ f)))
      (amplify k (diagonal (![b 0,(d:ℂ)*e 1,(d:ℂ)*e 2] ∘ g))) < d := by
    rw [← hA,← hB]
    exact H.weighted
  have hfar : d ≤ ‖(d:ℂ)*e 1-a 1‖ := by rw [rays,norm_sub_rev]; exact H.far 1 (by decide) 1 (by decide)
  have eventual := weighted_shared_row_eventual_scalar_fit k f g hf hg hdef d (b 0) (e 1) (e 2)
    (a 1) (a 2) hd (unit 1 h₁) (unit 2 h₂) hfar hfit
  obtain ⟨R,hR,hr⟩ := ((eventually_ge_atTop d).and eventual).exists
  have hRD : d+(R-d)=R := by ring
  have hres : radialTiedOutputs b d (R-d) = ![b 0,(R:ℂ)*e 1,(R:ℂ)*e 2] := by
    have calcRay (j : Fin 3) (hj : j ≠ 0) : radialTiedOutputs b d (R-d) j = (R:ℂ)*e j := by
      simp [radialTiedOutputs,hj,hRD,Complex.real_smul,div_eq_mul_inv,e,mul_assoc]
    funext j
    fin_cases j
    · exact radialTiedOutputs_at_omitted b d (R-d)
    · exact calcRay 1 (by decide)
    · exact calcRay 2 (by decide)
  refine ⟨R-d,sub_nonneg.mpr hR,?_⟩
  rw [hres,hRD]
  simpa only [← hA] using hr

/-- At a shared tight row or column, a weighted fit below the uniform optimum
forces a configuration with three tight retained pairs and the same multiplicities. -/
theorem weighted_shared_tie_yields_three_ties (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {p // f p=2}+Fintype.card {p // g p=0}<Fintype.card I)
    {d : ℝ} (H : WeightedScalarHallGap k a b f g d) (h : SharedRetainedTie a b d) :
    ∃ (x y : Fin 3 → ℂ) (s : ℝ), WeightedScalarHallGap k x y f g s ∧ ThreeRetainedTies x y s := by
  apply weighted_three_ties_of_normalized_row k a b f g d hf hg hdef H h
  intro A B F G hF hG hD gap hzero h₁ h₂
  exact weighted_three_ties_of_radial_fit k A B F G hD gap hzero h₁ h₂
    (normalized_row_has_radial_fit k A B F G hF hG hD gap hzero h₁ h₂)

/-- Under the same physical multiplicities, every weighted fit below the uniform
scalar optimum yields one where three edges of the deficient square are tight. -/
theorem weighted_scalarHallGap_yields_three_ties (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {p // f p=2}+Fintype.card {p // g p=0}<Fintype.card I)
    {d : ℝ} (H : WeightedScalarHallGap k a b f g d) :
    ∃ (x y : Fin 3 → ℂ) (s : ℝ), WeightedScalarHallGap k x y f g s ∧ ThreeRetainedTies x y s := by
  obtain ⟨x,y,s,gap,h⟩ := weighted_scalarHallGap_yields_shared_tie k a b f g hf hg hdef H
  exact weighted_shared_tie_yields_three_ties k x y f g hf hg hdef gap h

/-- A genuine three-site amplification gain forces equal scalar costs on an
L-shaped set of three retained pairs, with the omitted pair inside the weighted
amplified radius. The deformed triple compares that radius with its uniform
scalar orbit distance. -/
theorem weighted_three_gain_yields_three_scalar_ties (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hgain : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) <
      orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    ∃ (P Q : Equiv.Perm (Fin 3)) (x y : Fin 3 → ℂ) (s : ℝ),
      let F := P.symm ∘ f
      let G := Q.symm ∘ g
      Fintype.card {p // F p=2} + Fintype.card {p // G p=0} < Fintype.card I ∧
      WeightedScalarHallGap k x y F G s ∧ ThreeRetainedTies x y s ∧
        ‖x 2-y 0‖ ≤ orbitDist (amplify k (diagonal (x ∘ F))) (amplify k (diagonal (y ∘ G))) := by
  obtain ⟨P,Q,A,B,d,hdef,gap,h,_⟩ := weighted_three_gain_yields_shared_scalar_tie k a b f g hf hg hgain
  have hF := P.symm.surjective.comp hf
  have hG := Q.symm.surjective.comp hg
  obtain ⟨x,y,s,G,ht⟩ := weighted_shared_tie_yields_three_ties k A B _ _ hF hG hdef gap h
  exact ⟨P,Q,x,y,s,hdef,G,ht,G.omitted_le_weighted hF hG hdef⟩

end UnitaryOrbitAmplification
