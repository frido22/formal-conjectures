/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedOutwardTie
public import AmplificationProof.WeightedTransverseTie

/-! # Reducing a three-site amplification gap to a shared scalar tie -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

private theorem same_row_tie {a b : Fin 3 → ℂ} {d : ℝ} {i j q : Fin 3}
    (hi : i ≠ 2) (hj : j ≠ 0) (hq : q ≠ 0) (hjq : j ≠ q)
    (h₁ : ‖a i-b j‖=d) (h₂ : ‖a i-b q‖=d) : SharedRetainedTie a b d := by
  refine Or.inl ⟨i,hi,?_⟩
  rcases (by decide : ∀ j q : Fin 3, j ≠ 0 → q ≠ 0 → j ≠ q →
    (j=1 ∧ q=2) ∨ (j=2 ∧ q=1)) j q hj hq hjq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₂,h₁⟩

private theorem same_col_tie {a b : Fin 3 → ℂ} {d : ℝ} {i p j : Fin 3}
    (hi : i ≠ 2) (hp : p ≠ 2) (hj : j ≠ 0) (hip : i ≠ p)
    (h₁ : ‖a i-b j‖=d) (h₂ : ‖a p-b j‖=d) : SharedRetainedTie a b d := by
  refine Or.inr ⟨j,hj,?_⟩
  rcases (by decide : ∀ i p : Fin 3, i ≠ 2 → p ≠ 2 → i ≠ p →
    (i=0 ∧ p=1) ∨ (i=1 ∧ p=0)) i p hi hp hip with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h₁,h₂⟩
  · exact ⟨h₂,h₁⟩

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem distinct_tight_pair_to_shared (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {l // f l=2} + Fintype.card {l // g l=0} < Fintype.card I)
    {d : ℝ} (H : WeightedScalarHallGap k a b f g d) (i p j q : Fin 3)
    (hi : i ≠ 2) (hp : p ≠ 2) (hj : j ≠ 0) (hq : q ≠ 0)
    (h₁ : ‖a i-b j‖=d) (h₂ : ‖a p-b q‖=d) (hd : a i-b j ≠ a p-b q) :
    ∃ (x y : Fin 3 → ℂ) (s : ℝ), WeightedScalarHallGap k x y f g s ∧ SharedRetainedTie x y s := by
  by_cases h : SharedRetainedTie a b d
  · exact ⟨a,b,d,H,h⟩
  have hip : i ≠ p := by
    rintro rfl
    exact h (same_row_tie hi hj hq (fun he ↦ hd (he ▸ rfl)) h₁ h₂)
  have hjq : j ≠ q := by
    rintro rfl
    exact h (same_col_tie hi hp hj hip h₁ h₂)
  apply weighted_opposite_to_shared k a b f g hf hg hdef d H i p j q hi hp hj hq hip hjq h₁ h₂ hd
  · exact (H.far i hi q hq).lt_of_ne fun he ↦ h (same_row_tie hi hj hq hjq h₁ he.symm)
  · exact (H.far p hp j hj).lt_of_ne fun he ↦ h (same_col_tie hi hp hj hip h₁ he.symm)

/-- A weighted fit below the scalar triple optimum yields another such fit,
with the same label multiplicities, at a shared tight row or column. -/
theorem weighted_scalarHallGap_yields_shared_tie (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {l // f l=2} + Fintype.card {l // g l=0} < Fintype.card I)
    {d : ℝ} (H : WeightedScalarHallGap k a b f g d) :
    ∃ (x y : Fin 3 → ℂ) (s : ℝ), WeightedScalarHallGap k x y f g s ∧ SharedRetainedTie x y s := by
  classical
  obtain ⟨i,hi,j,hj,ht⟩ := H.exists_tight hdef
  by_cases h : ∀ p ≠ 2, ∀ q ≠ 0, ‖a p-b q‖=d → a p-b q=a i-b j
  · obtain ⟨x,y,H',keep,p,hp,q,hq,_,h₂,hd⟩ :=
      weighted_transverse_new_core_tie k a b f g hf hg hdef H i j hi hj ht h
    exact distinct_tight_pair_to_shared k x y f g hf hg hdef H' i p j q hi hp hj hq (keep i hi j hj ht) h₂ hd
  · push Not at h
    obtain ⟨p,hp,q,hq,h₂,hd⟩ := h
    exact distinct_tight_pair_to_shared k a b f g hf hg hdef H i p j q hi hp hj hq ht h₂ hd.symm

/-- A genuine weighted amplification gain forces a shared scalar tie at some
other triple with the same multiplicities up to relabeling. The amplified fit
there is strictly below the uniform triple optimum, and the omitted pair lies
within the amplified distance. -/
theorem weighted_three_gain_yields_shared_scalar_tie (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hgain : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) <
      orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))) :
    ∃ (P Q : Equiv.Perm (Fin 3)) (x y : Fin 3 → ℂ) (s : ℝ),
      let F := P.symm ∘ f
      let G := Q.symm ∘ g
      Fintype.card {p // F p=2} + Fintype.card {p // G p=0} < Fintype.card I ∧
      WeightedScalarHallGap k x y F G s ∧ SharedRetainedTie x y s ∧
        ‖x 2-y 0‖ ≤ orbitDist (amplify k (diagonal (x ∘ F))) (amplify k (diagonal (y ∘ G))) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hgain
  obtain ⟨P,Q,hF,hG,hf',hg',hdef,far,_,_⟩ :=
    three_type_deficient_presentation_of_gap k a b f g hf hg r _ hr' hr le_rfl
  let A := a ∘ P
  let B := b ∘ Q
  let F := P.symm ∘ f
  let G := Q.symm ∘ g
  have hw : orbitDist (amplify k (diagonal (A ∘ F))) (amplify k (diagonal (B ∘ G))) < r := by
    rwa [hF,hG]
  have hbase : r ≤ orbitDist (diagonal (A ∘ F)) (diagonal (B ∘ G)) := by
    rw [hF,hG]
    exact hr'.le
  have gap := weighted_scalarHallGap_of_deficient_gap k A B F G hf' hg'
    (fun i hi j hj ↦ (far i hi j hj).le) hdef hw hbase
  obtain ⟨x,y,s,H,tie⟩ := weighted_scalarHallGap_yields_shared_tie k A B F G hf' hg' hdef gap
  exact ⟨P,Q,x,y,s,hdef,H,tie,H.omitted_le_weighted hf' hg' hdef⟩

end UnitaryOrbitAmplification
