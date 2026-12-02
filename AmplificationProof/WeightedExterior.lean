/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorDescent
public import AmplificationProof.WeightedSharedTie

/-! # Weighted spectral descent with two exterior output sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- If the two outer output sites are exterior to the pivot disk, a balanced
weighted three-site amplified fit gives a strict one-copy fit. -/
theorem weighted_exterior_strict_fit_descends (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {r : ℝ} (hbal : Fintype.card {i // f i=0}=Fintype.card {i // g i=0})
    (ht₀ : r<‖a 0-b 1‖) (ht₁ : r<‖a 0-b 2‖)
    (hs₀ : r≤‖a 1-b 1‖) (hs₁ : r≤‖a 1-b 2‖) (hb : ‖a 0-b 0‖<r) (hne : b 1≠b 2)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r := by
  classical
  have hr := (norm_nonneg _).trans_lt hb
  let s := a 1-a 0
  let t := a 2-a 0
  let c := b 0-a 0
  let e₀ := b 1-a 0
  let e₁ := b 2-a 0
  let a' : Fin 3 → ℂ := ![0,s,t]
  let b' : Fin 3 → ℂ := ![c,e₀,e₁]
  have ha' (i) : a' i=a i-a 0 := by fin_cases i <;> simp [a',s,t]
  have hb' (i) : b' i=b i-a 0 := by fin_cases i <;> rfl
  let f' := f ∘ (Prod.fst : I × Fin k → I)
  let g' := g ∘ (Prod.fst : I × Fin k → I)
  have hbig : orbitDist (diagonal (a' ∘ f')) (diagonal (b' ∘ g')) < r := by
    apply Eq.trans_lt _ (show orbitDist (diagonal (a ∘ f')) (diagonal (b ∘ g')) < r from
      (by simpa only [amplify_diagonal,f',g',Function.comp_def] using hfit))
    simpa only [Function.comp_def,ha',hb'] using diagonal_orbitDist_sub_scalar (a ∘ f') (b ∘ g') (a 0)
  have hbal' : Fintype.card {p // f' p=0}=Fintype.card {p // g' p=0} :=
    (weighted_count_fiber_copies f k 0).trans ((congrArg (· * k) hbal).trans (weighted_count_fiber_copies g k 0).symm)
  obtain ⟨x,hx⟩ := hf 1
  let _ : Nonempty {p // f' p=1} := ⟨(x,0),hx⟩
  obtain ⟨e,W,hph,hW⟩ := weighted_corner_trial f' g' 1 c e₀ e₁ s t ⟨(x,0),hx⟩ hbal'
    (by simpa only [Complex.ofReal_one,one_mul] using hbig)
  obtain ⟨V,hV⟩ := exterior_block_descent r c e₀ e₁ s t e hph hr (by simpa [c,norm_sub_rev] using hb)
    (by simpa [e₀,norm_sub_rev] using ht₀) (by simpa [e₁,norm_sub_rev] using ht₁)
    (fun h ↦ hne (sub_left_inj.mp h))
    (by simpa [e₀,s,norm_sub_rev] using hs₀) (by simpa [e₁,s,norm_sub_rev] using hs₁) W
    (by simpa only [sharedTieBlockResidual,exteriorBlockResidual,Complex.ofReal_one,one_smul] using hW)
  have hfar (i : Fin 3) (hi : i≠2) (j : Fin 3) (hj : j≠0) : r≤‖a i-b j‖ := by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact ht₀.le | exact ht₁.le | exact hs₀ | exact hs₁
  apply balanced_weighted_corner_reassembly k a b f g hf hg hr hbal hfar hb hfit
  apply strict_orbitDist_of_scalar_shared_block a b (Equiv.refl _) (Equiv.refl _) 1 e₀ e₁
    (by simp [e₀]) (by simp [e₁]) r V
  simpa [exteriorBlockResidual,c,s,t] using hV

/-- A balanced weighted Hall rectangle suffices at every cutoff, including a
cutoff equal to one or more of its four edge lengths. -/
theorem balanced_weighted_hall_strict_fit_descends (k : ℕ) [NeZero k]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (hf : Function.Surjective f) (hg : Function.Surjective g)
    {r : ℝ} (hbal : Fintype.card {i // f i=0}=Fintype.card {i // g i=0})
    (hfar : ∀ i, i≠2 → ∀ j, j≠0 → r≤‖a i-b j‖) (hne : b 1≠b 2)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < r) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r := by
  have hb := ((weighted_hall_arms k a b f g hf hg hfar hfit).1 0 (by decide)).2
  obtain ⟨v,hv,hvr⟩ := exists_between (max_lt hfit hb)
  have h := weighted_exterior_strict_fit_descends k a b f g hf hg hbal
    (hvr.trans_le (hfar 0 (by decide) 1 (by decide))) (hvr.trans_le (hfar 0 (by decide) 2 (by decide)))
    (hvr.le.trans (hfar 1 (by decide) 1 (by decide))) (hvr.le.trans (hfar 1 (by decide) 2 (by decide)))
    ((le_max_right ..).trans_lt hv) hne ((le_max_left ..).trans_lt hv)
  exact h.trans hvr

end UnitaryOrbitAmplification
