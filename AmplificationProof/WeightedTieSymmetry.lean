/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedScalarBarrier

/-! # Relabeling weighted Hall squares with three tight edges -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Three edges of a retained two-by-two Hall square attain the same cutoff. -/
def ThreeRetainedTies (a b : Fin 3 → ℂ) (d : ℝ) : Prop :=
  ∃ i p j q : Fin 3, i≠2 ∧ p≠2 ∧ i≠p ∧ j≠0 ∧ q≠0 ∧ j≠q ∧
    ‖a i-b j‖=d ∧ ‖a i-b q‖=d ∧ ‖a p-b j‖=d

/-- After exchanging the spectra, swap type labels zero and two to restore
the convention that the omitted input is type two and the omitted output is type zero. -/
abbrev reverseHallTypes : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem map_avoids (P : Equiv.Perm (Fin 3)) {x y z : Fin 3} (h : P y=z) (hx : x≠y) :
    P x≠z := fun hh ↦ hx (P.injective (hh.trans h.symm))

private theorem inv_avoids (P : Equiv.Perm (Fin 3)) {x y z : Fin 3} (h : P y=z) (hx : x≠z) :
    P.symm x≠y := fun hh ↦ hx ((P.symm_apply_eq.mp hh).trans h)

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A common translation preserves the ordinary and weighted distances and all
nine scalar cross distances of a weighted Hall configuration. -/
theorem WeightedScalarHallGap.translate {k : ℕ} {a b : Fin 3 → ℂ} {f g : I → Fin 3} {d : ℝ}
    (H : WeightedScalarHallGap k a b f g d) (z : ℂ) :
    WeightedScalarHallGap k (fun i ↦ a i-z) (fun j ↦ b j-z) f g d := by
  refine ⟨(diagonal_orbitDist_sub_scalar a b z).trans H.scalar,?_,?_,?_,?_⟩
  · have he := diagonal_orbitDist_sub_scalar (fun p : I × Fin k ↦ a (f p.1)) (fun p : I × Fin k ↦ b (g p.1)) z
    simpa only [amplify_diagonal,Function.comp_apply] using he.trans_lt (by simpa only [amplify_diagonal,Function.comp_apply] using H.weighted)
  · simpa only [sub_sub_sub_cancel_right] using H.far
  · simpa only [sub_sub_sub_cancel_right] using H.left
  · simpa only [sub_sub_sub_cancel_right] using H.right

/-- Independent permutations preserving the omitted labels preserve the
weighted Hall data when the physical type maps are transformed contravariantly. -/
theorem WeightedScalarHallGap.relabel {k : ℕ} {a b : Fin 3 → ℂ} {f g : I → Fin 3} {d : ℝ}
    (H : WeightedScalarHallGap k a b f g d) (P Q : Equiv.Perm (Fin 3)) (hp : P 2=2) (hq : Q 0=0) :
    WeightedScalarHallGap k (a ∘ P) (b ∘ Q) (P.symm ∘ f) (Q.symm ∘ g) d := by
  refine ⟨(orbitDist_diagonal_independent_reindex a b P Q).trans H.scalar,?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,Equiv.apply_symm_apply] using H.weighted
  · intro i hi j hj
    exact H.far _ (map_avoids P hp hi) _ (map_avoids Q hq hj)
  · intro i hi
    simpa only [Function.comp_apply,hq] using H.left _ (map_avoids P hp hi)
  · intro j hj
    simpa only [Function.comp_apply,hp] using H.right _ (map_avoids Q hq hj)

/-- Exchange input and output and restore the omitted labels. -/
theorem WeightedScalarHallGap.exchange {k : ℕ} {a b : Fin 3 → ℂ} {f g : I → Fin 3} {d : ℝ}
    (H : WeightedScalarHallGap k a b f g d) :
    WeightedScalarHallGap k (b ∘ reverseHallTypes) (a ∘ reverseHallTypes)
      (reverseHallTypes.symm ∘ g) (reverseHallTypes.symm ∘ f) d := by
  have e₀ : reverseHallTypes 0=2 := by decide
  have e₂ : reverseHallTypes 2=0 := by decide
  refine ⟨(orbitDist_diagonal_independent_reindex b a _ _).trans ((orbitDist_comm _ _).trans H.scalar),?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,Equiv.apply_symm_apply] using (orbitDist_comm _ _).trans_lt H.weighted
  · intro i hi j hj
    exact (H.far _ (map_avoids _ e₀ hj) _ (map_avoids _ e₂ hi)).trans_eq (norm_sub_rev _ _)
  · intro i hi
    change ‖b (reverseHallTypes i)-a (reverseHallTypes 0)‖<d
    rw [e₀,norm_sub_rev]
    exact H.right _ (map_avoids _ e₂ hi)
  · intro j hj
    change ‖b (reverseHallTypes 2)-a (reverseHallTypes j)‖<d
    rw [e₂,norm_sub_rev]
    exact H.left _ (map_avoids _ e₀ hj)

/-- Moving both spectra by the same scalar preserves three tight retained edges. -/
theorem threeRetainedTies_translate_iff (a b : Fin 3 → ℂ) (d : ℝ) (z : ℂ) :
    ThreeRetainedTies (fun i ↦ a i-z) (fun j ↦ b j-z) d ↔ ThreeRetainedTies a b d := by
  simp only [ThreeRetainedTies,sub_sub_sub_cancel_right]

/-- Three tight edges survive independent relabelings of the retained rows
and columns. -/
theorem ThreeRetainedTies.relabel {a b : Fin 3 → ℂ} {d : ℝ} (H : ThreeRetainedTies a b d)
    (P Q : Equiv.Perm (Fin 3)) (hp : P 2=2) (hq : Q 0=0) : ThreeRetainedTies (a ∘ P) (b ∘ Q) d := by
  obtain ⟨i,p,j,q,hi,hp',hip,hj,hq',hjq,h₁,h₂,h₃⟩ := H
  refine ⟨P.symm i,P.symm p,Q.symm j,Q.symm q,inv_avoids P hp hi,inv_avoids P hp hp',P.symm.injective.ne hip,
    inv_avoids Q hq hj,inv_avoids Q hq hq',Q.symm.injective.ne hjq,?_,?_,?_⟩ <;>
    simpa only [Function.comp_apply,Equiv.apply_symm_apply]

/-- Reflecting a three-edge configuration across its diagonal again gives
three retained tight edges. -/
theorem ThreeRetainedTies.exchange {a b : Fin 3 → ℂ} {d : ℝ} (H : ThreeRetainedTies a b d) :
    ThreeRetainedTies (b ∘ reverseHallTypes) (a ∘ reverseHallTypes) d := by
  obtain ⟨i,p,j,q,hi,hp,hip,hj,hq,hjq,h₁,h₂,h₃⟩ := H
  have e₀ : reverseHallTypes 0=2 := by decide
  have e₂ : reverseHallTypes 2=0 := by decide
  refine ⟨reverseHallTypes.symm j,reverseHallTypes.symm q,reverseHallTypes.symm i,reverseHallTypes.symm p,
    inv_avoids _ e₂ hj,inv_avoids _ e₂ hq,reverseHallTypes.symm.injective.ne hjq,inv_avoids _ e₀ hi,
    inv_avoids _ e₀ hp,reverseHallTypes.symm.injective.ne hip,?_,?_,?_⟩
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply,norm_sub_rev (b j)] using h₁
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply,norm_sub_rev (b j)] using h₃
  · simpa only [Function.comp_apply,Equiv.apply_symm_apply,norm_sub_rev (b q)] using h₂

/-- A construction for a shared tight row based at zero suffices for every
shared retained edge. The final physical type maps are the original ones. -/
theorem weighted_three_ties_of_normalized_row (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (d : ℝ) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {p // f p=2}+Fintype.card {p // g p=0}<Fintype.card I)
    (gap : WeightedScalarHallGap k a b f g d) (shared : SharedRetainedTie a b d)
    (solve : ∀ (A B : Fin 3 → ℂ) (F G : I → Fin 3), Function.Surjective F → Function.Surjective G →
      Fintype.card {p // F p=2}+Fintype.card {p // G p=0}<Fintype.card I →
      WeightedScalarHallGap k A B F G d → A 0=0 → ‖B 1‖=d → ‖B 2‖=d →
      ∃ (x y : Fin 3 → ℂ) (d' : ℝ), WeightedScalarHallGap k x y F G d' ∧ ThreeRetainedTies x y d') :
    ∃ (x y : Fin 3 → ℂ) (d' : ℝ), WeightedScalarHallGap k x y f g d' ∧ ThreeRetainedTies x y d' := by
  have row (A B : Fin 3 → ℂ) (F G : I → Fin 3) (hF : Function.Surjective F) (hG : Function.Surjective G)
      (hd : Fintype.card {p // F p=2}+Fintype.card {p // G p=0}<Fintype.card I)
      (H : WeightedScalarHallGap k A B F G d) (i : Fin 3) (hi : i≠2)
      (h₁ : ‖A i-B 1‖=d) (h₂ : ‖A i-B 2‖=d) :
      ∃ (x y : Fin 3 → ℂ) (d' : ℝ), WeightedScalarHallGap k x y F G d' ∧ ThreeRetainedTies x y d' := by
    let P := Equiv.swap (0 : Fin 3) i
    have hp : P 2=2 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
    have hp' : P.symm 2=2 := P.symm_apply_eq.mpr hp.symm
    have h₀ : P 0=i := Equiv.swap_apply_left _ _
    have rel : WeightedScalarHallGap k (A ∘ P) B (P.symm ∘ F) G d := by
      simpa only [Equiv.refl_symm,Equiv.coe_refl,Function.comp_id,Function.id_comp] using H.relabel P (Equiv.refl _) hp rfl
    have hcard : Fintype.card {p // (P.symm ∘ F) p=2}+Fintype.card {p // G p=0}<Fintype.card I := by
      rwa [relabeled_fiber_card,hp]
    obtain ⟨x,y,d',hnew,htie⟩ := solve _ _ (P.symm ∘ F) G (P.symm.surjective.comp hF) hG hcard
      (rel.translate (A i)) (by simp [h₀]) ((norm_sub_rev _ _).trans h₁) ((norm_sub_rev _ _).trans h₂)
    refine ⟨x ∘ P.symm,y,d',?_,?_⟩
    · simpa only [Equiv.symm_symm,Equiv.refl_symm,Equiv.coe_refl,Function.comp_id,Function.id_comp,
        Function.comp_def,Equiv.apply_symm_apply,id_eq] using hnew.relabel P.symm (Equiv.refl _) hp' rfl
    · simpa only [Equiv.coe_refl,Function.comp_id] using htie.relabel P.symm (Equiv.refl _) hp' rfl
  rcases shared with ⟨i,hi,h₁,h₂⟩|⟨j,hj,h₁,h₂⟩
  · exact row a b f g hf hg hdef gap i hi h₁ h₂
  have e₀ : reverseHallTypes 0=2 := by decide
  have e₁ : reverseHallTypes 1=1 := by decide
  have e₂ : reverseHallTypes 2=0 := by decide
  have hcard : Fintype.card {p // (reverseHallTypes.symm ∘ g) p=2}+
      Fintype.card {p // (reverseHallTypes.symm ∘ f) p=0}<Fintype.card I := by
    rwa [relabeled_fiber_card,relabeled_fiber_card,e₀,e₂,Nat.add_comm]
  obtain ⟨x,y,d',H,hT⟩ := row (b ∘ reverseHallTypes) (a ∘ reverseHallTypes)
    (reverseHallTypes.symm ∘ g) (reverseHallTypes.symm ∘ f) (reverseHallTypes.symm.surjective.comp hg)
    (reverseHallTypes.symm.surjective.comp hf) hcard gap.exchange (reverseHallTypes.symm j)
    (inv_avoids _ e₂ hj)
    (by simpa only [Function.comp_apply,Equiv.apply_symm_apply,e₁,norm_sub_rev (b j)] using h₂)
    (by simpa only [Function.comp_apply,Equiv.apply_symm_apply,e₂,norm_sub_rev (b j)] using h₁)
  refine ⟨y ∘ reverseHallTypes,x ∘ reverseHallTypes,d',?_,hT.exchange⟩
  simpa only [Function.comp_def,reverseHallTypes,Equiv.symm_swap,Equiv.swap_apply_self] using H.exchange

end UnitaryOrbitAmplification
