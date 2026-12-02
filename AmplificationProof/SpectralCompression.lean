/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Compressing a unitary intertwiner along individual spectral fibers -/

@[expose] public section

namespace Matrix

open WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem exists_supported_vector (M : Matrix ι ι ℂ) (s t : Finset ι)
    (hsz : Fintype.card ι < s.card + t.card) :
    ∃ x : ι → ℂ, x ≠ 0 ∧ (∀ i ∉ s, x i = 0) ∧ (∀ j ∉ t, (M *ᵥ x) j = 0) := by
  classical
  let E := Function.ExtendByZero.linearMap ℂ ℂ (Subtype.val : s → ι)
  let F := (LinearMap.funLeft ℂ ℂ (Subtype.val : ↥tᶜ → ι)).comp (M.mulVecLin.comp E)
  have hk : ∃ v, F v = 0 ∧ v ≠ 0 := by
    by_contra! h
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hc := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hc
    have := t.card_add_card_compl
    omega
  obtain ⟨v, hv, hne⟩ := hk
  refine ⟨E v, ?_, ?_, fun j hj ↦ congrFun hv ⟨j, Finset.mem_compl.mpr hj⟩⟩
  · intro h
    apply hne
    funext i
    simpa only [E, Function.ExtendByZero.linearMap_apply, Subtype.val_injective.extend_apply, Pi.zero_apply]
      using congrFun h i.val
  · intro i hi
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hi j.property

/-- A Hall rectangle supports a nonzero input whose image is supported on its output sites. -/
theorem exists_vector_on_fibers [Nonempty κ] (M : Matrix (ι × κ) (ι × κ) ℂ)
    (s t : Finset ι) (hsz : Fintype.card ι < s.card + t.card) :
    ∃ x : ι × κ → ℂ, x ≠ 0 ∧ (∀ i ∉ s, ∀ l, x (i,l) = 0) ∧
      (∀ j ∉ t, ∀ l, (M *ᵥ x) (j,l) = 0) := by
  classical
  let s' := s ×ˢ (Finset.univ : Finset κ)
  let t' := t ×ˢ (Finset.univ : Finset κ)
  have hdim : Fintype.card (ι × κ) < s'.card + t'.card := by
    simpa [s', t', Nat.add_mul] using Nat.mul_lt_mul_of_pos_right hsz (Fintype.card_pos (α := κ))
  obtain ⟨x, hne, hx, hy⟩ := exists_supported_vector M s' t' hdim
  exact ⟨x, hne, fun i hi l ↦ hx (i,l) (by simp [s', hi]),
    fun j hj l ↦ hy (j,l) (by simp [t', hj])⟩

end Matrix
