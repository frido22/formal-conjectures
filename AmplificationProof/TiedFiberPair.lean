/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.HallCoreCompression

/-! # Choosing one line in each of two tied fibers -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

variable {K L M : Type*} [Fintype K] [Fintype L] [Fintype M]
  [DecidableEq L] [DecidableEq M] [Nonempty L] [Nonempty M]

/-- Excess dimension allows one line to be chosen in each spectral fiber with
a nonzero joint kernel vector. The restriction to the two lines has rank at most one. -/
theorem exists_tied_fiber_frame (A : Matrix K (L ⊕ M) ℂ)
    (h : Fintype.card K < Fintype.card L + Fintype.card M) :
    ∃ J : Matrix (L ⊕ M) (Fin 2) ℂ, Jᴴ*J = 1 ∧
      (∀ z₀ z₁ : ℂ, diagonal (Sum.elim (fun _ : L ↦ z₀) (fun _ : M ↦ z₁))*J = J*diagonal ![z₀,z₁]) ∧
      (A*J).rank ≤ 1 := by
  classical
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin)
    (by simpa only [Module.finrank_pi, Fintype.card_sum] using h)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  change A *ᵥ x = 0 at hx
  let X : Matrix L (Fin 1) ℂ := of fun i _ ↦ x (.inl i)
  let Y : Matrix M (Fin 1) ℂ := of fun i _ ↦ x (.inr i)
  obtain ⟨V,hV,hX⟩ := hall_cover_columns_by_frame 1 Fintype.card_pos X
  obtain ⟨W,hW,hY⟩ := hall_cover_columns_by_frame 1 Fintype.card_pos Y
  let J : Matrix (L ⊕ M) (Fin 2) ℂ := of (Sum.elim (fun l ↦ ![V l 0,0]) (fun m ↦ ![0,W m 0]))
  have hv : ∑ i, star (V i 0)*V i 0 = 1 := by
    simpa [mul_apply,conjTranspose_apply] using congrFun (congrFun hV 0) 0
  have hw : ∑ i, star (W i 0)*W i 0 = 1 := by
    simpa [mul_apply,conjTranspose_apply] using congrFun (congrFun hW 0) 0
  refine ⟨J,?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_sum_type]
    · exact hv
    · exact hw
  · intro z₀ z₁
    ext (i|i) j <;> fin_cases j <;> simp [J,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  · let u : Fin 2 → ℂ := ![(Vᴴ*X) 0 0,(Wᴴ*Y) 0 0]
    have he : J *ᵥ u = x := by
      funext i
      rcases i with l | m
      · simpa [J,u,X,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.mul_apply] using
          congrFun (congrFun hX l) 0
      · simpa [J,u,Y,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.mul_apply] using
          congrFun (congrFun hY m) 0
    have hu : u ≠ 0 := by
      intro hh
      exact hne (by rw [← he,hh,mulVec_zero])
    have hm : u ∈ (A*J).mulVecLin.ker := by
      change (A*J) *ᵥ u = 0
      rwa [← mulVec_mulVec,he]
    have hker : (A*J).mulVecLin.ker ≠ ⊥ := fun hz ↦ hu (by simpa only [hz,Submodule.mem_bot] using hm)
    have hpos := Submodule.one_le_finrank_iff.mpr hker
    have hdim := (A*J).mulVecLin.finrank_range_add_finrank_ker
    change (A*J).rank + _ = _ at hdim
    rw [Module.finrank_pi,Fintype.card_fin] at hdim
    omega

/-- Select the same two lines for prescribed spectral values. -/
theorem exists_tied_fiber_pair (A : Matrix K (L ⊕ M) ℂ)
    (h : Fintype.card K < Fintype.card L + Fintype.card M) (z₀ z₁ : ℂ) :
    ∃ J : Matrix (L ⊕ M) (Fin 2) ℂ, Jᴴ*J = 1 ∧
      diagonal (Sum.elim (fun _ : L ↦ z₀) (fun _ : M ↦ z₁))*J = J*diagonal ![z₀,z₁] ∧
      (A*J).rank ≤ 1 := by
  obtain ⟨J,hJ,he,hA⟩ := exists_tied_fiber_frame A h
  exact ⟨J,hJ,he z₀ z₁,hA⟩

end UnitaryOrbitAmplification
