/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.UnitaryComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Scalar reconstruction from a positive invariant metric -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An invariant positive metric factors through an intertwiner with the
prescribed simple unitary diagonal. -/
theorem shared_tie_metric_factor (F G P : Mat I) (e : I → ℂ)
    (he : Function.Injective e) (hu : ∀ i, ‖e i‖ = 1)
    (hG : G.PosDef) (hF : F*G*Fᴴ = G) (hP : IsUnit P) (hPF : P*F=diagonal e*P) :
    ∃ L : Mat I, IsUnit L ∧ L*Lᴴ=G ∧ F*L=L*diagonal e := by
  let E := diagonal e
  let X := P*G*Pᴴ
  have hX : X.PosSemidef := hG.posSemidef.mul_mul_conjTranspose_same P
  have hXE : E*X*Eᴴ = X := calc
    _ = (E*P)*G*(E*P)ᴴ := by simp [X, conjTranspose_mul, Matrix.mul_assoc]
    _ = P*(F*G*Fᴴ)*Pᴴ := by rw [← hPF]; simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = X := by rw [hF]
  have hEU : Eᴴ*E=1 := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [E]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      norm_num
    · simp [E, hij]
  have hEX : E*X=X*E := calc
    _ = (E*X*Eᴴ)*E := by rw [Matrix.mul_assoc (E*X), hEU, Matrix.mul_one]
    _ = X*E := by rw [hXE]
  let D := diagonal fun i ↦ (Real.sqrt (X i i).re : ℂ)
  have hDX : D*Dᴴ=X := by
    ext i j
    by_cases hij : i=j
    · subst j
      obtain ⟨hr,him⟩ := Complex.nonneg_iff.mp (hX.diag_nonneg (i := i))
      have hx : ((X i i).re : ℂ) = X i i := Complex.ext rfl him
      simpa [D, ← Complex.ofReal_mul, Real.mul_self_sqrt hr] using hx
    · have hx := congrFun (congrFun hEX i) j
      change (diagonal e * X) i j = (X * diagonal e) i j at hx
      simp only [diagonal_mul, mul_diagonal] at hx
      have hz : (e i-e j)*X i j=0 := by linear_combination hx
      simp [D, hij, (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (he.ne hij))]
  have hED : E*D=D*E := by simp [E,D,diagonal_mul_diagonal, mul_comm]
  have hdet := P.isUnit_iff_isUnit_det.mp hP
  have hPi : P⁻¹*P=1 := nonsing_inv_mul P hdet
  have hiP : P*P⁻¹=1 := mul_nonsing_inv P hdet
  let L := P⁻¹*D
  have hL : L*Lᴴ=G := calc
    _ = P⁻¹*X*(P⁻¹)ᴴ := by simp only [L,conjTranspose_mul,Matrix.mul_assoc,← hDX]
    _ = (P⁻¹*P)*G*(P⁻¹*P)ᴴ := by simp [X,conjTranspose_mul,Matrix.mul_assoc]
    _ = G := by simp [hPi]
  have hLE : F*L=L*E := calc
    _ = P⁻¹*(P*F)*P⁻¹*D := by simp only [← Matrix.mul_assoc,hPi,Matrix.one_mul,L]
    _ = P⁻¹*(E*D) := by rw [hPF]; simp only [Matrix.mul_assoc, hiP,Matrix.one_mul,E]
    _ = L*E := by rw [hED,← Matrix.mul_assoc]
  have hLu := hG.isUnit
  rw [← hL, isUnit_iff_isUnit_det, det_mul] at hLu
  exact ⟨L, L.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (fun h ↦ (isUnit_iff_ne_zero.mp hLu) (by rw [h,zero_mul]))),hL,hLE⟩

/-- Two orthonormal columns in three coordinates extend to a unitary by
adjoining a normalized vector in the kernel of their adjoint. -/
theorem shared_tie_complete_columns (R : Matrix (Unit ⊕ Fin 2) (Fin 2) ℂ) (hR : Rᴴ*R=1) :
    ∃ W : unitaryGroup (Unit ⊕ Fin 2) ℂ, (W.val).toCols₂=R := by
  have hk : ∃ v : Unit ⊕ Fin 2 → ℂ, Rᴴ *ᵥ v=0 ∧ v ≠ 0 := by
    by_contra! h
    have H := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h) : Function.Injective Rᴴ.mulVecLin)
    simp at H
  obtain ⟨v,hv,hvn⟩ := hk
  let z : EuclideanSpace ℂ (Unit ⊕ Fin 2) := toLp 2 v
  have hz : z ≠ 0 := fun H ↦ hvn (congrArg ofLp H)
  let u := (‖z‖⁻¹ : ℂ) • z
  have hu : ‖u‖=1 := norm_smul_inv_norm hz
  let C : Matrix (Unit ⊕ Fin 2) Unit ℂ := Matrix.of fun i _ ↦ u i
  have hC : Cᴴ*C=1 := by
    ext ⟨⟩ ⟨⟩
    change (∑ i, star (u i)*u i) = 1
    calc
      _ = ⟪u,u⟫_ℂ := by simp only [PiLp.inner_apply,RCLike.inner_apply,mul_comm]; rfl
      _ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  have hzC : Rᴴ*C=0 := by
    ext i ⟨⟩
    change (Rᴴ *ᵥ ((‖z‖⁻¹ : ℂ) • v)) i = 0
    rw [Matrix.mulVec_smul,hv,smul_zero,Pi.zero_apply]
  have hCz : Cᴴ*R=0 := by simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using congrArg conjTranspose hzC
  let W := fromCols C R
  have hW : W ∈ unitaryGroup (Unit ⊕ Fin 2) ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    change (fromCols C R)ᴴ * fromCols C R = 1
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, hC, hR, hzC, hCz, fromBlocks_one]
  exact ⟨⟨W,hW⟩, rfl⟩

/-- A rank-one factor of the defect gives a three-dimensional unitary with
the prescribed lower-right two-by-two block. -/
theorem shared_tie_unitary_of_defect_column (L : Mat (Fin 2)) (u : Matrix (Fin 2) Unit ℂ)
    (hu : u*uᴴ=1-L*Lᴴ) :
    ∃ W : unitaryGroup (Unit ⊕ Fin 2) ℂ, W.val.toBlocks₂₂=Lᴴ := by
  let R := fromRows uᴴ Lᴴ
  have hR : Rᴴ*R=1 := by
    dsimp only [R]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, fromCols_mul_fromRows,hu,sub_add_cancel]
  obtain ⟨W,hW⟩ := shared_tie_complete_columns R hR
  exact ⟨W, congrArg (fun M ↦ M.toRows₂) hW⟩

/-- A normalized two-dimensional invariant metric reconstructs a scalar
three-dimensional unitary with invertible exceptional corner, the same Gram
matrix, and the prescribed diagonal intertwining equation. -/
theorem shared_tie_scalar_reconstruction (F G P : Mat (Fin 2)) (e₀ e₁ : ℂ)
    (hne : e₀ ≠ e₁) (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (hG : G.PosDef) (hdef : (1-G).PosSemidef) (hr : (1-G).rank ≤ 1) (hF : F*G*Fᴴ=G)
    (hP : IsUnit P) (hPF : P*F=diagonal ![e₀,e₁]*P) :
    ∃ W : unitaryGroup (Unit ⊕ Fin 2) ℂ,
      IsUnit W.val.toBlocks₁₁ ∧ W.val.toBlocks₂₂ᴴ * W.val.toBlocks₂₂ = G ∧
      W.val.toBlocks₂₂ * Fᴴ = (diagonal ![e₀,e₁])ᴴ * W.val.toBlocks₂₂ := by
  have he : Function.Injective (![e₀,e₁] : Fin 2 → ℂ) := by
    intro i j H
    fin_cases i <;> fin_cases j <;> simp_all
  have hu (i : Fin 2) : ‖(![e₀,e₁] : Fin 2 → ℂ) i‖=1 := by fin_cases i <;> assumption
  obtain ⟨L,hL,hgram,hFL⟩ := shared_tie_metric_factor F G P _ he hu hG hF hP hPF
  obtain ⟨u,huu⟩ := exists_column_of_posSemidef_rank_one _ hdef hr
  obtain ⟨W,hD⟩ := shared_tie_unitary_of_defect_column L u (by rwa [hgram])
  refine ⟨W, (isUnit_block_iff_of_unitary W).mpr (hD ▸ hL.star), ?_, ?_⟩
  · simpa only [hD,conjTranspose_conjTranspose] using hgram
  · simpa only [hD,conjTranspose_mul] using congrArg conjTranspose hFL

end UnitaryOrbitAmplification
