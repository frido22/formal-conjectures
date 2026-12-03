/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieReconstruction
public import AmplificationProof.SharedTieCompression

/-! # Rank-one input effects for two tied output rows -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Plane" => Matrix (Fin 2) (Fin 2) ℂ

/-- Contribution from an input site to the positive Gram inequality on the tied output rows. -/
noncomputable def tiedRowContribution (z : Fin 2 → ℂ) (s : ℂ) (G : Plane) : Plane :=
  star s • (diagonal z * G) + s • (G * (diagonal z)ᴴ) - (‖s‖^2 : ℝ) • G

private theorem plane_rank_one_of_singular (M : Plane) (hm : ¬ IsUnit M) : M.rank ≤ 1 := by
  have h := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at h
  change M.rank + Module.finrank ℂ (LinearMap.ker M.mulVecLin) = 2 at h
  by_contra! hn
  have hk : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hm (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk))

private noncomputable def firstAxis : Plane := Matrix.single 0 0 1

private theorem firstAxis_psd : firstAxis.PosSemidef := by
  have he : firstAxis = diagonal (![1,0] : Fin 2 → ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [firstAxis, Matrix.single]
  rw [he]
  apply PosSemidef.diagonal
  intro i; fin_cases i <;> simp

/-- A positive two-dimensional effect is a rank-one effect plus a nonnegative
multiple of the first coordinate projection. -/
theorem exists_rank_one_diagonal_peel (G : Plane) (hG : G.PosSemidef) :
    ∃ (V : Plane) (c : ℝ), 0 ≤ c ∧ V.PosSemidef ∧ V.rank ≤ 1 ∧
      G = V + c • Matrix.single 0 0 (1 : ℂ) := by
  by_cases hu : IsUnit G
  swap
  · exact ⟨G,0,le_rfl,hG,plane_rank_one_of_singular G hu,by simp⟩
  have hD : 0 < G 1 1 := (hG.posDef_iff_isUnit.mpr hu).diag_pos
  have hDn : G 1 1 ≠ 0 := hD.ne'
  let w : Matrix (Fin 2) Unit ℂ := Matrix.of fun i _ ↦ G i 1
  let V := (G 1 1)⁻¹ • (w*wᴴ)
  have hp : V.PosSemidef := (posSemidef_self_mul_conjTranspose w).smul (inv_nonneg.mpr hD.le)
  have hr : V.rank ≤ 1 := by
    rw [show V = (((G 1 1)⁻¹) • w) * wᴴ by simp only [V, Matrix.smul_mul]]
    exact (rank_mul_le_left ..).trans (by simpa using (((G 1 1)⁻¹) • w).rank_le_card_width)
  let c := G.det / G 1 1
  have hcn : 0 ≤ c := div_nonneg hG.det_nonneg hD.le
  have hc : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp hcn).2.symm)
  refine ⟨V,c.re,(Complex.nonneg_iff.mp hcn).1,hp,hr,?_⟩
  change G=V+(c.re : ℂ) • Matrix.single 0 0 1
  rw [hc]
  ext i j
  have hs (i j : Fin 2) : star (G j i) = G i j := hG.1.apply i j
  fin_cases i <;> fin_cases j <;>
    simp only [V,w,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_unique, hs, Matrix.single, smul_eq_mul,
      c, Matrix.det_fin_two] <;> norm_num <;> field_simp [hDn]
  ring

private theorem tiedRow_peel (z : Fin 2 → ℂ) (s : ℂ) (G V : Plane) (c : ℝ)
    (he : G=V+c • firstAxis) :
    tiedRowContribution z s V = tiedRowContribution z s G +
      (c*(‖z 0-s‖^2-‖z 0‖^2)) • firstAxis := by
  rw [he]
  have he' : (star s)*(z 0)+s*star (z 0)-(‖s‖^2 : ℝ) =
      ((‖z 0‖^2-‖z 0-s‖^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  simp only [Complex.star_def] at he'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tiedRowContribution,firstAxis,Matrix.single,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Complex.real_smul]
  push_cast at he' ⊢
  linear_combination -(c:ℂ)*he'

/-- A shared far corner allows the doubled Hall input to be replaced by a rank-one
effect, preserving strict positivity on the two output rows. -/
theorem exists_rank_one_tied_row_effect (z : Fin 2 → ℂ) (s t : ℂ) (G T : Plane)
    (hG : G.PosSemidef) (hfar : ‖z 0‖ ≤ ‖z 0-s‖)
    (hpos : (tiedRowContribution z s G + tiedRowContribution z t T).PosDef) :
    ∃ V : Plane, V.PosSemidef ∧ V.rank ≤ 1 ∧
      (tiedRowContribution z s V + tiedRowContribution z t T).PosDef := by
  obtain ⟨V,c,hc,hV,hr,he⟩ := exists_rank_one_diagonal_peel G hG
  have hs := tiedRow_peel z s G V c he
  have hnn := mul_nonneg hc (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hfar 2))
  have hd := firstAxis_psd.smul hnn
  refine ⟨V,hV,hr,?_⟩
  rw [hs,add_right_comm]
  exact hpos.add_posSemidef hd

private theorem tiedRow_smul (z : Fin 2 → ℂ) (s : ℂ) (G : Plane) (c : ℝ) :
    tiedRowContribution z s (c • G) = c • tiedRowContribution z s G := by
  simp only [tiedRowContribution, Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add]
  rw [smul_comm (star s) c,smul_comm s c,smul_comm (‖s‖^2 : ℝ) c]

private theorem rank_real_smul_of_pos {c : ℝ} (hc : 0<c) (V : Plane) : (c • V).rank=V.rank := by
  have he : c • V = (c : ℂ) • V := by ext i j; rfl
  rw [he]
  apply Matrix.rank_smul_of_mem_nonZeroDivisors
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hc.ne')

/-- Three scalar input effects realize the strict Gram bound on the tied output rows.
They are positive, sum to the identity, and have rank at most one each. -/
theorem exists_three_tied_row_effects (z : Fin 2 → ℂ) (s t : ℂ) (G T : Plane)
    (hG : G.PosSemidef) (hT : T.PosSemidef) (hTr : T.rank≤1) (hfar : ‖z 0‖ ≤ ‖z 0-s‖)
    (hpos : (tiedRowContribution z s G + tiedRowContribution z t T).PosDef) :
    ∃ Z S U : Plane, Z.PosSemidef ∧ S.PosSemidef ∧ U.PosSemidef ∧
      Z.rank≤1 ∧ S.rank≤1 ∧ U.rank≤1 ∧ Z+S+U=1 ∧
      (tiedRowContribution z s S + tiedRowContribution z t U).PosDef := by
  obtain ⟨V,hV,hr,hf⟩ := exists_rank_one_tied_row_effect z s t G T hG hfar hpos
  let Y := V+T
  have hp : Y.PosSemidef := hV.add hT
  have hy : Y≠0 := by
    intro hz
    have hv : V=0 := le_antisymm ((le_add_of_nonneg_right hT.nonneg).trans_eq hz) hV.nonneg
    have ht : T=0 := by simpa [Y,hv] using hz
    simp [hv,ht,tiedRowContribution] at hf
    exact hf.isUnit.ne_zero rfl
  let c := ‖Y‖⁻¹
  have hc : 0<c := inv_pos.mpr (norm_pos_iff.mpr hy)
  have hcy : (c • Y).PosSemidef := hp.smul hc.le
  have hn : ‖c • Y‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,show c = ‖Y‖⁻¹ from rfl,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hd : (1-c • Y).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hcy.nonneg).mp hn.le))
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hcy.nonneg
  rw [hn,spectrum.mem_iff,map_one] at hs
  refine ⟨1-c • Y,c • V,c • T,hd,hV.smul hc.le,hT.smul hc.le,plane_rank_one_of_singular _ hs,
    (rank_real_smul_of_pos hc V).trans_le hr,(rank_real_smul_of_pos hc T).trans_le hTr,?_,?_⟩
  · simp only [Y,smul_add]
    abel
  · rw [tiedRow_smul,tiedRow_smul,← smul_add]
    exact hf.smul hc

private noncomputable def effectColumns (u v w : Matrix (Fin 2) Unit ℂ) : Matrix (Unit ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ Sum.elim (fun _ ↦ star (u j ())) (fun k ↦ ![star (v j ()),star (w j ())] k) i

private theorem effectColumns_gram (u v w : Matrix (Fin 2) Unit ℂ) :
    (effectColumns u v w)ᴴ * effectColumns u v w = u*uᴴ + v*vᴴ + w*wᴴ := by
  ext i j
  simp [effectColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
    Matrix.add_apply,add_assoc]

private theorem norm_sq_star (y : ℂ) : ((‖y‖^2 : ℝ) : ℂ)=y*star y := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
  rfl

/-- The two-row residual of a scalar triple when its chosen output basis is given by the
last two columns of a unitary expressed in input coordinates. -/
noncomputable def tiedScalarRowResidual (z : Fin 2 → ℂ) (s t : ℂ)
    (Q : Matrix (Unit ⊕ Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Unit ⊕ Fin 2) ℂ :=
  diagonal z * Qᴴ-Qᴴ * diagonal (Sum.elim (fun _ : Unit ↦ 0) ![s,t])

private theorem row_residual_entry (z : Fin 2 → ℂ) (s t : ℂ) (Q : Matrix (Unit ⊕ Fin 2) (Fin 2) ℂ)
    (i : Fin 2) (k : Unit ⊕ Fin 2) : tiedScalarRowResidual z s t Q i k =
      (z i-Sum.elim (fun _ : Unit ↦ 0) ![s,t] k) * star (Q k i) := by
  simp only [tiedScalarRowResidual,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  ring

private theorem row_contribution_entry (z : Fin 2 → ℂ) (s : ℂ) (G : Plane) (i j : Fin 2) :
    tiedRowContribution z s G i j = (star s*z i+s*star (z j)-((‖s‖^2 : ℝ):ℂ))*G i j := by
  simp only [tiedRowContribution,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.star_apply,Complex.real_smul,smul_eq_mul]
  ring

private theorem effectColumns_row_gram (z : Fin 2 → ℂ) (s t : ℂ) {d : ℝ}
    (hz : ∀ i, ‖z i‖=d) (u v w : Matrix (Fin 2) Unit ℂ)
    (hU : u*uᴴ+v*vᴴ+w*wᴴ=1) :
    let R := tiedScalarRowResidual z s t (effectColumns u v w)
    ((d^2 : ℝ) : ℂ) • (1 : Plane) - R*Rᴴ =
      tiedRowContribution z s (v*vᴴ) + tiedRowContribution z t (w*wᴴ) := by
  ext i j
  have hu := congrArg (fun X : Plane ↦ X i j) hU
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique] at hu
  have hsum : ((d^2 : ℝ) : ℂ)*(1 : Plane) i j = (z i*star (z j)) *
      (u i ()*star (u j ())+v i ()*star (v j ())+w i ()*star (w j ())) := by
    rw [hu]
    by_cases he : i = j
    · subst j
      rw [←norm_sq_star,hz]
    · simp [he]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_unique, Fintype.sum_sum_type,Fin.sum_univ_two,
    row_residual_entry,row_contribution_entry,effectColumns,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,
    Matrix.cons_val_zero,Matrix.cons_val_one,sub_zero,star_star,star_sub,star_mul,star_zero,smul_eq_mul,norm_sq_star]
  rw [hsum]
  ring

/-- A possibly amplified fit on the two tied output rows, expressed by its input effects,
produces a three-dimensional scalar unitary satisfying the same strict two-row Gram bound. -/
theorem exists_scalar_tied_rows (z : Fin 2 → ℂ) (s t : ℂ) {d : ℝ} (hz : ∀ i, ‖z i‖=d)
    (G T : Plane) (hG : G.PosSemidef) (hT : T.PosSemidef) (hTr : T.rank≤1)
    (hfar : ‖z 0‖ ≤ ‖z 0-s‖)
    (hpos : (tiedRowContribution z s G + tiedRowContribution z t T).PosDef) :
    ∃ U : unitaryGroup (Unit ⊕ Fin 2) ℂ, let R := tiedScalarRowResidual z s t U.val.toCols₂
      (((d^2 : ℝ) : ℂ) • (1 : Plane)-R*Rᴴ).PosDef := by
  obtain ⟨Z,S,T,hZ,hS,hT',hrZ,hrS,hrT,hsum,hf⟩ := exists_three_tied_row_effects z s t G T hG hT hTr hfar hpos
  obtain ⟨u,hu⟩ := exists_column_of_posSemidef_rank_one Z hZ hrZ
  obtain ⟨v,hv⟩ := exists_column_of_posSemidef_rank_one S hS hrS
  obtain ⟨w,hw⟩ := exists_column_of_posSemidef_rank_one T hT' hrT
  have hU : u*uᴴ+v*vᴴ+w*wᴴ=1 := by rwa [hu,hv,hw]
  obtain ⟨U,he⟩ := shared_tie_complete_columns (effectColumns u v w) ((effectColumns_gram ..).trans hU)
  refine ⟨U,?_⟩
  dsimp only
  rw [he,effectColumns_row_gram z s t hz u v w hU,hv,hw]
  exact hf

private theorem row_block_gram {I : Type*} [Fintype I] (z : Fin 2 → ℂ) (s : ℂ)
    (Q : Matrix I (Fin 2) ℂ) :
    let R := diagonal z*Qᴴ-s • Qᴴ
    R*Rᴴ = diagonal z*(Qᴴ*Q)*(diagonal z)ᴴ - tiedRowContribution z s (Qᴴ*Q) := by
  dsimp only [tiedRowContribution]
  simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul,Matrix.mul_assoc]
  have hs : (s*star s) • (Qᴴ*Q) = (‖s‖^2 : ℝ) • (Qᴴ*Q) := by rw [←norm_sq_star]; rfl
  have hs' : ((star s)*s) • (Qᴴ*Q) = (‖s‖^2 : ℝ) • (Qᴴ*Q) := by rw [mul_comm,hs]
  simp only [hs']
  abel

/-- Rectangular input blocks on two tied orthonormal output directions descend to a
three-dimensional scalar unitary at the same two-row norm threshold. -/
theorem exists_scalar_tied_rows_of_blocks {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (z : Fin 2 → ℂ) (s t : ℂ) {d : ℝ} (hz : ∀ i, ‖z i‖=d)
    (P : Matrix I (Fin 2) ℂ) (Q : Matrix J (Fin 2) ℂ) (V : Matrix K (Fin 2) ℂ)
    (horth : Pᴴ*P+Qᴴ*Q+Vᴴ*V=1) (hr : (Vᴴ*V).rank≤1) (hfar : ‖z 0‖≤‖z 0-s‖)
    (hpos : let A := diagonal z*Pᴴ
            let B := diagonal z*Qᴴ-s • Qᴴ
            let C := diagonal z*Vᴴ-t • Vᴴ
            (((d^2 : ℝ) : ℂ) • (1 : Plane) - (A*Aᴴ+B*Bᴴ+C*Cᴴ)).PosDef) :
    ∃ U : unitaryGroup (Unit ⊕ Fin 2) ℂ, let R := tiedScalarRowResidual z s t U.val.toCols₂
      (((d^2 : ℝ) : ℂ) • (1 : Plane)-R*Rᴴ).PosDef := by
  apply exists_scalar_tied_rows z s t hz (Qᴴ*Q) (Vᴴ*V) (posSemidef_conjTranspose_mul_self _)
    (posSemidef_conjTranspose_mul_self _) hr hfar
  have he : diagonal z*(diagonal z)ᴴ=((d^2 : ℝ):ℂ) • (1 : Plane) := by
    ext i j
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    by_cases h : i=j
    · subst j
      simp only [diagonal_apply_eq,Pi.star_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
      rw [←norm_sq_star,hz]
    · simp [h]
  dsimp only at hpos
  have hzero := row_block_gram z 0 P
  simp only [zero_smul,sub_zero,tiedRowContribution,star_zero,norm_zero,zero_pow (by decide : 2≠0),
    add_zero,sub_self] at hzero
  rw [hzero,row_block_gram z s Q,row_block_gram z t V] at hpos
  have hadd : diagonal z*(Pᴴ*P)*(diagonal z)ᴴ + diagonal z*(Qᴴ*Q)*(diagonal z)ᴴ +
      diagonal z*(Vᴴ*V)*(diagonal z)ᴴ = ((d^2 : ℝ):ℂ) • (1 : Plane) := by
    rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.mul_add,← Matrix.mul_add,horth,Matrix.mul_one,he]
  have hc : ((d^2 : ℝ):ℂ) • (1 : Plane) - (diagonal z*(Pᴴ*P)*(diagonal z)ᴴ +
      (diagonal z*(Qᴴ*Q)*(diagonal z)ᴴ-tiedRowContribution z s (Qᴴ*Q)) +
      (diagonal z*(Vᴴ*V)*(diagonal z)ᴴ-tiedRowContribution z t (Vᴴ*V))) =
      tiedRowContribution z s (Qᴴ*Q)+tiedRowContribution z t (Vᴴ*V) := by rw [←hadd]; abel
  rwa [hc] at hpos

end UnitaryOrbitAmplification
