/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieForm

/-! # Compressing the Schur complement at two tied sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" J:arg => Matrix J J ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The Schur form compresses exactly on a common invariant subspace of the
input diagonal and the adjoint of the effective output. -/
theorem sharedTieForm_compress (d : ℝ) (b : ℂ) (H F G : Mat I) (V : Matrix I J ℂ)
    (H' F' : Mat J) (hv : Vᴴ*V=1) (hh : H*V=V*H') (hf : Fᴴ*V=V*F'ᴴ) :
    Vᴴ*sharedTieForm d b H F G*V = sharedTieForm d b H' F' (Vᴴ*G*V) := by
  let S := sharedTieFactor d b F
  let S' := sharedTieFactor d b F'
  have hs : S*V = V*S' := by
    simp only [S,S',sharedTieFactor,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,hf]
  have hprod (A B : Mat I) (A' B' : Mat J) (ha : A*V=V*A') (hb : B*V=V*B') :
      (A*B)*V=V*(A'*B') := by rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,Matrix.mul_assoc]
  have hR := hprod S H S' H' hs hh
  have hFH := hprod Fᴴ H F'ᴴ H' hf hh
  have hfc : Vᴴ*(Fᴴ*H)*V = F'ᴴ*H' := by
    rw [Matrix.mul_assoc,hFH,← Matrix.mul_assoc,hv,Matrix.one_mul]
  have hfc' : Vᴴ*(Hᴴ*F)*V = H'ᴴ*F' := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using congrArg conjTranspose hfc
  have comp (A T : Mat I) (A' : Mat J) (hA : A*V=V*A') :
      Vᴴ*(Aᴴ*T*A)*V = A'ᴴ*(Vᴴ*T*V)*A' := by
    calc
      _ = (A*V)ᴴ*T*(A*V) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hA]; simp only [conjTranspose_mul,Matrix.mul_assoc]
  have hhh : Vᴴ*(Hᴴ*H)*V = H'ᴴ*H' := by simpa only [Matrix.mul_one,hv] using comp H 1 H' hh
  have hG : Vᴴ*(1-G)*V = 1-Vᴴ*G*V := by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv]
  have hRR := comp (S*H) (1-G) (S'*H') hR
  rw [hG] at hRR
  simp only [sharedTieForm,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.smul_mul,Matrix.mul_smul,hfc,hfc',hhh]
  simp only [Matrix.mul_sub,Matrix.sub_mul] at hRR
  rw [hRR]

omit [DecidableEq I] [DecidableEq J] in
private theorem compressed_metric (F G : Mat I) (V : Matrix I J ℂ) (F' : Mat J)
    (hf : Fᴴ*V=V*F'ᴴ) (hmetric : F*G*Fᴴ=G) :
    F'*(Vᴴ*G*V)*F'ᴴ = Vᴴ*G*V := by
  have hf' : Vᴴ*F=F'*Vᴴ := by simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose hf
  calc
    _ = (F'*Vᴴ)*G*(V*F'ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Vᴴ*(F*G*Fᴴ)*V := by rw [← hf',← hf]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hmetric]

private theorem sharedTieForm_mono (d : ℝ) (b : ℂ) (H F G Y : Mat J) (hk : 0 ≤ d^2-‖b‖^2)
    (hpos : (sharedTieForm d b H F G).PosDef) (hdiff : (Y-G).PosSemidef) :
    (sharedTieForm d b H F Y).PosDef := by
  let Q := sharedTieFactor d b F*H
  let c : ℂ := (((d^2-‖b‖^2)⁻¹ : ℝ) : ℂ)
  have hc : 0 ≤ c := by change (0 : ℂ) ≤ (( _ : ℝ) : ℂ); exact_mod_cast inv_nonneg.mpr hk
  have he : sharedTieForm d b H F Y = sharedTieForm d b H F G + c • (Qᴴ*(Y-G)*Q) := by
    simp only [sharedTieForm,Q,c,Matrix.mul_sub,Matrix.sub_mul,smul_sub]
    abel
  rw [he]
  exact hpos.add_posSemidef ((hdiff.conjTranspose_mul_mul_same Q).smul hc)

/-- Compression followed by positive scalar normalization produces a norm-one
metric while preserving the strict effective inequality. -/
theorem sharedTie_compress_normalize [Nonempty J] (d : ℝ) (b : ℂ) (H F G : Mat I)
    (V : Matrix I J ℂ) (H' F' : Mat J) (hv : Vᴴ*V=1) (hh : H*V=V*H') (hf : Fᴴ*V=V*F'ᴴ)
    (hG : G.PosDef) (hbound : (1-G).PosSemidef) (hmetric : F*G*Fᴴ=G)
    (hk : 0 ≤ d^2-‖b‖^2) (hpos : (sharedTieForm d b H F G).PosDef) :
    ∃ Y : Mat J, Y.PosDef ∧ (1-Y).PosSemidef ∧ ‖Y‖=1 ∧ F'*Y*F'ᴴ=Y ∧
      (sharedTieForm d b H' F' Y).PosDef := by
  let G' := Vᴴ*G*V
  have hi : Function.Injective V.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec,hv,one_mulVec] using congrArg Vᴴ.mulVec h
  have hp : G'.PosDef := hG.conjTranspose_mul_mul_same hi
  have hb : (1-G').PosSemidef := by
    have h := hbound.conjTranspose_mul_mul_same V
    rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv] at h
  have hn : 0 < ‖G'‖ := norm_pos_iff.mpr hp.isUnit.ne_zero
  have hu : ‖G'‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg G' hp.posSemidef.nonneg).mpr
    (sub_nonneg.mp hb.nonneg)
  let c := ‖G'‖⁻¹
  let Y := c • G'
  have hc : 0 < c := inv_pos.mpr hn
  have hc₁ : 1 ≤ c := (one_le_inv₀ hn).mpr hu
  have hy : Y.PosDef := hp.smul hc
  have hnorm : ‖Y‖=1 := by rw [show Y=c • G' from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hc]; exact inv_mul_cancel₀ hn.ne'
  have hbY : (1-Y).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg Y hy.posSemidef.nonneg).mp hnorm.le)
  have hF := compressed_metric F G V F' hf hmetric
  have hbase : (sharedTieForm d b H' F' G').PosDef := by
    rw [← sharedTieForm_compress d b H F G V H' F' hv hh hf]
    exact hpos.conjTranspose_mul_mul_same hi
  have hdiff : (Y-G').PosSemidef := by
    rw [show Y-G'=(c-1) • G' by rw [sub_smul,one_smul]]
    exact hp.posSemidef.smul (sub_nonneg.mpr hc₁)
  refine ⟨Y,hy,hbY,hnorm,?_,sharedTieForm_mono d b H' F' G' Y hk hbase hdiff⟩
  change F'*(c • G')*F'ᴴ = c • G'
  rw [Matrix.mul_smul,Matrix.smul_mul,hF]

/-- A positive two-dimensional norm-one metric has a defect of rank at most one. -/
theorem rank_one_sub_metric_le_one (Y : Mat (Fin 2)) (hY : Y.PosDef) (hn : ‖Y‖=1) :
    (1-Y).rank ≤ 1 := by
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hY.posSemidef.nonneg
  rw [hn,spectrum.mem_iff,map_one] at hs
  let D := 1-Y
  have h := D.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_fin] at h
  change D.rank + Module.finrank ℂ (LinearMap.ker D.mulVecLin) = 2 at h
  by_contra! hg
  change 1 < D.rank at hg
  have hk : LinearMap.ker D.mulVecLin=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hs (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk))

end UnitaryOrbitAmplification
