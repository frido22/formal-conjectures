/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.ExteriorGramForm
public import AmplificationProof.SharedTieCompression

/-! # Doubled compression and normalization for two exterior sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The doubled Gram form compresses exactly, including its off-diagonal
identity and its rectangular correction. -/
theorem exteriorGramForm_compress (r : ℝ) (b : ℂ) (H F G N : Mat I) (V : Matrix I J ℂ)
    (H' F' : Mat J) (hv : Vᴴ*V=1) (hh : H*V=V*H') (hf : Fᴴ*V=V*F'ᴴ) :
    let W := fromBlocks V 0 0 V
    Wᴴ * exteriorGramForm r b H F G N * W =
      exteriorGramForm r b H' F' (Vᴴ*G*V) (Vᴴ*N*V) := by
  let W := fromBlocks V 0 0 V
  let T := fromCols (exteriorCoupling b H F) (-(1 : Mat I))
  let T' := fromCols (exteriorCoupling b H' F') (-(1 : Mat J))
  have htop : Vᴴ * exteriorTop H F * V = exteriorTop H' F' := by
    simpa [sharedTieForm, exteriorTop, hv] using sharedTieForm_compress 1 0 H F 1 V H' F' hv hh hf
  have hs : (star b • 1 - Fᴴ) * V = V * (star b • 1 - F'ᴴ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, hf]
  have hQ : exteriorCoupling b H F * V = V * exteriorCoupling b H' F' := by
    rw [exteriorCoupling, exteriorCoupling, Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hs, Matrix.mul_assoc]
  have hT : T*W = V*T' := by
    simp [T, T', W, fromCols_mul_fromBlocks, hQ]
  have hG : Vᴴ*(1-G)*V = 1-Vᴴ*G*V := by rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv]
  have hR : Wᴴ * (Tᴴ*(1-G)*T) * W = T'ᴴ*(1-Vᴴ*G*V)*T' := by
    calc
      _ = (T*W)ᴴ * (1-G) * (T*W) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hT, ← hG]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hB : Wᴴ * fromBlocks (exteriorTop H F) 1 1 N * W =
      fromBlocks (exteriorTop H' F') 1 1 (Vᴴ*N*V) := by
    simp [W, fromBlocks_conjTranspose, fromBlocks_multiply, hv, htop]
  change Wᴴ * (fromBlocks (exteriorTop H F) 1 1 N - _ • (Tᴴ*(1-G)*T)) * W =
    fromBlocks (exteriorTop H' F') 1 1 (Vᴴ*N*V) - _ • (T'ᴴ*(1-Vᴴ*G*V)*T')
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hB, hR]

/-- Increasing either matrix in the positive semidefinite order preserves
strict positivity of the doubled Gram form. -/
theorem exteriorGramForm_mono (r : ℝ) (b : ℂ) (H F G N Y Z : Mat I)
    (hκ : 0 ≤ r^2 - ‖b‖^2) (hG : (Y-G).PosSemidef) (hN : (Z-N).PosSemidef)
    (hpos : (exteriorGramForm r b H F G N).PosDef) :
    (exteriorGramForm r b H F Y Z).PosDef := by
  let T := fromCols (exteriorCoupling b H F) (-(1 : Mat I))
  let B := fromCols (0 : Mat I) (1 : Mat I)
  let c : ℂ := (((r^2-‖b‖^2)⁻¹ : ℝ) : ℂ)
  have hc : 0 ≤ c := Complex.zero_le_real.mpr (inv_nonneg.mpr hκ)
  have hbase : fromBlocks (exteriorTop H F) 1 1 Z =
      fromBlocks (exteriorTop H F) 1 1 N + Bᴴ*(Z-N)*B := by
    have hstep : Bᴴ*(Z-N)*B = fromBlocks (0 : Mat I) 0 0 (Z-N) := by
      change (fromCols (0 : Mat I) 1)ᴴ*(Z-N)*fromCols (0 : Mat I) 1 = _
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols]
      simp
    rw [hstep, fromBlocks_add]
    simp
  have he : exteriorGramForm r b H F Y Z = exteriorGramForm r b H F G N +
      Bᴴ*(Z-N)*B + c • (Tᴴ*(Y-G)*T) := by
    change fromBlocks (exteriorTop H F) 1 1 Z - c • (Tᴴ*(1-Y)*T) =
      (fromBlocks (exteriorTop H F) 1 1 N - c • (Tᴴ*(1-G)*T)) + Bᴴ*(Z-N)*B + c • (Tᴴ*(Y-G)*T)
    rw [hbase]
    simp only [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  rw [he]
  exact (hpos.add_posSemidef (hN.conjTranspose_mul_mul_same B)).add_posSemidef
    ((hG.conjTranspose_mul_mul_same T).smul hc)

/-- The same scalar may rescale both compressed matrices. -/
theorem exteriorGramForm_scale (r : ℝ) (b : ℂ) (H F G N : Mat I) (c : ℝ) (hc : 1 ≤ c)
    (hκ : 0 ≤ r^2-‖b‖^2) (hG : G.PosSemidef) (hN : N.PosSemidef)
    (hpos : (exteriorGramForm r b H F G N).PosDef) :
    (exteriorGramForm r b H F (c • G) (c • N)).PosDef := by
  have hdiff (M : Mat I) (hm : M.PosSemidef) : (c • M - M).PosSemidef := by
    rw [show c • M - M = (c-1) • M by rw [sub_smul, one_smul]]
    exact hm.smul (sub_nonneg.mpr hc)
  exact exteriorGramForm_mono r b H F G N _ _ hκ (hdiff G hG) (hdiff N hN) hpos

/-- Normalize the compressed metric to norm one, preserving the coupled
rescaling of N and the strict doubled Gram inequality. -/
theorem exteriorGram_compress_normalize [Nonempty J] (r : ℝ) (b : ℂ) (H F G N : Mat I)
    (V : Matrix I J ℂ) (H' F' : Mat J) (hv : Vᴴ*V=1) (hh : H*V=V*H') (hf : Fᴴ*V=V*F'ᴴ)
    (hG : G.PosDef) (hb : (1-G).PosSemidef) (hN : N.PosSemidef)
    (hκ : 0 ≤ r^2-‖b‖^2) (hpos : (exteriorGramForm r b H F G N).PosDef) :
    ∃ c : ℝ, 1 ≤ c ∧ (c • (Vᴴ*G*V)).PosDef ∧ (1-c • (Vᴴ*G*V)).PosSemidef ∧
      ‖c • (Vᴴ*G*V)‖ = 1 ∧ (exteriorGramForm r b H' F' (c • (Vᴴ*G*V)) (c • (Vᴴ*N*V))).PosDef := by
  let G' := Vᴴ*G*V
  let N' := Vᴴ*N*V
  let W := fromBlocks V 0 0 V
  have hi : Function.Injective V.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec, hv, one_mulVec] using congrArg Vᴴ.mulVec h
  have hW : Wᴴ*W=1 := by simp [W, fromBlocks_conjTranspose, fromBlocks_multiply, hv, fromBlocks_one]
  have hWi : Function.Injective W.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec, hW, one_mulVec] using congrArg Wᴴ.mulVec h
  have hp : G'.PosDef := hG.conjTranspose_mul_mul_same hi
  have hpN : N'.PosSemidef := hN.conjTranspose_mul_mul_same V
  have hbound : (1-G').PosSemidef := by
    have h := hb.conjTranspose_mul_mul_same V
    rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hv] at h
  have hbase : (exteriorGramForm r b H' F' G' N').PosDef := by
    rw [← exteriorGramForm_compress r b H F G N V H' F' hv hh hf]
    exact hpos.conjTranspose_mul_mul_same hWi
  have hn : 0 < ‖G'‖ := norm_pos_iff.mpr hp.isUnit.ne_zero
  have hu : ‖G'‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg G' hp.posSemidef.nonneg).mpr
    (sub_nonneg.mp hbound.nonneg)
  let c := ‖G'‖⁻¹
  have hc : 0 < c := inv_pos.mpr hn
  have hc₁ : 1 ≤ c := (one_le_inv₀ hn).mpr hu
  have hy : (c • G').PosDef := hp.smul hc
  have hnorm : ‖c • G'‖=1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact inv_mul_cancel₀ hn.ne'
  have hby : (1-c • G').PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact sub_nonneg.mpr ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hy.posSemidef.nonneg).mp hnorm.le)
  exact ⟨c,hc₁,hy,hby,hnorm,exteriorGramForm_scale r b H' F' G' N' c hc₁ hκ hp.posSemidef hpN hbase⟩

end UnitaryOrbitAmplification
