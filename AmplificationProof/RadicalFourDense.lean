/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RadicalFourCyclic

/-! # Full support of every output eigenbasis in the radical example -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic

private def first (k i : Four) : Cq := radicalRawF i k
private def second (k : Four) : Four → Cq := radicalRawF *ᵥ first k
private def third (k : Four) : Four → Cq := radicalRawF *ᵥ second k

private def minor {R : Type*} [CommRing R] (k : Four) (x y z : Four → R) : R :=
  let a := k.succAbove 0
  let b := k.succAbove 1
  let c := k.succAbove 2
  x a*(y b*z c-y c*z b)-y a*(x b*z c-x c*z b)+z a*(x b*y c-x c*y b)

private def rawMinor (k : Four) : Cq := minor k (first k) (second k) (third k)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
private theorem minor_sign (k : Four) :
    Positive radicand (if k=0 ∨ k=2 then -(rawMinor k).re else (rawMinor k).re) := by
  fin_cases k <;> decide +kernel

private def columns {R : Type*} [CommRing R] (k : Four) (x y z : Four → R) : Matrix Four Four R :=
  Matrix.of fun i ↦ ![if i=k then 1 else 0,x i,y i,z i]

private theorem columns_det {R : Type*} [CommRing R] (k : Four) (x y z : Four → R) :
    (columns k x y z).det=(-1)^(k:ℕ)*minor k x y z := by
  rw [det_succ_column_zero,Fin.sum_univ_four]
  fin_cases k <;> simp [columns,minor,det_fin_three,Fin.succAbove,Fin.succ,submatrix_apply] <;> ring

private theorem weighted_coordinate_cyclic (k : Four) :
    (radicalKrylov radicalWeightedF (Pi.single k 1)).det≠0 := by
  let e := catSqrt radicand
  have c₁ : radicalWeightedF*ᵥPi.single k 1=e ∘ first k := by
    ext i
    simp [radicalWeightedF,e,evaluated,first]
  have c₂ : radicalWeightedF*ᵥ(e ∘ first k)=e ∘ second k :=
    funext fun i ↦ (e.map_mulVec radicalRawF (first k) i).symm
  have c₃ : radicalWeightedF*ᵥ(e ∘ second k)=e ∘ third k :=
    funext fun i ↦ (e.map_mulVec radicalRawF (second k) i).symm
  have data : radicalKrylov radicalWeightedF (Pi.single k 1) =
      columns k (e ∘ first k) (e ∘ second k) (e ∘ third k) := by
    ext i j
    fin_cases j
    · change (radicalWeightedF^0 *ᵥ Pi.single k 1) i = if i=k then 1 else 0
      by_cases h : i=k <;> simp [h]
    · change (radicalWeightedF^1 *ᵥ Pi.single k 1) i = (e ∘ first k) i
      rw [pow_one,c₁]
    · change (radicalWeightedF^2 *ᵥ Pi.single k 1) i = (e ∘ second k) i
      rw [pow_two,← mulVec_mulVec,c₁,c₂]
    · change (radicalWeightedF^3 *ᵥ Pi.single k 1) i = (e ∘ third k) i
      rw [pow_succ' radicalWeightedF 2,pow_two,← mulVec_mulVec,← mulVec_mulVec,c₁,c₂,c₃]
  have value : minor k (e ∘ first k) (e ∘ second k) (e ∘ third k)=e (rawMinor k) := by
    simp only [minor,rawMinor,Function.comp_apply,map_add,map_sub,map_mul]
  rw [data,columns_det,value]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro h
  have hr : atSqrt radicand (rawMinor k).re=0 := by
    simpa only [e,catSqrt_re,Complex.zero_re] using congrArg Complex.re h
  obtain ⟨hp,hn⟩ := (atSqrt_eq_zero_iff ..).mp hr
  have sign := minor_sign k
  split at sign <;> contradiction

private theorem transport_frame (P F H : Mat) (h : P*F=H*P) (v : Four → ℂ) :
    P*radicalKrylov F v=radicalKrylov H (P*ᵥv) := by
  ext i j
  change (P*ᵥ((F^(j:ℕ))*ᵥv)) i = ((H^(j:ℕ))*ᵥ(P*ᵥv)) i
  rw [mulVec_mulVec,(show SemiconjBy P F H from h).pow_right (j:ℕ),← mulVec_mulVec]

/-- Each of the four standard coordinate vectors is cyclic for the output matrix. -/
theorem output_coordinate_cyclic (k : Four) : (radicalKrylov B (Pi.single k 1)).det≠0 := by
  let w (i : Four) : ℂ := (Real.sqrt (weights i:ℝ):ℂ)
  have hd : J.det≠0 := by
    rw [J,det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.mpr _).ne'
    exact_mod_cast (show (0:ℚ)<weights i by fin_cases i <;> decide +kernel)
  have onCoord : J*ᵥPi.single k 1=w k • Pi.single k 1 := by
    ext i
    by_cases h : i=k <;> simp [J,w,h]
  have smul_frame : radicalKrylov B (w k • Pi.single k 1)=w k • radicalKrylov B (Pi.single k 1) := by
    ext i j
    simp [radicalKrylov,mulVec_smul]
  have ht := congrArg Matrix.det (transport_frame J radicalWeightedF B radical_weighted_intertwines (Pi.single k 1))
  rw [det_mul,onCoord,smul_frame,det_smul] at ht
  intro h
  exact (mul_ne_zero hd (weighted_coordinate_cyclic k)) (ht.trans (by rw [h,mul_zero]))

/-- Every entry of every unitary eigenbasis of the radical output is nonzero. -/
theorem output_eigenbasis_dense (b : Four → ℂ) (U : unitaryGroup Four ℂ)
    (hu : B=U.val*diagonal b*U.valᴴ) : ∀ i j,U.val i j≠0 := by
  intro i j
  let P := U.valᴴ
  have dp : P.det≠0 := by
    change U.valᴴ.det≠0
    rw [det_conjTranspose]
    exact star_ne_zero.mpr (Matrix.UnitaryGroup.det_isUnit U).ne_zero
  have comm : P*B=diagonal b*P := by
    rw [hu]
    simp only [P,← Matrix.mul_assoc,show U.valᴴ*U.val=1 from U.property.1,Matrix.one_mul]
  have ht := transport_frame P B (diagonal b) comm (Pi.single i 1)
  have form : radicalKrylov (diagonal b) (P*ᵥPi.single i 1)=
      diagonal (P*ᵥPi.single i 1)*vandermonde b := by
    ext k l
    change (((diagonal b)^(l:ℕ))*ᵥ(P*ᵥPi.single i 1)) k=_
    rw [diagonal_pow,mulVec_diagonal,diagonal_mul,vandermonde_apply]
    exact mul_comm ..
  have hn := mul_ne_zero dp (output_coordinate_cyclic i)
  rw [← det_mul,ht,form,det_mul,det_diagonal] at hn
  have hh := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1 j (Finset.mem_univ _)
  intro hz
  apply hh
  simp [P,Matrix.col,conjTranspose_apply,hz]

end UnitaryOrbitAmplification.RadicalFourExample
