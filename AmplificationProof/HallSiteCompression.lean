/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.HallBorderCompression
public import AmplificationProof.HallCoreSpin
public import AmplificationProof.HallCoreSites

/-! # Inverse compression on two retained spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker

local notation "Mat" I:arg => Matrix I I ℂ
variable {X Y Z T : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

private theorem hall_site_block_intertwine (s t : ℂ) (U : Matrix X Z ℂ) (V : Matrix Y T ℂ) :
    fromBlocks (s • (1 : Mat X)) 0 0 (t • (1 : Mat Y)) * fromBlocks U 0 0 V =
      fromBlocks U 0 0 V * fromBlocks (s • (1 : Mat Z)) 0 0 (t • (1 : Mat T)) := by
  simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_zero]

omit [DecidableEq X] [DecidableEq Y] [Fintype Z] [Fintype T] in
/-- The two physical isometries, lifted to spin coordinates, remain an isometry. -/
theorem hallSpin_site_gram (U : Matrix X Z ℂ) (V : Matrix Y T ℂ)
    (hU : Uᴴ*U=1) (hV : Vᴴ*V=1) :
    let W := (1 : Mat (Fin 2)) ⊗ₖ fromBlocks U 0 0 V
    Wᴴ*W=1 := by
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,hU,hV,fromBlocks_one,Matrix.one_mul,one_kronecker_one]

/-- Hermitian dilation respects an embedding intertwining both a matrix and
its adjoint. The spin index is the first coordinate. -/
theorem hallSpin_zero_intertwine (A : Mat X) (B : Mat Z) (U : Matrix X Z ℂ)
    (h : A*U=U*B) (hstar : Aᴴ*U=U*Bᴴ) :
    hallSpin 0 A*((1 : Mat (Fin 2)) ⊗ₖ U) = ((1 : Mat (Fin 2)) ⊗ₖ U)*hallSpin 0 B := by
  have hd : hermitianDilation A * fromBlocks U 0 0 U = fromBlocks U 0 0 U * hermitianDilation B := by
    change fromBlocks 0 A Aᴴ 0 * fromBlocks U 0 0 U = fromBlocks U 0 0 U * fromBlocks 0 B Bᴴ 0
    simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,h,hstar]
  rw [← hallSpinLift_eq_kronecker]
  simp only [hallSpin,hallSpinLift,Complex.ofReal_zero,zero_smul,zero_add,submatrix_mul_equiv,hd]

/-- The sitewise embedding intertwines the two lifted site-offset matrices. -/
theorem hallSpin_offset_intertwine (s t : ℂ) (U : Matrix X Z ℂ) (V : Matrix Y T ℂ) :
    let W := (1 : Mat (Fin 2)) ⊗ₖ fromBlocks U 0 0 V
    hallSpin 0 (hallSiteOffsets (L := X) (R := Y) s t)*W =
      W*hallSpin 0 (hallSiteOffsets (L := Z) (R := T) s t) := by
  apply hallSpin_zero_intertwine
  · exact hall_site_block_intertwine s t U V
  · simpa only [hallSiteOffsets,fromBlocks_conjTranspose,conjTranspose_smul,conjTranspose_one,conjTranspose_zero] using
      hall_site_block_intertwine (star s) (star t) U V

/-- The inverse lifted site matrix compresses exactly between sitewise
orthonormal frames. -/
theorem hallSpin_offset_inverse_compress (s t : ℂ) (U : Matrix X Z ℂ) (V : Matrix Y T ℂ)
    (hU : Uᴴ*U=1) (hV : Vᴴ*V=1)
    (hbig : (hallSpin 0 (hallSiteOffsets (L := X) (R := Y) s t)).det≠0)
    (hsmall : (hallSpin 0 (hallSiteOffsets (L := Z) (R := T) s t)).det≠0) :
    let W := (1 : Mat (Fin 2)) ⊗ₖ fromBlocks U 0 0 V
    Wᴴ*(hallSpin 0 (hallSiteOffsets (L := X) (R := Y) s t))⁻¹*W =
      (hallSpin 0 (hallSiteOffsets (L := Z) (R := T) s t))⁻¹ :=
  hall_inverse_site_compress _ _ _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hbig))
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hsmall)) (hallSpin_site_gram U V hU hV)
    (hallSpin_offset_intertwine s t U V)

end UnitaryOrbitAmplification
