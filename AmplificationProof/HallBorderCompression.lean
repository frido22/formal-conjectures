/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.DeficientBorder
public import AmplificationProof.Pencil

/-! # Exact compression of the lifted Hall border -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Kronecker

local notation "Mat" I:arg => Matrix I I ℂ
variable {S X Y L J L' J' : Type*} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
  [Fintype L'] [DecidableEq L'] [Fintype J'] [DecidableEq J']

/-- An intertwining isometry also compresses the inverse when the two
site matrices are invertible. -/
theorem hall_inverse_site_compress (A : Mat X) (B : Mat Y) (V : Matrix X Y ℂ)
    (hA : IsUnit A) (hB : IsUnit B) (hV : Vᴴ*V=1) (hAV : A*V=V*B) :
    Vᴴ*A⁻¹*V = B⁻¹ := by
  have ha := A.isUnit_iff_isUnit_det.mp hA
  have hb := B.isUnit_iff_isUnit_det.mp hB
  have hint : A⁻¹*V = V*B⁻¹ := calc
    _ = A⁻¹*(V*B)*B⁻¹ := by simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hb,Matrix.mul_one]
    _ = V*B⁻¹ := by rw [← hAV,Matrix.nonsing_inv_mul_cancel_left _ _ ha]
  rw [Matrix.mul_assoc,hint,← Matrix.mul_assoc,hV,Matrix.one_mul]

omit [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J] in
/-- A lifted physical pairing is the inverse spin matrix tensored with its
ordinary rectangular Gram matrix. -/
theorem hall_border_lifted_gram (R : Mat S) (P : Matrix X L ℂ) (Q : Matrix X J ℂ) :
    ((1 : Mat S) ⊗ₖ P)ᴴ * (R ⊗ₖ (1 : Mat X))⁻¹ * ((1 : Mat S) ⊗ₖ Q) =
      R⁻¹ ⊗ₖ (Pᴴ*Q) := by
  simp only [conjTranspose_kronecker,conjTranspose_one,inv_kronecker,inv_one,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

omit [DecidableEq L] [DecidableEq J] [Fintype L'] [DecidableEq L'] [Fintype J'] [DecidableEq J'] in
private theorem lifted_pair_compress (R : Mat S) (P : Matrix X L ℂ) (Q : Matrix X J ℂ)
    (P' : Matrix Y L' ℂ) (Q' : Matrix Y J' ℂ) (V : Matrix L L' ℂ) (T : Matrix J J' ℂ)
    (h : P'ᴴ*Q'=Vᴴ*(Pᴴ*Q)*T) :
    ((1 : Mat S) ⊗ₖ V)ᴴ * (((1 : Mat S) ⊗ₖ P)ᴴ * (R ⊗ₖ (1 : Mat X))⁻¹ * ((1 : Mat S) ⊗ₖ Q)) *
      ((1 : Mat S) ⊗ₖ T) =
      ((1 : Mat S) ⊗ₖ P')ᴴ * (R ⊗ₖ (1 : Mat Y))⁻¹ * ((1 : Mat S) ⊗ₖ Q') := by
  rw [hall_border_lifted_gram R P Q,hall_border_lifted_gram R P' Q']
  simp only [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,h]

omit [DecidableEq L] [DecidableEq J] [Fintype L'] [DecidableEq L'] [Fintype J'] [DecidableEq J'] in
private theorem hall_compress_block_matrix (A : Mat L) (B : Matrix L J ℂ) (C : Matrix J L ℂ) (D : Mat J)
    (V : Matrix L L' ℂ) (T : Matrix J J' ℂ) :
    let W := fromBlocks V 0 0 T
    Wᴴ * fromBlocks A B C D * W =
      fromBlocks (Vᴴ*A*V) (Vᴴ*B*T) (Tᴴ*C*V) (Tᴴ*D*T) := by
  simp [fromBlocks_conjTranspose,fromBlocks_multiply]

/-- Sitewise compression preserves the complete lifted Hall border when the
two completed physical frames realize the compressed cross Gram matrix. -/
theorem hallBorderCore_spin_compress (R : Mat S) (C : Mat (S × L)) (B : Mat (S × J))
    (C' : Mat (S × L')) (B' : Mat (S × J'))
    (P : Matrix X L ℂ) (Q : Matrix X J ℂ) (P' : Matrix Y L' ℂ) (Q' : Matrix Y J' ℂ)
    (V : Matrix L L' ℂ) (T : Matrix J J' ℂ)
    (hP : Pᴴ*P=1) (hQ : Qᴴ*Q=1) (hP' : P'ᴴ*P'=1) (hQ' : Q'ᴴ*Q'=1)
    (hV : Vᴴ*V=1) (hT : Tᴴ*T=1) (hcross : Q'ᴴ*P'=Tᴴ*(Qᴴ*P)*V)
    (hC : ((1 : Mat S) ⊗ₖ V)ᴴ*C⁻¹*((1 : Mat S) ⊗ₖ V)=C'⁻¹)
    (hB : ((1 : Mat S) ⊗ₖ T)ᴴ*B⁻¹*((1 : Mat S) ⊗ₖ T)=B'⁻¹) :
    let W := fromBlocks ((1 : Mat S) ⊗ₖ V) 0 0 ((1 : Mat S) ⊗ₖ T)
    Wᴴ*hallBorderCore (R ⊗ₖ (1 : Mat X)) C B ((1 : Mat S) ⊗ₖ P) ((1 : Mat S) ⊗ₖ Q)*W =
      hallBorderCore (R ⊗ₖ (1 : Mat Y)) C' B' ((1 : Mat S) ⊗ₖ P') ((1 : Mat S) ⊗ₖ Q') := by
  have hll := lifted_pair_compress R P P P' P' V V (by rw [hP',hP,Matrix.mul_one,hV])
  have hrr := lifted_pair_compress R Q Q Q' Q' T T (by rw [hQ',hQ,Matrix.mul_one,hT])
  have hrl := lifted_pair_compress R Q P Q' P' T V hcross
  have hlr := lifted_pair_compress R P Q P' Q' V T (by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using congrArg conjTranspose hcross)
  dsimp only [hallBorderCore]
  rw [hall_compress_block_matrix]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,hll,hrr,hlr,hrl,hC,hB]

end UnitaryOrbitAmplification
