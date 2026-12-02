/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.HallCoreSites
public import AmplificationProof.WeightedSharedTie
public import AmplificationProof.SharedTieExpansion
public import AmplificationProof.TiedFiberPair

/-! # Extracting two strict tied output rows with arbitrary site multiplicities -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
private abbrev rFiber {I : Type*} (f : I → Fin 3) (j : Fin 3) := {p // f p=j}
private abbrev rowsAt {I J : Type*} (X : Matrix I J ℂ) (f : I → Fin 3) (j : Fin 3) :=
  X.submatrix (fun p : rFiber f j ↦ p.val) id
private abbrev colsAt {I J : Type*} (X : Matrix J I ℂ) (f : I → Fin 3) (j : Fin 3) :=
  X.submatrix id (fun p : rFiber f j ↦ p.val)

private theorem sum_three_fibers {I : Type*} [Fintype I] (f : I → Fin 3) (w : I → ℂ) :
    (∑ x : rFiber f 0, w x.val)+(∑ x : rFiber f 1, w x.val)+(∑ x : rFiber f 2, w x.val) =
      ∑ i, w i := by
  have h := (Equiv.sigmaFiberEquiv f).sum_comp w
  simpa only [← Finset.univ_sigma_univ, Finset.sum_sigma, Fin.sum_univ_three, add_assoc,
    Equiv.sigmaFiberEquiv_apply] using h

private theorem split_row_gram {I J : Type*} [Fintype I] (f : I → Fin 3) (X : Matrix J I ℂ) :
    colsAt X f 0*(colsAt X f 0)ᴴ + colsAt X f 1*(colsAt X f 1)ᴴ +
      colsAt X f 2*(colsAt X f 2)ᴴ = X*Xᴴ := by
  ext i j
  exact sum_three_fibers f (fun p ↦ X i p * star (X j p))

private theorem split_column_gram {I J : Type*} [Fintype I] (f : I → Fin 3) (X : Matrix I J ℂ) :
    (rowsAt X f 0)ᴴ*rowsAt X f 0 + (rowsAt X f 1)ᴴ*rowsAt X f 1 +
      (rowsAt X f 2)ᴴ*rowsAt X f 2 = Xᴴ*X := by
  simpa only [colsAt, ← conjTranspose_submatrix, conjTranspose_conjTranspose] using split_row_gram f Xᴴ

private theorem output_compressed_row_gram {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Mat I) (E : Matrix I (Fin 2) ℂ) (hE : Eᴴ*E=1) {d : ℝ} (hd : 0 < d) (hfit : ‖M‖ < d) :
    (((d^2 : ℝ):ℂ) • (1 : Mat (Fin 2))-(Eᴴ*M)*(Eᴴ*M)ᴴ).PosDef := by
  have hfull := (norm_lt_iff_posDef_complex_gram Mᴴ d hd).mp
    (by simpa only [l2_opNorm_conjTranspose] using hfit)
  rw [conjTranspose_conjTranspose] at hfull
  have hi : Function.Injective E.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec,hE,one_mulVec] using congrArg Eᴴ.mulVec h
  have h := hfull.conjTranspose_mul_mul_same hi
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hE] at h
  simpa only [Complex.ofReal_pow,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc] using h

private theorem selected_output_rows {I L M : Type*} [Fintype I] [DecidableEq I]
    [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (O : Matrix I (L ⊕ M) ℂ) (J : Matrix (L ⊕ M) (Fin 2) ℂ)
    (hO : Oᴴ*O=1) (b z₀ z₁ : ℂ)
    (hJ : diagonal (Sum.elim (fun _ : L ↦ star (z₀-b)) (fun _ : M ↦ star (z₁-b)))*J =
      J*diagonal ![star (z₀-b),star (z₁-b)]) :
    (O*J)ᴴ*(b • (1 : Mat I)+O*hallSiteOffsets (L := L) (R := M) (z₀-b) (z₁-b)*Oᴴ) =
      diagonal ![z₀,z₁]*(O*J)ᴴ := by
  let S := hallSiteOffsets (L := L) (R := M) (z₀-b) (z₁-b)
  have hS : (diagonal (Sum.elim (fun _ : L ↦ star (z₀-b)) (fun _ : M ↦ star (z₁-b))))ᴴ=S := by
    ext (i|i) (j|j) <;> simp [S,hallSiteOffsets,diagonal_apply,Matrix.one_apply]
    all_goals by_cases h : i=j <;> simp_all [eq_comm]
  have hZ : (diagonal ![star (z₀-b),star (z₁-b)])ᴴ=diagonal ![z₀-b,z₁-b] := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    fin_cases i <;> simp
  have he := congrArg Matrix.conjTranspose hJ
  rw [conjTranspose_mul,conjTranspose_mul,hS,hZ] at he
  have hz : b • (1 : Mat (Fin 2))+diagonal ![z₀-b,z₁-b]=diagonal ![z₀,z₁] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change (O*J)ᴴ*(b • (1 : Mat I)+O*S*Oᴴ)=_
  rw [conjTranspose_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    ← Matrix.mul_assoc _ _ Oᴴ,← Matrix.mul_assoc _ O S,Matrix.mul_assoc Jᴴ Oᴴ O,hO,
    Matrix.mul_one,he,← hz,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc]

private theorem scalar_rows_from_physical_frame {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (f : I → Fin 3) (d : ℝ) (z : Fin 2 → ℂ) (s t : ℂ) (E : Matrix I (Fin 2) ℂ)
    (B : Mat I) (hE : Eᴴ*E=1) (hB : Eᴴ*B=diagonal z*Eᴴ)
    (hd : 0 < d) (hz : ∀ i, ‖z i‖=d)
    (hfar : ‖z 0‖ ≤ ‖z 0-s‖) (hrank : (rowsAt E f 2).rank ≤ 1)
    (hfit : ‖B-diagonal (![0,s,t] ∘ f)‖ < d) :
    ∃ U : unitaryGroup (Unit ⊕ Fin 2) ℂ, let R := tiedScalarRowResidual z s t U.val.toCols₂
      (((d^2 : ℝ):ℂ) • (1 : Mat (Fin 2))-R*Rᴴ).PosDef := by
  let X := Eᴴ*(B-diagonal (![0,s,t] ∘ f))
  have HX := output_compressed_row_gram _ E hE hd hfit
  change (((d^2 : ℝ):ℂ) • (1 : Mat (Fin 2))-X*Xᴴ).PosDef at HX
  have pieces (j : Fin 3) : colsAt X f j =
      diagonal z*(rowsAt E f j)ᴴ-(![0,s,t] j) • (rowsAt E f j)ᴴ := by
    dsimp only [X]
    rw [Matrix.mul_sub,hB]
    ext i p
    simp [colsAt,rowsAt,Matrix.submatrix_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.conjTranspose_apply,Function.comp_apply,p.property,mul_comm]
  apply exists_scalar_tied_rows_of_blocks z s t hz (rowsAt E f 0) (rowsAt E f 1) (rowsAt E f 2)
    ((split_column_gram f E).trans hE) ((rank_conjTranspose_mul_self _).le.trans hrank) hfar
  dsimp only
  rw [← split_row_gram f X,pieces 0,pieces 1,pieces 2] at HX
  simpa only [show (![0,s,t] : Fin 3 → ℂ) 2=t from rfl,Matrix.cons_val_zero,Matrix.cons_val_one,
    zero_smul,sub_zero] using HX

private theorem scalar_rows_of_labeled_fit {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (f g : I → Fin 3) (hg : Function.Surjective g)
    (hsize : Fintype.card (rFiber f 2) < Fintype.card (rFiber g 1) + Fintype.card (rFiber g 2))
    (d : ℝ) (b z₀ z₁ s t : ℂ) (hd : 0 < d) (hz₀ : ‖z₀‖=d) (hz₁ : ‖z₁‖=d)
    (hfar : d ≤ ‖z₀-s‖)
    (hfit : orbitDist (diagonal (![0,s,t] ∘ f)) (diagonal (![b,z₀,z₁] ∘ g)) < d) :
    ∃ U : unitaryGroup (Unit ⊕ Fin 2) ℂ, let R := tiedScalarRowResidual ![z₀,z₁] s t U.val.toCols₂
      (((d^2 : ℝ):ℂ) • (1 : Mat (Fin 2))-R*Rᴴ).PosDef := by
  let _ : Nonempty (rFiber g 1) := by obtain ⟨l,hl⟩ := hg 1; exact ⟨⟨l,hl⟩⟩
  let _ : Nonempty (rFiber g 2) := by obtain ⟨l,hl⟩ := hg 2; exact ⟨⟨l,hl⟩⟩
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (diagonal (![0,s,t] ∘ f)) (diagonal (![b,z₀,z₁] ∘ g))
  obtain ⟨_,O,_,hO,_,hB⟩ := hall_core_physical_operators ![0,s,t] ![b,z₀,z₁] f g W
  let B := W.valᴴ*diagonal (![b,z₀,z₁] ∘ g)*W.val
  have hB' : B=b • 1+O*hallSiteOffsets (L := rFiber g 1) (R := rFiber g 2) (z₀-b) (z₁-b)*Oᴴ := hB
  obtain ⟨J,hJ,hz,hsmall⟩ := exists_tied_fiber_pair (rowsAt O f 2) hsize (star (z₀-b)) (star (z₁-b))
  let E := O*J
  have hE : Eᴴ*E=1 := by
    change (O*J)ᴴ*(O*J)=1
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Oᴴ,hO,Matrix.one_mul,hJ]
  have hEB : Eᴴ*B=diagonal ![z₀,z₁]*Eᴴ := by
    rw [hB']
    exact selected_output_rows O J hO b z₀ z₁ hz
  have hnorm : ‖B-diagonal (![0,s,t] ∘ f)‖ < d :=
    (norm_sub_rev _ _).trans_lt (hW ▸ hfit)
  apply scalar_rows_from_physical_frame f d ![z₀,z₁] s t E B hE hEB hd _ _ _ hnorm
  · intro p
    fin_cases p
    · exact hz₀
    · exact hz₁
  · exact hz₀.le.trans hfar
  · exact hsmall

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Positive Hall excess lets a strict weighted fit yield a scalar unitary
whose two tied output rows have strict Gram bound at the original radius. -/
theorem weighted_shared_row_scalar_rows (k : ℕ) [NeZero k] (f g : I → Fin 3)
    (_hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (d : ℝ) (b e₀ e₁ s t : ℂ) (hd : 0<d) (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1)
    (hfar : d ≤ ‖(d : ℂ)*e₀-s‖)
    (hfit : orbitDist (amplify k (diagonal (![0,s,t] ∘ f)))
      (amplify k (diagonal (![b,(d : ℂ)*e₀,(d : ℂ)*e₁] ∘ g))) < d) :
    ∃ U : unitaryGroup (Unit ⊕ Fin 2) ℂ, let R := tiedScalarRowResidual ![(d : ℂ)*e₀,(d : ℂ)*e₁] s t U.val.toCols₂
      (((d^2 : ℝ):ℂ) • (1 : Mat (Fin 2))-R*Rᴴ).PosDef := by
  let F : I × Fin k → Fin 3 := f ∘ Prod.fst
  let G : I × Fin k → Fin 3 := g ∘ Prod.fst
  have surG : Function.Surjective G := by
    intro j
    obtain ⟨i,hi⟩ := hg j
    exact ⟨(i,0),hi⟩
  have hc : Fintype.card (rFiber f 2) < Fintype.card (rFiber g 1)+Fintype.card (rFiber g 2) := by
    have h := three_fiber_card_sum g
    dsimp only [rFiber]
    omega
  have hsize : Fintype.card (rFiber F 2) < Fintype.card (rFiber G 1)+Fintype.card (rFiber G 2) := by
    simpa only [rFiber,F,G,weighted_count_fiber_copies,← Nat.add_mul] using
      Nat.mul_lt_mul_of_pos_right hc (NeZero.pos k)
  have hz (e : ℂ) (he : ‖e‖=1) : ‖(d : ℂ)*e‖=d := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,he,mul_one]
  apply scalar_rows_of_labeled_fit F G surG hsize d b ((d : ℂ)*e₀) ((d : ℂ)*e₁) s t hd
    (hz e₀ he₀) (hz e₁ he₁) hfar
  simpa only [amplify_diagonal,F,G,Function.comp_def] using hfit

/-- Moving the tied sites out on their two rays eventually yields a full
scalar triple fit below the new radius. -/
theorem weighted_shared_row_eventual_scalar_fit (k : ℕ) [NeZero k] (f g : I → Fin 3)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (d : ℝ) (b e₀ e₁ s t : ℂ) (hd : 0<d) (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1)
    (hfar : d ≤ ‖(d : ℂ)*e₀-s‖)
    (hfit : orbitDist (amplify k (diagonal (![0,s,t] ∘ f)))
      (amplify k (diagonal (![b,(d : ℂ)*e₀,(d : ℂ)*e₁] ∘ g))) < d) :
    ∀ᶠ r : ℝ in atTop, orbitDist (diagonal ![0,s,t]) (diagonal ![b,(r : ℂ)*e₀,(r : ℂ)*e₁]) < r := by
  obtain ⟨U,hU⟩ := weighted_shared_row_scalar_rows k f g hf hg hdef d b e₀ e₁ s t hd he₀ he₁ hfar hfit
  let e : Fin 2 → ℂ := ![e₀,e₁]
  have he (i : Fin 2) : ‖e i‖=1 := by fin_cases i <;> assumption
  have hz : (d : ℂ) • e = ![(d : ℂ)*e₀,(d : ℂ)*e₁] := by funext i; fin_cases i <;> rfl
  have h := eventually_scalar_strict_of_tied_rows e s t b hd he U (by rwa [hz])
  filter_upwards [h] with r hr
  apply strict_orbitDist_of_scalar_shared_block ![0,s,t] ![b,(r : ℂ)*e₀,(r : ℂ)*e₁]
    (Equiv.refl _) (Equiv.refl _) r e₀ e₁ (by simp) (by simp) r (star U)
  simpa [e,star_eq_conjTranspose] using hr

end UnitaryOrbitAmplification
