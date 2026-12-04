/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AmplificationProof.RadicalFourPencilEntries
public import AmplificationProof.InertiaComparison
public import AmplificationProof.IsolatedPairOpening

/-! # Two strictly negative directions of the shifted four-site pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.RadicalFourExample

open Matrix RadicalFourArithmetic
open scoped MatrixOrder ComplexOrder

private theorem negative_plane_bound {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (M : Matrix I I ℂ) (hM : M.IsHermitian)
    (V : Matrix I J ℂ) (neg : (-(Vᴴ*M*V)).PosDef) : Fintype.card J≤negativeCount M := by
  classical
  let U := hM.eigenvectorUnitary.val
  let L := Uᴴ*V
  let d := hM.eigenvalues
  let D := diagonal (fun i ↦ (d i:ℂ))
  let f := (LinearMap.funLeft ℂ ℂ (Subtype.val : {i // d i<0} → I)).comp L.mulVecLin
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    by_contra nx
    let y := L *ᵥ x
    have vanished (i) (hi : d i<0) : y i=0 := congrFun hx ⟨i,hi⟩
    have term (i : I) : 0≤(star (y i)*((d i:ℂ)*y i)).re := by
      by_cases hi : d i<0
      · simp [vanished i hi]
      · rw [show star (y i)*((d i:ℂ)*y i)=(d i:ℂ)*(star (y i)*y i) by ring,
          Complex.re_ofReal_mul,Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
        exact mul_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)
    have pos : 0≤(star y ⬝ᵥ (D *ᵥ y)).re := by
      simp only [D,dotProduct,mulVec_diagonal,Pi.star_apply,Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ term i
    have he : Vᴴ*M*V=Lᴴ*D*L := by
      rw [show M=U*D*Uᴴ from hM.spectral_theorem]
      simp only [L,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    have hn := (Complex.pos_iff.mp (neg.dotProduct_mulVec_pos nx)).1
    rw [he,neg_mulVec,dotProduct_neg,Complex.neg_re,←mulVec_mulVec,←mulVec_mulVec,
      dotProduct_mulVec] at hn
    have hstar : star x ᵥ* Lᴴ=star y := by simp only [y,star_mulVec]
    rw [hstar] at hn
    change 0< -(star y ⬝ᵥ (D *ᵥ y)).re at hn
    linarith only [hn,pos]
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rw [negativeCount,hM.roots_charpoly_eq_eigenvalues,Multiset.countP_map]
  change Fintype.card J≤(Finset.univ.filter fun i ↦ d i<0).card
  simpa only [Module.finrank_pi,Fintype.card_subtype] using dim

private abbrev Pair := Four × Four
private def site (i : Two) : Four := if i=0 then 1 else 3

private def probe {R : Type*} [Ring R] (x : Pair → R) (i : Two) : R :=
  let v := x (1,site i)+2*x (2,site i)+x (3,site i)
  if i=0 then v else -v

private def columns : Matrix Pair Two ℂ := fun p i ↦
  let v := (![0,1,2,1] : Four → ℂ) p.1
  if p.2=site i then (if i=0 then v else -v) else 0

private def rawRestricted (i j : Two) : Qr :=
  probe (fun p ↦ probe (fun q ↦ rawShiftedOutput p q) j) i

private noncomputable def ev : Qr →+* ℂ := Complex.ofRealHom.comp (atSqrt radicand)

private theorem sum_columns (x : Pair → ℂ) (i : Two) :
    (∑ p,columns p i*x p)=probe x i := by
  fin_cases i <;>
    simp [columns,probe,site,Fintype.sum_prod_type,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem star_columns (p : Pair) (i : Two) : star (columns p i)=columns p i := by
  unfold columns
  split_ifs <;> rcases p with ⟨m,n⟩ <;> fin_cases m <;> norm_num

private theorem ev_probe (x : Pair → Qr) (i : Two) :
    probe (fun p ↦ ev (x p)) i=ev (probe x i) := by
  have two : ev (2:Qr)=2 := by
    change ev ((2:ℕ):Qr)=_
    rw [map_natCast]
    norm_num
  by_cases h : i=0 <;> simp [h,probe,two]

private noncomputable def restricted : Matrix Two Two ℂ :=
  fun i j ↦ ev (rawRestricted i j)

private theorem restriction :
    (columns : Matrix Pair Two ℂ)ᴴ * shiftedOutputForm * columns=restricted := by
  ext i j
  rw [Matrix.mul_assoc]
  change (∑ p,star (columns p i)*(∑ q,shiftedOutputForm p q*columns q j))=_
  simp only [star_columns]
  have eq (p : Pair) : (∑ q,shiftedOutputForm p q*columns q j)=
      ev (probe (fun q ↦ rawShiftedOutput p q) j) := by
    rw [←ev_probe,←sum_columns]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  simp only [eq,sum_columns,ev_probe]
  rfl

private def fraction (a : ℚ) : Qr := ⟨a,0⟩

private theorem restriction_intervals :
    atSqrt radicand (rawRestricted 0 0)< -1/10 ∧
    atSqrt radicand (rawRestricted 1 1)< -1/100 ∧
    -(3/100)<atSqrt radicand (rawRestricted 0 1) ∧ atSqrt radicand (rawRestricted 0 1)<3/100 := by
  have frac (a : ℚ) : atSqrt radicand (fraction a)=(a:ℝ) := by simp [fraction]
  have h₀ : Positive radicand (fraction (-1/10)-rawRestricted 0 0) := by decide +kernel
  have h₁ : Positive radicand (fraction (-1/100)-rawRestricted 1 1) := by decide +kernel
  have h₂ : Positive radicand (rawRestricted 0 1-fraction (-3/100)) := by decide +kernel
  have h₃ : Positive radicand (fraction (3/100)-rawRestricted 0 1) := by decide +kernel
  rw [←atSqrt_lt_iff,frac] at h₀ h₁ h₂ h₃
  norm_num at h₀ h₁ h₂ h₃ ⊢
  exact ⟨h₀,h₁,h₂,h₃⟩

/-- The columns supported on the first and third nonzero sites restrict the
shifted output pencil to a strictly negative two-dimensional form. -/
theorem shiftedOutput_two_negatives (hHerm : shiftedOutputForm.IsHermitian) :
    2≤negativeCount shiftedOutputForm := by
  let d (i j : Two) := atSqrt radicand (rawRestricted i j)
  have realEntry (i j : Two) : restricted i j=(d i j:ℂ) := rfl
  have hR : restricted.IsHermitian := restriction ▸ isHermitian_conjTranspose_mul_mul columns hHerm
  have sym : d 1 0=d 0 1 := by
    simpa only [realEntry,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_re]
      using congrArg Complex.re (hR.apply 0 1)
  have bounds : d 0 0< -1/10 ∧ d 1 1< -1/100 ∧ -(3/100)<d 0 1 ∧ d 0 1<3/100 :=
    restriction_intervals
  have pos : (-restricted).PosDef := by
    apply two_spectator_posDef_of_trace_det _ hR.neg
    · simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two,Matrix.neg_apply,realEntry,
        Complex.add_re,Complex.neg_re,Complex.ofReal_re]
      linarith [bounds.1,bounds.2.1]
    · rw [Matrix.det_fin_two]
      simp only [Matrix.neg_apply,realEntry,neg_mul_neg,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,sym]
      nlinarith only [bounds.1,bounds.2.1,
        mul_pos (sub_pos.mpr bounds.2.2.1) (sub_pos.mpr bounds.2.2.2),
        mul_pos (sub_pos.mpr bounds.1) (sub_pos.mpr bounds.2.1)]
  have h := negative_plane_bound shiftedOutputForm hHerm columns (restriction ▸ pos)
  simpa using h

end UnitaryOrbitAmplification.RadicalFourExample
