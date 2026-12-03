/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.GramDescentStep
public import AmplificationProof.HallCoreCompletion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Equal-size compression of a deficient Hall core -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {Ω I J K : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
private theorem gram_image {L : Matrix I J ℂ} (hL : Lᴴ*L=1) (X : Matrix J K ℂ) :
    (L*X)ᴴ*(L*X)=Xᴴ*X := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul]

omit [DecidableEq I] in
private theorem injective_of_column_gram {L : Matrix I J ℂ} (hL : Lᴴ*L=1) :
    Function.Injective (toEuclideanLin L) := by
  intro x y h
  have hh := congrArg (fun z : EuclideanSpace ℂ I ↦ Lᴴ *ᵥ z.ofLp) h
  change Lᴴ *ᵥ (L *ᵥ x.ofLp) = Lᴴ *ᵥ (L *ᵥ y.ofLp) at hh
  simp only [mulVec_mulVec, hL, one_mulVec] at hh
  exact congrArg (toLp 2) hh

omit [DecidableEq I] [Fintype K] [DecidableEq K] in
private theorem projection_fixes_columns (L : Matrix I J ℂ) (hL : Lᴴ*L=1) (X : Matrix I K ℂ)
    (hX : ∀ i, toLp 2 (X.col i) ∈ (toEuclideanLin L).range) : L*(Lᴴ*X)=X := by
  apply Matrix.ext_col
  intro i
  obtain ⟨y,hy⟩ := hX i
  have hh : L *ᵥ y.ofLp = X.col i := congrArg WithLp.ofLp hy
  change L *ᵥ (Lᴴ *ᵥ X.col i) = X.col i
  rw [← hh, mulVec_mulVec y.ofLp Lᴴ L, hL, one_mulVec]

private theorem extend_subspace_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (S : Submodule ℂ V) (m : ℕ)
    (hs : Module.finrank ℂ S ≤ m) (hv : m ≤ Module.finrank ℂ V) :
    ∃ T : Submodule ℂ V, S ≤ T ∧ Module.finrank ℂ T = m := by
  induction m, hs using Nat.le_induction with
  | base => exact ⟨S, le_rfl, rfl⟩
  | succ n hn ih =>
    obtain ⟨T,hST,hT⟩ := ih (by omega)
    have hne : T ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hT
      omega
    obtain ⟨v,hv'⟩ : ∃ v, v ∉ T := by
      by_contra! hall
      exact hne (eq_top_iff.mpr (fun v _ ↦ hall v))
    exact ⟨T ⊔ Submodule.span ℂ {v}, hST.trans le_sup_left,
      (Submodule.finrank_sup_span_singleton hv').trans (by rw [hT])⟩

omit [DecidableEq I] in
/-- A matrix with h columns factors through an orthonormal h-frame in the
same physical site whenever the site has at least h coordinates. -/
theorem hall_cover_columns_by_frame (h : ℕ) (hI : h ≤ Fintype.card I) (X : Matrix I (Fin h) ℂ) :
    ∃ V : Matrix I (Fin h) ℂ, Vᴴ*V=1 ∧ V*(Vᴴ*X)=X := by
  let S := (toEuclideanLin X).range
  have hs : Module.finrank ℂ S ≤ h := by
    simpa using (toEuclideanLin X).finrank_range_le
  have hi : h ≤ Module.finrank ℂ (EuclideanSpace ℂ I) := by simpa using hI
  obtain ⟨T,hst,ht⟩ := extend_subspace_finrank S h hs hi
  obtain ⟨V,hV,_,hspan⟩ := exists_subspace_frame T h ht
  refine ⟨V,hV,projection_fixes_columns V hV X fun i ↦ ?_⟩
  have hm : toLp 2 (X.col i) ∈ S := by
    refine ⟨toLp 2 (Pi.single i 1), ?_⟩
    change toLp 2 (X *ᵥ Pi.single i 1) = toLp 2 (X.col i)
    rw [mulVec_single_one]
  obtain ⟨y,hy⟩ := hspan _ (hst hm)
  exact ⟨toLp 2 y, congrArg (toLp 2) hy⟩

omit [DecidableEq Ω] in
/-- An excess of h in the summed dimensions of two isometric ranges supplies
h common orthonormal physical directions, expressed in both source frames. -/
theorem hall_common_isometric_columns (h : ℕ) (P : Matrix Ω I ℂ) (Q : Matrix Ω J ℂ)
    (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1) (hd : Fintype.card Ω + h ≤ Fintype.card I + Fintype.card J) :
    ∃ (X : Matrix I (Fin h) ℂ) (Y : Matrix J (Fin h) ℂ),
      Xᴴ*X=1 ∧ Yᴴ*Y=1 ∧ P*X=Q*Y := by
  let S := (toEuclideanLin P).range
  let T := (toEuclideanLin Q).range
  have hs : Module.finrank ℂ S = Fintype.card I := by
    rw [show S = (toEuclideanLin P).range from rfl, LinearMap.finrank_range_of_inj
      (injective_of_column_gram hp), finrank_euclideanSpace]
  have ht : Module.finrank ℂ T = Fintype.card J := by
    rw [show T = (toEuclideanLin Q).range from rfl, LinearMap.finrank_range_of_inj
      (injective_of_column_gram hq), finrank_euclideanSpace]
  let U := S ⊓ T
  have hdim : h ≤ Module.finrank ℂ U := by
    have hst := S.finrank_sup_add_finrank_inf_eq T
    have hub := Submodule.finrank_le (S ⊔ T)
    rw [finrank_euclideanSpace] at hub
    rw [hs,ht] at hst
    change h ≤ Module.finrank ℂ (S ⊓ T : Submodule ℂ (EuclideanSpace ℂ Ω))
    omega
  let B := stdOrthonormalBasis ℂ U
  let f (i : Fin h) : U := B (Fin.castLE hdim i)
  let Z : Matrix Ω (Fin h) ℂ := Matrix.of fun i j ↦ (f j).val.ofLp i
  have hz : Zᴴ*Z=1 := by
    have ho : Orthonormal ℂ f := B.orthonormal.comp _ (Fin.castLE_injective hdim)
    ext i j
    have hc : ⟪(f i).val,(f j).val⟫_ℂ = if i=j then 1 else 0 := orthonormal_iff_ite.mp ho i j
    simpa [Z, mul_apply, conjTranspose_apply, one_apply, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm] using hc
  have hP := projection_fixes_columns P hp Z (fun i ↦ (show (f i).val ∈ S ⊓ T from (f i).property).1)
  have hQ := projection_fixes_columns Q hq Z (fun i ↦ (show (f i).val ∈ S ⊓ T from (f i).property).2)
  refine ⟨Pᴴ*Z,Qᴴ*Z,?_,?_,hP.trans hQ.symm⟩
  · rw [← gram_image hp, hP,hz]
  · rw [← gram_image hq, hQ,hz]

omit [DecidableEq I] [DecidableEq J] in
private theorem split_frame_cover (h : ℕ) (hi : h ≤ Fintype.card I) (hj : h ≤ Fintype.card J)
    (X : Matrix (I ⊕ J) (Fin h) ℂ) :
    ∃ (E₀ : Matrix I (Fin h) ℂ) (E₁ : Matrix J (Fin h) ℂ),
      E₀ᴴ*E₀=1 ∧ E₁ᴴ*E₁=1 ∧
        let E := fromBlocks E₀ 0 0 E₁
        E*(Eᴴ*X)=X := by
  obtain ⟨E₀,h₀,hx₀⟩ := hall_cover_columns_by_frame h hi X.toRows₁
  obtain ⟨E₁,h₁,hx₁⟩ := hall_cover_columns_by_frame h hj X.toRows₂
  let E := fromBlocks E₀ 0 0 E₁
  refine ⟨E₀,E₁,h₀,h₁,?_⟩
  change E*(Eᴴ*X)=X
  calc
    _ = E*(Eᴴ*fromRows X.toRows₁ X.toRows₂) := by rw [fromRows_toRows]
    _ = fromRows (E₀*(E₀ᴴ*X.toRows₁)) (E₁*(E₁ᴴ*X.toRows₂)) := by
      simp only [E, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_mul_fromRows,
        Matrix.zero_mul, add_zero, zero_add]
    _ = X := by rw [hx₀,hx₁,fromRows_toRows]

private theorem cross_gram_defect (P : Matrix Ω I ℂ) (Q : Matrix Ω J ℂ)
    (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1) : (1-(Qᴴ*P)ᴴ*(Qᴴ*P)).PosSemidef := by
  let R := 1-Q*Qᴴ
  have hR : Rᴴ=R := by simp [R]
  have hQ : (Q*Qᴴ)*(Q*Qᴴ) = Q*Qᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hq, Matrix.one_mul]
  have he : R*R=R := by
    change (1-Q*Qᴴ)*(1-Q*Qᴴ)=1-Q*Qᴴ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ, sub_self, sub_zero]
  have hval : (R*P)ᴴ*(R*P) = 1-(Qᴴ*P)ᴴ*(Qᴴ*P) := by
    calc
      _ = Pᴴ*(R*R)*P := by simp only [conjTranspose_mul,hR,Matrix.mul_assoc]
      _ = _ := by
        rw [he]
        simp only [R,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hp,conjTranspose_mul,
          conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [← hval]
  exact posSemidef_conjTranspose_mul_self _

variable {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- With excess dimension h, the four retained sites can each be restricted to
h coordinates. The physical cross Gram is a contraction with h exact isometric
directions after this simultaneous restriction. -/
theorem hall_core_compress_equal_sites (h : ℕ) (P : Matrix Ω (A ⊕ B) ℂ)
    (Q : Matrix Ω (C ⊕ D) ℂ) (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1)
    (hd : Fintype.card Ω + h ≤ Fintype.card (A ⊕ B) + Fintype.card (C ⊕ D))
    (ha : h ≤ Fintype.card A) (hb : h ≤ Fintype.card B)
    (hc : h ≤ Fintype.card C) (hf : h ≤ Fintype.card D) :
    ∃ (E₀ : Matrix A (Fin h) ℂ) (E₁ : Matrix B (Fin h) ℂ)
      (F₀ : Matrix C (Fin h) ℂ) (F₁ : Matrix D (Fin h) ℂ),
      E₀ᴴ*E₀=1 ∧ E₁ᴴ*E₁=1 ∧ F₀ᴴ*F₀=1 ∧ F₁ᴴ*F₁=1 ∧
      let W := (Q*fromBlocks F₀ 0 0 F₁)ᴴ * (P*fromBlocks E₀ 0 0 E₁)
      (1-Wᴴ*W).PosSemidef ∧ ∃ X : Matrix (Fin h ⊕ Fin h) (Fin h) ℂ,
        Xᴴ*X=1 ∧ (1-Wᴴ*W)*X=0 := by
  obtain ⟨X,Y,hX,_,hXY⟩ := hall_common_isometric_columns h P Q hp hq hd
  obtain ⟨E₀,E₁,he₀,he₁,hEX⟩ := split_frame_cover h ha hb X
  obtain ⟨F₀,F₁,hf₀,hf₁,hFY⟩ := split_frame_cover h hc hf Y
  let E := fromBlocks E₀ 0 0 E₁
  let F := fromBlocks F₀ 0 0 F₁
  let M := P*E
  let N := Q*F
  let U := Eᴴ*X
  let V := Fᴴ*Y
  have hE : Eᴴ*E=1 := by simp [E,fromBlocks_conjTranspose,fromBlocks_multiply,he₀,he₁,fromBlocks_one]
  have hF : Fᴴ*F=1 := by simp [F,fromBlocks_conjTranspose,fromBlocks_multiply,hf₀,hf₁,fromBlocks_one]
  have hM : Mᴴ*M=1 := (gram_image hp E).trans hE
  have hN : Nᴴ*N=1 := (gram_image hq F).trans hF
  have hEU : E*U=X := hEX
  have hFV : F*V=Y := hFY
  have hU : Uᴴ*U=1 := by rw [← gram_image hE,hEU,hX]
  have hMV : M*U=N*V := by
    change (P*E)*U=(Q*F)*V
    rw [Matrix.mul_assoc,hEU,Matrix.mul_assoc,hFV,hXY]
  have hit : (Nᴴ*M)*U = V := by
    rw [Matrix.mul_assoc,hMV,← Matrix.mul_assoc,hN,Matrix.one_mul]
  have back : (Nᴴ*M)ᴴ*V=U := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← hMV,
      ← Matrix.mul_assoc,hM,Matrix.one_mul]
  refine ⟨E₀,E₁,F₀,F₁,he₀,he₁,hf₀,hf₁,cross_gram_defect M N hM hN,U,hU,?_⟩
  change (1-(Nᴴ*M)ᴴ*(Nᴴ*M))*U=0
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hit,back,sub_self]

/-- The four simultaneous site restrictions are the retained corner of an
actual unitary on three equal h-dimensional sites. -/
theorem hall_core_extract_unitary (h : ℕ) (P : Matrix Ω (A ⊕ B) ℂ) (Q : Matrix Ω (C ⊕ D) ℂ)
    (hp : Pᴴ*P=1) (hq : Qᴴ*Q=1)
    (hd : Fintype.card Ω + h ≤ Fintype.card (A ⊕ B) + Fintype.card (C ⊕ D))
    (ha : h ≤ Fintype.card A) (hb : h ≤ Fintype.card B)
    (hc : h ≤ Fintype.card C) (hf : h ≤ Fintype.card D) :
    ∃ (E₀ : Matrix A (Fin h) ℂ) (E₁ : Matrix B (Fin h) ℂ)
      (F₀ : Matrix C (Fin h) ℂ) (F₁ : Matrix D (Fin h) ℂ)
      (W : unitaryGroup (Fin h ⊕ (Fin h ⊕ Fin h)) ℂ),
      E₀ᴴ*E₀=1 ∧ E₁ᴴ*E₁=1 ∧ F₀ᴴ*F₀=1 ∧ F₁ᴴ*F₁=1 ∧
      W.val.toBlocks₂₂ = (Q*fromBlocks F₀ 0 0 F₁)ᴴ * (P*fromBlocks E₀ 0 0 E₁) := by
  obtain ⟨E₀,E₁,F₀,F₁,h₀,h₁,h₂,h₃,hD,X,hX,hker⟩ :=
    hall_core_compress_equal_sites h P Q hp hq hd ha hb hc hf
  obtain ⟨W,hW⟩ := exists_hall_core_completion _ hD X hX hker
  exact ⟨E₀,E₁,F₀,F₁,W,h₀,h₁,h₂,h₃,hW⟩

end UnitaryOrbitAmplification
