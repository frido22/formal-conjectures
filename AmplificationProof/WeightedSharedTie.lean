/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SharedTieDescent
public import AmplificationProof.ClusterIsolation
public import AmplificationProof.WeightedHallCounts

/-! # A shared tight row with unequal spectral multiplicities -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {K M N : Type*} [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N]

private theorem relabel_strict {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] (a b : I → ℂ) (l r : J ≃ I) {d : ℝ}
    (hfit : orbitDist (diagonal a) (diagonal b) < d) :
    orbitDist (diagonal (a ∘ l)) (diagonal (b ∘ r)) < d := by
  obtain ⟨U,hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
  let V := reindexUnitaryTrial r l U
  let C := spectralResidual a b U.val
  have hsub : spectralResidual (a ∘ l) (b ∘ r) V.val = C.submatrix r l := rfl
  have hnorm : ‖C.submatrix r l‖ = ‖C‖ := by
    have h := l2_opNorm_conjTranspose_mul_self (C.submatrix r l)
    rw [conjTranspose_submatrix, submatrix_mul_equiv] at h
    have hn : ‖(Cᴴ*C).submatrix l l‖ = ‖Cᴴ*C‖ := StarAlgEquiv.norm_map (reindexStarAlgEquiv l.symm) _
    rw [hn,l2_opNorm_conjTranspose_mul_self] at h
    nlinarith [norm_nonneg C,norm_nonneg (C.submatrix r l)]
  have hb := orbitDist_le (diagonal (a ∘ l)) (diagonal (b ∘ r)) V
  rw [← norm_intertwiner, ← spectralResidual_eq, hsub, hnorm] at hb
  rw [hU, ← norm_intertwiner, ← spectralResidual_eq] at hfit
  exact hb.trans_lt hfit

private theorem join_strict_matches {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] (a b : I → ℂ) (v w : J → ℂ) {d : ℝ} (hd : 0 < d)
    (hfit : orbitDist (diagonal a) (diagonal b) < d) (hm : ∀ j, ‖w j-v j‖ < d) :
    orbitDist (diagonal (Sum.elim a v)) (diagonal (Sum.elim b w)) < d := by
  obtain ⟨U,hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
  have hZ : fromBlocks U.val 0 0 (1 : Mat J) ∈ unitaryGroup (I ⊕ J) ℂ := by
    apply mem_unitaryGroup_iff'.mpr
    change (fromBlocks U.val 0 0 (1 : Mat J))ᴴ * _ = _
    rw [fromBlocks_conjTranspose,fromBlocks_multiply]
    simp [show U.valᴴ*U.val=1 from U.property.1,fromBlocks_one]
  let Z : unitaryGroup (I ⊕ J) ℂ := ⟨_,hZ⟩
  have hb := orbitDist_le (diagonal (Sum.elim a v)) (diagonal (Sum.elim b w)) Z
  rw [← norm_intertwiner, ← fromBlocks_diagonal, ← fromBlocks_diagonal] at hb
  change _ ≤ ‖fromBlocks (diagonal b) 0 0 (diagonal w) * fromBlocks U.val 0 0 (1 : Mat J) -
    fromBlocks U.val 0 0 (1 : Mat J) * fromBlocks (diagonal a) 0 0 (diagonal v)‖ at hb
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add, sub_eq_add_neg, fromBlocks_neg, neg_zero, fromBlocks_add, norm_cluster_blocks] at hb
  simp only [fromBlocks_diagonal] at hb
  apply hb.trans_lt
  apply max_lt
  · rw [hU, ← norm_intertwiner] at hfit
    simpa only [sub_eq_add_neg] using hfit
  · rw [← sub_eq_add_neg, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_lt_iff hd).mpr hm

private abbrev fiberCount {I : Type*} [Fintype I] (f : I → Fin 3) (j : Fin 3) :=
  Fintype.card {i // f i=j}

/-- Fiber multiplicities add when two labeled lists are concatenated. -/
theorem weighted_fiber_count_sum {I J : Type*} [Fintype I] [Fintype J] (f : I → Fin 3) (g : J → Fin 3) (j) :
    Fintype.card {i // Sum.elim f g i = j} =
    Fintype.card {i // f i = j} + Fintype.card {i // g i = j} := by
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.subtypeSum (p := fun i ↦ Sum.elim f g i = j))

private theorem count_copies (q : ℕ) (j : Fin 3) :
    fiberCount (Prod.fst : Fin 3 × Fin q → Fin 3) j = q := by
  let e : {i : Fin 3 × Fin q // i.1=j} ≃ Fin q :=
    ⟨fun i ↦ i.1.2,fun l ↦ ⟨(j,l),rfl⟩,by rintro ⟨⟨i,l⟩,rfl⟩; rfl,fun _ ↦ rfl⟩
  simpa using Fintype.card_congr e

private theorem fiber_relabel {I J : Type*} [Fintype I] [Fintype J] (f : I → Fin 3) (g : J → Fin 3)
    (h : ∀ j, fiberCount f j=fiberCount g j) : ∃ e : I ≃ J, g ∘ e = f := by
  classical
  let ef (j : Fin 3) := Fintype.equivOfCardEq (h j)
  exact ⟨Equiv.ofFiberEquiv ef,funext (Equiv.ofFiberEquiv_map ef)⟩

/-- Append any family of strict scalar matches to a prescribed number of
uniform triples, then regroup the input and output labels independently. -/
theorem weighted_three_reassembly_with_matches {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (a b : Fin 3 → ℂ) (f g : I → Fin 3) (q : ℕ) [NeZero q]
    (l r : J → Fin 3) {d : ℝ} (hd : 0<d)
    (hf : ∀ j, Fintype.card {i // f i=j}=q+Fintype.card {i // l i=j})
    (hg : ∀ j, Fintype.card {i // g i=j}=q+Fintype.card {i // r i=j})
    (hfit : orbitDist (diagonal a) (diagonal b)<d) (hm : ∀ j, ‖b (r j)-a (l j)‖<d) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g))<d := by
  let A := Sum.elim (Prod.fst : Fin 3 × Fin q → Fin 3) l
  let B := Sum.elim (Prod.fst : Fin 3 × Fin q → Fin 3) r
  have hac (j) : fiberCount f j = fiberCount A j := (hf j).trans (by
    change _ = Fintype.card {i // Sum.elim Prod.fst l i = j}
    rw [weighted_fiber_count_sum]
    exact congrArg (· + _) (count_copies q j).symm)
  have hbc (j) : fiberCount g j = fiberCount B j := (hg j).trans (by
    change _ = Fintype.card {i // Sum.elim Prod.fst r i = j}
    rw [weighted_fiber_count_sum]
    exact congrArg (· + _) (count_copies q j).symm)
  obtain ⟨el,hel⟩ := fiber_relabel f A hac
  obtain ⟨er,her⟩ := fiber_relabel g B hbc
  have hc := (orbitDist_amplify_le q (diagonal a) (diagonal b)).trans_lt hfit
  rw [amplify_diagonal, amplify_diagonal] at hc
  have h₃ := join_strict_matches (a ∘ Prod.fst) (b ∘ Prod.fst) (a ∘ l) (b ∘ r) hd hc
    hm
  have ha : Sum.elim (a ∘ (Prod.fst : Fin 3 × Fin q → Fin 3)) (a ∘ l) = a ∘ A := by
    funext i
    cases i <;> rfl
  have hb : Sum.elim (b ∘ (Prod.fst : Fin 3 × Fin q → Fin 3)) (b ∘ r) = b ∘ B := by
    funext i
    cases i <;> rfl
  rw [ha,hb] at h₃
  have := relabel_strict (a ∘ A) (b ∘ B) el er h₃
  simpa only [Function.comp_assoc,hel,her] using this

/-- Amplifying by `k` multiplies each spectral multiplicity by `k`. -/
theorem weighted_count_fiber_copies {I : Type*} [Fintype I] (f : I → Fin 3) (k : ℕ) (j : Fin 3) :
    Fintype.card {p : I × Fin k // (f ∘ Prod.fst) p=j} = Fintype.card {i // f i=j}*k := by
  let e : {p : I × Fin k // f p.1=j} ≃ {i // f i=j} × Fin k :=
    ⟨fun p ↦ (⟨p.1.1,p.2⟩,p.1.2), fun p ↦ ⟨(p.1.1,p.2),p.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa [fiberCount] using Fintype.card_congr e

/-- A common complex translation preserves the orbit distance of diagonal lists. -/
theorem diagonal_orbitDist_sub_scalar {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → ℂ) (z : ℂ) :
    orbitDist (diagonal (fun i ↦ a i-z)) (diagonal (fun i ↦ b i-z)) =
      orbitDist (diagonal a) (diagonal b) := by
  unfold orbitDist
  congr 1
  funext U
  rw [← norm_intertwiner,← norm_intertwiner,← spectralResidual_eq,← spectralResidual_eq]
  congr 1
  ext i j
  simp [spectralResidual]

end UnitaryOrbitAmplification
