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

private theorem two_phase_data {I : Type*} [Fintype I] [DecidableEq I] (e : I → ℂ)
    (e₀ e₁ : ℂ) (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1) (hp : ∀ i, e i=e₀ ∨ e i=e₁) :
    diagonal e ∈ unitaryGroup I ℂ ∧
    ((diagonal e)ᴴ - star e₀ • 1)*((diagonal e)ᴴ - star e₁ • 1)=0 := by
  have hu (i : I) : ‖e i‖=1 := by rcases hp i with h|h <;> simp_all
  constructor
  · apply mem_unitaryGroup_iff'.mpr
    change (diagonal e)ᴴ * diagonal e = _
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    · simp [hij]
  · have hdiag (z : ℂ) : (diagonal e)ᴴ - star z • 1 = diagonal (fun i ↦ star (e i) - star z) := by
      ext i j
      by_cases hij : i=j <;> simp [hij]
    rw [hdiag,hdiag,diagonal_mul_diagonal]
    have hzero : (fun i ↦ (star (e i)-star e₀)*(star (e i)-star e₁)) = 0 := by
      funext i
      rcases hp i with h|h <;> simp [h]
    rw [hzero]
    exact diagonal_zero

private theorem effective_quadratic {I : Type*} [Fintype I] [DecidableEq I] (E D : Mat I)
    (z w : ℂ) (hD : IsUnit D) (hE : E*Eᴴ=1) (hp : (Eᴴ-z • 1)*(Eᴴ-w • 1)=0) :
    ∃ F : Mat I, D*Fᴴ=Eᴴ*D ∧ F*(Dᴴ*D)*Fᴴ=Dᴴ*D ∧ (Fᴴ-z • 1)*(Fᴴ-w • 1)=0 := by
  let F := (D⁻¹*(Eᴴ*D))ᴴ
  have h : D*Fᴴ=Eᴴ*D := by
    dsimp only [F]
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hD), Matrix.one_mul]
  have hh : F*Dᴴ = Dᴴ*E := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h
  refine ⟨F,h,?_,?_⟩
  · calc
      _ = (F*Dᴴ)*(D*Fᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Dᴴ*E)*(Eᴴ*D) := by rw [hh,h]
      _ = Dᴴ*(E*Eᴴ)*D := by simp only [Matrix.mul_assoc]
      _ = Dᴴ*D := by rw [hE, Matrix.mul_one]
  · have hs (a : ℂ) : D*(Fᴴ - a • 1) = (Eᴴ - a • 1)*D := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_one, h]
    apply hD.mul_left_cancel
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, hp, Matrix.zero_mul,
      Matrix.mul_zero]

/-- The two circle phases may be distributed independently of the two input
multiplicities. Only the zero input and the short output use a common block size. -/
theorem weighted_shared_tie_block_descent [Nonempty M] (d : ℝ) (b e₀ e₁ s t : ℂ)
    (e : M ⊕ N → ℂ) (hp : ∀ i, e i=e₀ ∨ e i=e₁)
    (hd : 0 < d) (hb : ‖b‖ < d) (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1) (hne : e₀ ≠ e₁)
    (h₀ : d ≤ ‖(d : ℂ)*e₀-s‖) (h₁ : d ≤ ‖(d : ℂ)*e₁-s‖)
    (W : unitaryGroup (K ⊕ (M ⊕ N)) ℂ)
    (hw : ‖sharedTieBlockResidual d b (fromBlocks (s • (1 : Mat M)) 0 0 (t • (1 : Mat N)))
      (diagonal e) W.val‖ < d) :
    ∃ V : unitaryGroup (Unit ⊕ Fin 2) ℂ,
      ‖sharedTieBlockResidual d b (diagonal ![s,t]) (diagonal ![e₀,e₁]) V.val‖ < d := by
  let H := fromBlocks (s • (1 : Mat M)) 0 0 (t • (1 : Mat N))
  let E := diagonal e
  let D := W.val.toBlocks₂₂
  let G := Dᴴ*D
  obtain ⟨hunit,hpE⟩ := two_phase_data e e₀ e₁ he₀ he₁ hp
  have hκ : 0 < d^2-‖b‖^2 := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hd.le).mpr hb)
  have hgram : (((d^2 : ℝ) : ℂ) • (1 : Mat (K ⊕ (M ⊕ N))) -
      (sharedTieBlockResidual d b H E W.val)ᴴ*(sharedTieBlockResidual d b H E W.val)).PosDef := by
    simpa only [Complex.ofReal_pow] using
      (norm_lt_iff_posDef_complex_gram (sharedTieBlockResidual d b H E W.val) d hd).mp hw
  have hC := shared_tie_corner_isUnit d b H E W hunit.1 hgram
  have hD := (isUnit_block_iff_of_unitary W).mp hC
  obtain ⟨F,hDF,hmetric,hpoly⟩ := effective_quadratic E D (star e₀) (star e₁) hD hunit.2 hpE
  have hpos := (shared_tie_gram_iff d b H E F W hunit.1 hκ hDF hC).mp hgram
  have hg : (1-G).PosSemidef := Matrix.le_iff.mp (unitary_block_gram_le_one W)
  have hno := shared_tie_no_first_eigenline d b e₀ e₁ s t F G hd.le hκ hg hpos he₀ he₁ h₀ h₁ hpoly
  obtain ⟨J,F',P,hJ,hF,hH,hP,hdiag⟩ := shared_tie_adjoint_plane F e₀ e₁ s t hne hpoly hno
  obtain ⟨Y,hY,hYle,hYn,hYF,hsmall⟩ := sharedTie_compress_normalize d b H F G J (diagonal ![s,t])
    F' hJ hH hF (unitary_block_gram_posDef W hD) hg hmetric hκ.le hpos
  obtain ⟨V,hVC,hVG,hVF⟩ := shared_tie_scalar_reconstruction F' Y P e₀ e₁ hne he₀ he₁ hY hYle
    (rank_one_sub_metric_le_one Y hY hYn) hYF hP hdiag
  have hE' := (two_phase_data (![e₀,e₁] : Fin 2 → ℂ) e₀ e₁ he₀ he₁
    (by intro i; fin_cases i <;> simp)).1
  rw [← hVG] at hsmall
  have hv := (shared_tie_gram_iff d b (diagonal ![s,t]) (diagonal ![e₀,e₁]) F' V
    hE'.1 hκ hVF hVC).mpr hsmall
  refine ⟨V, (norm_lt_iff_posDef_complex_gram _ d hd).mpr ?_⟩
  simpa only [Complex.ofReal_pow] using hv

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

/-- Reconstruct a weighted strict fit from equal numbers of complete triples,
the remaining central matches, and the two remaining matches on the outer arm. -/
theorem weighted_three_reassembly {I : Type*} [Fintype I] [DecidableEq I]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (q u v w : ℕ) [NeZero q] {d : ℝ} (hd : 0 < d)
    (hf : ∀ j, Fintype.card {i // f i=j} = ![q+u,q,q+v+w] j)
    (hg : ∀ j, Fintype.card {i // g i=j} = ![q+u,q+v,q+w] j)
    (hfit : orbitDist (diagonal a) (diagonal b) < d)
    (h₀ : ‖b 0-a 0‖ < d) (h₁ : ‖b 1-a 2‖ < d) (h₂ : ‖b 2-a 2‖ < d) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < d := by
  let l : Fin u ⊕ (Fin v ⊕ Fin w) → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 2) (fun _ ↦ 2))
  let r : Fin u ⊕ (Fin v ⊕ Fin w) → Fin 3 := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  refine weighted_three_reassembly_with_matches a b f g q l r hd ?_ ?_ hfit ?_
  · intro j
    refine (hf j).trans ?_
    fin_cases j <;> simp [l,weighted_fiber_count_sum,Nat.add_assoc]
  · intro j
    refine (hg j).trans ?_
    fin_cases j <;> simp [r,weighted_fiber_count_sum]
  · rintro (j|j|j) <;> assumption

private abbrev tripleLabels {I J K : Type*} : I ⊕ (J ⊕ K) → Fin 3 :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))

private theorem triply_indexed {I : Type*} [Fintype I] (f : I → Fin 3) :
    ∃ e : ({i // f i=0} ⊕ ({i // f i=1} ⊕ {i // f i=2})) ≃ I, ∀ i, f (e i)=tripleLabels i := by
  obtain ⟨e,h⟩ := fiber_relabel (tripleLabels (I := {i // f i=0}) (J := {i // f i=1}) (K := {i // f i=2})) f
    (by intro j; fin_cases j <;> simp [tripleLabels,weighted_fiber_count_sum,fiberCount])
  exact ⟨e,fun i ↦ congrFun h i⟩

/-- Independently regroup two labeled spectral lists into three input fibers and
one short output fiber. The two remaining output labels may occur anywhere
in the combined complementary input space. -/
theorem weighted_corner_trial {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (f g : I → Fin 3) (c : ℝ) (b e₀ e₁ s t : ℂ) {δ : ℝ} (hsite : ∃ i, f i=1)
    (hbal : Fintype.card {i // f i=0}=Fintype.card {i // g i=0})
    (hfit : orbitDist (diagonal (![0,s,t] ∘ f)) (diagonal (![b,(c : ℂ)*e₀,(c : ℂ)*e₁] ∘ g)) < δ) :
    let X (i : Fin 3) := {p // f p=i}
    ∃ (e : X 1 ⊕ X 2 → ℂ) (W : unitaryGroup (X 0 ⊕ (X 1 ⊕ X 2)) ℂ), (∀ i, e i=e₀ ∨ e i=e₁) ∧
      ‖sharedTieBlockResidual c b (fromBlocks (s • (1 : Mat (X 1))) 0 0 (t • (1 : Mat (X 2))))
        (diagonal e) W.val‖ < δ := by
  classical
  let X (i : Fin 3) := {p // f p=i}
  let Y (i : Fin 3) := {p // g p=i}
  let l : X 0 ≃ Y 0 := Fintype.equivOfCardEq hbal
  have hr : Fintype.card (X 1 ⊕ X 2) = Fintype.card (Y 1 ⊕ Y 2) := by
    simp only [Fintype.card_sum,X,Y]
    have hF := three_fiber_card_sum f
    have hG := three_fiber_card_sum g
    omega
  let r : (X 1 ⊕ X 2) ≃ (Y 1 ⊕ Y 2) := Fintype.equivOfCardEq hr
  obtain ⟨L,hL⟩ := triply_indexed f
  obtain ⟨R,hR⟩ := triply_indexed g
  let T := (l.sumCongr r).trans R
  let e : X 1 ⊕ X 2 → ℂ := (Sum.elim (fun _ : Y 1 ↦ e₀) (fun _ : Y 2 ↦ e₁)) ∘ r
  have hph (i) : e i = e₀ ∨ e i=e₁ := by
    rcases h : r i with j|j <;> simp [e,h]
  let a : Fin 3 → ℂ := ![0,s,t]
  let w : Fin 3 → ℂ := ![b,(c : ℂ)*e₀,(c : ℂ)*e₁]
  have ha : (a ∘ f) ∘ L = Sum.elim (fun _ : X 0 ↦ 0) (Sum.elim (fun _ : X 1 ↦ s) (fun _ : X 2 ↦ t)) := by
    funext i
    rcases i with i|i|i <;> simp [a,hL,tripleLabels]
  have hw : (w ∘ g) ∘ T = Sum.elim (fun _ : X 0 ↦ b) ((c : ℂ) • e) := by
    funext i
    rcases i with i|i
    · simp [w,T,hR,tripleLabels]
    · rcases h : r i with j|j <;> simp [w,T,hR,e,h,tripleLabels]
  have hm := relabel_strict (a ∘ f) (w ∘ g) L T hfit
  rw [ha,hw,← fromBlocks_diagonal,← fromBlocks_diagonal,← fromBlocks_diagonal] at hm
  simp only [diagonal_zero,← Matrix.smul_one_eq_diagonal,Matrix.diagonal_smul] at hm
  let _ : Nonempty (X 1) := ⟨hsite.choose,hsite.choose_spec⟩
  let HA := fromBlocks (0 : Mat (X 0)) 0 0 (fromBlocks (s • (1 : Mat (X 1))) 0 0 (t • (1 : Mat (X 2))))
  let HB := fromBlocks (b • (1 : Mat (X 0))) 0 0 ((c : ℂ) • diagonal e)
  obtain ⟨W,hW⟩ := exists_orbitDist_eq HA HB
  have hW' : orbitDist HA HB < δ := hm
  rw [hW,← norm_intertwiner] at hW'
  exact ⟨e,W,hph,hW'⟩

/-- Extract a scalar triple from any finite fitting configuration whose central
and short types have equal multiplicity. The remaining four multiplicities
may differ. -/
theorem scalar_triple_of_weighted_shared_fit {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (f g : I → Fin 3) (d : ℝ) (b e₀ e₁ s t : ℂ)
    (hsite : ∃ i, f i=1)
    (hbal : Fintype.card {i // f i=0}=Fintype.card {i // g i=0})
    (hd : 0 < d) (hb : ‖b‖ < d) (he₀ : ‖e₀‖=1) (he₁ : ‖e₁‖=1) (hne : e₀≠e₁)
    (h₀ : d ≤ ‖(d : ℂ)*e₀-s‖) (h₁ : d ≤ ‖(d : ℂ)*e₁-s‖)
    (hfit : orbitDist (diagonal (![0,s,t] ∘ f)) (diagonal (![b,(d : ℂ)*e₀,(d : ℂ)*e₁] ∘ g)) < d) :
    orbitDist (diagonal ![0,s,t]) (diagonal ![b,(d : ℂ)*e₀,(d : ℂ)*e₁]) < d := by
  classical
  let _ : Nonempty {i // f i=1} := ⟨hsite.choose,hsite.choose_spec⟩
  obtain ⟨e,W,hph,hW'⟩ := weighted_corner_trial f g d b e₀ e₁ s t hsite hbal hfit
  obtain ⟨V,hV⟩ := weighted_shared_tie_block_descent d b e₀ e₁ s t e hph hd hb he₀ he₁ hne h₀ h₁ W hW'
  let a : Fin 3 → ℂ := ![0,s,t]
  let w : Fin 3 → ℂ := ![b,(d : ℂ)*e₀,(d : ℂ)*e₁]
  apply strict_orbitDist_of_scalar_shared_block a w (Equiv.refl _) (Equiv.refl _) d e₀ e₁
    (by simp [a,w]) (by simp [a,w]) d V
  simpa [a,w,sharedTieBlockResidual] using hV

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

/-- A successful scalar triple repairs the entire weighted Hall rectangle when
the central and short multiplicities coincide. -/
theorem balanced_weighted_corner_reassembly {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3) (hf : Function.Surjective f)
    (hg : Function.Surjective g) {d : ℝ} (hd : 0 < d)
    (hbal : Fintype.card {i // f i=0}=Fintype.card {i // g i=0})
    (hfar : ∀ i, i≠2 → ∀ j, j≠0 → d≤‖a i-b j‖) (hb : ‖a 0-b 0‖<d)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d)
    (htr : orbitDist (diagonal a) (diagonal b) < d) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < d := by
  classical
  obtain ⟨hc₀,hc₁,hc₂,hm₁,hm₂⟩ := weighted_hall_counts_of_balanced_corner k a b f g hf hg hfar hbal hfit
  let α := fiberCount f
  let β := fiberCount g
  have hA : α 0+α 1+α 2=Fintype.card I := three_fiber_card_sum f
  have hB : β 0+β 1+β 2=Fintype.card I := three_fiber_card_sum g
  change α 1≤α 0 at hc₀
  change α 1≤β 1 at hc₁
  change α 1≤β 2 at hc₂
  change α 0=β 0 at hbal
  have hn : 0<α 1 := Fintype.card_pos_iff.mpr ⟨(hf 1).choose,(hf 1).choose_spec⟩
  let _ : NeZero (α 1) := ⟨hn.ne'⟩
  apply weighted_three_reassembly a b f g (α 1) (α 0-α 1) (β 1-α 1) (β 2-α 1) hd _ _ htr
    (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev])
  · intro j
    change α j = _
    fin_cases j <;> simp <;> omega
  · intro j
    change β j = _
    fin_cases j <;> simp <;> omega

/-- At every positive amplification, a weighted three-site pair with a shared
tight row descends to one copy if the tight central type and the short output
type have equal multiplicity. The other four type sizes are independent. -/
theorem weighted_shared_row_strict_fit_descends {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (hf : Function.Surjective f) (hg : Function.Surjective g) {d : ℝ}
    (hbal : Fintype.card {i // f i=0}=Fintype.card {i // g i=0})
    (ht₀ : ‖a 0-b 1‖=d) (ht₁ : ‖a 0-b 2‖=d)
    (hs₀ : d≤‖a 1-b 1‖) (hs₁ : d≤‖a 1-b 2‖) (hb : ‖a 0-b 0‖<d) (hne : b 1≠b 2)
    (hfit : orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) < d) :
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < d := by
  classical
  obtain ⟨hd,e₀,e₁,he₀,he₁,hne',heq₀,heq₁⟩ := exists_sharedTie_phases (a 0) (b 1) (b 2) d ht₀ ht₁ hne
  let a' : Fin 3 → ℂ := ![0,a 1-a 0,a 2-a 0]
  let b' : Fin 3 → ℂ := ![b 0-a 0,(d : ℂ)*e₀,(d : ℂ)*e₁]
  have ha' (i) : a' i=a i-a 0 := by fin_cases i <;> simp [a']
  have hb' (i) : b' i=b i-a 0 := by fin_cases i <;> simp [b',heq₀,heq₁]
  let f' := f ∘ (Prod.fst : I × Fin k → I)
  let g' := g ∘ (Prod.fst : I × Fin k → I)
  have hbig : orbitDist (diagonal (a' ∘ f')) (diagonal (b' ∘ g')) < d := by
    apply Eq.trans_lt _ (show orbitDist (diagonal (a ∘ f')) (diagonal (b ∘ g')) < d from
      (by simpa only [amplify_diagonal,f',g',Function.comp_def] using hfit))
    simpa only [Function.comp_def,ha',hb'] using diagonal_orbitDist_sub_scalar (a ∘ f') (b ∘ g') (a 0)
  have hbal' : fiberCount f' 0=fiberCount g' 0 := by
    exact (weighted_count_fiber_copies f k 0).trans ((congrArg (· * k) hbal).trans
      (weighted_count_fiber_copies g k 0).symm)
  have hscalar := scalar_triple_of_weighted_shared_fit f' g' d (b 0-a 0) e₀ e₁ (a 1-a 0) (a 2-a 0)
    ⟨((hf 1).choose,0),(hf 1).choose_spec⟩ hbal' hd (by rwa [norm_sub_rev]) he₀ he₁ hne'
    (by rw [← heq₀,sub_sub_sub_cancel_right,norm_sub_rev]; exact hs₀)
    (by rw [← heq₁,sub_sub_sub_cancel_right,norm_sub_rev]; exact hs₁) hbig
  have hsmall : orbitDist (diagonal a') (diagonal b') = orbitDist (diagonal a) (diagonal b) := by
    rw [funext ha',funext hb']
    exact diagonal_orbitDist_sub_scalar a b (a 0)
  have htr := hsmall.symm.trans_lt hscalar
  have hfar (i : Fin 3) (hi : i≠2) (j : Fin 3) (hj : j≠0) : d≤‖a i-b j‖ := by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact ht₀.ge | exact ht₁.ge | exact hs₀ | exact hs₁
  exact balanced_weighted_corner_reassembly k a b f g hf hg hd hbal hfar hb hfit htr

end UnitaryOrbitAmplification
