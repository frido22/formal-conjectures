/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedScalarBarrier
public import AmplificationProof.OppositeTiePath
public import AmplificationProof.FarOmittedDescent

/-! # Moving opposite retained edges into a shared weighted tie -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Set
open scoped Matrix.Norms.L2Operator

private theorem other_two_labels :
    ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → ∀ l, l ≠ x → l=y ∨ l=z := by decide

private theorem diagonal_motion_bound {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (a b x y : J → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i, ‖x i-a i‖ ≤ t) (hb : ∀ i, ‖y i-b i‖ ≤ t) :
    orbitDist (diagonal x) (diagonal y) ≤ orbitDist (diagonal a) (diagonal b)+2*t := by
  have h := orbitDist_perturb_le (diagonal x) (diagonal y) (diagonal a) (diagonal b)
  rw [Matrix.diagonal_sub, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
    Matrix.l2_opNorm_diagonal] at h
  have hx : ‖fun i ↦ x i-a i‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr ha
  have hy : ‖fun i ↦ y i-b i‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).mpr hb
  linarith

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- At a scalar Hall gap the omitted sites lie within the weighted amplified
distance, even when only the uniform triple supplies the lower bound. -/
theorem WeightedScalarHallGap.omitted_le_weighted {k : ℕ} [NeZero k] {a b : Fin 3 → ℂ}
    {f g : I → Fin 3} {d : ℝ} (gap : WeightedScalarHallGap k a b f g d)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hdef : Fintype.card {l // f l=2} + Fintype.card {l // g l=0} < Fintype.card I) :
    ‖a 2-b 0‖ ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) := by
  by_contra! ho
  have ht := far_omitted_uniform_fit k a b f g hf hg gap.far hdef gap.weighted ho
  have hq : 0 < threeHallDeficiency f g := by unfold threeHallDeficiency; omega
  let _ : NeZero (threeHallDeficiency f g*k) := ⟨(Nat.mul_pos hq (NeZero.pos k)).ne'⟩
  have hn (x : Fin 3 → ℂ) : IsStarNormal (diagonal x) := by
    constructor
    change (diagonal x)ᴴ*diagonal x = diagonal x*(diagonal x)ᴴ
    simp [Matrix.diagonal_mul_diagonal, mul_comm]
  rw [orbitDist_amplify_normal_order_three _ _ _ (hn a) (hn b), gap.scalar] at ht
  exact ht.false

/-- Two opposite, differently directed tight edges yield a shared retained tie
while preserving the scalar triple gap and the weighted strict fit. -/
theorem weighted_opposite_to_shared (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (f g : I → Fin 3)
    (_hf : Function.Surjective f) (_hg : Function.Surjective g)
    (hdef : Fintype.card {l // f l=2} + Fintype.card {l // g l=0} < Fintype.card I)
    (d : ℝ) (gap : WeightedScalarHallGap k a b f g d) (i p j q : Fin 3)
    (hi : i ≠ 2) (hp : p ≠ 2) (hj : j ≠ 0) (hq : q ≠ 0) (hip : i ≠ p) (hjq : j ≠ q)
    (tie₁ : ‖a i-b j‖=d) (tie₂ : ‖a p-b q‖=d) (hdir : a i-b j ≠ a p-b q)
    (cross₁ : d < ‖a i-b q‖) (cross₂ : d < ‖a p-b j‖) :
    ∃ (x y : Fin 3 → ℂ) (d' : ℝ), WeightedScalarHallGap k x y f g d' ∧ SharedRetainedTie x y d' := by
  have hd : 0 < d := (norm_nonneg _).trans_lt (gap.left 0 (by decide))
  obtain ⟨F,G,T,hT,hF₀,hG₀,hFc,hGc,path,hit⟩ :=
    exists_opposite_tie_path a b i p j q hip hjq d hd tie₁ tie₂ hdir cross₁ cross₂
  obtain ⟨δ,hδ,weighted,leftArm,rightArm⟩ := gap.exists_margin
  have row := other_two_labels 2 i p hi.symm hp.symm hip
  have col := other_two_labels 0 j q hj.symm hq.symm hjq
  have far (t : ℝ) (ht : t ∈ Icc 0 T) (c : Fin 3) (hc : c ≠ 2) (e : Fin 3) (he : e ≠ 0) :
      d+2*t ≤ ‖F t c-G t e‖ := by
    obtain ⟨_,_,_,_,e₁,e₂,c₁,c₂⟩ := path t ht
    rcases row c hc with rfl|rfl <;> rcases col e he with rfl|rfl
    · exact e₁.ge
    · exact c₁
    · exact c₂
    · exact e₂.ge
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) :
      orbitDist (amplify k (diagonal (F t ∘ f))) (amplify k (diagonal (G t ∘ g))) ≤ d+2*t-δ := by
    have move : orbitDist (amplify k (diagonal (F t ∘ f))) (amplify k (diagonal (G t ∘ g))) ≤
        orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g)))+2*t := by
      simp only [amplify_diagonal]
      exact diagonal_motion_bound _ _ _ _ ht.1 (fun l ↦ (path t ht).1 (f l.1))
        (fun l ↦ (path t ht).2.1 (g l.1))
    linarith
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) (c : Fin 3) (hc : c ≠ 2) : ‖F t c-G t 0‖ ≤ d+2*t-δ := by
    obtain ⟨move,_,_,fixG,_,_,_,_⟩ := path t ht
    rw [fixG 0 hj.symm hq.symm]
    have tri := norm_sub_le_norm_sub_add_norm_sub (F t c) (a c) (b 0)
    linarith [move c, leftArm c hc, ht.1]
  have hr (t : ℝ) (ht : t ∈ Icc 0 T) (e : Fin 3) (he : e ≠ 0) : ‖F t 2-G t e‖ ≤ d+2*t-δ := by
    obtain ⟨_,move,fixF,_,_,_,_,_⟩ := path t ht
    rw [fixF 2 hi.symm hp.symm]
    have tri := norm_sub_le_norm_sub_add_norm_sub (a 2) (b e) (G t e)
    rw [norm_sub_rev (b e) (G t e)] at tri
    linarith [move e, rightArm e he, ht.1]
  have hend : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have scalar := weighted_scalar_radius_pinned k f g hdef F G hFc hGc (fun t : ℝ ↦ d+2*t)
    (by fun_prop) (s := 0) (t := T) (u₀ := 0) ⟨le_rfl,hT.le⟩ hδ
    (by simpa only [hF₀,hG₀,mul_zero,add_zero] using gap.scalar) hw hl hr far
    (fun t ht ↦ ⟨i,hi,j,hj,(path t ht).2.2.2.2.1⟩) T hend
  have endpoint : WeightedScalarHallGap k (F T) (G T) f g (d+2*T) := {
    scalar := scalar
    weighted := (hw T hend).trans_lt (sub_lt_self _ hδ)
    far := far T hend
    left := fun c hc ↦ (hl T hend c hc).trans_lt (sub_lt_self _ hδ)
    right := fun e he ↦ (hr T hend e he).trans_lt (sub_lt_self _ hδ) }
  refine ⟨F T, G T, d+2*T, endpoint, ?_⟩
  obtain ⟨_,_,_,_,end₁,end₂,_,_⟩ := path T hend
  have shared (c : Fin 3) (hc : c ≠ 2) (ej : ‖F T c-G T j‖=d+2*T) (eq : ‖F T c-G T q‖=d+2*T) :
      SharedRetainedTie (F T) (G T) (d+2*T) := by
    left
    refine ⟨c,hc,?_,?_⟩
    · rcases col 1 (by decide) with h|h <;> rwa [h]
    · rcases col 2 (by decide) with h|h <;> rwa [h]
  exact hit.elim (shared i hi end₁) (fun e ↦ shared p hp e end₂)

end UnitaryOrbitAmplification
