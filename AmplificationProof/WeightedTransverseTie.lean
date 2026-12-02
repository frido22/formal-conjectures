/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.WeightedScalarBarrier
public import AmplificationProof.TransverseCoreCrossing

/-! # A new tight edge at the same scalar and weighted gap radius -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- When every tight core difference equals one vector, contract the perpendicular
coordinate until another edge has the same length with a different direction.
All prior tight edges and the scalar and weighted gap persist at that radius. -/
theorem weighted_transverse_new_core_tie (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) (_hf : Function.Surjective f) (_hg : Function.Surjective g) {d : ℝ}
    (hdef : Fintype.card {p // f p=2} + Fintype.card {p // g p=0} < Fintype.card I)
    (gap : WeightedScalarHallGap k a b f g d) (i j : Fin 3) (hi : i ≠ 2) (hj : j ≠ 0)
    (htie : ‖a i-b j‖=d)
    (hsame : ∀ l ≠ 2, ∀ m ≠ 0, ‖a l-b m‖=d → a l-b m=a i-b j) :
    ∃ x y : Fin 3 → ℂ, WeightedScalarHallGap k x y f g d ∧
      (∀ l ≠ 2, ∀ m ≠ 0, ‖a l-b m‖=d → ‖x l-y m‖=d) ∧
      ∃ p ≠ 2, ∃ q ≠ 0, ‖a p-b q‖≠d ∧ ‖x p-y q‖=d ∧ x i-y j ≠ x p-y q := by
  classical
  let z := a i-b j
  have hd : 0 < d := (norm_nonneg _).trans_lt (gap.left i hi)
  have hz : 0 < ‖z‖ := htie.trans_gt hd
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  let c := star z / (‖z‖ : ℂ)
  have hc : ‖c‖=1 := by simp [c,div_self hz.ne']
  have hphase : c*z=(‖z‖ : ℂ) := by
    change star z/(‖z‖ : ℂ)*z=_
    rw [div_mul_eq_mul_div,div_eq_iff hn,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm,pow_two,Complex.ofReal_mul]
  let a' (p : Fin 3) := c*a p
  let b' (q : Fin 3) := c*b q
  let D (p q : Fin 3) := c*(a p-b q)
  let x (t : ℝ) := transverseMap t ∘ a'
  let y (t : ℝ) := transverseMap t ∘ b'
  have hxy (t : ℝ) (p q : Fin 3) : x t p-y t q=transverseMap t (D p q) := by
    change transverseMap t (c*a p) - transverseMap t (c*b q) = _
    rw [transverse_sub, ← mul_sub]
  have hnorm (p q : Fin 3) : ‖D p q‖=‖a p-b q‖ := by simp [D,hc]
  have hreal (p : Fin 3) (hp : p≠2) (q : Fin 3) (hq : q≠0) (h : ‖a p-b q‖=d) :
      (D p q).im=0 := by
    change (c*(a p-b q)).im=0
    rw [hsame p hp q hq h,show a i-b j=z from rfl,hphase,Complex.ofReal_im]
  have hfixed (t : ℝ) (p : Fin 3) (hp : p≠2) (q : Fin 3) (hq : q≠0) (h : ‖a p-b q‖=d) :
      x t p-y t q=D p q := (hxy t p q).trans (transverse_real (hreal p hp q hq h) t)
  have holds (t : ℝ) (p : Fin 3) (hp : p≠2) (q : Fin 3) (hq : q≠0) (h : ‖a p-b q‖=d) :
      ‖x t p-y t q‖=d := (congrArg norm (hfixed t p hp q hq h)).trans ((hnorm p q).trans h)
  have contracts (t : ℝ) (ht : t ∈ Icc 0 1) (p q : Fin 3) :
      ‖x t p-y t q‖ ≤ ‖a p-b q‖ := by
    rw [hxy]
    exact (transverse_norm_le t ht _).trans_eq (hnorm p q)
  have hrot : orbitDist (amplify k (diagonal (a' ∘ f))) (amplify k (diagonal (b' ∘ g))) =
      orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) := by
    simp only [amplify_diagonal]
    exact unit_scalar_orbitDist c hc (fun p : I × Fin k ↦ a (f p.1)) (fun p : I × Fin k ↦ b (g p.1))
  have hweight (t : ℝ) (ht : t ∈ Icc 0 1) :
      orbitDist (amplify k (diagonal (x t ∘ f))) (amplify k (diagonal (y t ∘ g))) ≤
      orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) :=
    (amp_transverse_le k t ht (a' ∘ f) (b' ∘ g)).trans_eq hrot
  obtain ⟨p,hp,q,hq,henter⟩ := weighted_real_core_edge k (x 0) (y 0) f g
    (fun l ↦ by simp [x,transverseMap]) (fun m ↦ by simp [y,transverseMap])
    hdef ((hweight 0 (by simp)).trans_lt gap.weighted)
  let E := {l : Fin 3 // l≠2} × {m : Fin 3 // m≠0}
  let edge (e : E) := D e.1 e.2
  have far (e : E) : d ≤ ‖edge e‖ :=
    (gap.far e.1 e.1.property e.2 e.2.property).trans_eq (hnorm _ _).symm
  have real (e : E) (h : ‖edge e‖=d) : (edge e).im=0 :=
    hreal _ e.1.property _ e.2.property ((hnorm _ _).symm.trans h)
  have enter : ∃ e : E, ‖transverseMap 0 (edge e)‖<d :=
    ⟨(⟨p,hp⟩,⟨q,hq⟩),by simpa only [hxy] using henter⟩
  obtain ⟨T,hT,u,hnew,hnow,him,hfar⟩ := transverse_core_first_contact edge hd far real enter
  have subint (t : ℝ) (ht : t ∈ Icc T 1) : t ∈ Icc 0 1 := ⟨hT.1.le.trans ht.1,ht.2⟩
  have far' (t : ℝ) (ht : t ∈ Icc T 1) (l : Fin 3) (hl : l≠2) (m : Fin 3) (hm : m≠0) :
      d≤‖x t l-y t m‖ := by
    rw [hxy]
    exact hfar t ht (⟨l,hl⟩,⟨m,hm⟩)
  obtain ⟨δ,hδ,hw,hl,hr⟩ := gap.exists_margin
  have hbase : orbitDist (diagonal (x 1)) (diagonal (y 1))=d := by
    have one (v : Fin 3 → ℂ) : transverseMap 1 ∘ v=v := funext fun p ↦ transverse_one _
    rw [show x 1=a' from one a',show y 1=b' from one b']
    exact (unit_scalar_orbitDist c hc a b).trans gap.scalar
  have hstart : T ∈ Icc T 1 := ⟨le_rfl,hT.2.le⟩
  have scalar := weighted_scalar_radius_pinned k f g hdef x y
    (continuous_pi fun _ ↦ transverse_cont _) (continuous_pi fun _ ↦ transverse_cont _)
    (fun _ ↦ d) continuous_const (s := T) (t := 1) (u₀ := 1) ⟨hT.2.le,le_rfl⟩ hδ hbase
    (fun t ht ↦ (hweight t (subint t ht)).trans hw)
    (fun t ht l h ↦ (contracts t (subint t ht) l 0).trans (hl l h))
    (fun t ht m h ↦ (contracts t (subint t ht) 2 m).trans (hr m h)) far'
    (fun t _ ↦ ⟨i,hi,j,hj,holds t i hi j hj htie⟩) T hstart
  have gap' : WeightedScalarHallGap k (x T) (y T) f g d := {
    scalar := scalar
    weighted := (hweight T (subint T hstart)).trans_lt gap.weighted
    far := far' T hstart
    left := fun l h ↦ (contracts T (subint T hstart) l 0).trans_lt (gap.left l h)
    right := fun m h ↦ (contracts T (subint T hstart) 2 m).trans_lt (gap.right m h) }
  refine ⟨x T,y T,gap',holds T,u.1,u.1.property,u.2,u.2.property,
    fun h ↦ hnew ((hnorm _ _).trans h),?_,?_⟩
  · rw [hxy]
    exact hnow
  · intro he
    have hzero := (congrArg Complex.im (hfixed T i hi j hj htie)).trans (hreal i hi j hj htie)
    exact him ((congrArg Complex.im ((hxy T u.1 u.2).symm.trans he.symm)).trans hzero)

end UnitaryOrbitAmplification
