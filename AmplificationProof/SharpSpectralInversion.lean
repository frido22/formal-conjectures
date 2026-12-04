/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AmplificationProof.SpectralInversion

/-! # A sharp inversion certificate on an open set of unrestricted four-site pairs -/

@[expose] public section

namespace UnitaryOrbitAmplification.SharpSpectralInversion

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

local notation "Site" => Fin 4
local notation "Pair" => (Site → ℂ) × (Site → ℂ)

noncomputable def nearInput (p : ℂ) (x : Pair) (i : Site) := ‖x.1 i-p‖^2
noncomputable def nearOutput (p : ℂ) (x : Pair) (j : Site) := ‖x.2 j-p‖^2
noncomputable def edge (x : Pair) (i j : Site) := ‖x.1 i-x.2 j‖^2
/-- Squared length after inversion, less the squared length of the anchor edge. -/
noncomputable def excess (p : ℂ) (x : Pair) (i j : Site) :=
  nearInput p x 2*nearOutput p x 0*edge x i j / (nearInput p x i*nearOutput p x j)-edge x 2 0
noncomputable def discriminant (p : ℂ) (x : Pair) (j : Site) :=
  4*excess p x 2 j*excess p x 3 j-(excess p x 2 j+excess p x 3 j-excess p x 3 0)^2

/-- The pole singles out input 2 and output 0. The other matching edges
are cheaper, and both non-anchor output columns satisfy strict triangle inequalities. -/
structure Certificate (p : ℂ) (x : Pair) : Prop where
  input : 0 < nearInput p x 2
  output : 0 < nearOutput p x 0
  closestInput : ∀ i ≠ 2, nearInput p x 2 < nearInput p x i
  closestOutput : ∀ j ≠ 0, nearOutput p x 0 < nearOutput p x j
  matching : ∀ i ≠ 2, edge x i (Equiv.swap 0 2 i) < edge x 2 0
  anchor : 0 < excess p x 3 0
  first : ∀ j ∈ ({1,2} : Finset Site), 0 < excess p x 2 j
  second : ∀ j ∈ ({1,2} : Finset Site), 0 < excess p x 3 j
  triangles : ∀ j ∈ ({1,2} : Finset Site), 0 < discriminant p x j

private theorem Certificate.positive {p : ℂ} {x : Pair} (h : Certificate p x) :
    (∀ i, 0 < nearInput p x i) ∧ (∀ j, 0 < nearOutput p x j) :=
  ⟨fun i ↦ by by_cases v : i=2; simpa [v] using h.input; exact h.input.trans (h.closestInput i v),
   fun j ↦ by by_cases v : j=0; simpa [v] using h.output; exact h.output.trans (h.closestOutput j v)⟩

/-- Every finite copy count attains the distance of the anchor edge. -/
theorem Certificate.distance {p : ℂ} {x : Pair} (h : Certificate p x) (k : ℕ) [NeZero k] :
    orbitDist (amplify k (diagonal x.1)) (amplify k (diagonal x.2)) = ‖x.1 2-x.2 0‖ := by
  apply le_antisymm
  · apply (orbitDist_amplify_le ..).trans ((orbitDist_diagonal_match x.1 x.2 (Equiv.swap 0 2)).trans ?_)
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    by_cases e : i=2
    · subst i; simp
    · exact (h.matching i e).le
  let l := ‖x.1 2-p‖
  let m := ‖x.2 0-p‖
  let f := spectralInversion p l m
  have hl : 0 < l := lt_of_le_of_ne (norm_nonneg _) fun e ↦ h.input.ne' (by change l^2=0; rw [← e]; norm_num)
  have hm : 0 < m := lt_of_le_of_ne (norm_nonneg _) fun e ↦ h.output.ne' (by change m^2=0; rw [← e]; norm_num)
  have ha i : l ≤ ‖x.1 i-p‖ := by
    by_cases v : i=2
    · simp [l,v]
    · exact (sq_le_sq₀ hl.le (norm_nonneg _)).mp (h.closestInput i v).le
  have hb j : m ≤ ‖x.2 j-p‖ := by
    by_cases v : j=0
    · simp [m,v]
    · exact (sq_le_sq₀ hm.le (norm_nonneg _)).mp (h.closestOutput j v).le
  have e (i j : Site) : ‖f (x.1 i)-f (x.2 j)‖^2-‖x.1 2-x.2 0‖^2 = excess p x i j := by
    unfold excess nearInput nearOutput edge
    rw [spectralInversion_sq_distance p l m _ _ (sub_ne_zero.mp (norm_pos_iff.mp (hl.trans_le (ha i))))
      (sub_ne_zero.mp (norm_pos_iff.mp (hm.trans_le (hb j))))]
  apply spectralInversion_triangle_lower k x.1 x.2 {2,3} ({3}ᶜ : Finset Site) (by decide)
    (x.1 2) (x.1 3) p l m ‖x.1 2-x.2 0‖ (excess p x 3 0) hl hm (norm_nonneg _) h.anchor.le ha hb
    (fun i hi ↦ (show i=2 ∨ i=3 by simpa using hi).imp (congrArg x.1) (congrArg x.1))
  intro j hj
  change let a := ‖f (x.1 2)-f (x.2 j)‖^2-‖x.1 2-x.2 0‖^2
         let b := ‖f (x.1 3)-f (x.2 j)‖^2-‖x.1 2-x.2 0‖^2
         0 ≤ a ∧ 0 ≤ b ∧ (a+b-excess p x 3 0)^2 ≤ 4*a*b
  simp only [e]
  by_cases v : j=0
  · subst j
    have zero : excess p x 2 0 = 0 := by
      unfold excess
      field_simp [h.input.ne',h.output.ne']; ring
    simp [zero,h.anchor.le]
  · have mem := (show ∀ j : Site, j≠0 → j ∈ ({3}ᶜ : Finset Site) → j ∈ ({1,2} : Finset Site) by decide) j v hj
    exact ⟨(h.first j mem).le,(h.second j mem).le,sub_nonneg.mp (h.triangles j mem).le⟩

private theorem eventually_positive_on {y : Pair} (P : Site → Prop) (g : Site → Pair → ℝ)
    (hc : ∀ i, ContinuousAt (g i) y) (h : ∀ i, P i → 0 < g i y) :
    ∀ᶠ x in 𝓝 y, ∀ i, P i → 0 < g i x := by
  apply eventually_all.mpr
  intro i
  by_cases hi : P i
  · filter_upwards [continuousAt_const.eventually_lt (hc i) (h i hi)] with x hx
    exact fun _ ↦ hx
  · exact Eventually.of_forall fun _ h ↦ (hi h).elim

/-- Strictness makes the certificate stable under independent spectral perturbations. -/
theorem Certificate.eventually {p : ℂ} {y : Pair} (h : Certificate p y) :
    ∀ᶠ x in 𝓝 y, Certificate p x := by
  have ca (i : Site) : ContinuousAt (fun x : Pair ↦ nearInput p x i) y := by unfold nearInput; fun_prop
  have cb (j : Site) : ContinuousAt (fun x : Pair ↦ nearOutput p x j) y := by unfold nearOutput; fun_prop
  have ct (i j : Site) : ContinuousAt (fun x : Pair ↦ edge x i j) y := by unfold edge; fun_prop
  have ce (i j : Site) : ContinuousAt (fun x : Pair ↦ excess p x i j) y :=
    ((((ca 2).mul (cb 0)).mul (ct i j)).div ((ca i).mul (cb j))
      (mul_pos (h.positive.1 i) (h.positive.2 j)).ne').sub (ct 2 0)
  have cd (j : Site) : ContinuousAt (fun x : Pair ↦ discriminant p x j) y :=
    ((continuousAt_const.mul (ce 2 j)).mul (ce 3 j)).sub (((ce 2 j).add (ce 3 j)).sub (ce 3 0) |>.pow 2)
  have ai := eventually_positive_on (fun i ↦ i≠2) (fun i x ↦ nearInput p x i-nearInput p x 2)
    (fun i ↦ (ca i).sub (ca 2)) (fun i hi ↦ sub_pos.mpr (h.closestInput i hi))
  have bj := eventually_positive_on (fun j ↦ j≠0) (fun j x ↦ nearOutput p x j-nearOutput p x 0)
    (fun j ↦ (cb j).sub (cb 0)) (fun j hj ↦ sub_pos.mpr (h.closestOutput j hj))
  have arms := eventually_positive_on (fun i ↦ i≠2) (fun i x ↦ edge x 2 0-edge x i (Equiv.swap 0 2 i))
    (fun i ↦ (ct 2 0).sub (ct i _)) (fun i hi ↦ sub_pos.mpr (h.matching i hi))
  filter_upwards [continuousAt_const.eventually_lt (ca 2) h.input,
    continuousAt_const.eventually_lt (cb 0) h.output, ai, bj, arms,
    continuousAt_const.eventually_lt (ce 3 0) h.anchor,
    eventually_positive_on _ _ (ce 2) h.first, eventually_positive_on _ _ (ce 3) h.second,
    eventually_positive_on _ _ cd h.triangles] with x a b ai' bj' m' d q₁ q₂ tri
  exact ⟨a,b,fun i hi ↦ sub_pos.mp (ai' i hi),fun j hj ↦ sub_pos.mp (bj' j hj),
    fun i hi ↦ sub_pos.mp (m' i hi),d,q₁,q₂,tri⟩

end UnitaryOrbitAmplification.SharpSpectralInversion
