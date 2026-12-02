/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Amplification.Compression
public import Mathlib.Combinatorics.Hall.Basic

/-! # A two-row Hall obstruction bounds the matching error -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {I : Type*} [Fintype I]

/-- Without a permutation of cost at most the threshold, a deficient rectangle has
every cross distance strictly above it. -/
theorem exists_strictly_far_rectangle (a b : I → ℂ) (d : ℝ)
    (hn : ¬ ∃ σ : Equiv.Perm I, ∀ i, ‖a i - b (σ i)‖ ≤ d) :
    ∃ s t : Finset I, Fintype.card I < s.card + t.card ∧
      ∀ i ∈ s, ∀ j ∈ t, d < ‖a i - b j‖ := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖a i - b j‖ ≤ d
  have deficient : ∃ s : Finset I, (s.biUnion N).card < s.card := by
    by_contra! hall
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
    exact hn ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),
      fun i ↦ (Finset.mem_filter.mp (hm i)).2⟩
  obtain ⟨s, hs⟩ := deficient
  refine ⟨s, (s.biUnion N)ᶜ, ?_, ?_⟩
  · have := (s.biUnion N).card_add_card_compl
    omega
  · intro i hi j hj
    exact lt_of_not_ge fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)

private abbrev V3 := EuclideanSpace ℂ (Fin 3)

private noncomputable def v3 (x y z : ℂ) : V3 := toLp 2 ![x,y,z]

private theorem v3_norm (x y z : ℂ) :
    ‖v3 x y z‖^2=‖x‖^2+‖y‖^2+‖z‖^2 := by
  simp [v3,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,add_assoc]

private theorem unit_pair (x y : ℂ) (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 1) :
    ∃ v : V3, ‖v‖ = 1 ∧ (∑ l, star (v l) * v3 1 0 0 l) = x ∧
      (∑ l, star (v l) * v3 0 1 0 l) = y := by
  let t := Real.sqrt (1 - ‖x‖ ^ 2 - ‖y‖ ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t ^ 2 = 1 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨v3 (star x) (star y) t, ?_, ?_, ?_⟩
  · have hn := v3_norm (star x) (star y) t
    simp only [norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, ht₂] at hn
    nlinarith [norm_nonneg (v3 (star x) (star y) (t : ℂ))]
  · simp [v3, Fin.sum_univ_three]
  · simp [v3, Fin.sum_univ_three]

variable [DecidableEq I] [Nonempty I]

/-- Orthogonal source directions give a closed condition involving only the
two distances from every retained output. -/
theorem orbitDist_amplify_lower_of_two_site_harmonic (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hs : Fintype.card I<S.card+T.card) (u v : ℂ)
    (ha : ∀ i∈S, a i=u ∨ a i=v) {r : ℝ} (hr : 0<r)
    (hfar : ∀ j∈T, r≤‖b j-u‖ ∧ r≤‖b j-v‖)
    (harm : ∀ j∈T, (r/‖b j-u‖)^2+(r/‖b j-v‖)^2≤1) :
    r≤orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  let X (j : I) := (r : ℂ)/(b j-u)
  let Y (j : I) := (r : ℂ)/(b j-v)
  have out (j : {j // j ∈ T}) := unit_pair (X j) (Y j) (by
    simpa only [X, Y, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] using harm j j.property)
  choose V hV hX hY using out
  let input (i : I) := if a i=u then v3 1 0 0 else v3 0 1 0
  let output (j : I) := if hj : j∈T then V ⟨j,hj⟩ else v3 1 0 0
  have h₁ : ‖v3 1 0 0‖ = 1 := by
    have hn := v3_norm 1 0 0
    simp only [norm_one, norm_zero, zero_pow (by decide : 2 ≠ 0), one_pow, add_zero] at hn
    nlinarith [norm_nonneg (v3 1 0 0)]
  have h₂ : ‖v3 0 1 0‖ = 1 := by
    have hn := v3_norm 0 1 0
    simp only [norm_one, norm_zero, zero_pow (by decide : 2 ≠ 0), one_pow, add_zero, zero_add] at hn
    nlinarith [norm_nonneg (v3 0 1 0)]
  have hI (i : I) : ‖input i‖=1 := by
    dsimp [input]; split_ifs
    · exact h₁
    · exact h₂
  have hO (j : I) : ‖output j‖=1 := by
    dsimp [output]; split_ifs with hj
    · exact hV ⟨j,hj⟩
    · exact h₁
  apply le_ciInf
  intro W
  change r≤‖amplify k (diagonal a)-star W.val*amplify k (diagonal b)*W.val‖
  rw [← norm_intertwiner,amplify_diagonal,amplify_diagonal,← spectralResidual_eq]
  have hlower := schur_rectangle_lower a b W S T hs (r : ℂ) input output hI hO
  rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at hlower
  apply hlower
  intro i hi j hj
  have hu := norm_pos_iff.mp (hr.trans_le (hfar j hj).1)
  have hv := norm_pos_iff.mp (hr.trans_le (hfar j hj).2)
  by_cases hh : a i=u
  · simp only [input,ite_eq_left hh,output,dite_eq_left hj,hX ⟨j,hj⟩,hh]
    exact div_mul_cancel₀ _ hu
  · have he := (ha i hi).resolve_left hh
    simp only [input,ite_eq_right hh,output,dite_eq_left hj,hY ⟨j,hj⟩,he]
    exact div_mul_cancel₀ _ hv

private theorem matching_le_sqrt_two_of_two_rows {n : ℕ} [NeZero n]
    (rows : ∀ S T : Finset (Fin n), n < S.card + T.card →
      (∃ x y, x ∈ S ∧ y ∈ S ∧ n < ({x, y} : Finset (Fin n)).card + T.card) ∨
       ∃ x y, x ∈ T ∧ y ∈ T ∧ n < ({x, y} : Finset (Fin n)).card + S.card)
    (k : ℕ) [NeZero k] (a b : Fin n → ℂ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖a i - b (σ i)‖ ≤
      Real.sqrt 2 * orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  let d := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  have hd : 0 ≤ d := le_ciInf fun _ ↦ norm_nonneg _
  have hsqrt : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsquare : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hsone : 1≤Real.sqrt 2 := by nlinarith
  by_contra hn
  obtain ⟨S,T,hsize,hfar⟩ := exists_strictly_far_rectangle a b (Real.sqrt 2*d) hn
  rw [Fintype.card_fin] at hsize
  have smax : S.card≤n := by simpa using S.card_le_univ
  have tmax : T.card≤n := by simpa using T.card_le_univ
  have hST := (Finset.card_pos.mp (show 0<S.card by omega)).product (Finset.card_pos.mp (show 0<T.card by omega))
  obtain ⟨z,hz,hmin⟩ := (S ×ˢ T).exists_min_image (fun z ↦ ‖a z.1-b z.2‖) hST
  have near := hfar z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
  have hnear : d<‖a z.1-b z.2‖/Real.sqrt 2 := (lt_div_iff₀ hsqrt).mpr (by rwa [mul_comm])
  obtain ⟨r,hdr,hr⟩ := exists_between hnear
  have hrp := hd.trans_lt hdr
  have far (i : Fin n) (hi : i∈S) (j : Fin n) (hj : j∈T) : r*Real.sqrt 2≤‖a i-b j‖ :=
    ((lt_div_iff₀ hsqrt).mp hr).le.trans (hmin (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩))
  have lower (v w : Fin n → ℂ) (x y : Fin n) (U : Finset (Fin n)) (hs : n<({x,y} : Finset (Fin n)).card+U.card)
      (hsep : ∀ j∈U, r*Real.sqrt 2≤‖w j-v x‖ ∧ r*Real.sqrt 2≤‖w j-v y‖) :
      r≤orbitDist (amplify k (diagonal v)) (amplify k (diagonal w)) := by
    have hr₂ : r≤r*Real.sqrt 2 := le_mul_of_one_le_right hrp.le hsone
    have half (l : ℝ) (hl : r*Real.sqrt 2≤l) : (r/l)^2≤1/2 := by
      have hlp := (mul_pos hrp hsqrt).trans_le hl
      have hratio : r/l≤1/Real.sqrt 2 := (div_le_div_iff₀ hlp hsqrt).mpr (by simpa only [one_mul] using hl)
      simpa only [div_pow,one_pow,hsquare] using pow_le_pow_left₀ (div_nonneg hrp.le hlp.le) hratio 2
    apply orbitDist_amplify_lower_of_two_site_harmonic k v w {x,y} U (by simpa using hs) (v x) (v y) _ hrp
    · intro j hj
      exact ⟨hr₂.trans (hsep j hj).1,hr₂.trans (hsep j hj).2⟩
    · intro j hj
      linarith only [half _ (hsep j hj).1,half _ (hsep j hj).2]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact Or.inl rfl
      · exact Or.inr (congrArg v (Finset.mem_singleton.mp hi))
  rcases rows S T hsize with ⟨x,y,hx,hy,hs⟩|⟨x,y,hx,hy,hs⟩
  · apply hdr.not_ge (lower a b x y T hs ?_)
    intro j hj
    exact ⟨(far x hx j hj).trans_eq (norm_sub_rev ..),(far y hy j hj).trans_eq (norm_sub_rev ..)⟩
  · apply hdr.not_ge ((lower b a x y S hs ?_).trans_eq (orbitDist_comm ..))
    intro i hi
    exact ⟨far i hi x hx,far i hi y hy⟩

/-- In order four the amplified orbit distance times square root two always
admits a simultaneous matching of the four physical spectral sites. -/
theorem order_four_matching_le_sqrt_two_amplified (k : ℕ) [NeZero k] (a b : Fin 4 → ℂ) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, ‖a i-b (σ i)‖≤
      Real.sqrt 2*orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) :=
  matching_le_sqrt_two_of_two_rows (by decide) k a b

end UnitaryOrbitAmplification
