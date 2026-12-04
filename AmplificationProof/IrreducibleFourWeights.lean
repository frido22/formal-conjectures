/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.IrreducibleFourBlocks
public import AmplificationProof.IrreducibleFourPencils
public import AmplificationProof.Overlap
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-! # Multiplicity rigidity of fitting four-site summands -/

@[expose] public section

namespace UnitaryOrbitAmplification.IrreducibleFourExample

open Matrix Finset PencilData
open scoped Matrix.Norms.L2Operator

local notation "Four" => Fin 4

/-- The multiplicity of one original spectral site in a summand. -/
def siteMultiplicity {n : ℕ} (f : Fin n → Four) (u : Four) : ℕ :=
  (univ.filter fun i ↦ f i = u).card

private theorem count_sites {n : ℕ} (f : Fin n → Four) (s : Finset Four) :
    ∑ u ∈ s, siteMultiplicity f u = (univ.filter fun i ↦ f i ∈ s).card :=
  sum_card_fiberwise_eq_card_filter univ s f

private theorem count_all {n : ℕ} (f : Fin n → Four) :
    siteMultiplicity f 0 + siteMultiplicity f 1 + siteMultiplicity f 2 + siteMultiplicity f 3 = n := by
  simpa [Fin.sum_univ_four] using count_sites f univ

private theorem weight_sum {n : ℕ} (f : Fin n → Four) (w : Four → ℕ) :
    ∑ i, w (f i) = ∑ u, siteMultiplicity f u * w u := by
  rw [← sum_fiberwise univ f (fun i ↦ w (f i))]
  apply sum_congr rfl
  intro u _
  exact sum_const_nat fun i hi ↦ congrArg w (mem_filter.mp hi).2

def sourceWeights (s : Bool) : Four → ℕ := if s then ![1,1,2,1] else ![2,2,3,2]
def targetWeights (s : Bool) : Four → ℕ := if s then ![2,2,1,0] else ![3,3,1,2]

/-- Six disk inequalities and two pencil capacities used to count spectral labels
inside an arbitrary summand. -/
structure MultiplicityBounds (a b : Four → ℂ) (r : ℝ) : Prop where
  far : ∀ i ≠ 2, ∀ j < 2, r ≤ ‖a i-b j‖
  disks : ∀ u : Four, u = 1 ∨ u = 3 → ∃ (z : ℂ) (R : ℝ), 0 ≤ R ∧
    ‖b 0-z‖ ≤ R ∧ ‖b 1-z‖ ≤ R ∧ ∀ i ≠ 2, i ≠ u → R+r ≤ ‖a i-z‖
  pencils : ∀ {n : ℕ} [NeZero n] (f g : Fin n → Four),
    orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r → ∀ s : Bool,
    ∑ i, targetWeights s (g i) ≤ ∑ i, sourceWeights s (f i)

/-- Eight exact rational inertia counts for each of the two pencils imply
their capacities for every pair of spectral lists, including repeated labels. -/
theorem multiplicity_pencils_of_pivots (P : Bool → QMat 4) (sym : ∀ s, (P s)ᵀ=P s)
    (a b : Four → ℂ) (p q : Four → ℚ × ℚ) (r : ℚ)
    (hp : ∀ i, a i=qsite (p i).1 (p i).2) (hq : ∀ i, b i=qsite (q i).1 (q i).2)
    (counts : ∀ s i, pivots 3 (siteMatrix (P s) (p i).1 (p i).2 0) = some (sourceWeights s i) ∧
      pivots 3 (siteMatrix (P s) (q i).1 (q i).2 (-r)) = some (targetWeights s i))
    {n : ℕ} [NeZero n] (f g : Fin n → Four)
    (fit : orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < (r : ℝ)) (s : Bool) :
    ∑ i, targetWeights s (g i) ≤ ∑ i, sourceWeights s (f i) := by
  by_contra! gap
  have h := rationalCoordinatePencil_lower (P s) (sym s) (a ∘ f) (b ∘ g)
    (p ∘ f) (q ∘ g) (fun i ↦ hp (f i)) (fun i ↦ hq (g i)) r (sourceWeights s ∘ f) (targetWeights s ∘ g)
    (fun i ↦ ⟨(counts s (f i)).1,(counts s (g i)).2⟩) gap 1
  exact (h.trans (orbitDist_amplify_le ..)).not_gt fit

private theorem disk_capacity {a b : Four → ℂ} {r : ℝ} {n : ℕ} [NeZero n] (f g : Fin n → Four)
    (fit : orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r)
    (s t : Finset Four) (z : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (inside : ∀ j ∈ s, ‖b j-z‖ ≤ R) (outside : ∀ i ∉ t, R+r ≤ ‖a i-z‖) :
    ∑ j ∈ s, siteMultiplicity g j ≤ ∑ i ∈ t, siteMultiplicity f i := by
  rw [count_sites, count_sites]
  apply diagonal_disk_count 1 (b ∘ g) (a ∘ f) _ _ z hR
    (fun j hj ↦ inside (g j) (mem_filter.mp hj).2)
    (fun i hi ↦ outside (f i) (fun ht ↦ hi (mem_filter.mpr ⟨mem_univ _, ht⟩)))
    ((orbitDist_amplify_le ..).trans_lt ((orbitDist_comm ..).trans_lt fit))

local macro "site_bound" : tactic => `(tactic|
  (apply (sq_le_sq₀ (by first | exact norm_nonneg _ | norm_num [threshold])
    (by first | exact norm_nonneg _ | norm_num [threshold])).mp
   norm_num [threshold, inputs, outputs, site, cons_val_two, cons_val_three,
     Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]))

private theorem MultiplicityBounds.local_capacities {a b : Four → ℂ} {r : ℝ}
    (H : MultiplicityBounds a b r) {n : ℕ} (f g : Fin n → Four)
    (fit : orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r) :
    (∀ u, siteMultiplicity g 0 + siteMultiplicity g 1 ≤ siteMultiplicity f 2 + siteMultiplicity g u) ∧
    (∀ u, u = 1 ∨ u = 3 →
      siteMultiplicity g 0 + siteMultiplicity g 1 ≤ siteMultiplicity f 2 + siteMultiplicity f u) := by
  by_cases hn : n = 0
  · subst n
    simp [siteMultiplicity]
  let _ : NeZero n := ⟨hn⟩
  constructor
  rotate_left
  · intro u hu
    obtain ⟨z,R,pos,h₀,h₁,outside⟩ := H.disks u hu
    have cap := disk_capacity f g fit {0,1} {2,u} z R pos (by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by simpa using hj) with rfl|rfl
      exacts [h₀,h₁]) (by
      intro i hi
      have both : i ≠ 2 ∧ i ≠ u := by simpa using hi
      exact outside i both.1 both.2)
    have ne : (2 : Four) ≠ u := by omega
    simpa [ne] using cap
  have single (u : Four) (hu : u < 2) : siteMultiplicity g u ≤ siteMultiplicity f 2 := by
    have h := disk_capacity f g fit {u} {2} (b u) 0 le_rfl (by simp)
      (fun i hi ↦ by simpa using H.far i (by simpa using hi) u hu)
    simpa using h
  have p := H.pencils f g fit false
  have q := H.pencils f g fit true
  rw [weight_sum, weight_sum, Fin.sum_univ_four, Fin.sum_univ_four] at p q
  change siteMultiplicity g 0*3+siteMultiplicity g 1*3+siteMultiplicity g 2*1+siteMultiplicity g 3*2 ≤
    siteMultiplicity f 0*2+siteMultiplicity f 1*2+siteMultiplicity f 2*3+siteMultiplicity f 3*2 at p
  change siteMultiplicity g 0*2+siteMultiplicity g 1*2+siteMultiplicity g 2*1+siteMultiplicity g 3*0 ≤
    siteMultiplicity f 0*1+siteMultiplicity f 1*1+siteMultiplicity f 2*2+siteMultiplicity f 3*1 at q
  have cf := count_all f
  have cg := count_all g
  have l := single 0 (by decide)
  have t := single 1 (by decide)
  intro u
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl|rfl <;> omega

/-- In every balanced decomposition fitting below the threshold, each individual
summand contains all eight spectral sites with exactly the same multiplicity.
The summands and their internal multiplicities are arbitrary. -/
theorem MultiplicityBounds.summand_multiplicities {a b : Four → ℂ} {r : ℝ} (H : MultiplicityBounds a b r)
    {B : Type*} [Fintype B] {k : ℕ}
    (n : B → ℕ) (f g : ∀ h, Fin (n h) → Four)
    (counts : ∀ u : Four, (∑ h, siteMultiplicity (f h) u) = k ∧ (∑ h, siteMultiplicity (g h) u) = k)
    (fit : ∀ h, orbitDist (diagonal (a ∘ f h)) (diagonal (b ∘ g h)) < r) :
    ∀ h, ∃ m : ℕ, n h = 4*m ∧ ∀ u, siteMultiplicity (f h) u = m ∧ siteMultiplicity (g h) u = m := by
  classical
  let A h := siteMultiplicity (f h)
  let B' h := siteMultiplicity (g h)
  have caps := fun h ↦ H.local_capacities (f h) (g h) (fit h)
  have equal (w : B → ℕ) (hw : ∑ h, w h = k) (le : ∀ h, B' h 0+B' h 1 ≤ A h 2+w h) (h : B) :
      B' h 0 + B' h 1 = A h 2 + w h := by
    have sum : (∑ h, (B' h 0+B' h 1)) = ∑ h, (A h 2+w h) := by
      simp only [sum_add_distrib, A, B', hw, (counts 0).2, (counts 1).2, (counts 2).1]
    exact (sum_eq_sum_iff_of_le (s := univ) (fun j _ ↦ le j)).mp sum h (mem_univ h)
  have out (h) (u : Four) := equal (fun j ↦ B' j u) (counts u).2 (fun j ↦ (caps j).1 u) h
  have src (h) (u : Four) (hu : u = 1 ∨ u = 3) :=
    equal (fun j ↦ A j u) (counts u).1 (fun j ↦ (caps j).2 u hu) h
  intro h
  have hz := out h 0
  have ho := out h 1
  have h2 := out h 2
  have h3 := out h 3
  have a1 := src h 1 (.inl rfl)
  have a3 := src h 3 (.inr rfl)
  have ta : A h 0 + A h 1 + A h 2 + A h 3 = n h := count_all (f h)
  have tb : B' h 0 + B' h 1 + B' h 2 + B' h 3 = n h := count_all (g h)
  change ∃ m : ℕ, n h = 4*m ∧ ∀ u, A h u = m ∧ B' h u = m
  refine ⟨A h 2, by omega, ?_⟩
  intro u
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl|rfl <;> constructor <;> omega

private theorem partition_count {m n k : ℕ} (p : Fin m ⊕ Fin n ≃ Four × Fin k) (u : Four) :
    siteMultiplicity (fun i ↦ (p (.inl i)).1) u + siteMultiplicity (fun i ↦ (p (.inr i)).1) u = k := by
  let weight (x : Four × Fin k) : ℕ := if x.1 = u then 1 else 0
  have row (a : Four) : (∑ j : Fin k, weight (a,j)) = if a = u then k else 0 := by
    by_cases he : a = u <;> simp [weight, he]
  have total : (∑ x, weight x) = k := by
    rw [Fintype.sum_prod_type]
    simp only [row]
    simp
  have h := (p.sum_comp weight).trans total
  rw [Fintype.sum_sum_type] at h
  simpa [weight, siteMultiplicity] using h

/-- A proper split of four simple spectral coordinates necessarily costs at least
the multiplicity threshold. -/
theorem MultiplicityBounds.split_lower {a b : Four → ℂ} {r : ℝ} (H : MultiplicityBounds a b r)
    {m n : ℕ} [NeZero m] [NeZero n] (p q : Fin m ⊕ Fin n ≃ Four) (hm : m < 4) :
    r ≤ max (orbitDist (diagonal (a ∘ p ∘ Sum.inl)) (diagonal (b ∘ q ∘ Sum.inl)))
      (orbitDist (diagonal (a ∘ p ∘ Sum.inr)) (diagonal (b ∘ q ∘ Sum.inr))) := by
  by_contra! small
  let dim := fun s : Bool ↦ if s then m else n
  let sites (e : Fin m ⊕ Fin n ≃ Four) : (s : Bool) → Fin (dim s) → Four
    | true => fun i ↦ e (.inl i)
    | false => fun i ↦ e (.inr i)
  have total (e : Fin m ⊕ Fin n ≃ Four) (u : Four) : (∑ s, siteMultiplicity (sites e s) u) = 1 := by
    rw [Fintype.sum_bool]
    exact partition_count (e.trans (Equiv.prodUnique Four (Fin 1)).symm) u
  have fit (s : Bool) : orbitDist (diagonal (a ∘ sites p s)) (diagonal (b ∘ sites q s)) < r := by
    cases s
    · exact (le_max_right ..).trans_lt small
    · exact (le_max_left ..).trans_lt small
  obtain ⟨t,ht,_⟩ := H.summand_multiplicities dim (sites p) (sites q) (fun u ↦ ⟨total p u,total q u⟩) fit true
  change m = 4*t at ht
  have := NeZero.pos m
  omega

private def skip (i : Four) : Fin 3 ⊕ Fin 1 ≃ Four :=
  (Equiv.sumCongr (.refl _) (Equiv.equivPUnit _ : Fin 1 ≃ Unit)).trans
    ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv' i).symm)

/-- At one copy, every unitary with a proper spectral block costs at least the threshold. -/
theorem MultiplicityBounds.block_lower {a b : Four → ℂ} {r : ℝ} (H : MultiplicityBounds a b r)
    (U : unitaryGroup Four ℂ) (cut : HasProperSiteBlock U) : r ≤ ‖spectralResidual a b U.val‖ := by
  rcases cut with ⟨i,j,h⟩ | ⟨p,q,h⟩
  · exact (H.split_lower (skip i) (skip j) (by decide)).trans
      (spectral_block_lower a b U (skip i) (skip j) fun s _ ↦ h _ (j.succAbove_ne s))
  · exact (H.split_lower p q (by decide)).trans (spectral_block_lower a b U p q h)

end UnitaryOrbitAmplification.IrreducibleFourExample
