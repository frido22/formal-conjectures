/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RankTwoContact

/-! # Four-dimensional contact certificates for weighted spectral types -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix HyperplaneCoordinates
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

/-- Physical occurrences of the spectral types in a chosen set. -/
abbrev contactOccurrences (f : K → I) (s : Finset I) : Finset K :=
  Finset.univ.filter fun p ↦ f p ∈ s

omit [Fintype I] in
/-- In a four-dimensional moving pencil, occurrences of the same spectral type
share the same protected zero and the same moving eigenvalue. Thus the count gap
can be summed over arbitrary multiplicities of the two families. -/
theorem weighted_surplus_of_balanced_differences (A B : I → ℝ → Mat J)
    (f g : K → I) (hdim : Fintype.card J=4)
    (hA : ∀ i x, (A i x).IsHermitian) (hB : ∀ i x, (B i x).IsHermitian)
    (p q : I → ℕ) (r u : I → ℝ) (s t : Finset I)
    (hsize : Fintype.card K < (contactOccurrences f s).card+(contactOccurrences g t).card)
    (ha : ∀ i x, negativeCount (A i x) = p i + (if x < r i then 1 else 0))
    (hb : ∀ j x, negativeCount (B j x) = q j + (if x < u j then 1 else 0))
    (ha' : ∀ i x, nonpositiveCount (A i x) = p i + 1 + (if x ≤ r i then 1 else 0))
    (hb' : ∀ j x, nonpositiveCount (B j x) = q j + 1 + (if x ≤ u j then 1 else 0))
    (hAA : ∀ i j, i≠j → ∀ x, negativeCount (A j x-A i x)=2)
    (hBB : ∀ i j, i≠j → ∀ x, negativeCount (B j x-B i x)=2)
    (hAB : ∀ i ∈ s, ∀ j ∈ t, ∀ x, negativeCount (B j x-A i x)=2)
    (hBA : ∀ j ∈ t, ∀ i ∈ s, ∀ x, negativeCount (A i x-B j x)=2) :
    ∃ x : ℝ, (∑ i, negativeCount (A (f i) x)) < ∑ j, nonpositiveCount (B (g j) x) := by
  have same (P : I → ℝ → Mat J) (w : I → ℕ) (v : I → ℝ)
      (herm : ∀ i x, (P i x).IsHermitian)
      (hn : ∀ i x, negativeCount (P i x)=w i+(if x<v i then 1 else 0))
      (hw : ∀ i x, nonpositiveCount (P i x)=w i+1+(if x≤v i then 1 else 0))
      (hlink : ∀ i j, i≠j → ∀ x, negativeCount (P j x-P i x)=2) (i j : I) (x : ℝ) :
      nonpositiveCount (P i x) ≤ negativeCount (P j x)+2 := by
    by_cases h : i=j
    · subst j
      rw [hw,hn]
      split_ifs <;> omega
    · exact nonpositiveCount_le_negativeCount_add_two _ _ (herm i x) (herm j x) hdim (hlink i j h x)
  apply fourDimensional_hall_surplus (fun i ↦ A (f i)) (fun j ↦ B (g j))
    (p ∘ f) (q ∘ g) (r ∘ f) (u ∘ g) _ _ hsize
    (fun i ↦ ha (f i)) (fun j ↦ hb (g j)) (fun i x ↦ (ha' (f i) x).ge) (fun j x ↦ (hb' (g j) x).ge)
    (fun i j _ x ↦ same A p r hA ha ha' hAA (f i) (f j) x)
    (fun i j _ x ↦ same B q u hB hb hb' hBB (g i) (g j) x)
  · intro i hi j hj x
    exact nonpositiveCount_le_negativeCount_add_two _ _ (hA (f i) x) (hB (g j) x) hdim
      (hAB _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2 x)
  · intro j hj i hi x
    exact nonpositiveCount_le_negativeCount_add_two _ _ (hB (g j) x) (hA (f i) x) hdim
      (hBA _ (Finset.mem_filter.mp hj).2 _ (Finset.mem_filter.mp hi).2 x)

variable [Nonempty K]

/-- Common hyperplane contacts on the types certify a lower bound on every weighted
list with a deficient strictly far rectangle of physical occurrences. -/
theorem weighted_four_dimensional_contact_rectangle (a b : I → ℂ) (f g : K → I) (s t : Finset I)
    (hsize : Fintype.card K < (contactOccurrences f s).card+(contactOccurrences g t).card)
    (ha : Function.Injective a) (hb : Function.Injective b) (lo hi : ℝ)
    (hfar : ∀ i ∈ s, ∀ j ∈ t, |hi-lo| < ‖a i-b j‖)
    (S : Mat Spin) (hS : S.IsHermitian) (W : Matrix Spin Plane ℂ) (h₁ : Wᴴ*W=1) (h₂ : W*Wᴴ=1)
    (hA : ∀ i, ∃ v : Matrix Spin Unit ℂ, v≠0 ∧ shiftedSite S (a i) hi*v=0 ∧ (Wᴴ*v).toRows₂=0)
    (hB : ∀ j, ∃ v : Matrix Spin Unit ℂ, v≠0 ∧ shiftedSite S (b j) lo*v=0 ∧ (Wᴴ*v).toRows₂=0)
    (k : ℕ) [NeZero k] :
    hi-lo ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) := by
  classical
  have : Nonempty I := ⟨f (Classical.choice (inferInstance : Nonempty K))⟩
  apply amplified_lower_bound_of_vanishing_site_errors (a ∘ f) (b ∘ g) lo hi _ k
  intro ε hε
  obtain ⟨η, hη, hAA, hBB, hAB⟩ := exists_uniform_spin_margin a b s t lo hi ha hb hfar
  let δ := min η ε
  have hδ : 0 < δ := lt_min hη hε
  choose E p r hE hnE hx using fun i ↦ site_crossing_in_plane W h₁ h₂ S hS (a i) hi δ hδ (hA i)
  choose F q u hF hnF hy using fun j ↦ site_crossing_in_plane W h₁ h₂ S hS (b j) lo δ hδ (hB j)
  let A i x := shiftedSite (update W S x) (a i) hi + E i
  let B j x := shiftedSite (update W S x) (b j) lo + F j
  have hermA i x : (A i x).IsHermitian := (shiftedSite_hermitian (update_hermitian W hS x) _ _).add (hE i)
  have hermB j x : (B j x).IsHermitian := (shiftedSite_hermitian (update_hermitian W hS x) _ _).add (hF j)
  have he i := (hnE i).trans_le (min_le_left η ε)
  have hf j := (hnF j).trans_le (min_le_left η ε)
  have same (f : I → ℂ) (Z : I → Mat Spin) (hZ : ∀ i, (Z i).IsHermitian) (hn : ∀ i, ‖Z i‖ < η)
      (w : ℝ) (hh : ∀ i j, i ≠ j → 2*η < ‖f i-f j‖) (i j : I) (hij : i ≠ j) (x : ℝ) :
      negativeCount ((shiftedSite (update W S x) (f j) w + Z j) -
        (shiftedSite (update W S x) (f i) w + Z i)) = 2 := by
    apply perturbed_shiftedSite_negativeCount _ _ _ _ _ _ _ (hZ j) (hZ i)
    rw [sub_self, abs_zero]
    linarith [hh j i hij.symm, hn i, hn j]
  obtain ⟨x, hgap⟩ := weighted_surplus_of_balanced_differences A B f g (by decide) hermA hermB
    p q r u s t hsize (fun i x ↦ (hx i x).1) (fun j x ↦ (hy j x).1)
    (fun i x ↦ (hx i x).2) (fun j x ↦ (hy j x).2) (same a E hE he hi hAA)
    (same b F hF hf lo hBB) (fun i hi' j hj' x ↦ by
      apply perturbed_shiftedSite_negativeCount _ _ _ _ _ _ _ (hF j) (hE i)
      rw [abs_sub_comm lo hi, norm_sub_rev (b j) (a i)]
      linarith [hAB i hi' j hj', he i, hf j]) (fun j hj' i hi' x ↦ by
      apply perturbed_shiftedSite_negativeCount _ _ _ _ _ _ _ (hE i) (hF j)
      linarith [hAB i hi' j hj', he i, hf j])
  refine ⟨2, inferInstance, update W S x, fun i ↦ A (f i) x, fun j ↦ B (g j) x,
    update_hermitian W hS x, fun i ↦ hermA (f i) x, fun j ↦ hermB (g j) x, ?_, ?_, hgap⟩
  · intro i
    simpa only [A, Function.comp_apply, add_sub_cancel_left] using ((hnE (f i)).le.trans (min_le_right η ε))
  · intro j
    simpa only [B, Function.comp_apply, add_sub_cancel_left] using ((hnF (g j)).le.trans (min_le_right η ε))


/-- A two-column stationary contact at an unweighted triple certifies the same
distance against arbitrary multiplicities of its six spectral sites whenever
the physical occurrences of the strictly far rectangle are deficient. -/
theorem rank_two_stationary_weighted_rectangle (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : K → Fin 3) (U : unitaryGroup (Fin 3) ℂ) (X Y : Matrix (Fin 3) (Fin 2) ℂ)
    (d : ℝ) (hd : 0 ≤ d) (s t : Finset (Fin 3))
    (hsize : Fintype.card K < (contactOccurrences f s).card + (contactOccurrences g t).card)
    (ha : Function.Injective a) (hb : Function.Injective b) (hfar : ∀ i ∈ s, ∀ j ∈ t, d < ‖a i-b j‖) :
    let A := diagonal a
    let B := U.val * diagonal b * U.valᴴ
    (A-B)*Y=d • X → (A-B)ᴴ*X=d • Y → ((Y*Xᴴ)*A+(Y*Xᴴ)ᴴ*Aᴴ).IsHermitian →
    (fromRows Yᴴ Xᴴ).rank=3 →
      d ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) := by
  intro A B hx hy hc hrank
  let T := fromRows Yᴴ Xᴴ
  obtain ⟨L,hL⟩ := exists_left_inverse_of_rank_three T hrank
  obtain ⟨W, hW₁, hW₂, hplane⟩ := exists_chart_of_rank_le_three T (by simpa using T.rank_le_card_width)
  obtain ⟨S, hS, hsA, hsB⟩ := exact_contacts_of_left_inverse A B X Y d hx hy hc L hL
  change S*T+frameAction A T = 0 at hsA
  change S*T+frameAction B T = (-d) • T at hsB
  have he (f : Fin 3 → ℂ) (i : Fin 3) : diagonal f *ᵥ Pi.single i 1 = f i • Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [mulVec_diagonal, h]
  have hn (i : Fin 3) : (Pi.single i 1 : Fin 3 → ℂ) ≠ 0 := by
    intro h
    simpa using congrFun h i
  have hfar' : ∀ i ∈ s, ∀ j ∈ t, |0-(-d)| < ‖a i-b j‖ := by simpa [abs_of_nonneg hd] using hfar
  have hU : U.valᴴ*U.val = 1 := U.property.1
  suffices h : 0-(-d) ≤ orbitDist (amplify k (diagonal (a ∘ f))) (amplify k (diagonal (b ∘ g))) by simpa using h
  apply weighted_four_dimensional_contact_rectangle a b f g s t hsize ha hb (-d) 0 hfar' S hS W hW₁ hW₂ _ _ k
  · intro i
    apply frame_site_witness A T L hL W hplane S 0 (by simpa using hsA) (a i) (Pi.single i 1) (he a i) _ (hn i)
    change (diagonal a)ᴴ *ᵥ _ = _
    rw [diagonal_conjTranspose]
    exact he (star a) i
  · intro j
    let u := U.val *ᵥ Pi.single j 1
    have eig (f : Fin 3 → ℂ) : (U.val * diagonal f * U.valᴴ) *ᵥ u = f j • u := by
      rw [show (U.val * diagonal f * U.valᴴ) *ᵥ u = U.val *ᵥ (diagonal f *ᵥ Pi.single j 1) by
        simp only [u, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]]
      rw [he, mulVec_smul]
    apply frame_site_witness B T L hL W hplane S (-d) hsB (b j) u (eig b)
    · simpa only [B, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
        Matrix.mul_assoc] using
        (show (U.val * diagonal (star b) * U.valᴴ) *ᵥ u = star (b j) • u from eig (star b))
    · intro h
      have hu := congrArg (fun v : Fin 3 → ℂ ↦ U.valᴴ *ᵥ v) h
      simp only [u, mulVec_mulVec, hU, one_mulVec, mulVec_zero] at hu
      exact hn j hu

end UnitaryOrbitAmplification
