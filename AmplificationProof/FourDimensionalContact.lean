/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.InertiaComparison

/-! # A common rank-one update at four-dimensional contacts -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix

local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- At a finite clique of sites with one permanent zero and one moving eigenvalue,
choose the largest crossing among the sites with largest eventual negative count.
The weak count at that crossing forces every linked strict count into the same bin. -/
private theorem simultaneous_crossing {I : Type*} (c : Finset I) (hc : c.Nonempty)
    (h : I → ℕ) (r : I → ℝ)
    (link : ∀ i ∈ c, ∀ j ∈ c, i ≠ j → ∀ x : ℝ,
      h i + 1 + (if x ≤ r i then 1 else 0) ≤ h j + (if x < r j then 1 else 0) + 2) :
    ∃ x : ℝ, ∃ k : ℕ, ∀ i ∈ c, h i + (if x < r i then 1 else 0) = k := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image c h hc
  let s := c.filter fun j ↦ h j = h i
  obtain ⟨p, hp, hr⟩ := Finset.exists_max_image s r
    (show s.Nonempty from ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩)
  obtain ⟨hpc, hpi⟩ := Finset.mem_filter.mp hp
  refine ⟨r p, h i, fun j hj ↦ le_antisymm ?_ ?_⟩
  · by_cases he : h j = h i
    · have hle := hr j (Finset.mem_filter.mpr ⟨hj, he⟩)
      simp [he, not_lt.mpr hle]
    · have hle := hmax j hj
      split <;> omega
  · by_cases he : p = j
    · subst j
      simp [hpi]
    · have hl := link p hpc j hj he (r p)
      simp only [le_refl, ↓reduceIte, hpi] at hl
      omega

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem negativeCount_le_nonpositive (M : Mat J) : negativeCount M ≤ nonpositiveCount M := by
  simp only [negativeCount, nonpositiveCount, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ (fun _ h ↦ le_of_lt h))

/-- A deficient rectangle can absorb missing protected sites outside it. Each
listed exception costs at most one in the count bound. Only the sites on the
rectangle need the full crossing formulas. -/
theorem fourDimensional_hall_gain (A B : I → ℝ → Mat J)
    (a b : I → ℕ) (r q : I → ℝ) (s t eA eB : Finset I) (hs : s.Nonempty) (ht : t.Nonempty)
    (ha : ∀ i ∈ s, ∀ x, negativeCount (A i x) = a i + (if x < r i then 1 else 0))
    (hb : ∀ j ∈ t, ∀ x, negativeCount (B j x) = b j + (if x < q j then 1 else 0))
    (ha' : ∀ i ∈ s, ∀ x, a i + 1 + (if x ≤ r i then 1 else 0) ≤ nonpositiveCount (A i x))
    (hb' : ∀ j ∈ t, ∀ x, b j + 1 + (if x ≤ q j then 1 else 0) ≤ nonpositiveCount (B j x))
    (hpa : ∀ i ∉ eA, ∀ x, negativeCount (A i x) + 1 ≤ nonpositiveCount (A i x))
    (hpb : ∀ j ∉ eB, ∀ x, negativeCount (B j x) + 1 ≤ nonpositiveCount (B j x))
    (hAA : ∀ i j, i ≠ j → ∀ x, nonpositiveCount (A i x) ≤ negativeCount (A j x) + 2)
    (hBB : ∀ i j, i ≠ j → ∀ x, nonpositiveCount (B i x) ≤ negativeCount (B j x) + 2)
    (hAB : ∀ i ∈ s, ∀ j ∈ t, ∀ x, nonpositiveCount (A i x) ≤ negativeCount (B j x) + 2)
    (hBA : ∀ j ∈ t, ∀ i ∈ s, ∀ x, nonpositiveCount (B j x) ≤ negativeCount (A i x) + 2) :
    ∃ x : ℝ, (∑ i, negativeCount (A i x)) + s.card + t.card ≤
      (∑ j, nonpositiveCount (B j x)) + Fintype.card I + eA.card + eB.card := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs
  obtain ⟨j₀, hj₀⟩ := ht
  let c := s.disjSum t
  have hcl : c.Nonempty := ⟨Sum.inl i₀, Finset.inl_mem_disjSum.mpr hi₀⟩
  have hlink (i) (hi : i ∈ c) (j) (hj : j ∈ c) (hne : i ≠ j) (x : ℝ) :
      Sum.elim a b i + 1 + (if x ≤ Sum.elim r q i then 1 else 0) ≤
        Sum.elim a b j + (if x < Sum.elim r q j then 1 else 0) + 2 := by
    rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have H := (ha' i (Finset.inl_mem_disjSum.mp hi) x).trans (hAA i j (fun h ↦ hne (congrArg Sum.inl h)) x)
      rw [ha j (Finset.inl_mem_disjSum.mp hj)] at H
      convert! H using 1
    · have H := (ha' i (Finset.inl_mem_disjSum.mp hi) x).trans (hAB i (Finset.inl_mem_disjSum.mp hi) j (Finset.inr_mem_disjSum.mp hj) x)
      rw [hb j (Finset.inr_mem_disjSum.mp hj)] at H
      convert! H using 1
    · have H := (hb' i (Finset.inr_mem_disjSum.mp hi) x).trans (hBA i (Finset.inr_mem_disjSum.mp hi) j (Finset.inl_mem_disjSum.mp hj) x)
      rw [ha j (Finset.inl_mem_disjSum.mp hj)] at H
      convert! H using 1
    · have H := (hb' i (Finset.inr_mem_disjSum.mp hi) x).trans (hBB i j (fun h ↦ hne (congrArg Sum.inr h)) x)
      rw [hb j (Finset.inr_mem_disjSum.mp hj)] at H
      convert! H using 1
  obtain ⟨x, k, hk⟩ := simultaneous_crossing c hcl (Sum.elim a b) (Sum.elim r q) hlink
  have hsa (i) (hi : i ∈ s) : negativeCount (A i x) = k := by
    rw [ha i hi]
    exact hk (.inl i) (Finset.inl_mem_disjSum.mpr hi)
  have htb (j) (hj : j ∈ t) : negativeCount (B j x) = k := by
    rw [hb j hj]
    exact hk (.inr j) (Finset.inr_mem_disjSum.mpr hj)
  have hwt (j) (hj : j ∈ t) : k + 1 ≤ nonpositiveCount (B j x) := by
    have hl := hb' j hj x
    have hn := htb j hj
    rw [hb j hj] at hn
    by_cases h : x < q j
    · simp [h, h.le] at hl hn
      omega
    · simp [h] at hn
      split at hl <;> omega
  have hL (i) : negativeCount (A i x) ≤ k + (if i ∈ sᶜ then 1 else 0) + (if i ∈ eA then 1 else 0) := by
    by_cases hi : i ∈ s
    · simp [hi, hsa i hi]
    · have h₁ := hAA i i₀ (fun h ↦ hi (h ▸ hi₀)) x
      rw [hsa i₀ hi₀] at h₁
      simp only [Finset.mem_compl, hi, not_false_eq_true, ↓reduceIte]
      by_cases he : i ∈ eA
      · have H := negativeCount_le_nonpositive (A i x)
        simp [he]
        omega
      · have H := hpa i he x
        simp [he]
        omega
  have hR (j) : k + (if j ∈ t then 1 else 0) ≤ nonpositiveCount (B j x) + (if j ∈ eB then 1 else 0) := by
    by_cases hj : j ∈ t
    · simp only [hj, ↓reduceIte]
      exact (hwt j hj).trans (Nat.le_add_right ..)
    · have h₁ := hBB j₀ j (fun h ↦ hj (h ▸ hj₀)) x
      have h₂ := hwt j₀ hj₀
      simp only [hj, ↓reduceIte, add_zero]
      by_cases he : j ∈ eB
      · have H := negativeCount_le_nonpositive (B j x)
        simp [he]
        omega
      · have H := hpb j he x
        simp [he]
        omega
  have hsum₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hL i)
  have hsum₂ := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hR j)
  have htot := s.card_add_card_compl
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id] at hsum₁ hsum₂
  exact ⟨x, by omega⟩

/-- A common update gives a count surplus on every deficient Hall rectangle with
one moving eigenvalue per site, a protected zero and the dimension-four link bounds.
The left and right spectra may have arbitrary finite order and repeated jumps. -/
theorem fourDimensional_hall_surplus (A B : I → ℝ → Mat J)
    (a b : I → ℕ) (r q : I → ℝ) (s t : Finset I) (hsize : Fintype.card I < s.card + t.card)
    (ha : ∀ i x, negativeCount (A i x) = a i + (if x < r i then 1 else 0))
    (hb : ∀ j x, negativeCount (B j x) = b j + (if x < q j then 1 else 0))
    (ha' : ∀ i x, a i + 1 + (if x ≤ r i then 1 else 0) ≤ nonpositiveCount (A i x))
    (hb' : ∀ j x, b j + 1 + (if x ≤ q j then 1 else 0) ≤ nonpositiveCount (B j x))
    (hAA : ∀ i j, i ≠ j → ∀ x, nonpositiveCount (A i x) ≤ negativeCount (A j x) + 2)
    (hBB : ∀ i j, i ≠ j → ∀ x, nonpositiveCount (B i x) ≤ negativeCount (B j x) + 2)
    (hAB : ∀ i ∈ s, ∀ j ∈ t, ∀ x, nonpositiveCount (A i x) ≤ negativeCount (B j x) + 2)
    (hBA : ∀ j ∈ t, ∀ i ∈ s, ∀ x, nonpositiveCount (B j x) ≤ negativeCount (A i x) + 2) :
    ∃ x : ℝ, (∑ i, negativeCount (A i x)) < ∑ j, nonpositiveCount (B j x) := by
  have hs := Finset.card_le_univ s
  have ht := Finset.card_le_univ t
  have one (u v : ℝ) : (if u < v then 1 else 0 : ℕ) ≤ (if u ≤ v then 1 else 0) := by
    split_ifs <;> first | omega | linarith
  have hpa i (x : ℝ) : negativeCount (A i x)+1 ≤ nonpositiveCount (A i x) := by
    rw [ha]
    have := ha' i x
    have := one x (r i)
    omega
  have hpb i (x : ℝ) : negativeCount (B i x)+1 ≤ nonpositiveCount (B i x) := by
    rw [hb]
    have := hb' i x
    have := one x (q i)
    omega
  obtain ⟨x, hx⟩ := fourDimensional_hall_gain A B a b r q s t ∅ ∅
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (fun i _ ↦ ha i) (fun i _ ↦ hb i) (fun i _ ↦ ha' i) (fun i _ ↦ hb' i)
    (fun i _ ↦ hpa i) (fun i _ ↦ hpb i) hAA hBB hAB hBA
  simp only [Finset.card_empty, Nat.add_zero] at hx
  exact ⟨x, by omega⟩

/-- Negative inertia two for each ordered linked difference supplies the mixed
link bound on a four-dimensional auxiliary space. -/
theorem fourDimensional_surplus_of_balanced_differences (A B : I → ℝ → Mat J)
    (hdim : Fintype.card J = 4) (hA : ∀ i x, (A i x).IsHermitian) (hB : ∀ j x, (B j x).IsHermitian)
    (a b : I → ℕ) (r q : I → ℝ) (s t : Finset I) (hsize : Fintype.card I < s.card + t.card)
    (ha : ∀ i x, negativeCount (A i x) = a i + (if x < r i then 1 else 0))
    (hb : ∀ j x, negativeCount (B j x) = b j + (if x < q j then 1 else 0))
    (ha' : ∀ i x, a i + 1 + (if x ≤ r i then 1 else 0) ≤ nonpositiveCount (A i x))
    (hb' : ∀ j x, b j + 1 + (if x ≤ q j then 1 else 0) ≤ nonpositiveCount (B j x))
    (hAA : ∀ i j, i ≠ j → ∀ x, negativeCount (A j x - A i x) = 2)
    (hBB : ∀ i j, i ≠ j → ∀ x, negativeCount (B j x - B i x) = 2)
    (hAB : ∀ i ∈ s, ∀ j ∈ t, ∀ x, negativeCount (B j x - A i x) = 2)
    (hBA : ∀ j ∈ t, ∀ i ∈ s, ∀ x, negativeCount (A i x - B j x) = 2) :
    ∃ x : ℝ, (∑ i, negativeCount (A i x)) < ∑ j, nonpositiveCount (B j x) :=
  fourDimensional_hall_surplus A B a b r q s t hsize ha hb ha' hb'
    (fun i j hij x ↦ nonpositiveCount_le_negativeCount_add_two _ _ (hA i x) (hA j x) hdim (hAA i j hij x))
    (fun i j hij x ↦ nonpositiveCount_le_negativeCount_add_two _ _ (hB i x) (hB j x) hdim (hBB i j hij x))
    (fun i hi j hj x ↦ nonpositiveCount_le_negativeCount_add_two _ _ (hA i x) (hB j x) hdim (hAB i hi j hj x))
    (fun j hj i hi x ↦ nonpositiveCount_le_negativeCount_add_two _ _ (hB j x) (hA i x) hdim (hBA j hj i hi x))

end UnitaryOrbitAmplification
