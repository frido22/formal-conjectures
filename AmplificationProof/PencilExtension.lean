/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SpinInertia
public import AmplificationProof.EndpointContact
public import AmplificationProof.ClusterIsolation
public import AmplificationProof.Separation

/-! # Extending a sharp finite pencil certificate by additional spectral sites -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" I:arg => Matrix I I ℂ

/-- A site sufficiently far from the origin has equal strict and weak counts at a
given cutoff, each equal to the auxiliary multiplicity. -/
theorem pencil_site_counts_far {m : ℕ} [NeZero m] (S : Mat (Fin m ⊕ Fin m))
    (hS : S.IsHermitian) (z : ℂ) (t : ℝ) (hz : ‖S‖+|t|<‖z‖) :
    siteCount S z (· < t) = m ∧ siteCount S z (· ≤ t) = m := by
  have hzero : shiftedSite (0 : Mat (Fin m ⊕ Fin m)) 0 0=0 := by simp [shiftedSite]
  have hsite : shiftedSite (0 : Mat (Fin m ⊕ Fin m)) z t + S=shiftedSite S z t := by
    simp only [shiftedSite,zero_add]
    abel
  have hn := perturbed_shiftedSite_negativeCount 0 S 0 z 0 t 0 hS isHermitian_zero
    (by simpa [add_comm] using hz)
  have hp := perturbed_shiftedSite_negativeCount 0 0 S 0 z 0 t isHermitian_zero hS
    (by simpa [add_comm] using hz)
  simp only [hsite,hzero,add_zero,sub_zero,zero_sub] at hn hp
  have hdim := negativeCount_neg_add_nonpositiveCount _ (shiftedSite_hermitian hS z t)
  rw [hp,Fintype.card_sum,Fintype.card_fin] at hdim
  have hw : nonpositiveCount (shiftedSite S z t)=m := by omega
  have hr (p : Polynomial ℂ) := Polynomial.roots_comp_C_mul_X_add_C p 1 (t : ℂ) isUnit_one
  simp only [map_one,one_mul,Ring.inverse_one] at hr
  rw [negativeCount,shiftedSite,charpoly_sub_scalar,hr,Multiset.countP_map] at hn
  rw [nonpositiveCount,shiftedSite,charpoly_sub_scalar,hr,Multiset.countP_map] at hw
  constructor
  · simpa [siteCount,Complex.sub_re,Multiset.countP_eq_card_filter] using hn
  · simpa [siteCount,Complex.sub_re,Multiset.countP_eq_card_filter] using hw

variable {I J : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
variable {m : ℕ} [NeZero m]

omit [DecidableEq I] [Nonempty I] [DecidableEq J] [NeZero m] in
/-- The same pencil and cutoffs certify the joined lists, so the extension can be repeated. -/
theorem pencil_extension_site_surplus (S : Mat (Fin m ⊕ Fin m)) (a b : I → ℂ) (x y : J → ℂ)
    (lo hi : ℝ) (hseed : (∑ i, siteCount S (a i) (· < hi)) < ∑ i, siteCount S (b i) (· ≤ lo))
    (hcount : (∑ j, siteCount S (x j) (· < hi)) ≤ ∑ j, siteCount S (y j) (· ≤ lo)) :
    (∑ i, siteCount S (Sum.elim a x i) (· < hi)) < ∑ i, siteCount S (Sum.elim b y i) (· ≤ lo) := by
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using Nat.add_lt_add_of_lt_of_le hseed hcount

/-- A weak count comparison on the new block preserves the strict count surplus of
the original pencil and hence its lower bound at every copy count. -/
theorem pencil_extension_lower_bound (k : ℕ) [NeZero k] (S : Mat (Fin m ⊕ Fin m))
    (hS : S.IsHermitian) (a b : I → ℂ) (x y : J → ℂ) (lo hi : ℚ)
    (hseed : (∑ i, siteCount S (a i) (· < (hi:ℝ))) < ∑ i, siteCount S (b i) (· ≤ (lo:ℝ)))
    (hcount : (∑ j, siteCount S (x j) (· < (hi:ℝ))) ≤ ∑ j, siteCount S (y j) (· ≤ (lo:ℝ))) :
    (hi:ℝ)-lo ≤ orbitDist (amplify k (diagonal (Sum.elim a x)))
      (amplify k (diagonal (Sum.elim b y))) := by
  have h := site_cutoff_gap_le_pencil_distance S hS (Sum.elim a x) (Sum.elim b y) lo hi
    (pencil_extension_site_surplus S a b x y lo hi hseed hcount)
  exact h.trans (hermitianPencil_lower_bound S hS k _ _)

private theorem diagonal_join_upper (a b : I → ℂ) (x y : J → ℂ) (r : ℝ)
    (ha : orbitDist (diagonal a) (diagonal b) ≤ r) (hx : orbitDist (diagonal x) (diagonal y) ≤ r) :
    orbitDist (diagonal (Sum.elim a x)) (diagonal (Sum.elim b y)) ≤ r := by
  rcases isEmpty_or_nonempty J with h | h
  · let _ : IsEmpty J := h
    let e := Equiv.sumEmpty I J
    have he (a : I → ℂ) (x : J → ℂ) : Sum.elim a x=a ∘ e := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact isEmptyElim j
    simpa only [he a x,he b y,diagonal_reindex] using ha
  · let _ : Nonempty J := h
    rw [← fromBlocks_diagonal,← fromBlocks_diagonal]
    exact (orbitDist_cluster_blocks_le _ _ _ _).trans (max_le ha hx)

/-- A sharp seed and a fitting added block have exactly the certified distance after
joining, provided the added sites preserve the total count comparison. -/
theorem pencil_extension_distance (k : ℕ) [NeZero k] (S : Mat (Fin m ⊕ Fin m))
    (hS : S.IsHermitian) (a b : I → ℂ) (x y : J → ℂ) (lo hi : ℚ)
    (hseed : (∑ i, siteCount S (a i) (· < (hi:ℝ))) < ∑ i, siteCount S (b i) (· ≤ (lo:ℝ)))
    (hbase : orbitDist (diagonal a) (diagonal b) ≤ (hi:ℝ)-lo)
    (hadd : orbitDist (diagonal x) (diagonal y) ≤ (hi:ℝ)-lo)
    (hcount : (∑ j, siteCount S (x j) (· < (hi:ℝ))) ≤ ∑ j, siteCount S (y j) (· ≤ (lo:ℝ))) :
    orbitDist (amplify k (diagonal (Sum.elim a x))) (amplify k (diagonal (Sum.elim b y))) = (hi:ℝ)-lo := by
  exact le_antisymm ((orbitDist_amplify_le ..).trans (diagonal_join_upper a b x y _ hbase hadd))
    (pencil_extension_lower_bound k S hS a b x y lo hi hseed hcount)

/-- At a finite distance from the origin the added sites have balanced inertia, so
a fitting block preserves the exact width of an attained pencil certificate. -/
theorem pencil_extension_distance_far (k : ℕ) [NeZero k] (S : Mat (Fin m ⊕ Fin m))
    (hS : S.IsHermitian) (a b : I → ℂ) (x y : J → ℂ) (lo hi : ℚ)
    (hseed : (∑ i, siteCount S (a i) (· < (hi:ℝ))) < ∑ i, siteCount S (b i) (· ≤ (lo:ℝ)))
    (hbase : orbitDist (diagonal a) (diagonal b) ≤ (hi:ℝ)-lo)
    (hadd : orbitDist (diagonal x) (diagonal y) ≤ (hi:ℝ)-lo)
    (hx : ∀ i, ‖S‖+|(hi:ℝ)|<‖x i‖) (hy : ∀ j, ‖S‖+|(lo:ℝ)|<‖y j‖) :
    orbitDist (amplify k (diagonal (Sum.elim a x))) (amplify k (diagonal (Sum.elim b y))) = (hi:ℝ)-lo := by
  apply pencil_extension_distance k S hS a b x y lo hi hseed hbase hadd
  exact Finset.sum_le_sum fun i _ ↦ le_of_eq
    ((pencil_site_counts_far S hS _ _ (hx i)).1.trans (pencil_site_counts_far S hS _ _ (hy i)).2.symm)

end UnitaryOrbitAmplification
