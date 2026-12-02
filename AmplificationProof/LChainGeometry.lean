/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LChainData
public import AmplificationProof.WeightedTieSymmetry
public import AmplificationProof.WeightedCoreSites
public import AmplificationProof.OrderFourSpectra

/-! # Normalizing the three adjacent tight edges of a Hall rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Send the shared input and output to zero and one by one complex similarity. -/
noncomputable def chainNormalize (u v z : ℂ) : ℂ := (v-u)⁻¹*(z-u)

theorem chainNormalize_dist (u v x y : ℂ) :
    ‖chainNormalize u v x-chainNormalize u v y‖=‖x-y‖/‖v-u‖ := by
  rw [chainNormalize,chainNormalize,← mul_sub,sub_sub_sub_cancel_right,norm_mul,norm_inv]
  exact (div_eq_inv_mul ..).symm

private theorem affine_diagonal (c u : ℂ) (x y : I → ℂ) :
    orbitDist (diagonal (fun i ↦ c*(x i-u))) (diagonal (fun i ↦ c*(y i-u))) =
      ‖c‖*orbitDist (diagonal x) (diagonal y) := by
  have h (v : I → ℂ) : diagonal (fun i ↦ c*(v i-u))=c • diagonal (fun i ↦ v i-u) :=
    Matrix.diagonal_smul c _
  rw [h,h,orbitDist_smul,diagonal_orbitDist_sub_scalar]

/-- The same similarity scales the scalar orbit distance by the inverse anchor length. -/
theorem chainNormalize_diagonal (u v : ℂ) (x y : I → ℂ) :
    orbitDist (diagonal (chainNormalize u v ∘ x)) (diagonal (chainNormalize u v ∘ y)) =
      orbitDist (diagonal x) (diagonal y)/‖v-u‖ := by
  rw [div_eq_inv_mul,← norm_inv]
  exact affine_diagonal (v-u)⁻¹ u x y

/-- Arbitrary multiplicity lists and every amplification obey the same scaling. -/
theorem chainNormalize_amplified (k : ℕ) (u v : ℂ) (x y : I → ℂ) :
    orbitDist (amplify k (diagonal (chainNormalize u v ∘ x)))
        (amplify k (diagonal (chainNormalize u v ∘ y))) =
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))/‖v-u‖ := by
  simp only [amplify_diagonal]
  exact chainNormalize_diagonal u v (x ∘ Prod.fst) (y ∘ Prod.fst)

/-- A strict threshold in normalized coordinates corresponds to the scaled physical threshold. -/
theorem chainNormalize_amplified_lt_iff (k : ℕ) (u v : ℂ) (huv : v≠u) (x y : I → ℂ) (r : ℝ) :
    orbitDist (amplify k (diagonal (chainNormalize u v ∘ x)))
        (amplify k (diagonal (chainNormalize u v ∘ y))) < r ↔
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y)) < r*‖v-u‖ := by
  rw [chainNormalize_amplified,div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr huv))]

/-- Normalizing any two sites a full radius apart preserves the weighted gap,
the four forbidden edges, and the strict arms. -/
theorem chainNormalize_gap (k : ℕ) (a b : Fin 3 → ℂ) (f g : I → Fin 3) (u v : ℂ) {d : ℝ}
    (hd : 0<d) (hdist : ‖v-u‖=d) (H : WeightedScalarHallGap k a b f g d) :
    WeightedScalarHallGap k (chainNormalize u v ∘ a) (chainNormalize u v ∘ b) f g 1 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [chainNormalize_diagonal,hdist,H.scalar,div_self hd.ne']
  · change orbitDist (amplify k (diagonal (chainNormalize u v ∘ (a ∘ f))))
      (amplify k (diagonal (chainNormalize u v ∘ (b ∘ g))))<1
    rw [chainNormalize_amplified,hdist,div_lt_one hd]
    exact H.weighted
  · intro i hi j hj
    simpa only [Function.comp_apply,chainNormalize_dist,hdist,one_le_div hd] using H.far i hi j hj
  · intro i hi
    simpa only [Function.comp_apply,chainNormalize_dist,hdist,div_lt_one hd] using H.left i hi
  · intro j hj
    simpa only [Function.comp_apply,chainNormalize_dist,hdist,div_lt_one hd] using H.right j hj

/-- When labels are already ordered around the middle tight edge, the two normalized
spectral lists have the required unit-chain geometry and exactly the original label maps. -/
theorem weighted_lchain_normalize [Nonempty I] (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) {d : ℝ}
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (H : WeightedScalarHallGap k a b f g d) (homit : ‖a 2-b 0‖<d)
    (h01 : ‖a 0-b 1‖=d) (h02 : ‖a 0-b 2‖=d) (h11 : ‖a 1-b 1‖=d) :
    ∃ s e t v : ℂ, NormalizedLChain s e t v ∧
      WeightedScalarHallGap k ![0,s,t] ![v,1,e] f g 1 := by
  let N := chainNormalize (a 0) (b 1)
  have hd : 0<d := (norm_nonneg _).trans_lt (H.left 0 (by decide))
  have anchor : ‖b 1-a 0‖=d := (norm_sub_rev ..).trans h01
  have hz : b 1-a 0≠0 := norm_pos_iff.mp (anchor.trans_gt hd)
  have h0 : N (a 0)=0 := by simp [N,chainNormalize]
  have h1 : N (b 1)=1 := by simp [N,chainNormalize,hz]
  have hn (x y : ℂ) : ‖N x-N y‖=‖x-y‖/d := (chainNormalize_dist _ _ x y).trans (by rw [anchor])
  have A : N∘a=![0,N (a 1),N (a 2)] := by
    funext i; fin_cases i <;> simp [h0]
  have B : N∘b=![N (b 0),1,N (b 2)] := by
    funext j; fin_cases j <;> simp [h1]
  have G := chainNormalize_gap k a b f g (a 0) (b 1) hd anchor H
  change WeightedScalarHallGap k (N∘a) (N∘b) f g 1 at G
  obtain ⟨hA,hB⟩ := weighted_far_core_injective k (N∘a) (N∘b) f g hdef G.far G.left G.right G.weighted
  rw [A,B] at G
  refine ⟨N (a 1),N (b 2),N (a 2),N (b 0),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,G⟩
  · rw [← h1,hn,h11,div_self hd.ne']
  · have h := hn (a 0) (b 2)
    simpa only [h0,zero_sub,norm_neg,h02,div_self hd.ne'] using h
  · exact G.far 1 (by decide) 2 (by decide)
  · exact G.right 1 (by decide)
  · exact G.right 2 (by decide)
  · simpa using G.left 0 (by decide)
  · exact (norm_sub_rev ..).trans_lt (G.left 1 (by decide))
  · rw [hn,div_lt_one hd]; exact homit
  · rw [← h0]; exact hA.ne (by decide : (1 : Fin 3)≠0)
  · rw [← h1]; exact hB.ne (by decide : (2 : Fin 3)≠1)

/-- A shared row and column of tight edges can always be brought to the same
normalized chain. The two omitted fibers retain their multiplicities. -/
theorem weighted_lchain_normalize_at [Nonempty I] (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) {d : ℝ}
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (H : WeightedScalarHallGap k a b f g d) (homit : ‖a 2-b 0‖<d)
    (i j : Fin 3) (hi : i≠2) (hj : j≠0)
    (hrow : ∀ l, l≠0 → ‖a i-b l‖=d) (hcol : ∀ l, l≠2 → ‖a l-b j‖=d) :
    ∃ (p q : Equiv.Perm (Fin 3)) (s e t v : ℂ), p 0=i ∧ p 2=2 ∧ q 1=j ∧ q 0=0 ∧
      NormalizedLChain s e t v ∧ WeightedScalarHallGap k ![0,s,t] ![v,1,e] (p.symm∘f) (q.symm∘g) 1 := by
  let p := Equiv.swap (0 : Fin 3) i
  let q := Equiv.swap (1 : Fin 3) j
  have hp₀ : p 0=i := Equiv.swap_apply_left ..
  have hq₁ : q 1=j := Equiv.swap_apply_left ..
  have hp₂ : p 2=2 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have hq₀ : q 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm
  have hc : Fintype.card {x // (p.symm∘f) x=2}+Fintype.card {x // (q.symm∘g) x=0}<Fintype.card I := by
    simpa only [relabeled_fiber_card,hp₂,hq₀] using hdef
  have hh := H.relabel p q hp₂ hq₀
  obtain ⟨s,e,t,v,hG,hF⟩ := weighted_lchain_normalize k (a∘p) (b∘q) (p.symm∘f) (q.symm∘g) hc hh
    (by simpa only [Function.comp_apply,hp₂,hq₀] using homit)
    (by simpa only [Function.comp_apply,hp₀,hq₁] using hrow j hj)
    (by simpa only [Function.comp_apply,hp₀] using hrow (q 2) (hq₀ ▸ q.injective.ne (by decide : (2 : Fin 3)≠0)))
    (by simpa only [Function.comp_apply,hq₁] using hcol (p 1) (hp₂ ▸ p.injective.ne (by decide : (1 : Fin 3)≠2)))
  exact ⟨p,q,s,e,t,v,hp₀,hp₂,hq₁,hq₀,hG,hF⟩

/-- Normalize three retained ties in their original, unordered presentation. -/
theorem weighted_lchain_normalize_ties [Nonempty I] (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (f g : I → Fin 3) {d : ℝ}
    (hdef : Fintype.card {i // f i=2}+Fintype.card {i // g i=0}<Fintype.card I)
    (H : WeightedScalarHallGap k a b f g d) (homit : ‖a 2-b 0‖<d) (ties : ThreeRetainedTies a b d) :
    ∃ (P Q : Equiv.Perm (Fin 3)) (s e t v : ℂ), P 2=2 ∧ Q 0=0 ∧ NormalizedLChain s e t v ∧
      WeightedScalarHallGap k ![0,s,t] ![v,1,e] (P.symm∘f) (Q.symm∘g) 1 := by
  obtain ⟨i,p,j,q,hi,hp,hip,hj,hq,hjq,hij,hiq,hpj⟩ := ties
  have cover : ∀ u x y z : Fin 3, x≠u → y≠u → x≠y → z≠u → z=x ∨ z=y := by decide
  obtain ⟨P,Q,s,e,t,v,_,hP,_,hQ,hG,hF⟩ :=
    weighted_lchain_normalize_at k a b f g hdef H homit i j hi hj
      (fun l hl ↦ (cover 0 j q l hj hq hjq hl).elim (fun h ↦ h ▸ hij) (fun h ↦ h ▸ hiq))
      (fun l hl ↦ (cover 2 i p l hi hp hip hl).elim (fun h ↦ h ▸ hij) (fun h ↦ h ▸ hpj))
  exact ⟨P,Q,s,e,t,v,hP,hQ,hG,hF⟩

/-- After exchanging sides, old output labels one, two, zero become new input
labels zero, one, two. The inverse permutation orders the new outputs. -/
def chainSidePerm : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

private theorem reflected_lists (s e t b : ℂ) :
    ![0,1-e,1-b] = (fun z : ℂ ↦ 1-z) ∘ (![b,1,e] ∘ chainSidePerm) ∧
      ![1-t,1,1-s] = (fun z : ℂ ↦ 1-z) ∘ (![0,s,t] ∘ chainSidePerm.symm) := by
  constructor
  · funext i
    fin_cases i
    · change 0=1-(1 : ℂ); simp
    · rfl
    · rfl
  · funext i
    fin_cases i
    · rfl
    · change (1 : ℂ)=1-0; simp
    · rfl

private theorem reflect_diagonal (x y : I → ℂ) :
    orbitDist (diagonal ((fun z : ℂ ↦ 1-z) ∘ x)) (diagonal ((fun z : ℂ ↦ 1-z) ∘ y)) =
      orbitDist (diagonal x) (diagonal y) := by
  simpa [Function.comp_def] using affine_diagonal (-1) 1 x y

/-- The unweighted triple has the same orbit distance after reflection about
one half, exchange of the spectra, and restoration of the anchor labels. -/
theorem chain_reflect_scalar (s e t b : ℂ) :
    orbitDist (diagonal ![0,1-e,1-b]) (diagonal ![1-t,1,1-s]) =
      orbitDist (diagonal ![0,s,t]) (diagonal ![b,1,e]) := by
  obtain ⟨hl,hr⟩ := reflected_lists s e t b
  rw [hl,hr,reflect_diagonal,orbitDist_diagonal_independent_reindex,orbitDist_comm]

/-- Reflection and side exchange preserve the distance for arbitrary type maps
and every amplification after changing the label maps by the inverse permutations. -/
theorem chain_reflect_amplified (k : ℕ) (s e t b : ℂ) (f g : I → Fin 3) :
    orbitDist (amplify k (diagonal (![0,1-e,1-b] ∘ (chainSidePerm.symm∘g))))
        (amplify k (diagonal (![1-t,1,1-s] ∘ (chainSidePerm∘f)))) =
      orbitDist (amplify k (diagonal (![0,s,t] ∘ f))) (amplify k (diagonal (![b,1,e] ∘ g))) := by
  obtain ⟨hl,hr⟩ := reflected_lists s e t b
  have L : ![0,1-e,1-b] ∘ (chainSidePerm.symm∘g) = (fun z : ℂ ↦ 1-z) ∘ (![b,1,e]∘g) := by
    rw [hl]
    funext i
    simp
  have R : ![1-t,1,1-s] ∘ (chainSidePerm∘f) = (fun z : ℂ ↦ 1-z) ∘ (![0,s,t]∘f) := by
    rw [hr]
    funext i
    simp
  rw [L,R,amplify_diagonal,amplify_diagonal,amplify_diagonal,amplify_diagonal]
  exact (reflect_diagonal (fun i : I × Fin k ↦ ![b,1,e] (g i.1))
    (fun i : I × Fin k ↦ ![0,s,t] (f i.1))).trans (orbitDist_comm ..)

/-- The equal-weight triple has the same distance at every amplification. -/
theorem chain_reflect_uniform (k : ℕ) (s e t b : ℂ) :
    orbitDist (amplify k (diagonal ![0,1-e,1-b])) (amplify k (diagonal ![1-t,1,1-s])) =
      orbitDist (amplify k (diagonal ![0,s,t])) (amplify k (diagonal ![b,1,e])) := by
  have h := chain_reflect_amplified k s e t b id id
  simpa only [Function.comp_id,orbitDist_amplify_diagonal_independent_reindex] using h

omit [DecidableEq I] in
/-- The two omitted fibers exchange multiplicities in the reflected chart. -/
theorem chain_reflect_fiber_cards (f g : I → Fin 3) :
    Fintype.card {i // (chainSidePerm.symm∘g) i=2}=Fintype.card {i // g i=0} ∧
      Fintype.card {i // (chainSidePerm∘f) i=0}=Fintype.card {i // f i=2} := by
  exact ⟨relabeled_fiber_card g chainSidePerm 2,relabeled_fiber_card f chainSidePerm.symm 0⟩

/-- A full weighted obstruction can be viewed from either end of the middle
tight edge. The omitted input and output labels exchange roles. -/
theorem chain_reflect_gap (k : ℕ) (s e t b : ℂ) (f g : I → Fin 3)
    (H : WeightedScalarHallGap k ![0,s,t] ![b,1,e] f g 1) :
    WeightedScalarHallGap k ![0,1-e,1-b] ![1-t,1,1-s] (chainSidePerm.symm∘g) (chainSidePerm∘f) 1 := by
  obtain ⟨hl,hr⟩ := reflected_lists s e t b
  have hp : chainSidePerm 2=0 := rfl
  have hq : chainSidePerm.symm 0=2 := rfl
  refine ⟨(chain_reflect_scalar s e t b).trans H.scalar,(chain_reflect_amplified k s e t b f g).trans_lt H.weighted,
    ?_,?_,?_⟩
  · intro i hi j hj
    rw [hl,hr]
    simpa only [Function.comp_apply,sub_sub_sub_cancel_left] using
      H.far _ (hq ▸ chainSidePerm.symm.injective.ne hj) _ (hp ▸ chainSidePerm.injective.ne hi)
  · intro i hi
    rw [hl,hr]
    simpa only [Function.comp_apply,sub_sub_sub_cancel_left,hq] using H.right _ (hp ▸ chainSidePerm.injective.ne hi)
  · intro j hj
    rw [hl,hr]
    simpa only [Function.comp_apply,sub_sub_sub_cancel_left,hp] using H.left _ (hq ▸ chainSidePerm.symm.injective.ne hj)

end UnitaryOrbitAmplification
