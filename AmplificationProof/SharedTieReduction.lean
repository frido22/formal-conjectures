/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.TransverseBottleneck
public import AmplificationProof.OppositeTiePath

/-! # Reduction of order three to a shared edge of a Hall square -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- Two tight edges in one row of a two-by-two Hall square, with a strict
neighbor for that row at the remaining column. -/
def SharedRowHallTie (a b : Fin 3 → ℂ) (d : ℝ) : Prop :=
  ∃ i p j q c : Fin 3, i≠p ∧ j≠q ∧ c≠j ∧ c≠q ∧
    ‖a i-b j‖=d ∧ ‖a i-b q‖=d ∧ d≤‖a p-b j‖ ∧ d≤‖a p-b q‖ ∧ ‖a i-b c‖<d

private theorem avoids_two : ∀ x y : Fin 3, ∃ z, z≠x ∧ z≠y := by decide

private theorem in_square (π : Equiv.Perm (Fin 3)) (i₀ j₀ : Fin 3) : ∃ p, p≠i₀ ∧ π p≠j₀ := by
  obtain ⟨p,hp,hp'⟩ := avoids_two i₀ (π.symm j₀)
  exact ⟨p,hp,fun h ↦ hp' (π.injective (h.trans (π.apply_symm_apply j₀).symm))⟩

private theorem exhaust_three : ∀ x y z : Fin 3, x≠y → x≠z → y≠z → ∀ p, p=x ∨ p=y ∨ p=z := by decide

private theorem norm_diagonal_perturb {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℂ) {t : ℝ}
    (ht : 0≤t) (h : ∀ i, ‖a i-b i‖≤t) : ‖diagonal a-diagonal b‖≤t := by
  rw [Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg ht).mpr h

private theorem radial_barrier (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (d g T : ℝ)
    (hT : 0<T) (F G : ℝ → Fin 3 → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hf₀ : F 0=a) (hg₀ : G 0=b) (hD : orbitDist (diagonal a) (diagonal b)=d)
    (hamp : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))≤g) (hgap : g<d)
    (hv : ∀ t ∈ Icc 0 T, (∀ i, ‖F t i-a i‖≤t) ∧ (∀ j, ‖G t j-b j‖≤t))
    (hcost : ∀ t ∈ Icc 0 T, ∀ σ : Equiv.Perm (Fin 3), ∃ i, d+2*t≤‖F t i-G t (σ i)‖) :
    orbitDist (diagonal (F T)) (diagonal (G T))=d+2*T ∧
      orbitDist (amplify k (diagonal (F T))) (amplify k (diagonal (G T)))<d+2*T := by
  let f (t : ℝ) := orbitDist (diagonal (F t)) (diagonal (G t))-2*t
  have hfc : Continuous f := (continuous_orbit_paths _ _ hF.matrix_diagonal hG.matrix_diagonal).sub (continuous_const.mul continuous_id)
  have hzero : f 0=d := by simp [f,hf₀,hg₀,hD]
  have one (t) (ht : t ∈ Icc 0 T) : f t≤d := by
    have h := orbitDist_perturb_le (diagonal (F t)) (diagonal (G t)) (diagonal a) (diagonal b)
    rw [hD] at h
    dsimp [f]
    linarith [norm_diagonal_perturb _ _ ht.1 (hv t ht).1,norm_diagonal_perturb _ _ ht.1 (hv t ht).2]
  have many (t) (ht : t ∈ Icc 0 T) :
      orbitDist (amplify k (diagonal (F t))) (amplify k (diagonal (G t)))≤g+2*t := by
    have h := orbitDist_perturb_le (amplify k (diagonal (F t))) (amplify k (diagonal (G t)))
      (amplify k (diagonal a)) (amplify k (diagonal b))
    have ha : ‖amplify k (diagonal (F t))-amplify k (diagonal a)‖≤t := by
      simp only [amplify_diagonal]
      exact norm_diagonal_perturb _ _ ht.1 (fun z ↦ (hv t ht).1 z.1)
    have hb : ‖amplify k (diagonal (G t))-amplify k (diagonal b)‖≤t := by
      simp only [amplify_diagonal]
      exact norm_diagonal_perturb _ _ ht.1 (fun z ↦ (hv t ht).2 z.1)
    linarith
  have no_middle (t) (ht : t ∈ Icc 0 T) (h : f t<d) : f t≤g := by
    have hn : ¬∃ π : Equiv.Perm (Fin 3), ∀ p, ‖F t p-G t (π p)‖≤orbitDist (diagonal (F t)) (diagonal (G t)) := by
      rintro ⟨π,hπ⟩
      obtain ⟨p,hp⟩ := hcost t ht π
      dsimp [f] at h
      linarith [hπ p]
    have he := orbitDist_amplify_order_three_of_no_matching k (F t) (G t) hn
    have hm := many t ht
    rw [he] at hm
    dsimp [f]
    linarith
  have hfin : f T=d := by
    apply le_antisymm (one T ⟨hT.le,le_rfl⟩)
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hgap h)
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT.le hfc.continuousOn (show r ∈ Icc (f T) (f 0) from ⟨((le_max_right _ _).trans_lt hr).le,hzero ▸ hr'.le⟩)
    have hmid := no_middle t ht (he ▸ hr')
    exact ((le_max_left _ _).trans_lt hr).not_ge (he ▸ hmid)
  refine ⟨?_,(many T ⟨hT.le,le_rfl⟩).trans_lt (by linarith)⟩
  dsimp [f] at hfin
  linarith

private theorem perm_three (x y z : Fin 3) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ π : Equiv.Perm (Fin 3), π 0=x ∧ π 1=y ∧ π 2=z := by
  let f : Fin 3 → Fin 3 := ![x,y,z]
  have hf : Function.Injective f := by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp_all [f]
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),rfl,rfl,rfl⟩

/-- Put the shared row first, its other core row second, and the omitted
output first. The other two output coordinates are the tight neighbors. -/
theorem sharedRowHallTie_permutations {a b : Fin 3 → ℂ} {d : ℝ} (H : SharedRowHallTie a b d) :
    ∃ P Q : Equiv.Perm (Fin 3), ‖a (P 0)-b (Q 1)‖=d ∧ ‖a (P 0)-b (Q 2)‖=d ∧
      d≤‖a (P 1)-b (Q 1)‖ ∧ d≤‖a (P 1)-b (Q 2)‖ ∧ ‖a (P 0)-b (Q 0)‖<d := by
  obtain ⟨i,p,j,q,c,hip,hjq,hcj,hcq,h₁,h₂,h₃,h₄,h₅⟩ := H
  obtain ⟨r,hri,hrp⟩ := avoids_two i p
  obtain ⟨P,hP,hP',_⟩ := perm_three i p r hip hri.symm hrp.symm
  obtain ⟨Q,hQ,hQ',hQ''⟩ := perm_three c j q hcj hcq hjq
  exact ⟨P,Q,by simpa only [hP,hP',hQ,hQ',hQ''] using And.intro h₁ ⟨h₂,h₃,h₄,h₅⟩⟩

/-- An order-three gain at an attained one-copy radius with a shared tight row. -/
def ExistsOrderThreeSharedTieGain (k : ℕ) : Prop :=
  ∃ (a b : Fin 3 → ℂ) (r : ℝ), 0<r ∧ orbitDist (diagonal a) (diagonal b)=r ∧
    orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))<r ∧ SharedRowHallTie a b r

private theorem shared_core_row (a b : Fin 3 → ℂ) (d : ℝ) (i₀ j₀ : Fin 3)
    (far : ∀ p≠i₀, ∀ l≠j₀, d≤‖a p-b l‖) (arm : ∀ p≠i₀, ‖a p-b j₀‖<d)
    (i j q : Fin 3) (hi : i≠i₀) (hj : j≠j₀) (hq : q≠j₀) (hjq : j≠q)
    (h₁ : ‖a i-b j‖=d) (h₂ : ‖a i-b q‖=d) : SharedRowHallTie a b d := by
  obtain ⟨p,hp,hp'⟩ := avoids_two i i₀
  exact ⟨i,p,j,q,j₀,hp.symm,hjq,hj.symm,hq.symm,h₁,h₂,far p hp' j hj,far p hp' q hq,arm i hi⟩

private theorem opposite_to_shared (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) (d g : ℝ)
    (hd : 0<d) (hD : orbitDist (diagonal a) (diagonal b)=d)
    (hG : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))≤g) (hgap : g<d)
    (i₀ j₀ i p j q : Fin 3) (hi₀ : i≠i₀) (hp₀ : p≠i₀) (hj₀ : j≠j₀) (hq₀ : q≠j₀)
    (hip : i≠p) (hjq : j≠q) (h₁ : ‖a i-b j‖=d) (h₂ : ‖a p-b q‖=d)
    (direction : a i-b j ≠ a p-b q) (cross₁ : d<‖a i-b q‖) (cross₂ : d<‖a p-b j‖)
    (arm : ∀ l≠i₀, ‖a l-b j₀‖<d) : ExistsOrderThreeSharedTieGain k := by
  obtain ⟨F,G,T,hT,hF₀,hG₀,hFc,hGc,path,hit⟩ := exists_opposite_tie_path a b i p j q hip hjq d hd h₁ h₂ direction cross₁ cross₂
  have row (l) (h : l≠i₀) : l=i ∨ l=p := (exhaust_three i₀ i p hi₀.symm hp₀.symm hip l).resolve_left h
  have col (l) (h : l≠j₀) : l=j ∨ l=q := (exhaust_three j₀ j q hj₀.symm hq₀.symm hjq l).resolve_left h
  have far (t) (ht : t ∈ Icc 0 T) (l) (hl : l≠i₀) (m) (hm : m≠j₀) : d+2*t≤‖F t l-G t m‖ := by
    obtain ⟨_,_,_,_,e₁,e₂,f₁,f₂⟩ := path t ht
    rcases row l hl with rfl|rfl <;> rcases col m hm with rfl|rfl
    · exact e₁.ge
    · exact f₁
    · exact f₂
    · exact e₂.ge
  have hend : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  obtain ⟨hds,hgs⟩ := radial_barrier k a b d g T hT F G hFc hGc hF₀ hG₀ hD hG hgap
    (fun t ht ↦ ⟨(path t ht).1,(path t ht).2.1⟩) (fun t ht π ↦ by
      obtain ⟨l,hl,hm⟩ := in_square π i₀ j₀
      exact ⟨l,far t ht _ hl _ hm⟩)
  obtain ⟨move,_,_,fix,m₁,m₂,_,_⟩ := path T hend
  have edge (l) (hl : l≠i₀) : ‖F T l-G T j₀‖<d+2*T := by
    rw [fix _ hj₀.symm hq₀.symm]
    have H := norm_sub_le_norm_sub_add_norm_sub (F T l) (a l) (b j₀)
    linarith [move l,arm l hl]
  refine ⟨F T,G T,d+2*T,by linarith,hds,hgs,?_⟩
  rcases hit with h|h
  · exact shared_core_row _ _ _ i₀ j₀ (far T hend) edge i j q hi₀ hj₀ hq₀ hjq m₁ h
  · exact shared_core_row _ _ _ i₀ j₀ (far T hend) edge p j q hp₀ hj₀ hq₀ hjq h m₂

/-- Every generic order-three gain produces a gain where two edges of the
same deficient square saturate in one row. Exchanging the two spectra turns a
shared column into the displayed shared row. -/
theorem order_three_gain_yields_shared_row_tie (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (hinj : Function.Injective (fun e : Fin 3 × Fin 3 ↦ ‖a e.1-b e.2‖))
    (hg : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) < orbitDist (diagonal a) (diagonal b)) :
    ExistsOrderThreeSharedTieGain k := by
  let d := orbitDist (diagonal a) (diagonal b)
  let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨x,y,hD,hG,σ,τ,i,_,havoid,hσ,hτ,tight,hreal,_,_,strict,transverse⟩ :=
    order_three_gain_tied_matchings_transverse_edges k a b hinj hg
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hd : 0<d := ((norm_nonneg _).trans_eq hW.symm).trans_lt hg
  have hx : orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))<d := hG.trans_lt hg
  obtain ⟨i₀,j₀,far,arm,arm'⟩ := order_three_hall_shape_at k x y hx hD.ge
  obtain ⟨l,hl,hl'⟩ := in_square σ i₀ j₀
  obtain rfl : l=i := by by_contra h; exact (strict l h).not_ge (far l hl _ hl')
  obtain ⟨p,hp,hp'⟩ := in_square τ i₀ j₀
  have eq₂ : ‖x p-y (τ p)‖=d := le_antisymm (hτ p) (far p hp _ hp')
  have sep : (p,τ p) ≠ (l,σ l) := by rintro h; obtain rfl := congrArg Prod.fst h; exact havoid (congrArg Prod.snd h)
  have dir : x l-y (σ l) ≠ x p-y (τ p) := by
    intro h
    exact transverse _ sep eq₂ ((congrArg Complex.im h).symm.trans hreal)
  by_cases row : l=p
  · subst p
    exact ⟨x,y,d,hd,hD,hx,shared_core_row x y d i₀ j₀ far arm l (σ l) (τ l) hl hl' hp' havoid.symm tight eq₂⟩
  by_cases col : σ l=τ p
  · have hs : SharedRowHallTie y x d := by
      apply shared_core_row y x d j₀ i₀ (fun j hj s hs ↦ by simpa only [norm_sub_rev (y j) (x s)] using far s hs j hj)
        (fun j hj ↦ by simpa only [norm_sub_rev (y j) (x i₀)] using arm' j hj) (σ l) l p hl' hl hp row
      · simpa only [norm_sub_rev (y (σ l)) (x l)] using tight
      · simpa only [col,norm_sub_rev (y (τ p)) (x p)] using eq₂
    exact ⟨y,x,d,hd,(orbitDist_comm _ _).trans hD,(orbitDist_comm _ _).trans_lt hx,hs⟩
  by_cases eq : ‖x l-y (τ p)‖=d
  · exact ⟨x,y,d,hd,hD,hx,shared_core_row x y d i₀ j₀ far arm l (σ l) (τ p) hl hl' hp' col tight eq⟩
  by_cases eq' : ‖x p-y (σ l)‖=d
  · exact ⟨x,y,d,hd,hD,hx,shared_core_row x y d i₀ j₀ far arm p (σ l) (τ p) hp hl' hp' col eq' eq₂⟩
  exact opposite_to_shared k x y d g hd hD hG hg i₀ j₀ l p (σ l) (τ p) hl hp hl' hp' row col tight eq₂ dir
    ((far l hl _ hp').lt_of_ne (Ne.symm eq)) ((far p hp _ hl').lt_of_ne (Ne.symm eq')) arm

/-- The normal amplification problem in order three is equivalent to excluding
a strict gain at a shared tight row of a Hall square. -/
theorem order_three_amplification_iff_no_shared_row_tie_gain (k : ℕ) [NeZero k] :
    (∀ A B : Mat (Fin 3), IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B)=orbitDist A B) ↔ ¬ExistsOrderThreeSharedTieGain k := by
  constructor
  · rintro H ⟨a,b,d,_,hD,hG,_⟩
    have normal (v : Fin 3 → ℂ) : IsStarNormal (diagonal v) := by
      constructor
      change (diagonal v)ᴴ * diagonal v = diagonal v * (diagonal v)ᴴ
      simp [Matrix.diagonal_mul_diagonal,mul_comm]
    exact hG.ne ((H _ _ (normal a) (normal b)).trans hD)
  · intro hn
    apply (order_three_amplification_iff_generic_matching k).mpr
    intro P Q _ a b d hi σ i _ _
    apply le_antisymm (orbitDist_amplify_le ..)
    by_contra! h
    exact hn (order_three_gain_yields_shared_row_tie k a b hi h)
end UnitaryOrbitAmplification
