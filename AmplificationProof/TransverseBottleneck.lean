/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.OrderThreeNonmatching

/-! # A transverse contraction to two competing bottleneck edges -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set Matrix
open scoped Matrix.Norms.L2Operator Topology

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Preserve the real coordinate and multiply the imaginary coordinate by `t`. -/
def transverseMap (t : ℝ) (z : ℂ) : ℂ := ⟨z.re,t*z.im⟩

theorem transverse_sub (t : ℝ) (z w : ℂ) :
    transverseMap t z-transverseMap t w=transverseMap t (z-w) := by
  apply Complex.ext <;> simp [transverseMap,mul_sub]

theorem transverse_one (z : ℂ) : transverseMap 1 z=z := by
  apply Complex.ext <;> simp [transverseMap]

theorem transverse_real {z : ℂ} (h : z.im=0) (t : ℝ) : transverseMap t z=z := by
  apply Complex.ext <;> simp [transverseMap,h]

theorem transverse_cont (z : ℂ) : Continuous (fun t ↦ transverseMap t z) := by
  have h (t : ℝ) : transverseMap t z = (z.re:ℂ)+(t*z.im:ℝ)*Complex.I := by apply Complex.ext <;> simp [transverseMap]
  simp_rw [h]
  fun_prop

theorem transverse_norm_le (t : ℝ) (ht : t ∈ Icc 0 1) (z : ℂ) : ‖transverseMap t z‖≤‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  change z.re*z.re+(t*z.im)*(t*z.im)≤z.re*z.re+z.im*z.im
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg zero_le_one ht.1)) (sq_nonneg z.im)]

private noncomputable def transverseMatrix (t : ℝ) (A : Mat I) : Mat I :=
  ((1+t)/2) • A+((1-t)/2) • Aᴴ

omit [Fintype I] [Nonempty I] in
private theorem transverse_diagonal (t : ℝ) (a : I → ℂ) :
    diagonal (transverseMap t ∘ a)=transverseMatrix t (diagonal a) := by
  ext i j
  by_cases h : i=j
  · subst j
    apply Complex.ext <;> simp [transverseMatrix,transverseMap,Complex.real_smul] <;> ring
  · simp [transverseMatrix,Matrix.diagonal,h,Ne.symm h]

/-- Contracting both normal spectra in one real direction cannot increase their
orbit distance. This also applies to repeated spectra. -/
theorem orbitDist_transverse_le (t : ℝ) (ht : t ∈ Icc 0 1) (a b : I → ℂ) :
    orbitDist (diagonal (transverseMap t ∘ a)) (diagonal (transverseMap t ∘ b)) ≤
      orbitDist (diagonal a) (diagonal b) := by
  obtain ⟨U,hU⟩ := exists_orbitDist_eq (diagonal a) (diagonal b)
  rw [hU]
  apply (orbitDist_le _ _ U).trans
  let D := diagonal a-star U.val*diagonal b*U.val
  have he : diagonal (transverseMap t ∘ a)-star U.val*diagonal (transverseMap t ∘ b)*U.val=transverseMatrix t D := by
    simp only [transverse_diagonal,transverseMatrix,D,conjTranspose_sub,conjTranspose_mul,
      smul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,star_eq_conjTranspose,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
    abel
  rw [he]
  change ‖((1+t)/2) • D+((1-t)/2) • Dᴴ‖ ≤ ‖D‖
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1] : 0≤(1+t)/2),
    abs_of_nonneg (by linarith [ht.2] : 0≤(1-t)/2),l2_opNorm_conjTranspose]
  linarith

theorem amp_transverse_le (k : ℕ) [NeZero k] (t : ℝ) (ht : t ∈ Icc 0 1) (a b : I → ℂ) :
    orbitDist (amplify k (diagonal (transverseMap t ∘ a))) (amplify k (diagonal (transverseMap t ∘ b))) ≤
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  simp only [amplify_diagonal]
  exact orbitDist_transverse_le t ht (fun i : I × Fin k ↦ a i.1) (fun i : I × Fin k ↦ b i.1)

/-- The orbit distance is continuous along a pair of continuous matrix paths. -/
theorem continuous_orbit_paths (X Y : ℝ → Mat I) (hx : Continuous X) (hy : Continuous Y) :
    Continuous (fun t ↦ orbitDist (X t) (Y t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let F (x) := orbitDist (X x) (Y x)
  let E (x) := ‖X x-X t‖+‖Y x-Y t‖
  have he : Continuous E := ((hx.sub continuous_const).norm.add (hy.sub continuous_const).norm)
  have he₀ : E t=0 := by simp [E]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun x ↦ F t-E x) (h := fun x ↦ F t+E x)
  · have h : Continuous (fun x : ℝ ↦ F t - E x) := continuous_const.sub he
    simpa only [he₀,sub_zero,F] using h.tendsto t
  · have h : Continuous (fun x : ℝ ↦ F t + E x) := continuous_const.add he
    simpa only [he₀,add_zero,F] using h.tendsto t
  · intro x
    have h := orbitDist_perturb_le (X t) (Y t) (X x) (Y x)
    simp only [norm_sub_rev (X t) (X x),norm_sub_rev (Y t) (Y x)] at h
    dsimp [F,E]
    linarith
  · intro x
    simpa only [F,E,add_assoc] using orbitDist_perturb_le (X x) (Y x) (X t) (Y t)

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem alternative_matching_at_boundary [Finite I] (F : ℝ → ℝ) (hF : Continuous F)
    (C : ℝ → I → I → ℝ) (hC : ∀ i j, Continuous (fun t ↦ C t i j))
    (i j : I) (d g : ℝ) (hgap : g<d) (h₀ : F 0≤g) (h₁ : F 1=d)
    (hfix : ∀ t, C t i j=d) (hbound : ∀ t ∈ Icc 0 1, F t≤d)
    (hmatch : ∀ t ∈ Icc 0 1, g<F t → ∃ σ : Equiv.Perm I, ∀ p, C t p (σ p)≤F t) :
    ∃ t ∈ Icc 0 1, F t=d ∧ ∃ σ : Equiv.Perm I, σ i≠j ∧ ∀ p, C t p (σ p)≤d := by
  classical
  let good : Set ℝ := Icc 0 1 ∩ ⋃ σ : {τ : Equiv.Perm I // τ i≠j}, ⋂ p, {t | C t p (σ.val p)≤d}
  have hclosed : IsCompact good := isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun σ ↦
    isClosed_iInter fun p ↦ isClosed_le (hC p (σ.val p)) continuous_const)
  have attainable (r : ℝ) (hg : g<r) (hd : r<d) : ∃ t ∈ good, F t=r := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one' ℝ) hF.continuousOn (show r ∈ Icc (F 0) (F 1) from ⟨h₀.trans hg.le,h₁ ▸ hd.le⟩)
    obtain ⟨σ,hσ⟩ := hmatch t ht (he ▸ hg)
    have hn : σ i≠j := by intro h; have H := hσ i; rw [h,hfix,he] at H; exact hd.not_ge H
    exact ⟨t,⟨ht,mem_iUnion.mpr ⟨⟨σ,hn⟩,mem_iInter.mpr fun p ↦ (hσ p).trans (he ▸ hd.le)⟩⟩,he⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hgap
  obtain ⟨t₀,ht₀,_⟩ := attainable r hr hr'
  obtain ⟨t,ht,hm⟩ := hclosed.exists_isMaxOn ⟨t₀,ht₀⟩ hF.continuousOn
  have he : F t=d := by
    apply le_antisymm (hbound t ht.1)
    by_contra! h
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hgap h)
    obtain ⟨p,hp,he⟩ := attainable s ((le_max_left _ _).trans_lt hs) hs'
    exact ((le_max_right _ _).trans_lt hs).not_ge (he ▸ isMaxOn_iff.mp hm p hp)
  obtain ⟨σ,hσ⟩ := mem_iUnion.mp ht.2
  exact ⟨t,ht.1,he,σ.val,σ.property,fun p ↦ (show t ∈ {u | C u p (σ.val p)≤d} from mem_iInter.mp hσ p)⟩

/-- Keeping one real bottleneck fixed while contracting the imaginary coordinate
produces two competing optimal matchings. The second has a nonreal saturated
difference and the amplified distance is still at most its initial value. -/
private theorem transverse_ties_aux (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    let d := orbitDist (diagonal a) (diagonal b)
    let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
    g<d → (a i-b (σ i)).im=0 → ‖a i-b (σ i)‖=d → (∀ p, ‖a p-b (σ p)‖≤d) →
    (∀ p : Fin 3 × Fin 3, ‖a p.1-b p.2‖=d → p=(i,σ i)) →
    ∃ t ∈ Ioo 0 1,
      let x := transverseMap t ∘ a
      let y := transverseMap t ∘ b
      orbitDist (diagonal x) (diagonal y)=d ∧
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))≤g ∧
      (∀ p, ‖x p-y (σ p)‖≤d) ∧ x i-y (σ i)=a i-b (σ i) ∧
      ∃ τ : Equiv.Perm (Fin 3), τ i≠σ i ∧ (∀ p, ‖x p-y (τ p)‖≤d) ∧
        ∃ p, ‖x p-y (τ p)‖=d ∧ (x p-y (τ p)).im≠0 ∧
          (∀ l ≠ i, ‖x l-y (σ l)‖<d) ∧
          ∀ e : Fin 3 × Fin 3, e≠(i,σ i) → ‖x e.1-y e.2‖=d → (x e.1-y e.2).im≠0 := by
  classical
  intro d g hgap hreal hedge hσ unique
  let x (t : ℝ) := transverseMap t ∘ a
  let y (t : ℝ) := transverseMap t ∘ b
  let F (t : ℝ) := orbitDist (diagonal (x t)) (diagonal (y t))
  let C (t : ℝ) (p q : Fin 3) := ‖x t p-y t q‖
  have hdiag (s : Fin 3 → ℂ) : Continuous (fun t ↦ diagonal (transverseMap t ∘ s)) :=
    (continuous_pi fun p ↦ transverse_cont (s p)).matrix_diagonal
  have hF : Continuous F := continuous_orbit_paths _ _ (hdiag a) (hdiag b)
  have hC (p q) : Continuous (fun t ↦ C t p q) := ((transverse_cont (a p)).sub (transverse_cont (b q))).norm
  have self (s : Fin 3 → ℂ) : IsSelfAdjoint (diagonal (transverseMap 0 ∘ s)) := by
    change (Matrix.diagonal (transverseMap 0 ∘ s))ᴴ=Matrix.diagonal _
    rw [diagonal_conjTranspose]
    congr 1
    funext p
    apply Complex.ext <;> simp [transverseMap]
  have h₀ : F 0≤g := by
    have h := amp_transverse_le k 0 (by simp) a b
    rw [orbitDist_amplify_selfAdjoint k _ _ (self a) (self b)] at h
    exact h
  have h₁ : F 1=d := by simp [F,x,y,Function.comp_def,transverse_one,d]
  have hfix (t) : x t i-y t (σ i)=a i-b (σ i) :=
    (transverse_sub t _ _).trans (transverse_real hreal t)
  have hfixed (t p) (ht : t ∈ Icc 0 1) : C t p (σ p)≤d := by
    change ‖transverseMap t (a p)-transverseMap t (b (σ p))‖≤d
    rw [transverse_sub]
    exact (transverse_norm_le _ ht _).trans (hσ p)
  have hb (t) (ht : t ∈ Icc 0 1) : F t≤d := by
    apply (orbitDist_diagonal_match (x t) (y t) σ).trans
    exact (pi_norm_le_iff_of_nonneg (hedge ▸ norm_nonneg _)).mpr fun p ↦ hfixed t p ht
  have hm (t) (ht : t ∈ Icc 0 1) (h : g<F t) : ∃ τ : Equiv.Perm (Fin 3), ∀ p, C t p (τ p)≤F t := by
    by_contra hn
    have he := orbitDist_amplify_order_three_of_no_matching k (x t) (y t) hn
    exact h.not_ge (he.symm.le.trans (amp_transverse_le k t ht a b))
  obtain ⟨t,ht,he,τ,havoid,hτ⟩ := alternative_matching_at_boundary F hF C hC i (σ i) d g hgap h₀ h₁
    (fun t ↦ (congrArg norm (hfix t)).trans hedge) hb hm
  have hd : 0<d := by
    obtain ⟨W,hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
    exact ((norm_nonneg _).trans_eq hW.symm).trans_lt hgap
  obtain ⟨p,hp⟩ : ∃ p, C t p (τ p)=d := by
    by_contra! hn
    have h := (orbitDist_diagonal_match (x t) (y t) τ).trans_lt ((pi_norm_lt_iff hd).mpr fun p ↦ (hτ p).lt_of_ne (hn p))
    exact (show F t<d from h).ne he
  have hneq : (p,τ p)≠(i,σ i) := by rintro hh; obtain rfl := congrArg Prod.fst hh; exact havoid (congrArg Prod.snd hh)
  have hi : (a p-b (τ p)).im≠0 := by
    intro h
    apply hneq
    apply unique
    simpa only [C,x,y,Function.comp_apply,transverse_sub,transverse_real h] using hp
  have ht₀ : 0<t := ht.1.lt_of_ne (by intro eq; subst t; linarith)
  have ht₁ : t<1 := ht.2.lt_of_ne (by
    rintro rfl
    exact hneq (unique (p,τ p) (by simpa only [C,x,y,Function.comp_apply,transverse_one] using hp)))
  refine ⟨t,⟨ht₀,ht₁⟩,he,amp_transverse_le k t ht a b,fun p ↦ hfixed t p ht,hfix t,τ,havoid,hτ,p,hp,?_,?_,?_⟩
  · change (transverseMap t (a p)-transverseMap t (b (τ p))).im≠0
    rw [transverse_sub]
    exact mul_ne_zero ht₀.ne' hi
  · intro l hli
    change ‖transverseMap t (a l)-transverseMap t (b (σ l))‖<d
    rw [transverse_sub]
    exact (transverse_norm_le _ ht _).trans_lt ((hσ l).lt_of_ne (fun h ↦ hli (congrArg Prod.fst (unique (l,σ l) h))))
  · intro e hne hcost
    change ‖transverseMap t (a e.1)-transverseMap t (b e.2)‖=d at hcost
    change (transverseMap t (a e.1)-transverseMap t (b e.2)).im≠0
    rw [transverse_sub] at hcost ⊢
    apply mul_ne_zero ht₀.ne'
    intro h
    exact hne (unique e (by rwa [transverse_real h] at hcost))

/-- Keeping one real bottleneck fixed while contracting the imaginary coordinate
produces two competing optimal matchings. The second has a nonreal saturated
difference and the amplified distance is still at most its initial value. -/
theorem order_three_transverse_tied_matchings (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    let d := orbitDist (diagonal a) (diagonal b)
    let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
    g<d → (a i-b (σ i)).im=0 → ‖a i-b (σ i)‖=d → (∀ p, ‖a p-b (σ p)‖≤d) →
    (∀ p : Fin 3 × Fin 3, ‖a p.1-b p.2‖=d → p=(i,σ i)) →
    ∃ t ∈ Ioo 0 1,
      let x := transverseMap t ∘ a
      let y := transverseMap t ∘ b
      orbitDist (diagonal x) (diagonal y)=d ∧
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))≤g ∧
      (∀ p, ‖x p-y (σ p)‖≤d) ∧ x i-y (σ i)=a i-b (σ i) ∧
      ∃ τ : Equiv.Perm (Fin 3), τ i≠σ i ∧ (∀ p, ‖x p-y (τ p)‖≤d) ∧
        ∃ p, ‖x p-y (τ p)‖=d ∧ (x p-y (τ p)).im≠0 := by
  intro d g hgap hreal hedge hσ unique
  obtain ⟨t,ht,hD,hG,hm,hfix,τ,havoid,hτ,p,hp,hI,_,_⟩ := transverse_ties_aux k a b σ i hgap hreal hedge hσ unique
  exact ⟨t,ht,hD,hG,hm,hfix,τ,havoid,hτ,p,hp,hI⟩

omit [Nonempty I] in
theorem unit_scalar_orbitDist (c : ℂ) (hc : ‖c‖=1) (a b : I → ℂ) :
    orbitDist (diagonal (fun p ↦ c*a p)) (diagonal (fun p ↦ c*b p))=orbitDist (diagonal a) (diagonal b) := by
  have h (v : I → ℂ) : diagonal (fun p ↦ c*v p)=c • diagonal v := by
    ext i j
    by_cases he : i=j <;> simp [Matrix.diagonal,he]
  rw [h,h,orbitDist_smul,hc,one_mul]

/-- Every generic order-three gain would also occur for triples with two
optimal scalar matchings. One matching saturates a real difference, the other
avoids that edge and saturates a nonreal difference of the same length. -/
theorem order_three_gain_tied_matchings_transverse_edges (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (hinj : Function.Injective (fun p : Fin 3 × Fin 3 ↦ ‖a p.1-b p.2‖)) :
    let d := orbitDist (diagonal a) (diagonal b)
    let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
    g<d → ∃ x y : Fin 3 → ℂ, orbitDist (diagonal x) (diagonal y)=d ∧
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))≤g ∧
      ∃ (σ τ : Equiv.Perm (Fin 3)) (i p : Fin 3), τ i≠σ i ∧
        (∀ l, ‖x l-y (σ l)‖≤d) ∧ (∀ l, ‖x l-y (τ l)‖≤d) ∧
        ‖x i-y (σ i)‖=d ∧ (x i-y (σ i)).im=0 ∧ ‖x p-y (τ p)‖=d ∧ (x p-y (τ p)).im≠0 ∧
        (∀ l ≠ i, ‖x l-y (σ l)‖<d) ∧
        ∀ e : Fin 3 × Fin 3, e≠(i,σ i) → ‖x e.1-y e.2‖=d → (x e.1-y e.2).im≠0 := by
  classical
  intro d g hgap
  obtain ⟨u,⟨σ,hσ⟩,hmax,hall,unique⟩ := exists_common_bottleneck_edge a b hinj
  obtain ⟨τ,hτ⟩ : ∃ τ : Equiv.Perm (Fin 3), ∀ p, ‖a p-b (τ p)‖≤d := by
    by_contra hn
    exact hgap.ne (orbitDist_amplify_order_three_of_no_matching k a b hn)
  obtain ⟨p,hp⟩ := hmax τ
  have hcost : ‖a u.1-b u.2‖=d := le_antisymm (hp.trans (hτ p))
    ((orbitDist_diagonal_match a b σ).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hσ))
  let i := u.1
  have hindex : σ i=u.2 := hall σ hσ
  let z := a i-b (σ i)
  have hz : ‖z‖=d := by simpa only [z,hindex,i] using hcost
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hd : 0<d := ((norm_nonneg _).trans_eq hW.symm).trans_lt hgap
  have hn : (‖z‖:ℂ)≠0 := by exact_mod_cast (hz.trans_gt hd).ne'
  let c := star z/(‖z‖:ℂ)
  have hc : ‖c‖=1 := by simp [c,div_self (hz.trans_gt hd).ne']
  have hphase : c*z=(‖z‖:ℂ) := by
    change star z/(‖z‖:ℂ)*z=_
    rw [div_mul_eq_mul_div,div_eq_iff hn,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      ← Complex.sq_norm, pow_two,Complex.ofReal_mul]
  let a' (p) := c*a p
  let b' (p) := c*b p
  have H (p q) : ‖a' p-b' q‖=‖a p-b q‖ := by
    change ‖c*a p-c*b q‖=_
    rw [← mul_sub,norm_mul,hc,one_mul]
  have horb : orbitDist (diagonal a') (diagonal b')=d := unit_scalar_orbitDist c hc a b
  have hamp : orbitDist (amplify k (diagonal a')) (amplify k (diagonal b'))=g := by
    dsimp only [g]
    simp only [amplify_diagonal]
    exact unit_scalar_orbitDist c hc (fun v : Fin 3 × Fin k ↦ a v.1) (fun v : Fin 3 × Fin k ↦ b v.1)
  have hreal : (a' i-b' (σ i)).im=0 := by
    change (c*a i-c*b (σ i)).im=0
    rw [← mul_sub,show a i-b (σ i)=z from rfl,hphase,Complex.ofReal_im]
  have hbase : ‖a' i-b' (σ i)‖=d := (H i (σ i)).trans hz
  have hu (v : Fin 3 × Fin 3) (he : ‖a' v.1-b' v.2‖=d) : v=(i,σ i) := by
    rw [hindex]
    exact unique v ((H _ _).symm.trans (he.trans hcost.symm))
  have L := transverse_ties_aux k a' b' σ i
  dsimp only at L
  rw [horb,hamp] at L
  obtain ⟨t,_,hD,hG,hm,hfixed,π,havoid,hπ,p',hp',him,hs,hu'⟩ := L hgap hreal hbase
    (fun l ↦ (H _ _).le.trans ((hσ l).trans_eq hcost)) hu
  exact ⟨transverseMap t ∘ a',transverseMap t ∘ b',hD,hG,σ,π,i,p',havoid,hm,hπ,
    (congrArg norm hfixed).trans hbase,(congrArg Complex.im hfixed).trans hreal,hp',him,hs,hu'⟩
/-- Every generic order-three gain would also occur for triples with two
optimal scalar matchings. One matching saturates a real difference, the other
avoids that edge and saturates a nonreal difference of the same length. -/
theorem order_three_gain_has_nonparallel_tied_matchings (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ)
    (hinj : Function.Injective (fun p : Fin 3 × Fin 3 ↦ ‖a p.1-b p.2‖)) :
    let d := orbitDist (diagonal a) (diagonal b)
    let g := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
    g<d → ∃ x y : Fin 3 → ℂ, orbitDist (diagonal x) (diagonal y)=d ∧
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))≤g ∧
      ∃ (σ τ : Equiv.Perm (Fin 3)) (i p : Fin 3), τ i≠σ i ∧
        (∀ l, ‖x l-y (σ l)‖≤d) ∧ (∀ l, ‖x l-y (τ l)‖≤d) ∧
        ‖x i-y (σ i)‖=d ∧ (x i-y (σ i)).im=0 ∧ ‖x p-y (τ p)‖=d ∧ (x p-y (τ p)).im≠0 := by
  intro d g hgap
  obtain ⟨x,y,hD,hG,σ,τ,i,p,havoid,hσ,hτ,h₁,h₂,h₃,h₄,_,_⟩ := order_three_gain_tied_matchings_transverse_edges k a b hinj hgap
  exact ⟨x,y,hD,hG,σ,τ,i,p,havoid,hσ,hτ,h₁,h₂,h₃,h₄⟩

/-- It suffices in order three to prove invariance when two optimal permutations
saturate nonparallel edges and the second permutation avoids the first edge. -/
theorem order_three_amplification_iff_nonparallel_tied_matchings (k : ℕ) [NeZero k] :
    (∀ A B : Mat (Fin 3), IsStarNormal A → IsStarNormal B →
      orbitDist (amplify k A) (amplify k B)=orbitDist A B) ↔
    ∀ (x y : Fin 3 → ℂ) (σ τ : Equiv.Perm (Fin 3)) (i p : Fin 3),
      let d := orbitDist (diagonal x) (diagonal y)
      τ i≠σ i → (∀ l, ‖x l-y (σ l)‖≤d) → (∀ l, ‖x l-y (τ l)‖≤d) →
      ‖x i-y (σ i)‖=d → (x i-y (σ i)).im=0 →
      ‖x p-y (τ p)‖=d → (x p-y (τ p)).im≠0 →
      orbitDist (amplify k (diagonal x)) (amplify k (diagonal y))=d := by
  constructor
  · intro H x y σ τ i p d _ _ _ _ _ _ _
    have h (v : Fin 3 → ℂ) : IsStarNormal (diagonal v) := by
      constructor
      change (diagonal v)ᴴ * diagonal v = diagonal v * (diagonal v)ᴴ
      simp [Matrix.diagonal_mul_diagonal,mul_comm]
    exact H _ _ (h x) (h y)
  · intro H
    apply (order_three_amplification_iff_generic_matching k).mpr
    intro u v _ a b d hinj σ i _ _
    apply le_antisymm (orbitDist_amplify_le ..)
    by_contra! hg
    obtain ⟨x,y,hD,hG,π,τ,i',p,havoid,hπ,hτ,h₁,h₁',h₂,h₂'⟩ := order_three_gain_has_nonparallel_tied_matchings k a b hinj hg
    have he := H x y π τ i' p
    dsimp only at he
    rw [hD] at he
    rw [he havoid hπ hτ h₁ h₁' h₂ h₂'] at hG
    exact hg.not_ge hG

end UnitaryOrbitAmplification
