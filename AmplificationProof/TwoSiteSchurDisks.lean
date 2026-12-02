/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.SchurRectangle
public import AmplificationProof.MatchingThreshold
public import AmplificationProof.FiniteThreeHall

/-! # Common Schur disks for a Hall rectangle with two input values -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-- The possible correlation of two source vectors when a unit output vector
has the prescribed two complex inner products. -/
def twoSiteSchurDisk (x y : ℂ) : Set ℂ :=
  {p | ‖p-star x*y‖^2≤(1-‖x‖^2)*(1-‖y‖^2)}

private abbrev V3 := EuclideanSpace ℂ (Fin 3)
private noncomputable def v3 (x y z : ℂ) : V3 := toLp 2 ![x,y,z]

private theorem v3_norm (x y z : ℂ) :
    ‖v3 x y z‖^2=‖x‖^2+‖y‖^2+‖z‖^2 := by
  simp [v3,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,add_assoc]

private theorem determinant_identity (p x y : ℂ) :
    ‖y-x*p‖^2-(1-‖x‖^2)*(1-‖p‖^2)=‖p-star x*y‖^2-(1-‖x‖^2)*(1-‖y‖^2) := by
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im]
  ring

private noncomputable def schurHeight (p : ℂ) : ℝ := Real.sqrt (1-‖p‖^2)

private theorem height_sq (p : ℂ) (hp : ‖p‖≤1) : (schurHeight p)^2=1-‖p‖^2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg p])

private theorem v3_base_unit : ‖v3 1 0 0‖=1 := by
  have h := v3_norm 1 0 0
  simp only [norm_one,norm_zero,zero_pow (by decide : 2≠0),one_pow,add_zero] at h
  nlinarith [norm_nonneg (v3 1 0 0)]

private theorem v3_source_unit (p : ℂ) (hp : ‖p‖≤1) : ‖v3 p (schurHeight p) 0‖=1 := by
  have h := v3_norm p (schurHeight p) 0
  have hs : 0 ≤ schurHeight p := Real.sqrt_nonneg _
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,norm_zero,
    zero_pow (by decide : 2≠0),add_zero,height_sq p hp] at h
  nlinarith [norm_nonneg (v3 p (schurHeight p) 0)]

private theorem schur_disk_output (p x y : ℂ) (hp : ‖p‖≤1) (hx : ‖x‖≤1) (h : p∈twoSiteSchurDisk x y) :
    ∃ v : V3, ‖v‖=1 ∧ (∑ l,star (v l)*v3 1 0 0 l)=x ∧
      (∑ l,star (v l)*v3 p (schurHeight p) 0 l)=y := by
  have h₁ : ‖y-x*p‖^2≤(1-‖x‖^2)*(schurHeight p)^2 := by
    rw [height_sq p hp]
    change ‖p-star x*y‖^2≤_ at h
    linarith only [h,determinant_identity p x y]
  let w := (y-x*p)/(schurHeight p : ℂ)
  have hs : 0 ≤ schurHeight p := Real.sqrt_nonneg _
  have hx' : 0≤1-‖x‖^2 := by nlinarith [norm_nonneg x]
  have hw : ‖w‖^2≤1-‖x‖^2 ∧ w*(schurHeight p : ℂ)=y-x*p := by
    by_cases hz : schurHeight p=0
    · have hz' : y-x*p=0 := norm_eq_zero.mp (by rw [hz] at h₁; nlinarith [norm_nonneg (y-x*p)])
      simpa [w,hz,hz'] using hx'
    · have hpos := lt_of_le_of_ne hs (Ne.symm hz)
      have hnon : (schurHeight p : ℂ)≠0 := by exact_mod_cast hz
      refine ⟨?_,div_mul_cancel₀ _ hnon⟩
      rw [show ‖w‖^2=‖y-x*p‖^2/(schurHeight p)^2 by
        simp only [w,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,div_pow]]
      exact (div_le_iff₀ (sq_pos_of_pos hpos)).mpr h₁
  let t := Real.sqrt (1-‖x‖^2-‖w‖^2)
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht₂ : t^2=1-‖x‖^2-‖w‖^2 := Real.sq_sqrt (by linarith only [hw.1])
  refine ⟨v3 (star x) (star w) t,?_,?_,?_⟩
  · have hh := v3_norm (star x) (star w) t
    simp only [norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,ht₂] at hh
    nlinarith [norm_nonneg (v3 (star x) (star w) (t : ℂ))]
  · simp [v3,Fin.sum_univ_three]
  · simp [v3,Fin.sum_univ_three,hw.2]

/-- In every complex Hilbert space the source correlation belongs to the disk
cut out by each output vector. -/
theorem two_site_unit_vectors_mem_schur_disk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u w v : E) (hu : ‖u‖=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    ⟪u,w⟫_ℂ∈twoSiteSchurDisk ⟪v,u⟫_ℂ ⟪v,w⟫_ℂ := by
  let perp (z : E) := z-⟪v,z⟫_ℂ • v
  have self (z : E) : ⟪z,z⟫_ℂ=((‖z‖^2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  have hvv : ⟪v,v⟫_ℂ=1 := by rw [self,hv,one_pow,Complex.ofReal_one]
  have hp (z y : E) : ⟪perp z,perp y⟫_ℂ=⟪z,y⟫_ℂ-star ⟪v,z⟫_ℂ*⟪v,y⟫_ℂ := by
    have he : star ⟪v,z⟫_ℂ=⟪z,v⟫_ℂ := inner_conj_symm z v
    simp only [perp,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      hvv,mul_one,starRingEnd_apply,he]
    ring
  have hs (z : E) (hz : ‖z‖=1) : ‖perp z‖^2=1-‖⟪v,z⟫_ℂ‖^2 := by
    have he := hp z z
    rw [self,self,hz,one_pow,Complex.ofReal_one,Complex.star_def,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm] at he
    exact_mod_cast he
  change ‖⟪u,w⟫_ℂ-star ⟪v,u⟫_ℂ*⟪v,w⟫_ℂ‖^2≤_
  rw [← hp,← hs u hu,← hs w hw,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (perp u) (perp w)) _

/-- The common-disk condition characterizes two-column Schur factorizations
by unit vectors. Three complex coordinates always suffice. -/
theorem common_two_site_schur_disks_iff {J : Type*} (x y : J → ℂ) (hx : ∀ j, ‖x j‖≤1) :
    (∃ p : ℂ, ‖p‖≤1 ∧ ∀ j, p∈twoSiteSchurDisk (x j) (y j)) ↔
      ∃ (u w : EuclideanSpace ℂ (Fin 3)) (V : J → EuclideanSpace ℂ (Fin 3)), ‖u‖=1 ∧ ‖w‖=1 ∧
        ∀ j, ‖V j‖=1 ∧ ⟪V j,u⟫_ℂ=x j ∧ ⟪V j,w⟫_ℂ=y j := by
  constructor
  · rintro ⟨p,hp,hd⟩
    choose V hV hx' hy' using fun j ↦ schur_disk_output p (x j) (y j) hp (hx j) (hd j)
    refine ⟨v3 1 0 0,v3 p (schurHeight p) 0,V,v3_base_unit,v3_source_unit p hp,?_⟩
    have inner_sum (u w : V3) : ⟪u,w⟫_ℂ=∑ l,star (u l)*w l := by
      simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
    exact fun j ↦ ⟨hV j,(inner_sum ..).trans (hx' j),(inner_sum ..).trans (hy' j)⟩
  · rintro ⟨u,w,V,hu,hw,h⟩
    refine ⟨⟪u,w⟫_ℂ,by simpa only [hu,hw,one_mul] using norm_inner_le_norm u w,?_⟩
    intro j
    rw [← (h j).2.1,← (h j).2.2]
    exact two_site_unit_vectors_mem_schur_disk u w (V j) hu hw (h j).1

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- One common point in the reciprocal Schur disks gives a lower bound for
all amplifications. The number of retained output values is arbitrary. -/
theorem orbitDist_amplify_lower_of_two_site_schur_disks (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hs : Fintype.card I<S.card+T.card) (u v : ℂ)
    (ha : ∀ i∈S, a i=u ∨ a i=v) {r : ℝ} (hr : 0<r) (p : ℂ) (hp : ‖p‖≤1)
    (hfar : ∀ j∈T, r≤‖b j-u‖ ∧ r≤‖b j-v‖)
    (hdisc : ∀ j∈T, p∈twoSiteSchurDisk ((r : ℂ)/(b j-u)) ((r : ℂ)/(b j-v))) :
    r≤orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  let X (j : I) := (r : ℂ)/(b j-u)
  let Y (j : I) := (r : ℂ)/(b j-v)
  have out (j : {j // j∈T}) := schur_disk_output p (X j) (Y j) hp
    (by dsimp only [X]; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
        exact (div_le_one (hr.trans_le (hfar j j.property).1)).mpr (hfar j j.property).1) (hdisc j j.property)
  choose V hV hX hY using out
  let input (i : I) := if a i=u then v3 1 0 0 else v3 p (schurHeight p) 0
  let output (j : I) := if hj : j∈T then V ⟨j,hj⟩ else v3 1 0 0
  have hI (i : I) : ‖input i‖=1 := by
    dsimp [input]; split_ifs
    · exact v3_base_unit
    · exact v3_source_unit p hp
  have hO (j : I) : ‖output j‖=1 := by
    dsimp [output]; split_ifs with hj
    · exact hV ⟨j,hj⟩
    · exact v3_base_unit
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
  · simp only [input,if_pos hh,output,dif_pos hj,hX ⟨j,hj⟩,hh]
    exact div_mul_cancel₀ _ hu
  · have he := (ha i hi).resolve_left hh
    simp only [input,if_neg hh,output,dif_pos hj,hY ⟨j,hj⟩,he]
    exact div_mul_cancel₀ _ hv

/-- Orthogonal source directions give a closed condition involving only the
two distances from every retained output. -/
theorem orbitDist_amplify_lower_of_two_site_harmonic (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hs : Fintype.card I<S.card+T.card) (u v : ℂ)
    (ha : ∀ i∈S, a i=u ∨ a i=v) {r : ℝ} (hr : 0<r)
    (hfar : ∀ j∈T, r≤‖b j-u‖ ∧ r≤‖b j-v‖)
    (harm : ∀ j∈T, (r/‖b j-u‖)^2+(r/‖b j-v‖)^2≤1) :
    r≤orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  apply orbitDist_amplify_lower_of_two_site_schur_disks k a b S T hs u v ha hr 0 (by simp) hfar
  intro j hj
  change ‖0-star ((r:ℂ)/(b j-u))*((r:ℂ)/(b j-v))‖^2≤_
  simp only [zero_sub,norm_neg,norm_mul,norm_star,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_pow]
  nlinarith only [harm j hj]

/-- At a genuine gain, every two-input forbidden rectangle fails its common
Schur-disk condition at the one-copy distance. -/
theorem disjoint_two_site_schur_disks_of_gain (k : ℕ) [NeZero k] (a b : I → ℂ)
    (S T : Finset I) (hs : Fintype.card I<S.card+T.card) (u v : ℂ)
    (ha : ∀ i∈S, a i=u ∨ a i=v)
    (hgain : orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))<orbitDist (diagonal a) (diagonal b))
    (hfar : ∀ j∈T, orbitDist (diagonal a) (diagonal b)≤‖b j-u‖ ∧ orbitDist (diagonal a) (diagonal b)≤‖b j-v‖) :
    ¬∃ p : ℂ, ‖p‖≤1 ∧ ∀ j∈T, p∈twoSiteSchurDisk
      ((orbitDist (diagonal a) (diagonal b) : ℂ)/(b j-u)) ((orbitDist (diagonal a) (diagonal b) : ℂ)/(b j-v)) := by
  rintro ⟨p,hp,h⟩
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  exact hgain.not_ge (orbitDist_amplify_lower_of_two_site_schur_disks k a b S T hs u v ha
    ((hW.trans_ge (norm_nonneg _)).trans_lt hgain) p hp hfar h)

private theorem matching_le_sqrt_two_of_two_rows {n : ℕ} [NeZero n]
    (rows : ∀ S T : Finset (Fin n), n < S.card + T.card →
      (∃ x y, x ∈ S ∧ y ∈ S ∧ n < ({x, y} : Finset (Fin n)).card + T.card) ∨
       ∃ x y, x ∈ T ∧ y ∈ T ∧ n < ({x, y} : Finset (Fin n)).card + S.card)
    (k : ℕ) [NeZero k] (a b : Fin n → ℂ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ‖a i - b (σ i)‖ ≤
      Real.sqrt 2 * orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  classical
  let d := orbitDist (amplify k (diagonal a)) (amplify k (diagonal b))
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (amplify k (diagonal a)) (amplify k (diagonal b))
  have hd : 0≤d := hW.trans_ge (norm_nonneg _)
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

/-- Three eigenvalues admit a matching within square root two times the amplified orbit distance. -/
theorem order_three_matching_le_sqrt_two_amplified (k : ℕ) [NeZero k] (a b : Fin 3 → ℂ) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, ‖a i - b (σ i)‖ ≤
      Real.sqrt 2 * orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) :=
  matching_le_sqrt_two_of_two_rows (by decide) k a b

/-- In order four the amplified orbit distance times square root two always
admits a simultaneous matching of the four physical spectral sites. -/
theorem order_four_matching_le_sqrt_two_amplified (k : ℕ) [NeZero k] (a b : Fin 4 → ℂ) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, ‖a i-b (σ i)‖≤
      Real.sqrt 2*orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) :=
  matching_le_sqrt_two_of_two_rows (by decide) k a b

/-- The one-copy distance in order four is at most square root two times
every amplified distance, independently of the two spectra. -/
theorem order_four_normal_orbitDist_le_sqrt_two_amplified (k : ℕ) [NeZero k]
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B) :
    orbitDist A B≤Real.sqrt 2*orbitDist (amplify k A) (amplify k B) := by
  obtain ⟨a,P,hP⟩ := finite_normal_diagonalization A hA
  obtain ⟨b,Q,hQ⟩ := finite_normal_diagonalization B hB
  rw [hP,hQ,orbitDist_conj,orbitDist_amplify_conj]
  obtain ⟨σ,hσ⟩ := order_four_matching_le_sqrt_two_amplified k a b
  exact (orbitDist_diagonal_match a b σ).trans ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hσ 0))).mpr hσ)

private theorem disk_coordinates (p x y : ℂ) :
    p∈twoSiteSchurDisk x y ↔
      (p.re-(x.re*y.re+x.im*y.im))^2+(p.im-(x.re*y.im-x.im*y.re))^2≤
        (1-(x.re^2+x.im^2))*(1-(y.re^2+y.im^2)) := by
  change ‖p-star x*y‖^2≤(1-‖x‖^2)*(1-‖y‖^2) ↔ _
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring_nf

/-- Three distinct outputs can give pairwise compatible Schur disks with no
joint correlation, even though every original edge is strictly longer than one. -/
theorem three_schur_disks_pairwise_only :
    let y : Fin 3 → ℂ := ![Complex.I,-Complex.I,41/20]
    let D (j : Fin 3) := twoSiteSchurDisk (1/(y j-(-1))) (1/(y j-1))
    (∀ j, 1<‖y j-(-1)‖ ∧ 1<‖y j-1‖) ∧
      (D 0 ∩ D 1).Nonempty ∧ (D 0 ∩ D 2).Nonempty ∧ (D 1 ∩ D 2).Nonempty ∧
      ¬∃ p, p∈D 0 ∧ p∈D 1 ∧ p∈D 2 := by
  intro y D
  have disk₀ (p : ℂ) : p∈D 0 ↔ p.re^2+(p.im+1/2)^2≤1/4 := by
    change p∈twoSiteSchurDisk (1/(Complex.I-(-1))) (1/(Complex.I-1)) ↔ _
    rw [disk_coordinates]
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.inv_re,Complex.inv_im]
  have disk₁ (p : ℂ) : p∈D 1 ↔ p.re^2+(p.im-1/2)^2≤1/4 := by
    change p∈twoSiteSchurDisk (1/(-Complex.I-(-1))) (1/(-Complex.I-1)) ↔ _
    rw [disk_coordinates]
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.inv_re,Complex.inv_im]
  have disk₂ (p : ℂ) : p∈D 2 ↔ (p.re-400/1281)^2+p.im^2≤(369/1281)^2 := by
    change p∈twoSiteSchurDisk (1/((41/20 : ℂ)-(-1))) (1/((41/20 : ℂ)-1)) ↔ _
    rw [disk_coordinates]
    norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.inv_re,Complex.inv_im]
  refine ⟨?_,⟨0,(disk₀ _).mpr (by norm_num),(disk₁ _).mpr (by norm_num)⟩,
    ⟨(1-Complex.I)/8,(disk₀ _).mpr ?_,(disk₂ _).mpr ?_⟩,
    ⟨(1+Complex.I)/8,(disk₁ _).mpr ?_,(disk₂ _).mpr ?_⟩,?_⟩
  · have far (z : ℂ) (h : 1<‖z‖^2) : 1<‖z‖ := by nlinarith [norm_nonneg z]
    intro j
    fin_cases j <;> constructor <;> apply far <;>
      norm_num [y,Complex.sq_norm,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  · norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  · norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  · norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  · norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  · rintro ⟨p,h₀,h₁,h₂⟩
    rw [disk₀] at h₀
    rw [disk₁] at h₁
    rw [disk₂] at h₂
    have hr : p.re=0 := by nlinarith [sq_nonneg p.im,sq_nonneg p.re]
    have hi : p.im=0 := by nlinarith [sq_nonneg p.im,sq_nonneg p.re]
    norm_num [hr,hi] at h₂

end UnitaryOrbitAmplification
