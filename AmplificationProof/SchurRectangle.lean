/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Overlap

/-! # Contractive Schur multipliers on a deficient Hall rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ
variable {I K : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype K] [DecidableEq K] [Nonempty K]

omit [Nonempty I] in
private theorem schur_compression_entry {m : ℕ} (M : Mat I) (u v : I → EuclideanSpace ℂ (Fin m)) (i j : I) :
    ((siteEmbedding v)ᴴ * amplify m M * siteEmbedding u) i j =
      (∑ l, star (v i l) * u j l) * M i j := by
  change ((siteEmbedding v)ᴴ * blockDiagonal (fun _ : Fin m ↦ M) * siteEmbedding u) i j = _
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, siteEmbedding, conjTranspose_apply,
    blockDiagonal_apply, apply_ite, ite_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- A unit-vector factorization of the inverse residual entries on a deficient
rectangle gives an amplification-independent lower bound. -/
theorem schur_rectangle_lower {m : ℕ} [NeZero m] (a b : I → ℂ)
    (W : unitaryGroup (I × K) ℂ) (S T : Finset I) (hs : Fintype.card I < S.card+T.card)
    (c : ℂ) (u v : I → EuclideanSpace ℂ (Fin m)) (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1)
    (h : ∀ i ∈ S, ∀ j ∈ T, (∑ l, star (v j l) * u i l) * (b j-a i) = c) :
    ‖c‖ ≤ ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  obtain ⟨Z,hZ,hzero,hres⟩ := Matrix.exists_rectangle_compression a b W S T hs
  let R := spectralResidual a b Z
  have he : c • Z = (siteEmbedding v)ᴴ * amplify m R * siteEmbedding u := by
    ext j i
    rw [schur_compression_entry]
    change c * Z j i = (∑ l, star (v j l) * u i l) * ((b j-a i) * Z j i)
    by_cases hst : i ∈ S ∧ j ∈ T
    · rw [← mul_assoc, h i hst.1 j hst.2]
    · rw [hzero j i (by tauto), mul_zero, mul_zero, mul_zero]
  rw [← spectralResidual_eq, ← spectralResidual_eq] at hres
  suffices hnorm : ‖c • Z‖ ≤ ‖R‖ by simpa only [norm_smul, hZ, mul_one] using hnorm.trans hres
  rw [he]
  calc
    _ ≤ ‖(siteEmbedding v)ᴴ * amplify m R‖ * ‖siteEmbedding u‖ := l2_opNorm_mul _ _
    _ = ‖(siteEmbedding v)ᴴ * amplify m R‖ := by rw [siteEmbedding_norm u hu, mul_one]
    _ ≤ ‖(siteEmbedding v)ᴴ‖ * ‖amplify m R‖ := l2_opNorm_mul _ _
    _ = ‖R‖ := by rw [l2_opNorm_conjTranspose, siteEmbedding_norm v hv, one_mul, norm_amplify]

private def tripleVector (x y z : ℂ) : EuclideanSpace ℂ (Fin 3) := toLp 2 ![x,y,z]

private theorem triple_norm_sq (x y z : ℂ) :
    ‖tripleVector x y z‖^2 = ‖x‖^2+‖y‖^2+‖z‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, tripleVector, Fin.sum_univ_three, add_assoc]

/-- The corner coefficient of a two-by-two Schur contraction with pivot one
lies in a disk determined explicitly by the two adjacent coefficients. -/
theorem schur_square_lower (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ) (i₀ i₁ j₀ j₁ : I)
    (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hs : Fintype.card I < ({i₀,i₁} : Finset I).card + ({j₀,j₁} : Finset I).card)
    (p q e : ℂ) (hp : ‖p‖ < 1)
    (he : ‖e-q*p‖^2 ≤ (1-‖p‖^2)*(1-‖q‖^2))
    (hp' : p*(b j₀-a i₁) = b j₀-a i₀) (hq' : q*(b j₁-a i₀) = b j₀-a i₀)
    (he' : e*(b j₁-a i₁) = b j₀-a i₀) :
    ‖b j₀-a i₀‖ ≤ ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  let s := Real.sqrt (1-‖p‖^2)
  have hs' : 0 < s := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg p])
  have hs₂ : s^2 = 1-‖p‖^2 := Real.sq_sqrt (by nlinarith [norm_nonneg p])
  let w := (e-q*p)/(s : ℂ)
  have hw : ‖w‖^2 ≤ 1-‖q‖^2 := by
    rw [show ‖w‖^2 = ‖e-q*p‖^2 / s^2 by simp only [w, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs', div_pow]]
    exact (div_le_iff₀ (sq_pos_of_pos hs')).mpr (by simpa only [hs₂, mul_comm (1-‖p‖^2)] using he)
  have hw' : w * (s : ℂ) = e-q*p := div_mul_cancel₀ _ (by exact_mod_cast hs'.ne')
  let t := Real.sqrt (1-‖q‖^2-‖w‖^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht₂ : t^2 = 1-‖q‖^2-‖w‖^2 := Real.sq_sqrt (by linarith)
  let base := tripleVector 1 0 0
  let src := tripleVector p (s : ℂ) 0
  let dst := tripleVector (star q) (star w) (t : ℂ)
  have hbase : ‖base‖ = 1 := by
    have HH := triple_norm_sq 1 0 0
    simp only [norm_one, norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at HH
    nlinarith [norm_nonneg base]
  have hsrc : ‖src‖ = 1 := by
    have HH := triple_norm_sq p (s : ℂ) 0
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs', norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at HH
    nlinarith [norm_nonneg src]
  have hdst : ‖dst‖ = 1 := by
    have HH := triple_norm_sq (star q) (star w) (t : ℂ)
    simp only [norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at HH
    nlinarith [norm_nonneg dst]
  let u i := if i = i₁ then src else base
  let v j := if j = j₁ then dst else base
  have hu i : ‖u i‖ = 1 := by dsimp [u]; split_ifs <;> assumption
  have hv j : ‖v j‖ = 1 := by dsimp [v]; split_ifs <;> assumption
  apply schur_rectangle_lower a b W _ _ hs _ u v hu hv
  intro i hI j hJ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI hJ
  rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;>
    simp [u, v, hi, hj, base, src, dst, tripleVector, Fin.sum_univ_three, hw', hp', hq', he']

private theorem corner_inequality {c p q e : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) (he : e ≠ 0)
    (h : ‖c‖^2 * ‖p*q-c*e‖^2 ≤ ‖e‖^2 * (‖p‖^2-‖c‖^2)*(‖q‖^2-‖c‖^2)) :
    ‖c/e-c/q*(c/p)‖^2 ≤ (1-‖c/p‖^2)*(1-‖c/q‖^2) := by
  have hr : c/e-c/q*(c/p) = c*(p*q-c*e)/(e*p*q) := by field_simp
  rw [hr]
  simp only [norm_div, norm_mul, mul_pow, div_pow]
  have hp' := norm_pos_iff.mpr hp
  have hq' := norm_pos_iff.mpr hq
  have he' := norm_pos_iff.mpr he
  field_simp
  nlinarith only [h]

/-- A four-site inequality involving only ordinary distances bounds the
amplified orbit distance below by the length of the distinguished edge. -/
theorem orbitDist_amplify_lower_of_schur_square (k : ℕ) [NeZero k] (a b : I → ℂ)
    (i₀ i₁ j₀ j₁ : I) (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hs : Fintype.card I < ({i₀,i₁} : Finset I).card + ({j₀,j₁} : Finset I).card) :
    let c := b j₀-a i₀
    let p := b j₀-a i₁
    let q := b j₁-a i₀
    let e := b j₁-a i₁
    ‖c‖ < ‖p‖ → q ≠ 0 → e ≠ 0 →
    ‖c‖^2 * ‖a i₁-a i₀‖^2 * ‖b j₀-b j₁‖^2 ≤ ‖e‖^2 * (‖p‖^2-‖c‖^2)*(‖q‖^2-‖c‖^2) →
    ‖c‖ ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  intro c p q e hcp hq he h
  have hp := (norm_pos_iff.mp ((norm_nonneg c).trans_lt hcp))
  have hprod : p*q-c*e = (a i₁-a i₀)*(b j₀-b j₁) := by dsimp [p,q,c,e]; ring
  have hc := corner_inequality (c := c) hp hq he (by simpa only [hprod, norm_mul, mul_pow, ← mul_assoc] using h)
  apply le_ciInf
  intro W
  change ‖c‖ ≤ ‖amplify k (diagonal a) - star W.val * amplify k (diagonal b) * W.val‖
  rw [← norm_intertwiner, amplify_diagonal, amplify_diagonal, ← spectralResidual_eq]
  exact schur_square_lower a b W i₀ i₁ j₀ j₁ hi hj hs (c/p) (c/q) (c/e)
    (by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr hp)).mpr hcp) hc
    (div_mul_cancel₀ c hp) (div_mul_cancel₀ c hq) (div_mul_cancel₀ c he)

private def fiber (x : EuclideanSpace ℂ (I × K)) (i : I) : EuclideanSpace ℂ K :=
  toLp 2 fun l ↦ x (i,l)

omit [DecidableEq K] [Nonempty K] [DecidableEq I] [Nonempty I] in
private theorem fiber_squares (x : EuclideanSpace ℂ (I × K)) :
    (∑ i, ‖fiber x i‖^2) = ‖x‖^2 := by
  simp [fiber, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

omit [DecidableEq K] [Nonempty K] [Nonempty I] in
private theorem fiber_norm (x : EuclideanSpace ℂ (I × K)) (i : I) : ‖fiber x i‖ = ‖sitePart i x‖ := by
  simp [fiber, sitePart, EuclideanSpace.norm_eq, Fintype.sum_prod_type, apply_ite]
  conv_rhs => rw [Finset.sum_comm]
  simp

omit [Nonempty I] [Nonempty K] in
/-- The other entries in one input column bound the transition into a chosen
output fiber for every vector in that input. -/
theorem transition_energy_le (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (i j : I) (m : ℝ) (hm : ∀ j' ≠ j, m^2 ≤ ‖b j'-a i‖^2) (v : EuclideanSpace ℂ K) :
    (‖b j-a i‖^2-m^2) * ‖toLp 2 ((W.val.submatrix (Prod.mk j) (Prod.mk i)) *ᵥ v.ofLp)‖^2 ≤
      (‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖^2-m^2) * ‖v‖^2 := by
  let op := Matrix.toEuclideanCLM (n := I × K) (𝕜 := ℂ)
  let x : EuclideanSpace ℂ (I × K) := toLp 2 fun h ↦ if h.1=i then v h.2 else 0
  let y := op W.val x
  let R := spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val
  have hx : ‖x‖ = ‖v‖ := by simp [x, EuclideanSpace.norm_eq, Fintype.sum_prod_type, apply_ite, Finset.sum_ite_irrel]
  have hy : ‖y‖ = ‖v‖ := ((op W.val).norm_map_of_mem_unitary (Unitary.map_mem op W.property) x).trans hx
  have hyj : fiber y j = toLp 2 ((W.val.submatrix (Prod.mk j) (Prod.mk i)) *ᵥ v.ofLp) := by
    ext l
    simp [y, x, fiber, op, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite]
  have hR : op R x = toLp 2 (fun h : I × K ↦ (b h.1-a i) * y h) := by
    ext ⟨j',l⟩
    simp [op, R, spectralResidual, x, y, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite,
      Finset.mul_sum, mul_assoc]
  have htotal : ∑ j', ‖b j'-a i‖^2 * ‖fiber y j'‖^2 ≤ ‖R‖^2 * ‖v‖^2 := by
    have h := (op R).le_opNorm x
    rw [show ‖op R‖ = ‖R‖ from Matrix.l2_opNorm_toEuclideanCLM R, hx] at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [hR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow] at hh
    simpa only [fiber, EuclideanSpace.norm_sq_eq, ofLp_toLp, norm_mul, mul_pow, Finset.mul_sum] using hh
  let C := ‖b j-a i‖^2-m^2
  have hcost : C * ‖fiber y j‖^2 + m^2 * ‖v‖^2 ≤ ∑ l, ‖b l-a i‖^2 * ‖fiber y l‖^2 := by
    calc
      _ = ∑ l, ((if l=j then C else 0)+m^2) * ‖fiber y l‖^2 := by
        simp [add_mul, ite_mul, Finset.sum_add_distrib, ← Finset.mul_sum, fiber_squares, hy]
      _ ≤ _ := Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (by
        by_cases H : l=j
        · subst l; simp [C]
        · simpa [H] using hm l H) (sq_nonneg _)
  rw [hyj] at hcost
  change C * _ ≤ (‖R‖^2-m^2)*‖v‖^2
  linarith only [hcost.trans htotal]

omit [Nonempty I] in
private theorem supported_square_cost (g L : I → I → ℝ) (i₀ i₁ j₀ j₁ : I)
    (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hL : ∀ i j, i ∉ ({i₀,i₁} : Finset I) ∨ j ∉ ({j₀,j₁} : Finset I) → L i j = 0) :
    let c := g i₀ j₀
    let p := g i₁ j₀-c
    let q := g i₀ j₁-c
    let δ := g i₁ j₁-c-p-q
    (∑ i, ∑ j, g i j * L i j) = c*(∑ i, ∑ j, L i j) + p*(∑ j, L i₁ j) +
      q*(∑ i, L i j₁) + δ*L i₁ j₁ := by
  intro c p q δ
  have he (i j) : g i j * L i j = c*L i j + (if i=i₁ then p*L i j else 0) +
      (if j=j₁ then q*L i j else 0) + (if j=j₁ then (if i=i₁ then δ*L i j else 0) else 0) := by
    by_cases hI : i ∈ ({i₀,i₁} : Finset I)
    · by_cases hJ : j ∈ ({j₀,j₁} : Finset I)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hI hJ
        rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> simp [c,p,q,δ,hi,hj] <;> ring
      · simp [hL i j (.inr hJ)]
    · simp [hL i j (.inl hI)]
  simp_rw [he, Finset.sum_add_distrib]
  simp [← Finset.mul_sum, Finset.sum_ite_irrel]

private theorem weighted_corner_nonneg {p q e c δ X Y V L : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : 0 < e) (hL : L^2 ≤ V^2*Y^2)
    (hV : e*V^2 ≤ c*X^2) (hδ : δ^2*c ≤ 4*p*q*e) :
    0 ≤ p*X^2+q*Y^2+δ*L := by
  have hpos : 0 ≤ p*X^2+q*Y^2 := by positivity
  by_contra! hn
  have hlt : (p*X^2+q*Y^2)^2 < (-δ*L)^2 :=
    (sq_lt_sq₀ hpos (by linarith)).mpr (by linarith)
  have hsq : (-δ*L)^2 ≤ δ^2*(V^2*Y^2) := by rw [mul_pow, neg_sq]; gcongr
  have H : e * (p*X^2+q*Y^2)^2 < e * (p*X^2+q*Y^2)^2 := calc
    _ < e * (δ^2*(V^2*Y^2)) := mul_lt_mul_of_pos_left (hlt.trans_le hsq) he
    _ = δ^2*(e*V^2)*Y^2 := by ring
    _ ≤ δ^2*(c*X^2)*Y^2 := by gcongr
    _ = (δ^2*c)*X^2*Y^2 := by ring
    _ ≤ (4*p*q*e)*X^2*Y^2 := by gcongr
    _ = e*(4*(p*X^2)*(q*Y^2)) := by ring
    _ ≤ _ := by gcongr; nlinarith only [sq_nonneg (p*X^2-q*Y^2)]
  exact H.false

omit [Nonempty I] in
/-- The cost of the other output sites in the opposite column sharpens the
four-site obstruction to a strict amplified improvement at a matched edge. -/
theorem energy_square_lower (a b : I → ℂ) (W : unitaryGroup (I × K) ℂ)
    (i₀ i₁ j₀ j₁ : I) (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hs : Fintype.card I < ({i₀,i₁} : Finset I).card + ({j₀,j₁} : Finset I).card)
    (m : ℝ) (hm : ∀ j ≠ j₁, m^2 ≤ ‖b j-a i₁‖^2) :
    let d := ‖a i₀-b j₀‖
    let p := ‖a i₁-b j₀‖^2-d^2
    let q := ‖a i₀-b j₁‖^2-d^2
    let δ := ‖a i₁-b j₁‖^2-d^2-p-q
    let e := ‖a i₁-b j₁‖^2-m^2
    0 ≤ p → 0 ≤ q → 0 < e → δ^2*(d^2-m^2) ≤ 4*p*q*e →
      d ≤ ‖spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val‖ := by
  intro d p q δ e hp hq he hδ
  let R := spectralResidual (a ∘ Prod.fst) (b ∘ Prod.fst) W.val
  by_contra! hsmall
  have hsmall₂ : ‖R‖^2 < d^2 := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hsmall
  obtain ⟨w,hw,hI,hJ⟩ := Matrix.exists_vector_on_fibers W.val _ _ hs
  let x : EuclideanSpace ℂ (I × K) := toLp 2 w
  let y := (Matrix.toEuclideanCLM (𝕜 := ℂ) W.val) x
  let L := spectralOverlap W x
  have hz (i j) (H : i ∉ ({i₀,i₁} : Finset I) ∨ j ∉ ({j₀,j₁} : Finset I)) : L i j = 0 := by
    change spectralOverlap W x i j = 0
    rw [spectralOverlap_eq_block]
    rcases H with H | H
    · have hx : (fun l ↦ x (i,l)) = 0 := funext (hI i H)
      simp [hx]
    · have hy : (fun l ↦ (W.val *ᵥ x.ofLp) (j,l)) = 0 := funext (hJ j H)
      simp [hy]
  have hc := supported_square_cost (fun i j ↦ ‖a i-b j‖^2) L i₀ i₁ j₀ j₁ hi hj hz
  change _ = d^2 * (∑ i, ∑ j, L i j) + p * (∑ j,L i₁ j) + q * (∑ i,L i j₁) + δ* L i₁ j₁ at hc
  have hcost := spectralOverlap_cost_le a b W x
  change (∑ i,∑ j, ‖a i-b j‖^2 * L i j) ≤ ‖R‖^2*‖x‖^2 at hcost
  rw [hc, sum_spectralOverlap, spectralOverlap_row, spectralOverlap_col] at hcost
  let z := fiber x i₁
  let v : EuclideanSpace ℂ K := toLp 2 ((W.val.submatrix (Prod.mk j₁) (Prod.mk i₁)) *ᵥ z.ofLp)
  have hV := transition_energy_le a b W i₁ j₁ m hm z
  rw [norm_sub_rev (b j₁) (a i₁)] at hV
  change e * ‖v‖^2 ≤ (‖R‖^2-m^2)*‖z‖^2 at hV
  have hV' : e*‖v‖^2 ≤ (d^2-m^2)*‖z‖^2 := hV.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hL : |L i₁ j₁| ≤ ‖v‖ * ‖fiber y j₁‖ := by
    change |spectralOverlap W x i₁ j₁| ≤ _
    rw [spectralOverlap_eq_block]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)
  have hL₂ : (L i₁ j₁)^2 ≤ ‖v‖^2 * ‖fiber y j₁‖^2 := by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hL 2
  have hnonneg := weighted_corner_nonneg hp hq he hL₂ hV' hδ
  change 0 ≤ p*‖fiber x i₁‖^2+q*‖fiber y j₁‖^2+δ*L i₁ j₁ at hnonneg
  rw [fiber_norm, fiber_norm] at hnonneg
  have hnx : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr fun H ↦ hw (congrArg ofLp H))
  linarith only [hcost, hnonneg, mul_lt_mul_of_pos_right hsmall₂ hnx]

omit [Nonempty I] in
/-- A complementary column cost and the six distances meeting its Hall square
give a lower bound for the orbit distance at every positive copy count. -/
theorem orbitDist_amplify_lower_of_energy_square (k : ℕ) [NeZero k] (a b : I → ℂ)
    (i₀ i₁ j₀ j₁ : I) (hi : i₀ ≠ i₁) (hj : j₀ ≠ j₁)
    (hs : Fintype.card I < ({i₀,i₁} : Finset I).card + ({j₀,j₁} : Finset I).card)
    (m : ℝ) (hm : ∀ j ≠ j₁, m^2 ≤ ‖b j-a i₁‖^2) :
    let d := ‖a i₀-b j₀‖
    let p := ‖a i₁-b j₀‖^2-d^2
    let q := ‖a i₀-b j₁‖^2-d^2
    let δ := ‖a i₁-b j₁‖^2-d^2-p-q
    let e := ‖a i₁-b j₁‖^2-m^2
    0 ≤ p → 0 ≤ q → 0 < e → δ^2*(d^2-m^2) ≤ 4*p*q*e →
      d ≤ orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  intro d p q δ e hp hq he hδ
  apply le_ciInf
  intro W
  change d ≤ ‖amplify k (diagonal a) - star W.val * amplify k (diagonal b) * W.val‖
  rw [← norm_intertwiner, amplify_diagonal, amplify_diagonal, ← spectralResidual_eq]
  exact energy_square_lower a b W i₀ i₁ j₀ j₁ hi hj hs m hm hp hq he hδ

end UnitaryOrbitAmplification
