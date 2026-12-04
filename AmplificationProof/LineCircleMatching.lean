/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import AmplificationProof.WeightedSharedTie
public import Mathlib.Data.Fintype.Prod
public import AmplificationProof.NormalSegmentMatching
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Spectral matching for a line through a circle's center -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" I:arg => Matrix I I ℂ

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem circle_chord (x : ℝ) (z : ℂ) :
    ‖(x:ℂ)-z‖^2 = x^2 + ‖z‖^2 - 2*x*z.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- A positive definite anticommutator with a positive semidefinite matrix
forces the other Hermitian factor to be positive definite. -/
theorem posDef_of_anticommutator (D H : Mat J) (hd : D.PosSemidef) (hh : H.IsHermitian)
    (hp : (D*H+H*D).PosDef) : H.PosDef := by
  let U := hh.eigenvectorUnitary.val
  let L := diagonal fun i ↦ (hh.eigenvalues i : ℂ)
  have hU : Uᴴ*U=1 := hh.eigenvectorUnitary.property.1
  have inj : Function.Injective U.mulVec := by
    intro x y h
    simpa only [mulVec_mulVec,hU,one_mulVec] using congrArg Uᴴ.mulVec h
  have hu : H=U*L*Uᴴ := hh.spectral_theorem
  let D' := Uᴴ*D*U
  have left : H*U=U*L := by rw [hu,Matrix.mul_assoc _ Uᴴ U,hU,Matrix.mul_one]
  have right : Uᴴ*H=L*Uᴴ := by rw [hu,← Matrix.mul_assoc,← Matrix.mul_assoc,hU,Matrix.one_mul]
  have pos := hp.conjTranspose_mul_mul_same inj
  have he : Uᴴ*(D*H+H*D)*U=D'*L+L*D' := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    rw [left,← Matrix.mul_assoc Uᴴ H,right]
    simp only [D',Matrix.mul_assoc]
  rw [he] at pos
  apply hh.posDef_iff_eigenvalues_pos.mpr
  intro i
  have h := Complex.pos_iff.mp (pos.diag_pos (i:=i)) |>.1
  have d := Complex.nonneg_iff.mp ((hd.conjTranspose_mul_mul_same U).diag_nonneg (i:=i)) |>.1
  change 0 ≤ (D' i i).re at d
  simp only [L,Matrix.add_apply,mul_diagonal,diagonal_mul,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero] at h
  by_contra! le
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos d le]

private theorem card_le_positive_compression (u : I → ℝ) (V : Matrix I J ℂ)
    (h : (Vᴴ*diagonal (fun i ↦ (u i : ℂ))*V).PosDef) :
    Fintype.card J ≤ (Finset.univ.filter fun i ↦ 0 < u i).card := by
  classical
  let C := diagonal fun i ↦ ((max (u i) 0 : ℝ) : ℂ)
  have rem : (C-diagonal (fun i ↦ (u i : ℂ))).PosSemidef := by
    rw [show C=_ from rfl,diagonal_sub]
    exact posSemidef_diagonal_iff.mpr fun i ↦ by
      change 0 ≤ ((max (u i) 0 : ℝ) : ℂ) - (u i : ℂ)
      exact sub_nonneg.mpr (Complex.real_le_real.mpr (le_max_left ..))
  have pos := h.add_posSemidef (rem.conjTranspose_mul_mul_same V)
  have eq : Vᴴ*diagonal (fun i ↦ (u i : ℂ))*V+Vᴴ*(C-diagonal (fun i ↦ (u i : ℂ)))*V=Vᴴ*C*V := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [eq] at pos
  have bound := (rank_of_det_ne_zero ((Vᴴ*C*V).isUnit_iff_isUnit_det.mp pos.isUnit).ne_zero).symm.le.trans
    ((rank_mul_le_left (Vᴴ*C) V).trans (rank_mul_le_right Vᴴ C))
  rw [show C=_ from rfl,rank_diagonal,Fintype.card_subtype] at bound
  simpa only [ne_eq,Complex.ofReal_eq_zero,max_eq_right_iff,not_le] using bound

omit [DecidableEq I] in
private theorem column_gram (B : Mat I) (V : Matrix I J ℂ) (D : Mat J)
    (hV : Vᴴ*V=1) (hD : D.IsHermitian) :
    (B*V-V*D)ᴴ*(B*V-V*D) = Vᴴ*(Bᴴ*B)*V -
      (Vᴴ*B*V)ᴴ*D - D*(Vᴴ*B*V) + D*D := by
  have last : (V*D)ᴴ*(V*D)=D*D := by
    simp only [conjTranspose_mul,hD.eq,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V D,hV,Matrix.one_mul]
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,last]
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,hD.eq,Matrix.mul_assoc]
  abel

set_option maxHeartbeats 1200000 in
private theorem ray_count_of_radial_grams (x : J → ℝ) (b : I → ℂ) (V : Matrix I J ℂ)
    (C t r : ℝ) (hx : ∀ i, 0≤x i) (hb : ∀ j, C≤‖b j‖^2) (hV : Vᴴ*V=1)
    (far : ∀ i, 0 ≤ (x i)^2+C-r^2-2*t*x i)
    (fit : ∀ B : Mat I, B=diagonal b ∨ B=(diagonal b)ᴴ →
      ((r:ℂ)^2 • (1 : Mat J) -
        (B*V-V*diagonal (fun i ↦ (x i : ℂ)))ᴴ*(B*V-V*diagonal (fun i ↦ (x i : ℂ)))).PosDef) :
    Fintype.card J ≤ (Finset.univ.filter fun j ↦ t < (b j).re).card := by
  classical
  let B := diagonal b
  let D := diagonal fun i ↦ (x i : ℂ)
  let U := Vᴴ*B*V
  let g j := 2*((b j).re-t)
  let P := diagonal fun j ↦ (g j : ℂ)
  let H := Vᴴ*P*V
  have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ Complex.zero_le_real.mpr (hx i)
  have hP : P.IsHermitian := isHermitian_diagonal_iff.mpr fun i ↦ by simp [IsSelfAdjoint]
  have hH : H.IsHermitian := isHermitian_conjTranspose_mul_mul V hP
  have circle (j) : star (b j)*b j=((‖b j‖^2:ℝ):ℂ) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,Complex.star_def]
  let G := diagonal fun j ↦ ((‖b j‖^2:ℝ):ℂ)
  have hB : Bᴴ*B=G := by
    simp only [B,G,diagonal_conjTranspose,diagonal_mul_diagonal]
    congr 1; funext j; simpa using circle j
  have hB' : B*Bᴴ=G := by
    simp only [B,G,diagonal_conjTranspose,diagonal_mul_diagonal]
    congr 1; funext j; simpa [mul_comm] using circle j
  have hradius : (G-(C:ℂ) • (1 : Mat I)).PosSemidef := by
    rw [show G=_ from rfl,← diagonal_one,← diagonal_smul,diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro j
    simpa using sub_nonneg.mpr (Complex.real_le_real.mpr (hb j))
  have hG := hradius.conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hV] at hG
  have pform : P=B+Bᴴ-(2*(t:ℂ)) • (1 : Mat I) := by
    simp only [P,B,diagonal_conjTranspose,← diagonal_one,← diagonal_smul,diagonal_add,diagonal_sub]
    congr 1
    funext j
    apply Complex.ext <;> simp [g]
    ring
  have adj : Vᴴ*Bᴴ*V=Uᴴ := by simp only [U,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hform : H=U+Uᴴ-(2*(t:ℂ)) • (1 : Mat J) := by
    simp only [H,pform,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_one,hV,adj,U]
  let F := D*D+((C:ℂ)-(r:ℂ)^2) • (1 : Mat J) - (2*(t:ℂ)) • D
  have dform : F=diagonal (fun i ↦ (((x i)^2+C-r^2-2*t*x i : ℝ) : ℂ)) := by
    simp only [F,D,diagonal_mul_diagonal,← diagonal_one,← diagonal_smul,diagonal_add,diagonal_sub]
    congr 1; funext i; push_cast; simp; ring
  have hF : F.PosSemidef := dform ▸ posSemidef_diagonal_iff.mpr (fun i ↦ Complex.zero_le_real.mpr (far i))
  have h₁ := fit B (Or.inl rfl)
  have h₂ := fit Bᴴ (Or.inr rfl)
  rw [column_gram B V D hV hD.isHermitian,hB] at h₁
  rw [column_gram Bᴴ V D hV hD.isHermitian,adj,conjTranspose_conjTranspose,hB',
    conjTranspose_conjTranspose] at h₂
  have pos := ((h₁.add h₂).add_posSemidef (hF.add hF)).add_posSemidef (hG.add hG)
  have eq : (r:ℂ)^2 • (1 : Mat J) - (Vᴴ*G*V-Uᴴ*D-D*U+D*D) +
      ((r:ℂ)^2 • 1-(Vᴴ*G*V-U*D-D*Uᴴ+D*D)) + (F+F) +
      ((Vᴴ*G*V-(C:ℂ) • 1)+(Vᴴ*G*V-(C:ℂ) • 1)) = D*H+H*D := by
    simp only [F,hform,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,sub_smul]
    abel
  have positive : (D*H+H*D).PosDef := eq ▸ pos
  have count := card_le_positive_compression g V (posDef_of_anticommutator D H hD hH positive)
  simpa [g] using count

variable [Nonempty I]

private theorem strict_column_gram (M : Mat I) (S : Finset I) (r : ℝ) (hm : ‖M‖<r) :
    ((r:ℂ)^2 • (1 : Mat S) - (M.submatrix id (Subtype.val : S → I))ᴴ *
      M.submatrix id (Subtype.val : S → I)).PosDef := by
  have h := ((norm_lt_iff_posDef_complex_gram M r ((norm_nonneg _).trans_lt hm)).mp hm).submatrix
    (Subtype.val_injective : Function.Injective (Subtype.val : S → I))
  rw [conjTranspose_submatrix,← submatrix_mul _ _ _ id _ Function.bijective_id]
  convert h using 1
  ext i j
  simp only [submatrix_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Subtype.ext_iff]

omit [Nonempty I] in
private theorem conjugate_trial_norm (a b : I → ℂ) (W : unitaryGroup I ℂ) :
    ‖spectralResidual (fun i ↦ star (a i)) (fun j ↦ star (b j)) W.val‖ =
    ‖spectralResidual a b W.val‖ := by
  have hs (v : I → ℂ) : star (diagonal v) = diagonal (fun i ↦ star (v i)) := diagonal_conjTranspose v
  have he : W.val * star (spectralResidual a b W.val) * W.val =
      spectralResidual (fun i ↦ star (a i)) (fun i ↦ star (b i)) W.val := by
    simp only [spectralResidual_eq,star_sub,star_mul,mul_sub,sub_mul,hs]
    rw [← Matrix.mul_assoc W.val (star W.val),W.property.2,Matrix.one_mul,Matrix.mul_assoc W.val,
      Matrix.mul_assoc _ (star W.val),W.property.1,Matrix.mul_one]
  rw [←he,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,norm_star]

/-- Every strict trial obeys the Hall count on a ray of input sites when
the squared radii of the outputs have a common lower bound. -/
theorem ray_rectangle_card_of_radial_lower (a b : I → ℂ) (W : unitaryGroup I ℂ)
    (S T : Finset I) (x : S → ℝ) (C t r : ℝ) (hx : ∀ i : S, a i = (x i : ℂ))
    (hs : ∀ i, 0 ≤ x i) (hb : ∀ j, C ≤ ‖b j‖^2) (ht : ∀ j ∈ T, (b j).re ≤ t)
    (far : ∀ i, 0 ≤ (x i)^2+C-r^2-2*t*x i) (fit : ‖spectralResidual a b W.val‖ < r) :
    S.card+T.card ≤ Fintype.card I := by
  classical
  let V := W.val.submatrix id (Subtype.val : S → I)
  have iso : Vᴴ*V=1 := by
    simp only [V,conjTranspose_submatrix,← submatrix_mul _ _ _ id _ Function.bijective_id,
      show W.valᴴ*W.val=1 from W.property.1,submatrix_one _ Subtype.val_injective]
  have cols (u v : I → ℂ) (hu : ∀ i : S, u i=(x i:ℂ)) :
      (spectralResidual u v W.val).submatrix id (Subtype.val : S → I) =
      diagonal v*V-V*diagonal (fun i ↦ (x i:ℂ)) := by
    ext i j
    simp only [spectralResidual_eq,submatrix_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,V,id_eq,hu]
  have bound := ray_count_of_radial_grams x b V C t r hs hb iso far (by
    intro B hB
    rcases hB with rfl | rfl
    · rw [← cols a b hx]
      exact strict_column_gram (spectralResidual a b W.val) S r fit
    · have hstar : ∀i : S, star (a i)=(x i:ℂ) := fun i ↦ by simp [hx i]
      rw [diagonal_conjTranspose,← cols (star a) (star b) hstar]
      exact strict_column_gram _ S r ((conjugate_trial_norm a b W) ▸ fit))
  have subset : (Finset.univ.filter fun j ↦ t < (b j).re) ⊆ Tᶜ := by
    intro j hj
    exact Finset.mem_compl.mpr fun h ↦ (Finset.mem_filter.mp hj).2.not_ge (ht j h)
  have n := bound.trans (Finset.card_le_card subset)
  simpa only [Fintype.card_coe] using
    (calc Fintype.card S+T.card ≤ Tᶜ.card+T.card := Nat.add_le_add_right n _
          _ = Fintype.card I := by rw [add_comm,T.card_add_card_compl])

private theorem hall_on_ray (a : I → ℝ) (b : I → ℂ) (W : unitaryGroup I ℂ) (Y r : ℝ)
    (hb : ∀ j, ‖b j‖=Y) (fit : ‖spectralResidual (fun i ↦ (a i:ℂ)) b W.val‖<r)
    (S : Finset I) (hs : ∀ i∈S, 0≤a i) :
    S.card ≤ (S.biUnion fun i ↦ Finset.univ.filter fun j ↦ ‖(a i:ℂ)-b j‖<r).card := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖(a i:ℂ)-b j‖<r
  let T := (S.biUnion N)ᶜ
  by_cases emp : T=∅
  · have full : S.biUnion N=Finset.univ := by simpa [T] using emp
    exact (Finset.card_le_univ S).trans_eq (congrArg Finset.card full.symm)
  obtain ⟨p,hp,ht⟩ := Finset.exists_max_image T (fun j ↦ (b j).re) (Finset.nonempty_iff_ne_empty.mpr emp)
  have far (i : S) : 0≤(a i)^2+Y^2-r^2-2*(b p).re*a i := by
    have h : r≤‖(a i:ℂ)-b p‖ := by
      apply le_of_not_gt
      intro l
      exact Finset.mem_compl.mp hp (Finset.mem_biUnion.mpr ⟨i,i.property,Finset.mem_filter.mpr ⟨by simp,l⟩⟩)
    have hsq := sq_le_sq₀ ((norm_nonneg _).trans fit.le) (norm_nonneg _) |>.mpr h
    rw [circle_chord,hb] at hsq
    linarith only [hsq]
  have bound := ray_rectangle_card_of_radial_lower (fun i ↦ (a i:ℂ)) b W S T
    (fun i ↦ a i) (Y^2) (b p).re r (fun _ ↦ rfl) (fun i ↦ hs _ i.property)
    (fun j ↦ by rw [hb]) ht far fit
  change S.card ≤ (S.biUnion N).card
  dsimp only [T] at bound
  have c := (S.biUnion N).card_add_card_compl
  omega

private theorem circle_distance_mono (x : ℝ) (v w : ℂ) (he : ‖v‖=‖w‖)
    (hp : 0≤x*(v.re-w.re)) : ‖(x:ℂ)-v‖ ≤ ‖(x:ℂ)-w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [circle_chord,circle_chord,he]
  linarith only [hp]

/-- A Hermitian spectrum matches any circular spectrum centered on its real
axis at every strict trial radius. -/
theorem spectral_matching_real_circle_of_trial (a : I → ℝ) (b : I → ℂ) (Y r : ℝ)
    (hb : ∀ j, ‖b j‖=Y) (W : unitaryGroup I ℂ)
    (fit : ‖spectralResidual (fun i ↦ (a i:ℂ)) b W.val‖<r) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖(a i:ℂ)-b (σ i)‖<r := by
  classical
  let N (i : I) := Finset.univ.filter fun j ↦ ‖(a i:ℂ)-b j‖<r
  have hall (S : Finset I) : S.card ≤ (S.biUnion N).card := by
    let P := S.filter fun i ↦ 0≤a i
    let M := S.filter fun i ↦ ¬0≤a i
    have pc : P.card+M.card=S.card := S.card_filter_add_card_filter_not _
    have pu : P∪M=S := S.filter_union_filter_not_eq _
    by_cases hd : Disjoint (P.biUnion N) (M.biUnion N)
    · have pos := hall_on_ray a b W Y r hb fit P (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      have neg := hall_on_ray (fun i ↦ -a i) (fun j ↦ -b j) W Y r
        (fun j ↦ by simpa using hb j) (by
          simpa only [spectralResidual_eq,Complex.ofReal_neg,← diagonal_neg,Matrix.neg_mul,Matrix.mul_neg,
            neg_sub_neg,norm_sub_rev (W.val*diagonal (fun i ↦ (a i:ℂ)))] using fit)
        M (fun i hi ↦ neg_nonneg.mpr (le_of_not_ge (Finset.mem_filter.mp hi).2))
      have mn : M.card≤(M.biUnion N).card := by
        simpa only [N,Complex.ofReal_neg,neg_sub_neg,norm_sub_rev (b _)] using neg
      rw [← pc,← pu,Finset.union_biUnion,Finset.card_union_of_disjoint hd]
      exact Nat.add_le_add pos mn
    obtain ⟨p,hp,hm⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨i,hi,hip⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,hj,hjp⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨his,hisign⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs,hjsign⟩ := Finset.mem_filter.mp hj
    have full : S.biUnion N=Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro q
      rcases le_total (b p).re (b q).re with ord | ord
      · exact Finset.mem_biUnion.mpr ⟨i,his,Finset.mem_filter.mpr ⟨by simp,
          (circle_distance_mono (a i) (b q) (b p) ((hb q).trans (hb p).symm)
            (mul_nonneg hisign (sub_nonneg.mpr ord))).trans_lt (Finset.mem_filter.mp hip).2⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨j,hjs,Finset.mem_filter.mpr ⟨by simp,
          (circle_distance_mono (a j) (b q) (b p) ((hb q).trans (hb p).symm)
            (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hjsign) (sub_nonpos.mpr ord))).trans_lt
              (Finset.mem_filter.mp hjp).2⟩⟩
    rw [full]
    exact Finset.card_le_univ S
  obtain ⟨f,hf,hn⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),fun i ↦ (Finset.mem_filter.mp (hn i)).2⟩

/-- One permutation realizes the amplified distance for arbitrary real eigenvalues
and an output spectrum on a circle centered at zero. -/
theorem spectral_matching_real_circle (k : ℕ) [NeZero k] (a : I → ℝ) (b : I → ℂ) (Y : ℝ)
    (hb : ∀ j, ‖b j‖=Y) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖(a i:ℂ)-b (σ i)‖ ≤
      orbitDist (amplify k (diagonal (fun i ↦ (a i:ℂ)))) (amplify k (diagonal b)) := by
  classical
  let a' := fun i ↦ (a i:ℂ)
  let cost (σ : Equiv.Perm I) := ‖fun i ↦ a' i-b (σ i)‖
  obtain ⟨σ,_,hσ⟩ := Finset.exists_min_image Finset.univ cost Finset.univ_nonempty
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (amplify k (diagonal a')) (amplify k (diagonal b))
  have nonneg : 0≤orbitDist (amplify k (diagonal a')) (amplify k (diagonal b)) := hW ▸ norm_nonneg _
  refine ⟨σ,(pi_norm_le_iff_of_nonneg nonneg).mp ?_⟩
  change cost σ≤_
  by_contra! gap
  obtain ⟨r,hfit,hr⟩ := exists_between gap
  have rp := nonneg.trans_lt hfit
  rw [hW,← norm_intertwiner,amplify_diagonal,amplify_diagonal,← spectralResidual_eq] at hfit
  obtain ⟨τ,hτ⟩ := spectral_matching_real_circle_of_trial (fun p : I×Fin k ↦ a p.1) (b ∘ Prod.fst)
    Y r (fun j ↦ hb j.1) W hfit
  obtain ⟨p,hp⟩ := spectral_matching_cancel_copies a' b r τ (fun i ↦ (hτ i).le)
  exact hr.not_ge ((hσ p (Finset.mem_univ _)).trans ((pi_norm_le_iff_of_nonneg rp.le).mpr hp))

/-- The same scalar matching exists for a straight input line through the
center of the output circle, in any direction and with arbitrary multiplicities. -/
theorem spectral_matching_line_circle (k : ℕ) [NeZero k] (a b : I → ℂ) (c u : ℂ)
    (Y : ℝ) (hu : ‖u‖=1) (ha : ∀ i, (u*(a i-c)).im=0) (hb : ∀ j, ‖b j-c‖=Y) :
    ∃ σ : Equiv.Perm I, ∀ i, ‖a i-b (σ i)‖ ≤
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
  let x (i : I) := (u*(a i-c)).re
  have hreal (i : I) : (x i:ℂ)=u*(a i-c) := Complex.ext rfl (by simp [ha])
  obtain ⟨σ,hσ⟩ := spectral_matching_real_circle k x (fun j ↦ u*(b j-c)) Y
    (fun j ↦ by rw [norm_mul,hu,one_mul,hb])
  have diag (v : I×Fin k → ℂ) : diagonal (fun i ↦ u*(v i-c)) =
      u • diagonal (fun i ↦ v i-c) := Matrix.diagonal_smul u _
  have affine (v w : I×Fin k → ℂ) :
      orbitDist (diagonal (fun i ↦ u*(v i-c))) (diagonal (fun i ↦ u*(w i-c))) =
      orbitDist (diagonal v) (diagonal w) := by
    rw [diag v,diag w,orbitDist_smul,hu,one_mul,diagonal_orbitDist_sub_scalar]
  have fit : orbitDist (amplify k (diagonal (fun i ↦ (x i:ℂ))))
      (amplify k (diagonal (fun j ↦ u*(b j-c)))) =
      orbitDist (amplify k (diagonal a)) (amplify k (diagonal b)) := by
    simp only [amplify_diagonal,hreal]
    exact affine (fun i ↦ a i.1) (fun i ↦ b i.1)
  refine ⟨σ,fun i ↦ ?_⟩
  have hi := hσ i
  rw [fit,hreal,← mul_sub,sub_sub_sub_cancel_right,norm_mul,hu,one_mul] at hi
  exact hi

/-- Finite amplification preserves the operator-norm orbit distance between a
normal matrix with collinear spectrum and one with circular spectrum when the
input line contains the output circumcenter. -/
theorem orbitDist_amplify_line_circle {n : ℕ} [NeZero n] (k : ℕ) [NeZero k]
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) (hB : IsStarNormal B)
    (c u : ℂ) (Y : ℝ) (hu : ‖u‖=1) (ha : ∀ z ∈ spectrum ℂ A, (u*(z-c)).im=0)
    (hb : ∀ z ∈ spectrum ℂ B, ‖z-c‖=Y) :
    orbitDist (amplify k A) (amplify k B)=orbitDist A B := by
  obtain ⟨a,P,he⟩ := Matrix.exists_unitary_diagonal_of_normal A hA
  obtain ⟨b,Q,hf⟩ := Matrix.exists_unitary_diagonal_of_normal B hB
  change A = Unitary.conjStarAlgAut ℂ _ P (diagonal a) at he
  change B = Unitary.conjStarAlgAut ℂ _ Q (diagonal b) at hf
  rw [he,AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ P),spectrum_diagonal] at ha
  rw [hf,AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ Q),spectrum_diagonal] at hb
  rw [he,hf,orbitDist_amplify_conj,orbitDist_conj]
  obtain ⟨σ,hσ⟩ := spectral_matching_line_circle k a b c u Y hu
    (fun i ↦ ha _ ⟨i,rfl⟩) (fun j ↦ hb _ ⟨j,rfl⟩)
  apply le_antisymm (orbitDist_amplify_le ..)
  apply (orbitDist_diagonal_match a b σ).trans
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hσ (Classical.arbitrary _)))).mpr hσ

end UnitaryOrbitAmplification
