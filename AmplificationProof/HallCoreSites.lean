/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.OrderFourSpectra

/-! # Physical coordinates for a three-site Hall rectangle -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator

local notation "Mat" ι:arg => Matrix ι ι ℂ

/-- The shifts of the two retained sites on their own multiplicity spaces. -/
def hallSiteOffsets {L R : Type*} [DecidableEq L] [DecidableEq R] (s t : ℂ) : Mat (L ⊕ R) :=
  fromBlocks (s • (1 : Mat L)) 0 0 (t • (1 : Mat R))

private def tailFrame (Z J : Type*) [DecidableEq J] : Matrix (Z ⊕ J) J ℂ :=
  fromRows 0 1

private theorem tail_gram (Z J : Type*) [Fintype Z] [Fintype J] [DecidableEq J] :
    (tailFrame Z J)ᴴ*tailFrame Z J=1 := by
  simp [tailFrame,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]

private theorem tail_push {Z J : Type*} [Fintype J] [DecidableEq J] (H : Mat J) :
    tailFrame Z J*H*(tailFrame Z J)ᴴ=fromBlocks 0 0 0 H := by
  unfold tailFrame
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromRows_mul,fromRows_mul_fromCols]
  simp

private abbrev tripleSite (Z L R : Type*) (z s t : ℂ) : Z ⊕ (L ⊕ R) → ℂ :=
  Sum.elim (fun _ ↦ z) (Sum.elim (fun _ ↦ s) (fun _ ↦ t))

private theorem triple_labels_recover (Z L R : Type*) [DecidableEq Z] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (z s t : ℂ) :
    diagonal (tripleSite Z L R z s t) = z • 1 +
      tailFrame Z (L ⊕ R)*hallSiteOffsets (L := L) (R := R) (s-z) (t-z)*(tailFrame Z (L ⊕ R))ᴴ := by
  rw [tail_push]
  ext (i | (i | i)) (j | (j | j)) <;> simp [tripleSite,hallSiteOffsets,diagonal_apply,one_apply]
  all_goals split <;> simp_all

private abbrev fiber {I : Type*} (f : I → Fin 3) (i : Fin 3) := {p // f p=i}

private noncomputable def fiberChart {I : Type*} (f : I → Fin 3) (p : Equiv.Perm (Fin 3)) :
    fiber f (p 0) ⊕ (fiber f (p 1) ⊕ fiber f (p 2)) ≃ I := by
  let F : fiber f (p 0) ⊕ (fiber f (p 1) ⊕ fiber f (p 2)) → I :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  apply Equiv.ofBijective F
  constructor
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩) (⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩) hh <;>
      change i=j at hh <;> subst j <;> first | rfl | (exfalso; simpa using p.injective (hi.symm.trans hj))
  · intro i
    obtain ⟨j,hj⟩ := p.surjective (f i)
    fin_cases j
    · exact ⟨.inl ⟨i,hj.symm⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨i,hj.symm⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨i,hj.symm⟩),rfl⟩

private theorem reindex_push {I J X : Type*} [Fintype J] (e : I ≃ X)
    (C : Matrix X J ℂ) (A : Mat J) :
    (C*A*Cᴴ).submatrix e e = C.submatrix e id*A*(C.submatrix e id)ᴴ := by
  change _ = C.submatrix e (Equiv.refl J)*A.submatrix (Equiv.refl J) (Equiv.refl J)*
    (C.submatrix e (Equiv.refl J))ᴴ
  rw [conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]

/-- In the physical basis, a three-valued diagonal is the omitted scalar plus the
two retained shifts conjugated by one rectangular isometry. The weights of the
three sites may be arbitrary. -/
theorem hall_labeled_diagonal_retained {I : Type*} [Fintype I] [DecidableEq I]
    (a : Fin 3 → ℂ) (f : I → Fin 3) (p : Equiv.Perm (Fin 3)) :
    ∃ P : Matrix I ({i // f i=p 1} ⊕ {i // f i=p 2}) ℂ, Pᴴ*P=1 ∧
      diagonal (a ∘ f) = a (p 0) • 1 + P*hallSiteOffsets (L := {i // f i=p 1}) (R := {i // f i=p 2}) (a (p 1)-a (p 0)) (a (p 2)-a (p 0))*Pᴴ := by
  let e := fiberChart f p
  let C := tailFrame (fiber f (p 0)) (fiber f (p 1) ⊕ fiber f (p 2))
  let P := C.submatrix e.symm id
  have he : (a ∘ f) ∘ e = tripleSite _ _ _ (a (p 0)) (a (p 1)) (a (p 2)) := by
    funext i
    rcases i with i|i|i <;> change a (f i.val)=_ <;> rw [i.property] <;> rfl
  refine ⟨P,?_,?_⟩
  · change (C.submatrix e.symm id)ᴴ * C.submatrix e.symm id=1
    rw [conjTranspose_submatrix,submatrix_mul_equiv,show Cᴴ*C=1 from tail_gram _ _]
    rfl
  · have h := congrArg (fun M ↦ (M : Mat _).submatrix e.symm e.symm)
      (triple_labels_recover (fiber f (p 0)) (fiber f (p 1)) (fiber f (p 2)) (a (p 0)) (a (p 1)) (a (p 2)))
    rw [← he,submatrix_diagonal_equiv] at h
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
      submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply,submatrix_one_equiv,reindex_push] using h

private def omitLast : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)

private theorem rotate_gram {I J : Type*} [Fintype I] [DecidableEq I] (W : unitaryGroup I ℂ)
    (T : Matrix I J ℂ) : (W.valᴴ*T)ᴴ*(W.valᴴ*T)=Tᴴ*T := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc W.val,
    show W.val*W.valᴴ=1 from W.property.2,Matrix.one_mul]

private theorem rotate_recovery {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (W : unitaryGroup I ℂ) (T : Matrix I J ℂ) (E : Mat J) (B : Mat I) (z : ℂ)
    (hb : B=z • 1+T*E*Tᴴ) :
    W.valᴴ*B*W.val=z • 1+(W.valᴴ*T)*E*(W.valᴴ*T)ᴴ := by
  rw [hb,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    show W.valᴴ*W.val=1 from W.property.1,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

private theorem residual_recovery {I J K : Type*} [Fintype J] [Fintype K] [DecidableEq I]
    (P : Matrix I J ℂ) (Q : Matrix I K ℂ) (H : Mat J) (E : Mat K) (A B : Mat I) (u v : ℂ)
    (ha : A=u • 1+P*H*Pᴴ) (hb : B=v • 1+Q*E*Qᴴ) :
    B-A=(v-u) • 1-P*H*Pᴴ+Q*E*Qᴴ := by rw [ha,hb,sub_smul]; abel

/-- The actual normal operators of a trial in the input basis, with the two
retained frames represented in this common physical space. -/
theorem hall_core_physical_operators {I : Type*} [Fintype I] [DecidableEq I]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) (W : unitaryGroup I ℂ) :
    ∃ (P : Matrix I ({i // f i=0} ⊕ {i // f i=1}) ℂ)
      (Q : Matrix I ({i // g i=1} ⊕ {i // g i=2}) ℂ), Pᴴ*P=1 ∧ Qᴴ*Q=1 ∧
      diagonal (a ∘ f) = a 2 • 1+
        P*hallSiteOffsets (L := {i // f i=0}) (R := {i // f i=1}) (a 0-a 2) (a 1-a 2)*Pᴴ ∧
      W.valᴴ*diagonal (b ∘ g)*W.val = b 0 • 1+
        Q*hallSiteOffsets (L := {i // g i=1}) (R := {i // g i=2}) (b 1-b 0) (b 2-b 0)*Qᴴ := by
  obtain ⟨P,hP,hA⟩ := hall_labeled_diagonal_retained a f omitLast
  obtain ⟨T,hT,hB⟩ := hall_labeled_diagonal_retained b g (Equiv.refl _)
  exact ⟨P,W.valᴴ*T,hP,(rotate_gram W T).trans hT,hA,rotate_recovery W T _ _ _ hB⟩

/-- A strict orbit fit gives physical retained isometries for the forbidden
input labels zero and one and output labels one and two. -/
theorem hall_core_retained_fit {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (a b : Fin 3 → ℂ) (f g : I → Fin 3) {r : ℝ}
    (hf : orbitDist (diagonal (a ∘ f)) (diagonal (b ∘ g)) < r) :
    ∃ (P : Matrix I ({i // f i=0} ⊕ {i // f i=1}) ℂ)
      (Q : Matrix I ({i // g i=1} ⊕ {i // g i=2}) ℂ), Pᴴ*P=1 ∧ Qᴴ*Q=1 ∧
      ‖(b 0-a 2) • (1 : Mat I)-P*hallSiteOffsets (L := {i // f i=0}) (R := {i // f i=1}) (a 0-a 2) (a 1-a 2)*Pᴴ+
        Q*hallSiteOffsets (L := {i // g i=1}) (R := {i // g i=2}) (b 1-b 0) (b 2-b 0)*Qᴴ‖<r := by
  obtain ⟨W,hW⟩ := exists_orbitDist_eq (diagonal (a ∘ f)) (diagonal (b ∘ g))
  obtain ⟨P,Q,hP,hQ,hA,hB⟩ := hall_core_physical_operators a b f g W
  refine ⟨P,Q,hP,hQ,?_⟩
  rw [← residual_recovery P Q _ _ _ _ _ _ hA hB,norm_sub_rev]
  exact hW ▸ hf

private theorem tail_corner {Z J : Type*} [Fintype Z] [Fintype J] [DecidableEq J]
    (W : Mat (Z ⊕ J)) : (tailFrame Z J)ᴴ*W*tailFrame Z J = W.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks W]
  simp [tailFrame,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

/-- The bottom-right block of a completed trial is exactly the cross Gram of
the equal-multiplicity retained frames. A strict physical residual for these
frames gives a strict fit of the original spectra at that multiplicity. -/
theorem hall_core_uniform_fit (h : ℕ) [NeZero h] (a b : Fin 3 → ℂ) (r : ℝ)
    (W : unitaryGroup (Fin h ⊕ (Fin h ⊕ Fin h)) ℂ) :
    ∃ P Q : Matrix (Fin h ⊕ (Fin h ⊕ Fin h)) (Fin h ⊕ Fin h) ℂ,
      Pᴴ*P=1 ∧ Qᴴ*Q=1 ∧ Qᴴ*P=W.val.toBlocks₂₂ ∧
      (‖(b 0-a 2) • (1 : Mat (Fin h ⊕ (Fin h ⊕ Fin h)))-P*hallSiteOffsets (L := Fin h) (R := Fin h) (a 0-a 2) (a 1-a 2)*Pᴴ+
          Q*hallSiteOffsets (L := Fin h) (R := Fin h) (b 1-b 0) (b 2-b 0)*Qᴴ‖<r →
        orbitDist (amplify h (diagonal a)) (amplify h (diagonal b))<r) := by
  let P := tailFrame (Fin h) (Fin h ⊕ Fin h)
  let Q := W.valᴴ*P
  have hP : Pᴴ*P=1 := tail_gram _ _
  refine ⟨P,Q,hP,(rotate_gram W P).trans hP,?_,?_⟩
  · change (W.valᴴ*P)ᴴ*P=_
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    exact tail_corner W.val
  · intro hf
    let a' := tripleSite (Fin h) (Fin h) (Fin h) (a 2) (a 0) (a 1)
    let b' := tripleSite (Fin h) (Fin h) (Fin h) (b 0) (b 1) (b 2)
    have ha := triple_labels_recover (Fin h) (Fin h) (Fin h) (a 2) (a 0) (a 1)
    have hb := triple_labels_recover (Fin h) (Fin h) (Fin h) (b 0) (b 1) (b 2)
    have hr := residual_recovery P Q _ _ (diagonal a') _ _ _ ha (rotate_recovery W P _ (diagonal b') _ hb)
    rw [← hr,norm_sub_rev] at hf
    have hfit := (orbitDist_le (diagonal a') (diagonal b') W).trans_lt hf
    rw [← orbitDist_amplify_diagonal_independent_reindex h a b omitLast (Equiv.refl _),
      amplify_diagonal,amplify_diagonal,← diagonal_reindex (sharedTieIndex (K := Fin h) (Equiv.refl _))]
    have fa : ((a ∘ omitLast) ∘ Prod.fst) ∘ sharedTieIndex (K := Fin h) (Equiv.refl _) = a' := by
      funext i; rcases i with i|i|i <;> rfl
    have fb : ((b ∘ Equiv.refl _) ∘ Prod.fst) ∘ sharedTieIndex (K := Fin h) (Equiv.refl _) = b' := by
      funext i; rcases i with i|i|i <;> rfl
    rw [← fa,← fb] at hfit
    exact hfit

end UnitaryOrbitAmplification
