/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.RealFourSpinSite
public import AmplificationProof.CalibratedMinimizerKernel

/-! # Site counts and contact frames of a diagonalized physical pencil -/

@[expose] public section

namespace UnitaryOrbitAmplification.RealFourSpin

open Matrix
open scoped Kronecker

local notation "Mat" I:arg => Matrix I I ℂ
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem pencil_diagonal_sites (K : Mat Four) (b : I → ℂ) (t : ℝ) :
    pencil K (diagonal b) + (t : ℂ) • 1 = blockDiagonal (fun j ↦ site K (b j) t) := by
  ext ⟨s,i⟩ ⟨q,j⟩ : 1
  by_cases eq : i=j
  · subst j
    simp [pencil,site,kroneckerMap_apply,conjTranspose_apply,Matrix.one_apply,mul_comm]
  · simp [pencil,kroneckerMap_apply,conjTranspose_apply,blockDiagonal_apply,eq,Ne.symm eq]

private theorem spectral_blocks (K : Mat Four) (b : I → ℂ) (t : ℝ) (O : unitaryGroup I ℂ) :
    let V := (1 : Mat Four) ⊗ₖ O.val
    pencil K (O.valᴴ * diagonal b * O.val) + (t : ℂ) • 1 =
      Vᴴ * blockDiagonal (fun j ↦ site K (b j) t) * V := by
  intro V
  rw [← pencil_diagonal_sites]
  have unit : Vᴴ*V=1 := (kronecker_mem_unitary (one_mem _) O.property).1
  have conj : Vᴴ * pencil K (diagonal b) * V = pencil K (O.valᴴ * diagonal b * O.val) := by
    simp only [V,pencil,conjTranspose_kronecker,conjTranspose_one,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_add,Matrix.add_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,show O.valᴴ*O.val=1 from O.property.1]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add,Matrix.add_mul,conj]
  simp [unit]

/-- Both inertia counts are sums of the single-site counts in any spectral basis. -/
theorem spectral_site_counts (K : Mat Four) (b : I → ℂ) (t : ℝ) (O : unitaryGroup I ℂ) :
    let H := pencil K (O.valᴴ*diagonal b*O.val) + (t : ℂ) • 1
    negativeCount H = ∑ i, negativeCount (site K (b i) t) ∧
      nonpositiveCount H = ∑ j, nonpositiveCount (site K (b j) t) := by
  intro H
  let V := (1 : Mat Four) ⊗ₖ O.val
  let S := fun j ↦ site K (b j) t
  have uv : V*Vᴴ=1 := (kronecker_mem_unitary (one_mem _) O.property).2
  have poly : H.charpoly=(blockDiagonal S).charpoly := by
    change (pencil K _ + _).charpoly=_
    rw [spectral_blocks]
    change (Vᴴ*blockDiagonal S*V).charpoly=_
    rw [charpoly_mul_comm,← Matrix.mul_assoc,uv,Matrix.one_mul]
  simpa only [negativeCount,nonpositiveCount,poly,S] using
    And.intro (block_site_root_count S (fun z : ℂ ↦ z.re<0))
      (block_site_root_count S (fun z : ℂ ↦ z.re≤0))

/-- A flattened physical contact frame gives a kernel column at every spectral site. -/
theorem spectral_contact_columns (K : Mat Four) (b : I → ℂ) (t : ℝ) (O : unitaryGroup I ℂ)
    (T : Matrix Four I ℂ) (contact : (pencil K (O.valᴴ*diagonal b*O.val) + (t : ℂ) • 1) *ᵥ
      (fun p : Four × I ↦ T p.1 p.2) = 0) (j : I) :
    site K (b j) t *ᵥ (T*O.valᵀ).col j=0 := by
  let V := (1 : Mat Four) ⊗ₖ O.val
  let H := blockDiagonal (fun i ↦ site K (b i) t)
  let x := fun p : Four × I ↦ T p.1 p.2
  have uv : V*Vᴴ=1 := (kronecker_mem_unitary (one_mem _) O.property).2
  have killed : (Vᴴ*H*V)*ᵥx=0 := by simpa only [spectral_blocks] using contact
  have acted : H*ᵥ(V*ᵥx)=0 := by
    simpa only [mulVec_mulVec,← Matrix.mul_assoc,uv,Matrix.one_mul,mulVec_zero] using
      congrArg (V *ᵥ ·) killed
  have coord : V*ᵥx = (fun p : Four × I ↦ (T*O.valᵀ) p.1 p.2) := by
    ext ⟨s,i⟩
    simp [V,x,mulVec,dotProduct,mul_apply,kroneckerMap_apply,Matrix.one_apply,
      Fintype.sum_prod_type,mul_comm]
  rw [coord] at acted
  ext s
  simpa [H,mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul] using congrFun acted (s,j)

end UnitaryOrbitAmplification.RealFourSpin
