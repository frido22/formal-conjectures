/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.TransverseBottleneck

/-! # First transverse crossing in a finite family of differences -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set

private theorem transverse_squared (t : ℝ) (z : ℂ) :
    ‖transverseMap t z‖^2 = z.re^2+t^2*z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  change z.re*z.re+(t*z.im)*(t*z.im) = _
  ring

private theorem transverse_increasing {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (z : ℂ) :
    ‖transverseMap s z‖≤‖transverseMap t z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [transverse_squared,transverse_squared]
  gcongr

/-- The first new contact met while contracting the imaginary coordinates
is nonreal. Every difference remains outside the open disk up to that point. -/
theorem transverse_core_first_contact {E : Type*} [Finite E] (z : E → ℂ) {d : ℝ} (hd : 0<d)
    (hfar : ∀ i, d≤‖z i‖) (hreal : ∀ i, ‖z i‖=d → (z i).im=0)
    (henter : ∃ i, ‖transverseMap 0 (z i)‖<d) :
    ∃ T ∈ Ioo (0:ℝ) 1, ∃ u, ‖z u‖≠d ∧ ‖transverseMap T (z u)‖=d ∧
      (transverseMap T (z u)).im≠0 ∧ ∀ t ∈ Icc T 1, ∀ i, d≤‖transverseMap t (z i)‖ := by
  classical
  have single (i : E) : ∃ s ∈ Ico (0:ℝ) 1, d≤‖transverseMap s (z i)‖ ∧
      (0<s ↔ ‖transverseMap 0 (z i)‖<d) ∧ (0<s → ‖transverseMap s (z i)‖=d) := by
    by_cases h₀ : ‖transverseMap 0 (z i)‖<d
    · have him : (z i).im≠0 := fun h ↦ (hfar i).not_gt (by simpa [transverse_real h] using h₀)
      have hi : d<‖z i‖ := lt_of_le_of_ne (hfar i) fun H ↦ him (hreal i H.symm)
      let f (s : ℝ) := ‖transverseMap s (z i)‖^2
      have hf : Continuous f := by
        simp only [f,transverse_squared]
        fun_prop
      have hlo : f 0 < d^2 := (sq_lt_sq₀ (norm_nonneg _) hd.le).mpr h₀
      have hhi : d^2 < f 1 := by
        change d^2 < ‖transverseMap 1 (z i)‖^2
        rw [transverse_one]
        exact (sq_lt_sq₀ hd.le (norm_nonneg _)).mpr hi
      obtain ⟨s,hs,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) hf.continuousOn
        (show d^2 ∈ Icc (f 0) (f 1) from ⟨hlo.le,hhi.le⟩)
      have hs₀ : 0<s := lt_of_le_of_ne hs.1 (by rintro rfl; exact hlo.ne he)
      have hs₁ : s<1 := lt_of_le_of_ne hs.2 (by rintro rfl; exact hhi.ne he.symm)
      have heq : ‖transverseMap s (z i)‖=d := (sq_eq_sq₀ (norm_nonneg _) hd.le).mp he
      exact ⟨s,⟨hs₀.le,hs₁⟩,heq.ge,iff_of_true hs₀ h₀,fun _ ↦ heq⟩
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,le_of_not_gt h₀,iff_of_false (lt_irrefl _) h₀,fun h ↦ (lt_irrefl _ h).elim⟩
  choose s hs hdisk hpos heq using single
  obtain ⟨i,hi⟩ := henter
  have : Nonempty E := ⟨i⟩
  obtain ⟨u,hu⟩ := Finite.exists_max s
  have hT : 0<s u := ((hpos i).mpr hi).trans_le (hu i)
  have hin := (hpos u).mp hT
  have him : (z u).im≠0 := fun h ↦ (hfar u).not_gt (by simpa [transverse_real h] using hin)
  exact ⟨s u,⟨hT,(hs u).2⟩,u,fun H ↦ him (hreal u H),heq u hT,mul_ne_zero hT.ne' him,
    fun t ht j ↦ (hdisk j).trans (transverse_increasing (hs j).1 ((hu j).trans ht.1) _)⟩

end UnitaryOrbitAmplification
