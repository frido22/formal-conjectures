/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.Orbit

/-! # Moving opposite bottleneck edges until another edge meets them -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Set

private theorem radial_crossing (x y w : ℂ) (d : ℝ) (hd : 0 < d) (hw : ‖w‖ < 2)
    (hx : d < ‖x‖) (hy : d < ‖y‖) :
    ∃ T : ℝ, 0 < T ∧
      (∀ t ∈ Icc 0 T, d + 2*t ≤ ‖x + t • w‖ ∧ d + 2*t ≤ ‖y + t • w‖) ∧
      (‖x + T • w‖ = d + 2*T ∨ ‖y + T • w‖ = d + 2*T) := by
  let m (t : ℝ) := min ‖x + t • w‖ ‖y + t • w‖
  let R := (‖x‖ + 1)/(2 - ‖w‖)
  have hden : 0 < 2 - ‖w‖ := sub_pos.mpr hw
  have hR : 0 < R := div_pos (by positivity) hden
  have hmul : R * (2 - ‖w‖) = ‖x‖ + 1 := div_mul_cancel₀ _ hden.ne'
  have h₀ : 0 < m 0 - d := by simpa [m, lt_min_iff] using (sub_pos.mpr (lt_min hx hy))
  have hlim : m R ≤ d + 2*R := by
    refine (min_le_left _ _).trans ?_
    have h := norm_add_le x (R • w)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h
    linarith
  have cont : Continuous (fun t : ℝ ↦ (d + 2*t) - m t) := by dsimp [m]; fun_prop
  obtain ⟨T, hT, ht⟩ := intermediate_value_Icc hR.le cont.continuousOn
    (show (0 : ℝ) ∈ Icc ((d+2*0)-m 0) ((d+2*R)-m R) from ⟨by linarith, sub_nonneg.mpr hlim⟩)
  have he : m T = d+2*T := by dsimp only at ht; linarith
  have hpos : 0 < T := by
    refine lt_of_le_of_ne hT.1 ?_
    rintro rfl
    linarith
  have prev (z : ℂ) {t : ℝ} (h : t ≤ T) (hz : m T ≤ ‖z+T • w‖) : d+2*t ≤ ‖z+t • w‖ := by
    have hz' : ‖z+T • w‖ ≤ ‖z+t • w‖+(T-t)*‖w‖ := by
      calc
        _ = ‖(z+t • w)+(T-t) • w‖ := by rw [sub_smul]; abel_nf
        _ ≤ _ := by
          simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] using
            norm_add_le (z+t • w) ((T-t) • w)
    have := mul_le_mul_of_nonneg_left hw.le (sub_nonneg.mpr h)
    linarith
  refine ⟨T, hpos, fun t ht ↦ ⟨prev x ht.2 (min_le_left _ _), prev y ht.2 (min_le_right _ _)⟩, ?_⟩
  rcases le_total ‖x+T • w‖ ‖y+T • w‖ with h | h
  · exact Or.inl (by simpa only [m, min_eq_left h] using he)
  · exact Or.inr (by simpa only [m, min_eq_right h] using he)

/-- Move two equal opposite matched edges radially apart. Their common length
grows at speed two. Distinct directions force a third corner to catch them. -/
theorem exists_opposite_tie_path (a b : Fin 3 → ℂ) (i₁ i₂ j₁ j₂ : Fin 3)
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) (d : ℝ) (hd : 0 < d)
    (h₁ : ‖a i₁ - b j₁‖ = d) (h₂ : ‖a i₂ - b j₂‖ = d)
    (hdir : a i₁ - b j₁ ≠ a i₂ - b j₂)
    (hp : d < ‖a i₁ - b j₂‖) (hq : d < ‖a i₂ - b j₁‖) :
    ∃ F G : ℝ → Fin 3 → ℂ, ∃ T : ℝ, 0 < T ∧ F 0 = a ∧ G 0 = b ∧
      Continuous F ∧ Continuous G ∧
      (∀ t ∈ Icc 0 T, (∀ l, ‖F t l-a l‖ ≤ t) ∧ (∀ l, ‖G t l-b l‖ ≤ t) ∧
        (∀ l, l ≠ i₁ → l ≠ i₂ → F t l = a l) ∧ (∀ l, l ≠ j₁ → l ≠ j₂ → G t l = b l) ∧
        ‖F t i₁-G t j₁‖ = d+2*t ∧ ‖F t i₂-G t j₂‖ = d+2*t ∧
        d+2*t ≤ ‖F t i₁-G t j₂‖ ∧ d+2*t ≤ ‖F t i₂-G t j₁‖) ∧
      (‖F T i₁-G T j₂‖ = d+2*T ∨ ‖F T i₂-G T j₁‖ = d+2*T) := by
  let u : ℂ := d⁻¹ • (a i₁-b j₁)
  let v : ℂ := d⁻¹ • (a i₂-b j₂)
  have hu : ‖u‖ = 1 := by simp [u, Real.norm_eq_abs, abs_of_pos hd, h₁, hd.ne']
  have hv : ‖v‖ = 1 := by simp [v, Real.norm_eq_abs, abs_of_pos hd, h₂, hd.ne']
  have hp₁ : d • u = a i₁-b j₁ := by simp [u, hd.ne']
  have hp₂ : d • v = a i₂-b j₂ := by simp [v, hd.ne']
  have huv : u ≠ v := fun h ↦ hdir (hp₁.symm.trans ((congrArg (d • ·) h).trans hp₂))
  have hspeed : ‖u+v‖ < 2 := by
    have h := parallelogram_law_with_norm ℝ u v
    rw [hu,hv] at h
    have hs := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    nlinarith [norm_nonneg (u+v)]
  let direction (p q l : Fin 3) := if l = p then u else if l = q then v else 0
  let F (t : ℝ) (l : Fin 3) := a l + t • direction i₁ i₂ l
  let G (t : ℝ) (l : Fin 3) := b l - t • direction j₁ j₂ l
  have hx (t : ℝ) : F t i₁ - G t j₂ = (a i₁-b j₂) + t • (u+v) := by
    simp [F,G,direction,hj.symm,smul_add]
    abel
  have hy (t : ℝ) : F t i₂ - G t j₁ = (a i₂-b j₁) + t • (u+v) := by
    simp [F,G,direction,hi.symm,smul_add]
    abel
  obtain ⟨T,hT,hlen,hs⟩ := radial_crossing (a i₁-b j₂) (a i₂-b j₁) (u+v) d hd hspeed hp hq
  have hmove (p q l : Fin 3) : ‖direction p q l‖ ≤ 1 := by
    unfold direction
    split_ifs <;> simp [hu,hv]
  have move (p q l : Fin 3) (t : ℝ) (ht : 0 ≤ t) : ‖t • direction p q l‖ ≤ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmove p q l) ht
  have edge (x y z : ℂ) (he : d • z=x-y) (hn : ‖z‖=1) (t : ℝ) (ht : 0 ≤ t) :
      ‖(x+t • z)-(y-t • z)‖=d+2*t := by
    have hz : (x+t • z)-(y-t • z)=(d+2*t) • z := by
      rw [show d+2*t = d+t+t from by ring, add_smul, add_smul, he]
      abel
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hn, mul_one]
  refine ⟨F,G,T,hT, by ext l; simp [F], by ext l; simp [G],
    continuous_pi fun l ↦ by dsimp [F]; fun_prop,
    continuous_pi fun l ↦ by dsimp [G]; fun_prop, ?_, ?_⟩
  · intro t ht
    refine ⟨fun l ↦ by simpa [F] using move i₁ i₂ l t ht.1,
      fun l ↦ by simpa [G] using move j₁ j₂ l t ht.1,
      fun l h₁ h₂ ↦ by simp [F,direction,h₁,h₂], fun l h₁ h₂ ↦ by simp [G,direction,h₁,h₂],
      ?_, ?_, ?_, ?_⟩
    · simpa [F,G,direction] using edge (a i₁) (b j₁) u hp₁ hu t ht.1
    · simpa [F,G,direction,hi.symm,hj.symm] using edge (a i₂) (b j₂) v hp₂ hv t ht.1
    · simpa only [hx] using (hlen t ht).1
    · simpa only [hy] using (hlen t ht).2
  · simpa only [hx,hy] using hs

end UnitaryOrbitAmplification
