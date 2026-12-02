/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
-/
module

public import AmplificationProof.LChainGeometry
public import AmplificationProof.LThresholdAlternative
public import AmplificationProof.OpeningContact
public import AmplificationProof.LPositiveDirections
public import AmplificationProof.LSpectatorRotation

/-! # Strict scalar fits from either arm of a normalized L -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local notation "Mat" n:arg => Matrix n n ℂ

private def onSpectator (D : Mat (Fin 2)) : Mat (Unit ⊕ Fin 2) :=
  fromBlocks (0 : Mat Unit) 0 0 D

private theorem onSpectator_smul (c : ℂ) (D : Mat (Fin 2)) :
    onSpectator (c • D) = c • onSpectator D := by
  simp [onSpectator, fromBlocks_smul]

private theorem phase_cancel {e : ℂ} (he : ‖e‖=1) : star (-e)*e = -1 := by
  rw [star_neg,neg_mul,Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
  norm_num

private theorem spectator_normalized {ι : Type*} [DecidableEq ι] {e : ℂ} (he : ‖e‖=1)
    (A C : Mat ι) :
    1 + star (-e) • A + star (-e) • (e • 1-C) = star (-e) • (A-C) := by
  rw [smul_sub,smul_sub,smul_smul,phase_cancel he,neg_one_smul]
  abel

/-- Restore the physical sites and the output rotation after opening the contact at (0,e). -/
private theorem strict_of_opened_contact {s e t b : ℂ} (he : ‖e‖=1)
    (G : unitaryGroup (Fin 2) ℂ) (U : unitaryGroup (Unit ⊕ Fin 2) ℂ)
    (hopen : ‖1 + onSpectator (star (-e) • diagonal ![s,t]) +
      U.val*onSpectator (star (-e) • (e • (1 : Mat (Fin 2)) -
        G.val*diagonal ![1,b]*G.valᴴ))*U.valᴴ‖ < 1) :
    orbitDist (diagonal ![0,s,t]) (diagonal ![b,1,e]) < 1 := by
  let D := diagonal ![1,b]
  let A := onSpectator (diagonal ![s,t])
  let B := fromBlocks (e • (1 : Mat Unit)) 0 0 D
  let V : unitaryGroup (Unit ⊕ Fin 2) ℂ :=
    ⟨fromBlocks (1 : Mat Unit) 0 0 G.val, by
      change _ᴴ * _ = 1 ∧ _ * _ᴴ = 1
      have hg₁ : G.valᴴ*G.val=1 := G.property.1
      have hg₂ : G.val*G.valᴴ=1 := G.property.2
      simp [fromBlocks_conjTranspose, fromBlocks_multiply,hg₁,hg₂]⟩
  let W := star (U*V)
  have hVB : V.val*B*V.valᴴ =
      fromBlocks (e • (1 : Mat Unit)) 0 0 (G.val*D*G.valᴴ) := by
    simp [V,B,fromBlocks_multiply,fromBlocks_conjTranspose]
  have hB : onSpectator (e • (1 : Mat (Fin 2))-G.val*D*G.valᴴ) =
      e • (1 : Mat (Unit ⊕ Fin 2)) - V.val*B*V.valᴴ := by
    rw [hVB]
    ext (i|i) (j|j) <;> simp [onSpectator,Matrix.one_apply]
  have hu : U.val*U.valᴴ = 1 := U.property.2
  have hW : star W.val*B*W.val = U.val*(V.val*B*V.valᴴ)*U.valᴴ := by
    change ((U.val*V.val)ᴴ)ᴴ * B * (U.val*V.val)ᴴ = _
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  change ‖1 + onSpectator (star (-e) • diagonal ![s,t]) +
      U.val*onSpectator (star (-e) • (e • (1 : Mat (Fin 2))-G.val*D*G.valᴴ))*U.valᴴ‖ < 1 at hopen
  rw [onSpectator_smul,onSpectator_smul,hB] at hopen
  have hres : 1 + star (-e) • A +
      U.val*(star (-e) • (e • 1 - V.val*B*V.valᴴ))*U.valᴴ =
        star (-e) • (A-star W.val*B*W.val) := by
    have hshift : U.val*(e • 1 - V.val*B*V.valᴴ)*U.valᴴ =
        e • 1 - U.val*(V.val*B*V.valᴴ)*U.valᴴ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu]
    rw [hW,Matrix.mul_smul,Matrix.smul_mul,hshift,spectator_normalized he]
  change ‖1 + star (-e) • A + U.val*(star (-e) • (e • 1 - V.val*B*V.valᴴ))*U.valᴴ‖<1 at hopen
  rw [hres,norm_smul,norm_star,norm_neg,he,one_mul] at hopen
  have htrial := (norm_intertwiner A B W).trans_lt hopen
  let p := Equiv.refl (Fin 3)
  let q := Equiv.swap (0 : Fin 3) 2
  have hq₀ : q 0=2 := by decide
  have hq₁ : q 1=1 := by decide
  have hq₂ : q 2=0 := by decide
  apply strict_orbitDist_of_scalar_shared_block ![0,s,t] ![b,1,e] p q 1 1 b
      (by simp [p,hq₁]) (by simp [p,hq₂]) 1 W
  simpa [p,hq₀,A,B,D,onSpectator] using htrial

/-- A spectator rotation and subsequent opening give a strict ordinary fit at the first arm. -/
theorem l_primal_first {s e t b : ℂ} (H : NormalizedLChain s e t b)
    (h : LThresholdArm (chainP t e) (chainQ s t) (chainS b e) (chainT s b) (chainWA s e)) :
    orbitDist (diagonal ![0,s,t]) (diagonal ![b,1,e]) < 1 := by
  obtain ⟨_,u,hu,hlow,hhigh⟩ := h
  let G : unitaryGroup (Fin 2) ℂ :=
    ⟨lSpectatorRotation u,lSpectatorRotation_unitary ⟨hu.1.le,hu.2.le⟩⟩
  have hentry : ‖G.val 0 1‖^2 = u := by
    change ‖-((Real.sqrt u : ℝ) : ℂ)‖^2 = u
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hu.1.le]
  let M := star (-e) • diagonal ![s,t]
  let N := star (-e) • (e • (1 : Mat (Fin 2)) - G.val*diagonal ![1,b]*G.valᴴ)
  obtain ⟨hM,hN,T,hT⟩ := l_spectator_positive_directions H G.val G.property.1 hentry hhigh
  have hspec := (H.spectator_rotation_lt_iff ⟨hu.1,hu.2.le⟩).mpr hlow
  have hs : ‖1 + M + N‖ < 1 := by
    change ‖1 + star (-e) • diagonal ![s,t] + star (-e) •
      (e • 1 - G.val*diagonal ![1,b]*G.valᴴ)‖ < 1
    rw [spectator_normalized H.he,norm_smul,norm_star,norm_neg,H.he,one_mul]
    exact hspec
  obtain ⟨U,hU⟩ := opening_contact M N hM hN hs T hT
  exact strict_of_opened_contact H.he G U hU

/-- Reflect the sites to realize the strict ordinary fit at the second arm. -/
theorem l_primal_second {s e t b : ℂ} (H : NormalizedLChain s e t b)
    (h : LThresholdArm (chainT s b) (chainS b e) (chainQ s t) (chainP t e) (chainWB s e)) :
    orbitDist (diagonal ![0,s,t]) (diagonal ![b,1,e]) < 1 := by
  obtain ⟨hp,hq,hs,ht,hw,_⟩ := chain_coefficients_reflect s e t b
  rw [← chain_reflect_scalar s e t b]
  apply l_primal_first H.reflect
  rwa [hp,hq,hs,ht,hw]

/-- Either strict arm yields a physical three-dimensional unitary fit. -/
theorem l_primal_strict {s e t b : ℂ} (H : NormalizedLChain s e t b)
    (h : LThresholdArm (chainP t e) (chainQ s t) (chainS b e) (chainT s b) (chainWA s e) ∨
      LThresholdArm (chainT s b) (chainS b e) (chainQ s t) (chainP t e) (chainWB s e)) :
    orbitDist (diagonal ![0,s,t]) (diagonal ![b,1,e]) < 1 :=
  h.elim (l_primal_first H) (l_primal_second H)

end UnitaryOrbitAmplification
