/-
Copyright 2026 The Formal Conjectures Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AmplificationProof.MixedFourInversionExample
public import AmplificationProof.Separation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Fintype.Prod
public import AmplificationProof.NormalSegmentMatching
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Convex.StrictConvexBetween

/-! # A sharp inversion certificate on an open set of unrestricted four-site pairs -/

@[expose] public section

namespace UnitaryOrbitAmplification

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

local notation "Site" => Fin 4
local notation "Pair" => (Site → ℂ) × (Site → ℂ)

namespace MixedFourInversionExample

/-- Independent perturbations of all eight complex sites retain exactly the
distance of the same matched edge, simultaneously for every finite copy count. -/
theorem distance_neighborhood :
    ∀ᶠ x : Pair in 𝓝 (inputs,outputs), ∀ (k : ℕ) [NeZero k],
      orbitDist (amplify k (diagonal x.1)) (amplify k (diagonal x.2)) = ‖x.1 2-x.2 0‖ := by
  filter_upwards [certificate.eventually] with x hx
  exact hx.distance

end MixedFourInversionExample
end UnitaryOrbitAmplification
