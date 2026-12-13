/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.LateralUnitBlock.LateralMoment

public section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal

/-! Fixed-charge inverse moments of the lateral unit interval. -/

/-- Every inverse order of the closed lateral unit interval is finite for any source
lateral GMC. The planar inverse estimate and the radial comparison are supplied by the
proved lateral unit-block transfer, with the charge domain obtained from the lateral
predicate itself. -/
theorem lateralGMC_unit_inverse_moment_lt_top
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (v : ℝ) (hv : 0 < v) :
    (∫⁻ ω, ENNReal.rpow (Z ω (Icc 0 1)) (-v) ∂P) < ⊤ :=
  by
  /- The unconditional reference inverse estimate and radial transfer give the lateral input
  needed by the conditional unit-block bound and its stopping-time form. -/
  apply lateralUnitBlock_lateral_unit_inverse_finite_of_reference P γ v Z hZ hv
  intro X M hX hM
  exact gmc_reference_inverse_moment_lt_top P X hX γ hZ.1 hZ.2.1 M hM v hv

end DOZZ.Proofs
