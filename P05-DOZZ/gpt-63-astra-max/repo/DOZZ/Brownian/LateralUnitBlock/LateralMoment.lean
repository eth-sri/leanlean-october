/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.InverseGamma

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# The precise reference inverse moment needed by the conditional unit-block estimate

A fixed disk of radius `1/8` centered at `3/4` lies strictly inside the source annulus
for `[0,1]`. Its inverse moment equals the reference disk inverse moment by exact local
scaling. This supplies the geometric and radial transfer, while retaining the reference
inverse-moment premise explicitly.
-/

/-- A single fixed chart disk is retained in the unit logarithmic annulus. -/
theorem lateralUnitBlock_retained_disk_subset_annulus :
    Metric.ball ((3 / 4 : ℝ) : ℂ) (1 / 8) ⊆ lateralLogAnnulus 0 1 := by
  have he : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num) (by linarith : 2 ≤ Real.exp 1)
  have hn : ‖((3 / 4 : ℝ) : ℂ)‖ = (3 / 4 : ℝ) := by
    simp
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  apply (mem_lateralLogAnnulus_iff 0 1 z).mpr
  have hlo := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) z
  rw [hn, norm_sub_rev] at hlo
  have hhi := norm_add_le (z - ((3 / 4 : ℝ) : ℂ)) ((3 / 4 : ℝ) : ℂ)
  rw [sub_add_cancel, hn] at hhi
  constructor
  · linarith
  · simpa using (show ‖z‖ < 1 by linarith)

/-- A reference inverse-moment hypothesis applies to the actual source witness in the lateral
predicate. The hypothesis is kept as an explicit argument; the reference inverse moment is
proved separately. -/
theorem lateralUnitBlock_lateral_unit_inverse_finite_of_reference
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ q : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z) (hq : 0 < q)
    (hReference : ∀ (X : Ω → Distr) (M : Ω → Measure ℂ),
      IsEquatorGFF P X → IsGMCOf P X γ M →
        gmcMassMoment P M (Metric.ball 0 (1 / 8)) (-q) < ⊤) :
    (∫⁻ ω, Z ω (Icc 0 1) ^ (-q) ∂P) < ⊤ := by
  obtain ⟨X, M, hS⟩ := hZ.2.2.2.2.2.2.2.2
  /- The source projection transfers precisely this one reference inverse moment to the
closed lateral unit interval, with no parameter uniformity or stronger moment input. -/
  have lateralUnitBlock_source_annulus_inverse_finite_of_reference :
      (∫⁻ ω, M ω (lateralLogAnnulus 0 1) ^ (-q) ∂P) < ⊤ := by
    apply lt_of_le_of_lt _ ((gmc_local_ball_moment_finite_iff P X hS.1 γ hZ.1 hZ.2.1 M hS.2.1
      ((3 / 4 : ℝ) : ℂ) (by norm_num)
      (by norm_num) le_rfl (by norm_num)
      (by
        norm_num) (-q)).mpr (hReference X M hS.1 hS.2.1))
    apply lintegral_mono
    intro ω
    change _ ^ _ ≤
      (M ω (Metric.ball ((3 / 4 : ℝ) : ℂ) (1 / 8))) ^ (-q)
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow
      (measure_mono lateralUnitBlock_retained_disk_subset_annulus) hq.le)
  exact lateralGMC_Icc_moment_eq_Ioc P γ Z hZ 0 1 (-q) (by norm_num) ▸ sourceLateral_interval_moment_finite_of_annular P X γ M Z hS hZ.2.2.2.1 0 1 (-q)
    (lateralUnitBlock_source_annulus_inverse_finite_of_reference)

/-! Every inverse moment of the lateral unit interval, using the actual source witnesses. -/

end DOZZ.Proofs
