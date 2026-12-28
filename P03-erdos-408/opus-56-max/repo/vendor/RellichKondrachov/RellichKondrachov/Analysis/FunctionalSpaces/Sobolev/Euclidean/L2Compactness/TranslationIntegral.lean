/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.Approximation
public import RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.Translation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness

open MeasureTheory Set

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Borel σ-algebra on the model space `E`. -/
local instance instMeasurableSpaceEL2CompactnessTranslationIntegral : MeasurableSpace E := borel E

local instance instBorelSpaceEL2CompactnessTranslationIntegral : BorelSpace E := ⟨rfl⟩

local instance instOpensMeasurableSpaceEL2CompactnessTranslationIntegral :
    OpensMeasurableSpace E := by infer_instance

variable {ψ : E → ℝ}

private lemma kernelMeasure_compl_ball_eq_zero_of_tsupport_subset {deltaLoss }
    (hψsupp : tsupport ψ ⊆ Metric.ball 0 deltaLoss) :
    kernelMeasure (E := E) ψ ((Metric.ball 0 deltaLoss)ᶜ) = 0 := by
  classical
  have hmeas : MeasurableSet ((Metric.ball (0 : E) deltaLoss)ᶜ) :=
    (measurableSet_ball : MeasurableSet (Metric.ball (0 : E) deltaLoss)).compl
  simp [kernelMeasure, MeasureTheory.withDensity_apply, hmeas,
    MeasureTheory.setLIntegral_eq_zero
      (μ := volume)
      (s := (Metric.ball 0 deltaLoss)ᶜ) hmeas (show Set.EqOn (fun x => ENNReal.ofReal (ψ x)) 0 ((Metric.ball (0 : E) deltaLoss)ᶜ) by
          intro x hx
          simp [(show ∀ x : E, x ∈ (Metric.ball (0 : E) deltaLoss)ᶜ → ψ x = 0 by
              intro x hx
              exact image_eq_zero_of_notMem_tsupport (f := ψ) (by grind)) x hx])]

theorem integral_norm_sq_translateL2_sub_le_sq_of_tsupport_subset_ball
    (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hψint : ∫ x, ψ x ∂(volume : Measure E) = 1)
    {deltaLoss η : ℝ} (hη : 0 ≤ η) (hψsupp : tsupport ψ ⊆ Metric.ball (0 : E) deltaLoss)
    (F : (E →₂[(volume : Measure E)] ℝ))
    (hmod :
      ∀ t : E, t ∈ Metric.ball (0 : E) deltaLoss →
        ‖(translateL2 (μ := (volume : Measure E)) (-t)) F - F‖ ≤ η) :
    ∫ t,
        ‖(translateL2 (μ := (volume : Measure E)) (-t)) F - F‖ ^ 2
      ∂kernelMeasure (E := E) ψ ≤ η ^ 2 := by
  classical
  let μ : Measure E := kernelMeasure (E := E) ψ
  have : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨kernelMeasure_univ (E := E) (ψ := ψ) hψc hψcs hψ0 hψint⟩
  have hAE_ball : Metric.ball 0 deltaLoss ∈ MeasureTheory.ae μ :=
    (MeasureTheory.mem_ae_iff.2 (by grind [kernelMeasure_compl_ball_eq_zero_of_tsupport_subset]))
  -- On `Metric.ball 0 deltaLoss`, the squared translation error is bounded by `η²`.
  simpa [abs_of_nonneg (show 0 ≤ ∫ t, ‖(translateL2 (μ := volume) (-t)) F - F‖ ^ 2 ∂μ by positivity), μ] using show |∫ t, ‖(translateL2 (μ := volume) (-t)) F - F‖ ^ 2 ∂μ| ≤ η ^ 2 by
      have := by
          simpa using
            MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ)
              (f := fun t => ‖(translateL2 (μ := volume) (-t)) F - F‖ ^ 2)
              (C := η ^ 2) (by
                  filter_upwards [hAE_ball] with t ht
                  have hle : ‖(translateL2 (μ := volume) (-t)) F - F‖ ≤ η := hmod t ht
                  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ‖(translateL2 (μ := (volume : Measure E)) (-t)) F - F‖ ^ 2 from sq_nonneg _), abs_of_nonneg (show 0 ≤ η ^ 2 from sq_nonneg _)] using by gcongr)
      simpa [Real.norm_eq_abs, show μ.real Set.univ = 1 by simp, mul_one] using this
