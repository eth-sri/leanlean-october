module

public import OAI.NumberTheory.DirichletL.Detector.InitialSubseries
public import Mathlib.MeasureTheory.Integral.Prod

public section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary

local notation "O" => ActualEisensteinCubic.O

theorem initialHigh_counting_product_integrable {ι } [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (e) (he : Function.Injective e)
    (S) (D) (η)
    (mask) (hm : ∀H,‖mask H‖≤1)
    (σ υ ξ) (hσ : 3/2<σ) (hυ : 2<υ) (hξ : 1<ξ)
    (T) (hT : Integrable T heightMeasure) (hcT : Continuous T) :
    Integrable (fun p =>initialHighOnLines S D η mask σ υ ξ (e p.1) p.2*T p.2)
      ((Measure.count:Measure ι).prod heightMeasure) := by
  apply ((show Integrable (fun i : ι=>initialHighMajorant σ υ ξ (e i)) Measure.count by
      rw [integrable_count_iff]
      simpa only [Function.comp_def,Real.norm_eq_abs,abs_of_nonneg (initialHighMajorant_nonneg _ _ _ _)] using
        (show Summable (initialHighMajorant σ υ ξ) from (frequencyWeight_summable_norm ξ hξ).mul_of_nonneg
            (highAbsoluteMajorant_summable σ υ ξ hσ hυ (by simpa using by linarith))
            (fun _=>norm_nonneg _) (highAbsoluteMajorant_nonneg _ _ _)).comp_injective he).mul_prod hT.norm).mono'
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_right
    intro i
    exact ((initialHighOnLines_continuous S D η mask σ υ ξ (e i)).mul hcT).measurable
  · apply Filter.Eventually.of_forall
    intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (initialHighOnLines_norm_le S D η mask hm σ υ ξ (e p.1) p.2) (norm_nonneg _)
