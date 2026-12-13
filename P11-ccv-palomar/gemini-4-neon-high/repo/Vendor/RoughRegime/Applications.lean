module

public import Mathlib

@[expose] public section

noncomputable section
open scoped ENNReal
open MeasureTheory

namespace RoughRegime.Applications

lemma square_tail_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (t ^ 2) * μ {x | t ≤ |f x|} ≤
      ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ := by
  rw [← lintegral_indicator_const (measurableSet_le measurable_const hf.abs)]
  refine lintegral_mono fun x => ?_
  by_cases hx : t ≤ |f x|
  · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_abs (f x), abs_nonneg (f x)])
  · simp [hx]

lemma eLpNorm_two_eq_squaredIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.enorm_eq_ofReal_abs, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

end RoughRegime.Applications
