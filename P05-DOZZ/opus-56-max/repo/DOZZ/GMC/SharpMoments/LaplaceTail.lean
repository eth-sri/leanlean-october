module

public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- Laplace transform of the cutoff mass of `A` at level `exp x`. -/
def cutoffLaplace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (A : Set ℂ) (x : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(Real.exp x) * (regularizedGMC P Xc γ r ω A).toReal) ∂P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} (hX : IsEquatorGFF P X)
  {s : ℝ} {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) (hs : 0 ≤ s) {A : Set ℂ}
  (hA : MeasurableSet A)

include hX hXc hA in
theorem measurable_regularizedGMC_apply_toReal (γ r : ℝ) :
    Measurable  fun ω => (regularizedGMC P Xc γ r ω A).toReal  :=
  ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe hA).comp (regularizedGMC_measurable γ r hX hXc))

include hs

theorem cutoffLaplace_integrand_le_one {m : ℝ} (hm : 0 ≤ m) :
    Real.exp (-s * m) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith)

include hX hXc hA in
theorem integrable_cutoffLaplace_integrand (γ r : ℝ) :
    Integrable (fun ω => Real.exp (-s * (regularizedGMC P Xc γ r ω A).toReal)) P := by
  let _  := hX.1
  refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp ((measurable_regularizedGMC_apply_toReal hX hXc hA ..).const_mul _)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  grind [Real.norm_eq_abs, Real.exp_pos, cutoffLaplace_integrand_le_one, ENNReal.toReal_nonneg]

omit hs

theorem cutoffLaplace_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (A : Set ℂ) (x : ℝ) :
    0 ≤ cutoffLaplace P Xc γ r A x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem cutoffLaplace_le_one
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (A : Set ℂ) (x : ℝ) :
    cutoffLaplace P Xc γ r A x ≤ 1 := by
  let _  := hX.1
  calc _
      ≤ ∫ _ω, (1 : ℝ) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (integrable_const 1) (Eventually.of_forall fun ω => ?_)
        apply cutoffLaplace_integrand_le_one <;> positivity
    _ = 1 := by simp

include hX hXc hA in
theorem cutoffLaplace_antitone (γ r : ℝ) :
    Antitone (cutoffLaplace P Xc γ r A) := by
  intro x y hxy
  refine integral_mono (integrable_cutoffLaplace_integrand hX hXc (by positivity) hA ..) (integrable_cutoffLaplace_integrand hX hXc (by positivity) hA ..) fun ω => ?_
  gcongr

/-- Small values of a nonnegative random variable cost at most `e` times its Laplace transform at
the reciprocal level. -/
theorem measure_toReal_le_le_exp_mul_laplace [IsProbabilityMeasure P] {m : Ω → ℝ} (hm : Measurable m) (hm0 : ∀ ω, 0 ≤ m ω) (x : ℝ) :
    P {ω | m ω ≤ Real.exp (-x)} ≤
      ENNReal.ofReal (Real.exp 1 * ∫ ω, Real.exp (- Real.exp x  * m ω) ∂P) := by
  have hint : Integrable (fun ω => Real.exp (-(Real.exp x) * m ω)) P := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact cutoffLaplace_integrand_le_one (Real.exp_pos x).le (hm0 ω)
  have hset : MeasurableSet {ω | _ ≤ Real.exp (-x)} := measurableSet_le hm measurable_const
  have hpoint ω : ({ω | m ω ≤ Real.exp (-x)}.indicator 1 ω) ≤
      Real.exp 1 * Real.exp (-(Real.exp x) * m ω) := by
    by_cases hω : m ω ≤ Real.exp (-x)
    · rw [Set.indicator_of_mem (show ω ∈ _ from hω), Pi.one_apply, ← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hmul  :=
        mul_le_mul_of_nonneg_left hω (Real.exp_pos x).le
      grind [Real.exp_add, add_neg_cancel, Real.exp_zero]
    · rw [Set.indicator_of_notMem (show ω ∉ _ from hω)]
      positivity
  have hP : P {ω | m ω ≤ Real.exp (-x)} =
      ENNReal.ofReal (∫ ω, {ω | m ω ≤ Real.exp (-x)}.indicator 1 ω ∂P) := by
    simp_all
  rw [hP, ← integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  exact integral_mono ((integrable_const 1).indicator hset) (hint.const_mul _) hpoint

/-- Gaussian-type negative moments give Gaussian small-value tails (Chernoff). -/
theorem measure_le_exp_neg_of_negMoment {Y : Ω → ℝ≥0∞} (hY : AEMeasurable Y P) {a b : ℝ} (hb : 0 < b) (hmom : ∀ q , 0 < q → ∫⁻ ω, Y ω ^ (-q) ∂P ≤ ENNReal.ofReal (Real.exp (a * q + b * q ^ 2))) {t : ℝ} (ht : a < t) :
    P {ω | Y ω ≤ ENNReal.ofReal (Real.exp (-t))} ≤
      ENNReal.ofReal (Real.exp (-(t - a) ^ 2 / (4 * b))) := by
  set q : ℝ := (t - a) / (2 * b) with hqdef
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hmarkov := mul_meas_ge_le_lintegral₀ (hY.pow_const (-q)) (ENNReal.ofReal (Real.exp (q * t)))
  calc _ ≤ (∫⁻ ω, Y ω ^ (-q) ∂P) / ENNReal.ofReal (Real.exp (q * t)) := (measure_mono fun ω => (show ∀ ω, Y ω ≤ ENNReal.ofReal (Real.exp (-t)) →
      ENNReal.ofReal (Real.exp (q * t)) ≤ Y ω ^ (-q) by
      intro ω hω
      have h1 :  ENNReal.ofReal (Real.exp (-t))  ^ (-q) ≤ Y ω ^ (-q) := by
        rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
        gcongr
      have h2 :  ENNReal.ofReal (Real.exp (-t))  ^ (-q) = ENNReal.ofReal (Real.exp (q * t)) := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
        ring_nf
      grind) ω).trans (by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          assumption)
    _ ≤ ENNReal.ofReal (Real.exp (a * q + b * q ^ 2)) / ENNReal.ofReal (Real.exp (q * t)) := by
        gcongr
        grind
    _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        congr 2
        grind

end DOZZ.Proofs
