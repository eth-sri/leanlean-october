module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology CompactlySupported ENNReal NNReal Interval

namespace KineticAleksandrovChallenge

/-- The derivative majorant is integrable on the positive half-line. -/
theorem integrable_bellmanDerivativeMajorant (a : ℝ) :
    Integrable (fun t => bellmanDerivativeMajorant a t.val)
      bellmanPositiveTimeVolume := by
  have hsmall : IntegrableOn (fun _ : ℝ => 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6))
      (Ioc (0 : ℝ) 1) := integrableOn_const measure_Ioc_lt_top.ne
  have hlarge : IntegrableOn (fun s : ℝ => Real.sqrt 3 / (2 * Real.pi) *
      s ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num)
      (by norm_num)).const_mul _
  have hi :=
    (hsmall.integrable_indicator measurableSet_Ioc).add
      (hlarge.integrable_indicator measurableSet_Ioi)
  have hmap : Measure.map Subtype.val
      bellmanPositiveTimeVolume = volume.restrict (Ioi 0) := by
    convert! map_comap_subtype_coe measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    simp
  have h : Integrable (bellmanDerivativeMajorant a)
      (Measure.map Subtype.val bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact hi.restrict
  exact (MeasurableEmbedding.subtype_coe
    measurableSet_Ioi).integrable_map_iff.mp h

/-- The polynomial weight is nonnegative. -/
theorem bellmanGaussianTimeWeight_nonneg (q : ℝ × ℝ) :
    0 ≤ bellmanGaussianTimeWeight q := by
  unfold bellmanGaussianTimeWeight
  positivity

/-- The actual Gaussian time derivative has an integrable separated bound. -/
theorem bellmanGaussianTimeDerivative_le_majorant (a : ℝ) (ha : 0 < a)
    (q : ℝ × ℝ) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) (t : BellmanPositiveTime) :
    ‖bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q‖ ≤
      bellmanGaussianTimeWeight q * bellmanDerivativeMajorant a t.val := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (bellmanGaussianKernel_pos t q)]
  by_cases ht : t.val ≤ 1
  · simp [bellmanDerivativeMajorant, indicator_of_mem
      (show t.val ∈ Ioc (0 : ℝ) 1 from ⟨t.property, ht⟩),
      indicator_of_notMem (show t.val ∉ Ioi (1 : ℝ) from not_lt.mpr ht), add_zero]
    -- A small-time coefficient bound after multiplication by the fourth time power.
    refine (mul_le_mul (by
        have ht2 : t.val ^ 2 ≤ 1 := by nlinarith only [t.property, ht]
        have ht3 : t.val ^ 3 ≤ 1 := by
          nlinarith
        have he : bellmanGaussianTimeCoefficient t.val q * t.val ^ 4 =
            9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val + q.2 ^ 2 * t.val ^ 2 - 2 * t.val ^ 3 := by
          dsimp [bellmanGaussianTimeCoefficient]
          grind
        apply (le_div_iff₀ (pow_pos t.property 4)).mpr
        rw [← abs_of_pos (pow_pos t.property 4), ← abs_mul, he]
        calc
          |9 * q.1 ^ 2 - 6 * q.1 * q.2 * t.val + q.2 ^ 2 * t.val ^ 2 - 2 * t.val ^ 3|
              ≤ |9 * q.1 ^ 2| + |6 * q.1 * q.2 * t.val| +
                |q.2 ^ 2 * t.val ^ 2| + |2 * t.val ^ 3| := by
                  grind
          _ ≤ bellmanGaussianTimeWeight q := by
            simp only [abs_mul, abs_of_nonneg (sq_nonneg q.1),
              abs_of_nonneg (sq_nonneg q.2), abs_of_pos t.property,
              abs_of_nonneg (pow_nonneg t.property.le 2),
              abs_of_nonneg (pow_nonneg t.property.le 3)]
            norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            dsimp [bellmanGaussianTimeWeight]
            rw [mul_assoc 6, (abs_mul _ _).symm]
            nlinarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6 * |q.1 * q.2|),
              mul_le_mul_of_nonneg_left ht2 (sq_nonneg q.2), ht3])
      (bellmanGaussianKernel_le_smallTime_four t ht q a ha hq)
      (bellmanGaussianKernel_pos t q).le
      (div_nonneg (bellmanGaussianTimeWeight_nonneg q) (by positivity))).trans_eq ?_
    field_simp [ne_of_gt t.property]
  · have h1 := lt_of_not_ge ht
    simp only [bellmanDerivativeMajorant, indicator_of_notMem
      (show t.val ∉ Ioc (0 : ℝ) 1 from fun h => ht h.2),
      indicator_of_mem (show t.val ∈ Ioi (1 : ℝ) from h1), zero_add]
    -- A large-time coefficient bound by the same polynomial weight.
    refine (mul_le_mul (by
        have hp (n : ℕ) : 1 ≤ t.val ^ n := one_le_pow₀ h1.le
        calc
          |9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 +
              q.2 ^ 2 / t.val ^ 2 - 2 / t.val|
              ≤ |9 * q.1 ^ 2 / t.val ^ 4| + |6 * q.1 * q.2 / t.val ^ 3| +
                |q.2 ^ 2 / t.val ^ 2| + |2 / t.val| := by
                  have h1 := abs_sub (9 * q.1 ^ 2 / t.val ^ 4)
                    (6 * q.1 * q.2 / t.val ^ 3)
                  have h2 := abs_add_le
                    (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3)
                    (q.2 ^ 2 / t.val ^ 2)
                  have h3 := abs_sub
                    (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 +
                      q.2 ^ 2 / t.val ^ 2) (2 / t.val)
                  linarith
          _ ≤ bellmanGaussianTimeWeight q := by
            simp [abs_div, abs_of_pos t.property,
              abs_of_nonneg (pow_nonneg t.property.le 4)]
            norm_num only
            rw [mul_assoc 6, ← abs_mul]
            exact add_le_add (add_le_add (add_le_add
              (div_le_self (by positivity) (hp 4))
              (div_le_self (by positivity) (hp 3)))
              (div_le_self (sq_nonneg _) (hp 2))) (div_le_self (by norm_num) h1.le))
      (bellmanGaussianKernel_le t q) (bellmanGaussianKernel_pos t q).le
      (bellmanGaussianTimeWeight_nonneg q)).trans_eq ?_
    rw [Real.rpow_neg t.property.le, Real.rpow_two]
    ring

/-- The integrated time derivative of the Gaussian is zero away from its pole. -/
theorem integral_bellmanGaussianTimeDerivative_eq_zero (q : BellmanPuncturedPlane) :
    (∫ t ,
      bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val
        ∂bellmanPositiveTimeVolume) = 0 := by
  let f' := fun s =>
    bellmanGaussianTimeCoefficient s q.val * bellmanGaussianTimeChart s q.val
  have he : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hi : IntegrableOn f' (Ioi 0) := by
    rw [IntegrableOn, ← map_bellmanPositiveTimeVolume_coe, he.integrable_map_iff]
    -- The time derivative is integrable for each punctured-plane point.
    have hm : Measurable (fun t =>
        bellmanGaussianTimeCoefficient t.val q.val * bellmanGaussianKernel t q.val) := by
      unfold bellmanGaussianTimeCoefficient bellmanGaussianKernel bellmanGaussianExponent
      fun_prop
    refine ((integrable_bellmanDerivativeMajorant (q.val.1 ^ 2 + q.val.2 ^ 2)).const_mul
      (bellmanGaussianTimeWeight q.val)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ (bellmanGaussianTimeDerivative_le_majorant _
      (bellmanPunctured_sq_pos q) q.val le_rfl)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (bellmanGaussianTimeChart_continuousWithinAt_zero q)
    (fun s hs => hasDerivAt_bellmanGaussianTimeChart ⟨s, hs⟩ q.val) hi
    (bellmanGaussianTimeChart_tendsto_atTop q.val)
  rw [← map_bellmanPositiveTimeVolume_coe, he.integral_map] at h
  simpa [f', bellmanGaussianTimeChart, bellmanGaussianKernel,
    bellmanGaussianExponent] using h

/-- A continuous factor times a continuous compactly supported test is integrable. -/
theorem bellman_integrable_mul_test {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun q => f q * g q) :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

/-- Integration by parts for smooth functions with a compactly supported right factor. -/
theorem bellman_integral_mul_direction {f g : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) (v : ℝ × ℝ) :
    (∫ q, f q * fderiv ℝ g q v) = -(∫ q, fderiv ℝ f q v * g q) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact bellman_integrable_mul_test (bellman_contDiff_direction hf v).continuous
      hg.continuous hc
  · exact bellman_integrable_mul_test hf.continuous
      (bellman_contDiff_direction hg v).continuous (hc.fderiv_apply ℝ v)
  · exact bellman_integrable_mul_test hf.continuous hg.continuous hc
  · exact fun q _ => hf.differentiable (by simp) q
  · exact fun q _ => hg.differentiable (by simp) q

/-- Spatial transfer of the Kolmogorov generator from the test to the Gaussian. -/
theorem bellmanGaussianKernel_integral_generator (t : BellmanPositiveTime)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∫ q, bellmanGaussianKernel t q *
      (q.2 * fderiv ℝ φ q (1, 0) +
        fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1))) =
    ∫ q, (-q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) +
      fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1)) *
        φ q := by
  have hk := contDiff_bellmanGaussianKernel t
  have hd (q : ℝ × ℝ) : fderiv ℝ (fun z => z.2 * φ z) q (1, 0) =
      q.2 * fderiv ℝ φ q (1, 0) := by
    rw [fderiv_fun_mul differentiableAt_snd (hφ.differentiable (by simp) q)]
    simp [fderiv_snd]
  have hx := bellman_integral_mul_direction hk (contDiff_snd.mul hφ) hc.mul_left (1, 0)
  simp [hd] at hx
  have hv := bellman_integral_mul_direction hk (bellman_contDiff_direction hφ (0, 1))
    (hc.fderiv_apply ℝ (0, 1)) (0, 1)
  rw [bellman_integral_mul_direction (bellman_contDiff_direction hk (0, 1)) hφ
    hc (0, 1), neg_neg] at hv
  have hiX : Integrable (fun q => bellmanGaussianKernel t q *
      (q.2 * fderiv ℝ φ q (1, 0))) :=
    bellman_integrable_mul_test hk.continuous
      (continuous_snd.mul (bellman_contDiff_direction hφ (1, 0)).continuous)
      (hc.fderiv_apply ℝ (1, 0)).mul_left
  have hjX : Integrable (fun q => -q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) *
      φ q) := bellman_integrable_mul_test
        (continuous_snd.neg.mul (bellman_contDiff_direction hk (1, 0)).continuous)
        hφ.continuous hc
  simp only [mul_add, add_mul]
  rw [integral_add hiX (bellman_integrable_mul_test hk.continuous
      (bellman_contDiff_direction (bellman_contDiff_direction hφ (0, 1)) (0, 1)).continuous
      ((hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1))), integral_add hjX (bellman_integrable_mul_test
      (bellman_contDiff_direction (bellman_contDiff_direction hk (0, 1)) (0, 1)).continuous
      hφ.continuous hc), hx]
  congr 1
  rw [← integral_neg]
  congr 1
  funext q
  ring

/-- The actual fundamental measure solves the stationary adjoint identity on punctured tests. -/
theorem bellmanFundamentalMeasure_stationary :
    IsBellmanStationaryAdjointPair bellmanFundamentalMeasure bellmanFundamentalMeasure := by
  intro φ hφ hc hs
  let fx := fun q => q.2 * fderiv ℝ φ q (1, 0)
  let fv := fun q =>
    fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1)
  have hcx : HasCompactSupport fx := (hc.fderiv_apply ℝ (1, 0)).mul_left
  have hcv :=
    (hc.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1)
  have hx : Continuous fx := continuous_snd.mul
    (bellman_contDiff_direction hφ (1, 0)).continuous
  have hv :=
    (bellman_contDiff_direction (bellman_contDiff_direction hφ (0, 1)) (0, 1)).continuous
  have hsx : tsupport fx ⊆ {q | q ≠ (0, 0)} :=
    tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (1, 0)).trans hs)
  have hsv :=
    (tsupport_fderiv_apply_subset ℝ (0, 1)).trans
      ((tsupport_fderiv_apply_subset ℝ (0, 1)).trans hs)
  rw [← integral_add (bellman_integrable_fundamental_test hx hcx hsx) (bellman_integrable_fundamental_test hv hcv hsv)]
  rw [bellmanFundamentalMeasure_integral_test (f := fun q => fx q + fv q) (hx.add hv) (hcx.add hcv)
    ((tsupport_add fx fv).trans (union_subset hsx hsv))]
  have heq (t : BellmanPositiveTime) (q : ℝ × ℝ) :
      -q.2 * fderiv ℝ (bellmanGaussianKernel t) q (1, 0) +
        fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1) =
      bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q := by
    rw [bellmanGaussianKernel_fderiv_position, bellmanGaussianKernel_fderiv_velocity_twice]
    dsimp [bellmanGaussianTimeCoefficient]
    ring
  change (∫ t , (∫ q , bellmanGaussianKernel t q *
    (q.2 * fderiv ℝ φ q (1, 0) +
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q (0, 1)))
    ∂bellmanPositiveTimeVolume) = 0
  simp_rw [bellmanGaussianKernel_integral_generator _ φ hφ hc, heq]
  -- The Gaussian time derivative has zero total spacetime pairing with a punctured test.
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  have heq (t : BellmanPositiveTime) :
      (∫ q , (bellmanGaussianTimeCoefficient t.val q *
        bellmanGaussianKernel t q) * φ q) =
      ∫ q , (bellmanGaussianTimeCoefficient t.val q.val *
        bellmanGaussianKernel t q.val) * φ q.val ∂bellmanPuncturedVolume := by
    rw [← map_bellmanPuncturedVolume_coe, he.integral_map]
  simp_rw [heq]
  -- Absolute spacetime integrability of the Gaussian time derivative against a compact test.
  have bellman_integrable_gaussian_timeDerivative_test : Integrable (fun w =>
        (bellmanGaussianTimeCoefficient w.1.val w.2.val *
          bellmanGaussianKernel w.1 w.2.val) * φ w.2.val)
        (bellmanPositiveTimeVolume.prod bellmanPuncturedVolume) := by
    have hcp := bellman_test_compact_subtype hc hs
    obtain ⟨a, ha, hb⟩ := bellmanPunctured_compact_lower_bound _ hcp
    have hweight : Continuous bellmanGaussianTimeWeight := by
      unfold bellmanGaussianTimeWeight
      fun_prop
    have hfi : Integrable (fun q : BellmanPuncturedPlane =>
        bellmanGaussianTimeWeight q.val * |φ q.val|) bellmanPuncturedVolume :=
      ((hweight.comp continuous_subtype_val).mul (hφ.continuous.comp continuous_subtype_val).abs)
        |>.integrable_of_hasCompactSupport hcp.abs.mul_left
    have hm : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
        (bellmanGaussianTimeCoefficient w.1.val w.2.val *
          bellmanGaussianKernel w.1 w.2.val) * φ w.2.val) := by
      apply Measurable.mul (Measurable.mul ?_ (continuous_bellmanGaussianKernel.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).measurable)
        (hφ.continuous.measurable.comp (measurable_subtype_coe.comp measurable_snd))
      unfold bellmanGaussianTimeCoefficient
      fun_prop
    refine ((integrable_bellmanDerivativeMajorant a).mul_prod hfi).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs (φ w.2.val)]
    by_cases hq : w.2 ∈ tsupport (fun q => φ q.val)
    · have h := mul_le_mul_of_nonneg_right
        (bellmanGaussianTimeDerivative_le_majorant a ha w.2.val (hb _ hq) w.1)
        (abs_nonneg (φ w.2.val))
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hq]
  rw [integral_integral_swap (bellman_integrable_gaussian_timeDerivative_test)]
  simp [integral_mul_const, integral_bellmanGaussianTimeDerivative_eq_zero,
    zero_mul]

/-- The explicit Gaussian fundamental measure supplies the degree-two witness at every ratio. -/
theorem two_mem_bellmanAdmissibleDegrees (R : ℝ) (hR : 1 ≤ R) :
    2 ∈ bellmanAdmissibleDegrees R := by
  rw [mem_bellmanAdmissibleDegrees_iff]
  exact ⟨bellmanFundamentalMeasure, bellmanFundamentalMeasure,
    bellmanFundamentalMeasure_radon, bellmanFundamentalMeasure_radon,
    Or.inl bellmanFundamentalMeasure_ne_zero, by simp, by calc
      bellmanFundamentalMeasure = (1 : ENNReal) • bellmanFundamentalMeasure := by simp
      _ ≤ ENNReal.ofReal R • bellmanFundamentalMeasure := by
        gcongr
        simp_all,
    bellmanFundamentalMeasure_stationary, bellmanFundamentalMeasure_densityDegree,
    bellmanFundamentalMeasure_densityDegree⟩

/-- Nontriviality of a compared pair forces its first measure to be nonzero. -/
theorem IsBellmanAdjointPair.left_ne_zero {lam Lam β : ℝ}
    {μ η : Measure BellmanPuncturedPlane} (h : IsBellmanAdjointPair lam Lam β μ η) :
    μ ≠ 0 := by
  intro hμ
  have hη : η = 0 := le_antisymm (by simpa only [hμ, smul_zero] using h.2.2.2.2.1)
    (bot_le : (⊥ : Measure BellmanPuncturedPlane) ≤ η)
  rcases h.2.2.1 with h | h
  · exact h hμ
  · exact h hη

/-- Simultaneous reflection of position and velocity on the punctured plane. -/
def bellmanReflection : BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun q := ⟨-q.val, by
    exact neg_ne_zero.mpr q.property⟩
  invFun q := ⟨-q.val, by
    aesop⟩
  left_inv q := by apply Subtype.ext; exact neg_neg _
  right_inv q := by apply Subtype.ext; exact neg_neg _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Density degree gives the exact pushforward factor under kinetic dilation. -/
theorem HasBellmanDensityDegree.map_dilation {β : ℝ} {μ : Measure BellmanPuncturedPlane}
    (hμ : HasBellmanDensityDegree β μ) (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanDilation r hr) μ = ENNReal.ofReal (r ^ (β - 4)) • μ := by
  let D := bellmanDilationHomeomorph r hr
  ext E hE
  change (Measure.map D μ) E = _
  rw [Measure.map_apply D.measurable hE, Measure.smul_apply, smul_eq_mul]
  have hpre : D ⁻¹' E = bellmanDilation r⁻¹ (inv_pos.mpr hr) '' E := by
    ext q
    constructor
    · intro hq
      exact ⟨D q, hq, D.symm_apply_apply q⟩
    · rintro ⟨z, hz, rfl⟩
      change D (D.symm z) ∈ E
      simp_all
  rw [hpre, hμ r⁻¹ (inv_pos.mpr hr) E hE]
  have hp : (r⁻¹) ^ (4 - β) = r ^ (β - 4) := by
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  grind

/-- The reciprocal degree factors multiply to one. -/
theorem bellmanRadial_degreeFactors_cancel (β r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (r ^ (β - 4)) * ENNReal.ofReal (r ^ (4 - β)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  simp

/-- The pushforward homogeneity formula implies the source measurable-set density degree. -/
theorem bellman_densityDegree_of_map_dilation (β : ℝ) (μ : Measure BellmanPuncturedPlane)
    (hm : ∀ r , ∀ hr , Measure.map (bellmanDilation r hr) μ =
      ENNReal.ofReal (r ^ (β - 4)) • μ) : HasBellmanDensityDegree β μ := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have he := congrArg (fun ν => ν (D '' E)) (hm r hr)
  change (Measure.map D μ) (D '' E) = _ at he
  rw [Measure.map_apply D.measurable (D.measurableEmbedding.measurableSet_image.mpr hE), D.injective.preimage_image,
    Measure.smul_apply, smul_eq_mul] at he
  calc
    μ (bellmanDilation r hr '' E) =
        (ENNReal.ofReal (r ^ (4 - β)) * ENNReal.ofReal (r ^ (β - 4))) * μ (D '' E) := by
      rw [mul_comm (ENNReal.ofReal (r ^ (4 - β))), bellmanRadial_degreeFactors_cancel β r hr, one_mul]
      rfl
    _ = ENNReal.ofReal (r ^ (4 - β)) * μ E := by rw [mul_assoc, ← he]

/-- Simultaneous reflection preserves every source density degree. -/
theorem HasBellmanDensityDegree.reflect {β : ℝ} {μ : Measure BellmanPuncturedPlane}
    (hμ : HasBellmanDensityDegree β μ) :
    HasBellmanDensityDegree β (Measure.map bellmanReflection μ) := by
  apply bellman_densityDegree_of_map_dilation
  intro r hr
  have he : bellmanDilation r hr ∘ bellmanReflection =
      bellmanReflection ∘ bellmanDilation r hr := by
    funext q
    -- Reflection commutes with every positive kinetic dilation.
    have bellmanReflection_dilation : bellmanReflection (bellmanDilation r hr q) =
          bellmanDilation r hr (bellmanReflection q) := by
      apply Subtype.ext
      apply Prod.ext
      · change -(r ^ 3 * q.val.1) = r ^ 3 * (-q.val.1)
        ring
      · change -(r * q.val.2) = r * (-q.val.2)
        ring
    exact (bellmanReflection_dilation).symm
  rw [Measure.map_map (measurable_bellmanDilation r hr) bellmanReflection.measurable,
    he, ← Measure.map_map bellmanReflection.measurable (measurable_bellmanDilation r hr),
    hμ.map_dilation r hr, Measure.map_smul _ bellmanReflection.measurable.aemeasurable]

/-- A homeomorphism preserves finiteness on compact sets. -/
theorem bellman_map_homeomorph_finiteOnCompacts {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] [T2Space A] [T2Space B]
    (T : A ≃ₜ B) (μ : Measure A) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (Measure.map T μ) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply T.measurable hK.measurableSet]
    have he : T ⁻¹' K = T.symm '' K := by
      aesop
    rw [he]
    exact (hK.image T.symm.continuous).measure_lt_top

/-- Simultaneous reflection preserves the positive Radon property on the punctured plane. -/
theorem IsBellmanRadon.reflect {μ : Measure BellmanPuncturedPlane} (hμ : IsBellmanRadon μ) :
    IsBellmanRadon (Measure.map bellmanReflection μ) := by
  let := hμ.1
  let := hμ.2
  exact ⟨bellman_map_homeomorph_finiteOnCompacts bellmanReflection μ,
    Measure.InnerRegular.map bellmanReflection⟩

/-- The first reflected test jet changes sign. -/
theorem bellman_reflected_fderiv (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (q e : ℝ × ℝ) :
    fderiv ℝ (fun z => φ (-z)) q e = -fderiv ℝ φ (-q) e := by
  change fderiv ℝ (φ ∘ Neg.neg) q e = _
  rw [((hφ.differentiable (by simp) (-q)).hasFDerivAt.comp q
    ((hasFDerivAt_id q).neg)).fderiv]
  simp

/-- Simultaneous position–velocity reflection preserves the stationary adjoint equation. -/
theorem IsBellmanStationaryAdjointPair.reflect {μ η : Measure BellmanPuncturedPlane}
    (hpair : IsBellmanStationaryAdjointPair μ η) :
    IsBellmanStationaryAdjointPair (Measure.map bellmanReflection μ)
      (Measure.map bellmanReflection η) := by
  intro φ hφ hc hs
  let ψ := fun q => φ (-q)
  have hsψ : tsupport ψ ⊆ {q | q ≠ (0, 0)} := by
    intro q hq hzero
    have hn := hs ((tsupport_comp_subset_preimage φ continuous_neg) hq)
    simp_all
  have he := hpair ψ (hφ.comp contDiff_neg) (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))) hsψ
  rw [bellmanReflection.measurableEmbedding.integral_map,
    bellmanReflection.measurableEmbedding.integral_map]
  have htransport : (fun q =>
      (bellmanReflection q).val.2 * fderiv ℝ φ (bellmanReflection q).val (1, 0)) =
      (fun q => q.val.2 * fderiv ℝ ψ q.val (1, 0)) := by
    funext q
    change (-q.val.2) * fderiv ℝ φ (-q.val) (1, 0) =
      q.val.2 * fderiv ℝ (fun z => φ (-z)) q.val (1, 0)
    rw [bellman_reflected_fderiv φ hφ]
    ring
  have hvv : (fun q =>
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (bellmanReflection q).val (0, 1)) =
      (fun q => fderiv ℝ (fun z => fderiv ℝ ψ z (0, 1)) q.val (0, 1)) := by
    funext q
    -- The second velocity jet of a reflected test retains its sign.
    have bellman_reflected_second_velocity : fderiv ℝ (fun z => fderiv ℝ (fun w => φ (-w)) z (0, 1)) q.val (0, 1) =
          fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) (-q.val) (0, 1) := by
      have he : (fun z => fderiv ℝ (fun w => φ (-w)) z (0, 1)) =
          (fun z => -(fderiv ℝ φ (-z) (0, 1))) := by
        funext z
        exact bellman_reflected_fderiv φ hφ z (0, 1)
      let g := fun z => fderiv ℝ φ z (0, 1)
      rw [he]
      change fderiv ℝ (-(g ∘ Neg.neg)) q.val (0, 1) = _
      rw [(((bellman_contDiff_direction hφ (0, 1)).differentiable (by simp) (-q.val)).hasFDerivAt.comp q.val
        ((hasFDerivAt_id q.val).neg)).neg.fderiv]
      simp
    exact (bellman_reflected_second_velocity).symm
  grind

/-- Reflection preserves the complete genuine homogeneous adjoint-pair condition. -/
theorem IsBellmanAdjointPair.reflect {R β : ℝ} {μ η : Measure BellmanPuncturedPlane}
    (hp : IsBellmanAdjointPair 1 R β μ η) :
    IsBellmanAdjointPair 1 R β (Measure.map bellmanReflection μ)
      (Measure.map bellmanReflection η) := by
  refine ⟨hp.1.reflect, hp.2.1.reflect, Or.inl ?_, ?_, ?_, hp.2.2.2.2.2.1.reflect,
    hp.2.2.2.2.2.2.1.reflect, hp.2.2.2.2.2.2.2.reflect⟩
  · intro he
    apply hp.left_ne_zero
    apply bellmanReflection.measurableEmbedding.map_injective
    simpa using he
  · have he := Measure.map_mono hp.2.2.2.1 bellmanReflection.measurable
    simp_all
  · have he := Measure.map_mono hp.2.2.2.2.1 bellmanReflection.measurable
    rwa [Measure.map_smul _ bellmanReflection.measurable.aemeasurable] at he

/-- The source coordinates X=s³ and v=sy on positive position. -/
def bellmanAngularPoint (w : BellmanPositiveTime × ℝ) : BellmanPuncturedPlane :=
  ⟨(w.1.val ^ 3, w.1.val * w.2), by
    intro h
    exact (pow_ne_zero 3 (ne_of_gt w.1.property)) (congrArg Prod.fst h)⟩

/-- The literal homogeneous representation of an arbitrary positive angular measure. -/
def bellmanAngularRep (β : ℝ) (F : Measure ℝ) : Measure BellmanPuncturedPlane :=
  Measure.map bellmanAngularPoint ((bellmanRadialWeight β).prod F)

/-- The oriented first angular moment from the source. -/
def bellmanAngularFirstMoment (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in 0..y, z * f z

/-- The oriented second angular moment from the source. -/
def bellmanAngularSecondMoment (f : ℝ → ℝ) (y : ℝ) : ℝ := ∫ z in 0..y, z ^ 2 * f z

/-- Local absolute continuity on ordered intervals also applies to oriented intervals. -/
theorem bellman_locallyAC_oriented {g : ℝ → ℝ}
    (hg : ∀ a b , a ≤ b → AbsolutelyContinuousOnInterval g a b) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b := by
  rcases le_total a b with h | h
  · grind
  · exact (hg b a h).symm

/-- Locally integrable angular densities have integrable polynomial moments on every interval. -/
theorem bellmanAngularMoment_intervalIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) (n : ℕ) :
    IntervalIntegrable (fun z => z ^ n * f z) volume a b := by
  apply (intervalIntegrable_iff').mpr
  exact (hf.integrableOn_isCompact isCompact_uIcc).continuousOn_mul
    (by fun_prop) isCompact_uIcc

/-- Two integrations of the actual density and flux give the source angular identity. -/
theorem angular_integrated (R β : ℝ) (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y)) :
    ∀ y : ℝ, h y = h 0 + J 0 * y - ((β - 2) / 3) * y * bellmanAngularFirstMoment f y +
      ((β - 3) / 3) * bellmanAngularSecondMoment f y := by
  -- Two source interval integrations yield the exact angular identity.
  intro y
  have hJa := bellman_locallyAC_oriented hd.2.2.2.2.2.1 0 y
  have hip := hJa.integral_mul_deriv_eq_deriv_mul contDiff_id.contDiffOn.absolutelyContinuousOnInterval
  simp at hip
  have hm : (∫ z in 0..y, deriv J z * z) =
      -((β - 2) / 3) * bellmanAngularSecondMoment f y := by
    calc
      _ = ∫ z in 0..y, -((β - 2) / 3) * (z ^ 2 * f z) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hd.2.2.2.2.2.2.2.2] with z hz
        grind
      _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
  -- Integrating the flux derivative gives its first-moment formula.
  have bellmanAngularFlux_integrated : J y = J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y := by
    have he := (bellman_locallyAC_oriented hd.2.2.2.2.2.1 0 y).integral_deriv_eq_sub
    have hc : (∫ z in 0..y, deriv J z) =
        -((β - 2) / 3) * bellmanAngularFirstMoment f y := by
      calc
        _ = ∫ z in 0..y, -((β - 2) / 3) * (z * f z) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [hd.2.2.2.2.2.2.2.2] with z hz
          grind
        _ = _ := by rw [intervalIntegral.integral_const_mul]; rfl
    linarith
  rw [hm, bellmanAngularFlux_integrated] at hip
  have hhe := (bellman_locallyAC_oriented hd.2.2.2.2.1 0 y).integral_deriv_eq_sub
  have hhInt : (∫ z in 0..y, deriv h z) =
      (∫ z in 0..y, J z) - bellmanAngularSecondMoment f y / 3 := by
    calc
      _ = ∫ z in 0..y, J z - (z ^ 2 * f z) / 3 := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hd.2.2.2.2.2.2.2.1] with z hz
        grind
      _ = _ := by
        rw [intervalIntegral.integral_sub hJa.continuousOn.intervalIntegrable ((bellmanAngularMoment_intervalIntegrable hd.2.2.1 0 y 2).div_const 3),
          intervalIntegral.integral_div]
        rfl
  linarith

/-- The source angular equation with the literal measure comparison bounds.
No density, regularity of a density, or moment bound is included in this predicate. -/
def IsBellmanAngularAdjointPair (lam Lam β : ℝ) (F H : Measure ℝ) : Prop :=
  IsFiniteMeasureOnCompacts F ∧ Measure.InnerRegular F ∧
    IsFiniteMeasureOnCompacts H ∧ Measure.InnerRegular H ∧ ENNReal.ofReal lam • F ≤ H ∧
    H ≤ ENNReal.ofReal Lam • F ∧
    ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ y, deriv (deriv φ) y ∂H) - (1 / 3 : ℝ) * (∫ y, y ^ 2 * deriv φ y ∂F) +
        ((β - 2) / 3) * (∫ y, y * φ y ∂F) = 0

/-- Mathlib's actual smooth compact test space on the whole real line. -/
abbrev BellmanRealTest := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ (⊤)

/-- A Radon measure has a locally integrable Radon–Nikodym density against any dominating
measure. -/
theorem bellman_rnDeriv_locallyIntegrable (μ ν : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] :
    LocallyIntegrable (fun x => (μ.rnDeriv ν x).toReal) ν := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne

/-- Absolute continuity on every compact interval gives global continuity of the
representative. -/
theorem bellman_locallyAC_continuous {h : ℝ → ℝ}
    (hh : ∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b) : Continuous h := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hle : y - 1 ≤ y + 1 := by linarith
  have hc : ContinuousOn h (Icc (y - 1) (y + 1)) := by
    simpa [uIcc_of_le hle] using (hh (y - 1) (y + 1) hle).continuousOn
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The oriented Lebesgue primitive of a locally integrable function is locally absolutely
continuous. -/
theorem bellman_lebesguePrimitive_locallyAC (g : ℝ → ℝ) (hg : LocallyIntegrable g volume)
    (a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ z in 0..x, g z) a b := by
  let l := min 0 a
  let u := max 0 b
  have hlu := (min_le_left 0 a).trans (le_max_left 0 b)
  have hi : IntervalIntegrable g volume l u :=
    (intervalIntegrable_iff').2 (hg.integrableOn_isCompact isCompact_uIcc)
  have hc := hi.absolutelyContinuousOnInterval_intervalIntegral
    (by
      rw [uIcc_of_le hlu]; exact ⟨min_le_left _ _, le_max_left _ _⟩)
  apply hc.mono
  rw [uIcc_of_le hab, uIcc_of_le hlu]
  grind

/-- The oriented interval primitive of a real measure with a continuous scalar weight. -/
abbrev bellmanMeasurePrimitive (μ : Measure ℝ) (g : ℝ → ℝ) (a y : ℝ) : ℝ :=
  ∫ z in a..y, g z ∂μ

/-- The interval primitive of an arbitrary locally finite measure is measurable, even with
atoms. -/
theorem bellmanMeasurePrimitive_stronglyMeasurable (μ : Measure ℝ) [SFinite μ]
    (g : ℝ → ℝ) (hg : Measurable g) (a : ℝ) :
    StronglyMeasurable (bellmanMeasurePrimitive μ g a) := by
  let A : Set (ℝ × ℝ) := {w | a < w.2 ∧ w.2 ≤ w.1}
  let B : Set (ℝ × ℝ) := {w | w.1 < w.2 ∧ w.2 ≤ a}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hB : MeasurableSet B := (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hfa :=
    ((hg.comp measurable_snd).indicator hA).stronglyMeasurable
  have hfb :=
    ((hg.comp measurable_snd).indicator hB).stronglyMeasurable
  have he : bellmanMeasurePrimitive μ g a =
      (fun y => ∫ z, A.indicator (fun w => g w.2) (y, z) ∂μ) -
      (fun y => ∫ z, B.indicator (fun w => g w.2) (y, z) ∂μ) := by
    funext y
    unfold bellmanMeasurePrimitive intervalIntegral
    have heA : (fun z => A.indicator (fun w => g w.2) (y, z)) =
        (Ioc a y).indicator g := by
      rfl
    have heB : (fun z => B.indicator (fun w => g w.2) (y, z)) =
        (Ioc y a).indicator g := by
      rfl
    simp
    rw [heA, heB, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
  rw [he]
  exact (hfa.integral_prod_right' ).sub (hfb.integral_prod_right' )

/-- A weighted measure primitive is Lebesgue integrable on every compact real interval. -/
theorem bellmanMeasurePrimitive_integrableOn_Icc (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    IntegrableOn (bellmanMeasurePrimitive μ g 0) (Icc a b) volume := by
  let C := ∫ z in Icc (min 0 a) (max 0 b), ‖g z‖ ∂μ
  apply (integrable_const C).mono' (bellmanMeasurePrimitive_stronglyMeasurable μ g hg.measurable 0).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  -- The primitive is bounded by the integral of |g| on any collar containing zero and x.
  have hs : uIoc 0 x ⊆ Icc (min 0 a) (max 0 b) := by
    grind
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set hg.norm.continuousOn.integrableOn_Icc (ae_of_all _ fun z => norm_nonneg (g z))
      (ae_of_all _ fun z hz => hs hz))

/-- The actual weighted measure primitive is locally Lebesgue integrable. -/
theorem bellmanMeasurePrimitive_locallyIntegrable (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) :
    LocallyIntegrable (bellmanMeasurePrimitive μ g 0) volume := fun x => ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), bellmanMeasurePrimitive_integrableOn_Icc μ g hg (x - 1) (x + 1)⟩

/-- Multiplying a locally integrable density by a polynomial preserves local integrability. -/
theorem bellman_polynomial_locallyIntegrable (f : ℝ → ℝ)
    (hf : LocallyIntegrable f volume) (n : ℕ) :
    LocallyIntegrable (fun x => x ^ n * f x) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (hf.integrableOn_isCompact hK).continuousOn_mul (by fun_prop) hK

/-- The ordinary derivative of a real smooth compact test, in the same Mathlib test space. -/
def bellmanTestDerivative (φ : BellmanRealTest) : BellmanRealTest where
  toFun := deriv φ
  contDiff' := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  hasCompactSupport' := φ.hasCompactSupport.deriv
  tsupport_subset' := subset_univ _

/-- A smooth compactly supported real test of integral zero has a smooth compact primitive. -/
theorem bellman_exists_test_primitive (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hm : (∫ x, φ x) = 0) :
    ∃ ψ , ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ deriv ψ = φ := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨a₀, _, hmin⟩ := hc.exists_isMinOn hn continuousOn_id
    obtain ⟨b₀, _, hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
    let a := a₀ - 1
    let b := b₀ + 1
    let ψ := fun t => ∫ x in a..t, φ x
    have hleft : ∀ t , t < a → ψ t = 0 := by
      intro t ht
      rw [show ψ t = ∫ x in a..t, φ x from rfl,
        intervalIntegral.integral_of_ge ht.le]
      apply neg_eq_zero.mpr
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      have hl : a₀ ≤ x := hmin hs
      have hr := hx.2
      linarith
    have hright : ∀ t , b < t → ψ t = 0 := by
      intro t ht
      change (∫ x in a..t, φ x) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset]
      · exact hm
      · intro x hx
        have hs := subset_tsupport φ hx
        have hl := hmin hs
        have hr := hmax hs
        dsimp at *
        constructor <;> linarith
    have hsupp : Function.support ψ ⊆ Icc a b := by
      intro t ht
      rcases lt_or_ge t a with hta | hta
      · exact False.elim (ht (hleft t hta))
      · have htb : t ≤ b := by
          by_contra hn
          exact ht (hright t (lt_of_not_ge hn))
        exact ⟨hta, htb⟩
    have hts := closure_minimal hsupp isClosed_Icc
    have hderiv : deriv ψ = φ := by
      funext t
      exact hφ.continuous.deriv_integral _ a t
    refine ⟨ψ, ?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hts, hderiv⟩
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨?_, ?_⟩
    · intro t
      exact (hφ.continuous.integral_hasStrictDerivAt a t).hasDerivAt.differentiableAt
    · rw [hderiv]
      exact hφ
  · have hz : φ = 0 := by
      funext t
      exact image_eq_zero_of_notMem_tsupport (fun ht => hn ⟨t, ht⟩)
    refine ⟨0, contDiff_zero_fun, HasCompactSupport.zero, ?_⟩
    rw [hz]
    exact deriv_zero

/-- A test-space linear functional annihilating all derivatives is a constant distribution. -/
theorem bellman_test_derivative_kernel (L : BellmanRealTest →ₗ[ℝ] ℝ)
    (hzero : ∀ ψ , L (bellmanTestDerivative ψ) = 0) :
    ∃ c , ∀ φ , L φ = c * (∫ x, φ x) := by
  let raw : ContDiffBump (0 : ℝ) :=
    { rIn := 1
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let ρ : BellmanRealTest :=
    { toFun := raw.normed volume
      contDiff' := raw.contDiff_normed
      hasCompactSupport' := raw.hasCompactSupport_normed
      tsupport_subset' := subset_univ _ }
  have hρ : (∫ x, ρ x) = 1 := raw.integral_normed
  refine ⟨L ρ, ?_⟩
  intro φ
  let a := ∫ x, φ x
  let θ := φ - a • ρ
  have hmean : (∫ x, θ x) = 0 := by
    change (∫ x, φ x - a * ρ x) = 0
    rw [integral_sub (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) ((ρ.contDiff.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).const_mul a), integral_const_mul, hρ]
    ring
  obtain ⟨ψ, hψ, hcψ, hdψ⟩ :=
    bellman_exists_test_primitive θ θ.contDiff θ.hasCompactSupport hmean
  let Ψ : BellmanRealTest := ⟨ψ, hψ, hcψ, subset_univ _⟩
  have he : bellmanTestDerivative Ψ = θ := by
    apply DFunLike.ext
    tauto
  have hz := hzero Ψ
  rw [he] at hz
  rw [map_sub, map_smul] at hz
  change L φ - a * L ρ = 0 at hz
  linarith

/-- The actual weighted measure pairing, using Mathlib's integral-against-test linear map. -/
def bellmanWeightedTestIntegral (μ : Measure ℝ) (g : ℝ → ℝ) : BellmanRealTest →ₗ[ℝ] ℝ :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ g).toLinearMap

/-- For a locally integrable weight the concrete test pairing is its literal measure integral. -/
theorem bellmanWeightedTestIntegral_apply (μ : Measure ℝ) (g : ℝ → ℝ)
    (hg : LocallyIntegrable g μ) (φ : BellmanRealTest) :
    bellmanWeightedTestIntegral μ g φ = ∫ x, φ x * g x ∂μ := by
  exact TestFunction.integralAgainstBilinCLM_eq_integral (hg.locallyIntegrableOn Set.univ)

/-- The oriented Lebesgue primitive is globally continuous. -/
theorem bellman_lebesguePrimitive_continuous (g : ℝ → ℝ)
    (hg : LocallyIntegrable g volume) : Continuous (fun x => ∫ z in 0..x, g z) :=
  bellman_locallyAC_continuous (bellman_lebesguePrimitive_locallyAC g hg)

/-- Equality on smooth tests gives equality of the two densities against a common dominator. -/
theorem bellman_test_pairing_rnDeriv_eq (μ ν : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (f : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (hvolν : volume ≪ ν)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal = (volume.rnDeriv ν x).toReal * f x := by
  -- Multiplying a locally integrable function by the density transfers local integrability.
  apply ae_eq_of_integral_contDiff_smul_eq
    (bellman_rnDeriv_locallyIntegrable μ ν)
    (by
        rw [locallyIntegrable_iff]
        intro K hK
        rw [← integrable_indicator_iff hK.measurableSet]
        convert ((integrable_toReal_rnDeriv_mul_iff hvolν).2 ((integrable_indicator_iff hK.measurableSet).2 (hf.integrableOn_isCompact hK))) using 1
        funext x
        by_cases hx : x ∈ K <;> simp [hx])
  intro φ hφ hc
  let ψ : BellmanRealTest := ⟨φ, hφ, hc, by simp⟩
  simp
  calc
    (∫ x, φ x * (μ.rnDeriv ν x).toReal ∂ν) = ∫ x, φ x ∂μ := by
      rw [show (fun x => φ x * (μ.rnDeriv ν x).toReal) =
        (fun x => (μ.rnDeriv ν x).toReal * φ x) by grind]
      exact integral_toReal_rnDeriv_mul hμν
    _ = _ := (ht ψ)
    _ = ∫ x, φ x * ((volume.rnDeriv ν x).toReal * f x) ∂ν := by
      rw [show (fun x => φ x * ((volume.rnDeriv ν x).toReal * f x)) =
        (fun x => (volume.rnDeriv ν x).toReal * (φ x * f x)) by grind]
      exact (integral_toReal_rnDeriv_mul hvolν).symm

/-- A positive Radon measure represented on smooth tests has the asserted Lebesgue density. -/
theorem bellman_measure_eq_withDensity_of_test_pairing (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) (hm : Measurable f)
    (hf : LocallyIntegrable f volume)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    μ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let ν := μ + volume
  have hμν : μ ≪ ν := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hvolν : volume ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hd : μ.rnDeriv ν =ᵐ[ν]
      (fun x => volume.rnDeriv ν x * ENNReal.ofReal (f x)) := by
    filter_upwards [(bellman_test_pairing_rnDeriv_eq μ ν hμν f hf hvolν ht), Measure.rnDeriv_lt_top μ ν, Measure.rnDeriv_lt_top volume ν]
      with x hx hμ hvol
    rw [← ENNReal.ofReal_toReal hμ.ne, hx, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hvol.ne]
  calc
    μ = ν.withDensity (μ.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq μ ν hμν).symm
    _ = _ :=
      withDensity_congr_ae hd
    _ = _ :=
      withDensity_mul ν (Measure.measurable_rnDeriv volume ν) (hm.ennreal_ofReal)
    _ = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
      rw [Measure.withDensity_rnDeriv_eq volume ν hvolν]

/-- A density representing a positive measure on smooth tests is nonnegative almost
everywhere. -/
theorem bellman_nonneg_of_test_pairing (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (f : ℝ → ℝ) (hf : LocallyIntegrable f volume)
    (ht : ∀ φ : BellmanRealTest, (∫ x, φ x ∂μ) = ∫ x, φ x * f x) :
    ∀ᵐ x ∂volume, 0 ≤ f x := by
  let ν := μ + volume
  have hvolν : volume ≪ ν := (Measure.le_add_left le_rfl).absolutelyContinuous
  filter_upwards [(hvolν.ae_le (bellman_test_pairing_rnDeriv_eq μ ν (Measure.le_add_right le_rfl).absolutelyContinuous f hf hvolν ht)), (hvolν.ae_le (Measure.rnDeriv_lt_top volume ν)), Measure.rnDeriv_pos hvolν] with x hx ht hxpos
  have hv := ENNReal.toReal_pos hxpos.ne' ht.ne
  have hp : 0 ≤ (volume.rnDeriv ν x).toReal * f x := by
    rw [← hx]
    exact ENNReal.toReal_nonneg
  nlinarith

/-- The explicit primitive of a flux minus a weighted measure is locally integrable. -/
theorem bellman_fluxMeasurePrimitive_locallyIntegrable (F : Measure ℝ)
    [IsFiniteMeasureOnCompacts F] (g J : ℝ → ℝ) (hg : Continuous g)
    (hJ : LocallyIntegrable J volume) (a : ℝ) :
    LocallyIntegrable
      (fun x => (∫ z in 0..x, J z) - a * bellmanMeasurePrimitive F g 0 x) volume := by
  convert!
    (bellman_lebesguePrimitive_continuous J hJ).locallyIntegrable.sub
      ((bellmanMeasurePrimitive_locallyIntegrable F g hg).smul a) using 1

/-- A continuous weight is integrable on every finite interval of a locally finite real
measure. -/
theorem bellmanMeasureWeight_intervalIntegrable (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable g μ a b := hg.continuousOn.intervalIntegrable

/-- Oriented measure primitives have the exact additive interval increment. -/
theorem bellmanMeasurePrimitive_sub (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (g : ℝ → ℝ) (hg : Continuous g) (a b y : ℝ) :
    bellmanMeasurePrimitive μ g a y - bellmanMeasurePrimitive μ g a b =
      ∫ z in b..y, g z ∂μ := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (bellmanMeasureWeight_intervalIntegrable μ g hg a b)
    (bellmanMeasureWeight_intervalIntegrable μ g hg b y)
  change (∫ z in a..y, g z ∂μ) - (∫ z in a..b, g z ∂μ) = _
  linarith

/-- Triangular Fubini for a real measure and real Lebesgue measure, retaining atoms of μ. -/
theorem bellman_measure_triangle_swap (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (r R : ℝ) (g ψ : ℝ → ℝ) (hg : Continuous g) (hψ : Continuous ψ) :
    (∫ x in Icc r R, ∫ z in Ioc r x, g z * ψ x ∂μ) =
      ∫ z in Ioc r R, (∫ x in Icc z R, g z * ψ x) ∂μ := by
  let ν := μ.restrict (Ioc r R)
  let νvol := volume.restrict (Icc r R)
  let T : Set (ℝ × ℝ) := {w | w.1 ≤ w.2}
  have hgi : Integrable g ν := hg.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hψi : Integrable ψ νvol := hψ.continuousOn.integrableOn_Icc
  have hp := hgi.mul_prod hψi
  have hleft : (∫ x, ∫ z, T.indicator (fun w => g w.1 * ψ w.2) (z, x)
      ∂ν ∂νvol) = ∫ x in Icc r R, ∫ z in Ioc r x, g z * ψ x ∂μ := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change (∫ z, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂ν) =
      ∫ z in Ioc r x, g z * ψ x ∂μ
    have he : (fun z => T.indicator (fun w => g w.1 * ψ w.2) (z, x)) =
        (Iic x).indicator (fun z => g z * ψ x) := by
      rfl
    rw [he, integral_indicator measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hs : Iic x ∩ Ioc r R = Ioc r x := by
      grind
    grind
  have hright : (∫ z, ∫ x, T.indicator (fun w => g w.1 * ψ w.2) (z, x)
      ∂νvol ∂ν) = ∫ z in Ioc r R, (∫ x in Icc z R, g z * ψ x) ∂μ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro z hz
    change (∫ x, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂νvol) =
      ∫ x in Icc z R, g z * ψ x
    have he : (fun x => T.indicator (fun w => g w.1 * ψ w.2) (z, x)) =
        (Ici z).indicator (fun x => g z * ψ x) := by
      rfl
    rw [he, integral_indicator measurableSet_Ici]
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici z ∩ Icc r R = Icc z R := by
      grind
    grind
  calc
    _ = ∫ x, ∫ z, T.indicator (fun w => g w.1 * ψ w.2) (z, x) ∂ν ∂νvol :=
      hleft.symm
    _ = _ :=
      integral_integral_swap (hp.indicator (isClosed_le continuous_fst continuous_snd).measurableSet).swap
    _ = _ := hright

end KineticAleksandrovChallenge
