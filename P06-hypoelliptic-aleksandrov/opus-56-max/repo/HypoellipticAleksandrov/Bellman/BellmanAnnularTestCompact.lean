module

public import HypoellipticAleksandrov.Definitions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Basic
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
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HypoellipticAleksandrov.Foundation.BellmanMeasureTriangleSwap
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Group.Measure
public import HypoellipticAleksandrov.Bellman.BellmanDerivativeMajorant
public import HypoellipticAleksandrov.Bellman.ExistsAngularDensitiesTail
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
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology Interval CompactlySupported NNReal

namespace KineticAleksandrovChallenge

/-- A continuous angular representative that is nonnegative almost everywhere is nonnegative. -/
theorem bellman_continuous_nonneg_of_ae {h : ℝ → ℝ} (hh : Continuous h)
    (hn : ∀ᵐ y ∂volume, 0 ≤ h y) : ∀ y , 0 ≤ h y := by
  have he : {y | 0 ≤ h y} =ᵐ[volume] univ := by
    aesop
  have hs := ((isClosed_le continuous_const hh).ae_eq_univ_iff_eq ).mp he
  intro y
  have hy : y ∈ {y | 0 ≤ h y} := by grind
  exact hy

/-- Almost everywhere ellipticity gives nonnegativity of the continuous angular density. -/
theorem bellmanAngularDensity_nonneg {f h : ℝ → ℝ}
    (hh : ∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b)
    (hf : ∀ᵐ y ∂volume, 0 ≤ f y) (hfh : ∀ᵐ y ∂volume, f y ≤ h y) :
    ∀ y , 0 ≤ h y := by
  apply bellman_continuous_nonneg_of_ae (bellman_locallyAC_continuous hh)
  filter_upwards [hf, hfh] with y hy hfy
  exact hy.trans hfy

/-- On the positive half-line the second moment is bounded by y times the first moment. -/
theorem bellmanAngularSecondMoment_le {f : ℝ → ℝ}
    (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z)
    {y : ℝ} (hy : 0 ≤ y) :
    bellmanAngularSecondMoment f y ≤ y * bellmanAngularFirstMoment f y := by
  rw [bellmanAngularFirstMoment,
    ← intervalIntegral.integral_const_mul]
  have hfirst : IntervalIntegrable (fun z => z * f z) volume 0 y := by
    simpa using bellmanAngularMoment_intervalIntegrable hi 0 y 1
  apply intervalIntegral.integral_mono_ae_restrict hy
    (bellmanAngularMoment_intervalIntegrable hi 0 y 2) (hfirst.const_mul y)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hf] with z hz
  intro hzy
  nlinarith [mul_nonneg (sub_nonneg.mpr hzy.2) (mul_nonneg hzy.1 hz)]

/-- A nonnegative angular solution of degree at least three has finite positive first moment. -/
theorem bellmanAngularFirstMoment_integrable (β : ℝ) (f h J : ℝ → ℝ)
    (hβ : 3 ≤ β) (hi : LocallyIntegrable f volume)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) (hh : ∀ y , 0 ≤ h y)
    (he : ∀ y , h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y) :
    IntegrableOn (fun z => z * f z) (Ioi 0) volume := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (3 * (h 0 + J 0)) 0
    (b := fun y : ℝ => y) (l := atTop)
  · intro y
    simpa using (bellmanAngularMoment_intervalIntegrable hi 0 y 1).1
  · tauto
  · filter_upwards [eventually_ge_atTop 1] with y hy
    have hyp : 0 < y := by linarith
    -- The integrated angular identity bounds the positive first moment using nonnegative h.
    have bellmanAngularFirstMoment_bound : bellmanAngularFirstMoment f y ≤ 3 * (h 0 / y + J 0) := by
      have hm := bellmanAngularSecondMoment_le hi hf hyp.le
      have hn := hh y
      rw [he y] at hn
      apply le_of_mul_le_mul_right _ hyp
      have heq : (3 * (h 0 / y + J 0)) * y = 3 * (h 0 + J 0 * y) := by
        grind
      rw [heq]
      nlinarith
    have hb := bellmanAngularFirstMoment_bound
    have hh0 := hh 0
    have hdiv : h 0 / y ≤ h 0 := by
      apply (div_le_iff₀ hyp).mpr
      nlinarith
    have hn : (∫ z in 0..y, ‖z * f z‖) = bellmanAngularFirstMoment f y := by
      apply intervalIntegral.integral_congr_ae_restrict
      rw [uIoc_of_le hyp.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hf] with z hz hfz
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1.le hfz)]
    linarith

/-- The first angular moment converges to the full positive first-moment integral. -/
theorem bellmanAngularFirstMoment_tendsto (f : ℝ → ℝ)
    (hi : IntegrableOn (fun z => z * f z) (Ioi 0) volume) :
    Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 (∫ z in Ioi 0, z * f z)) :=
  intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-- The second angular moment is nonnegative on positive oriented intervals. -/
theorem bellmanAngularSecondMoment_nonneg {f : ℝ → ℝ}
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ bellmanAngularSecondMoment f y := by
  apply intervalIntegral.integral_nonneg_of_ae hy
  filter_upwards [hf] with z hz
  positivity

/-- A finite angular tail cannot dominate a positive nonintegrable power on a positive half-
line. -/
theorem bellmanAngularTail_not_power_lower_bound (f : ℝ → ℝ) (β a c p : ℝ)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y | 2 < |y|} volume)
    (ha : 2 ≤ a) (hc : 0 < c) (hp : -1 ≤ p)
    (hlower : ∀ᵐ y ∂volume.restrict (Ioi a), c * y ^ p ≤ f y * y ^ (β - 4)) : False := by
  have hap : 0 < a := by linarith
  have hi : IntegrableOn (fun y => f y * y ^ (β - 4)) (Ioi a) volume := by
    apply (htail.mono_set (by
      grind)).congr_fun _ measurableSet_Ioi
    intro y hy
    grind
  have hpow : IntegrableOn (fun y => c * y ^ p) (Ioi a) volume := by
    apply hi.mono' (by fun_prop)
    filter_upwards [hlower, ae_restrict_mem measurableSet_Ioi] with y hy hya
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (hap.trans hya).le _))]
    exact hy
  have hrpow : IntegrableOn (fun y => y ^ p) (Ioi a) volume := by
    have hs := Integrable.const_mul hpow c⁻¹
    change Integrable (fun y => y ^ p) (volume.restrict (Ioi a))
    grind
  have he := (integrableOn_Ioi_rpow_iff hap).mp hrpow
  linarith

/-- Ellipticity and the finite tail exclude a positive limit of h(y)/y. -/
theorem bellmanAngularTail_no_positive_linear_limit (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (f h : ℝ → ℝ)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y | 2 < |y|} volume)
    (hcomp : ∀ᵐ y ∂volume, h y ≤ R * f y) (L : ℝ) (hL : 0 < L)
    (hlim : Tendsto (fun y => h y / y) atTop (𝓝 L)) : False := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_nhds (by linarith : L / 2 < L)))
  let b := max 2 a
  have hc : 0 < L / (2 * R) := div_pos hL (by positivity)
  apply bellmanAngularTail_not_power_lower_bound f β b (L / (2 * R)) (β - 3)
    htail (le_max_left _ _) hc (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcomp] with y hy hcy
  have hyp : 0 < y := by grind
  have hly := (lt_div_iff₀ hyp).mp (ha y ((le_max_right 2 a).trans hy.le))
  have hfy : (L / (2 * R)) * y ≤ f y := by
    have heq : R * ((L / (2 * R)) * y) = L / 2 * y := by field_simp
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg hyp.le (β - 4))
  have hp : y * y ^ (β - 4) = y ^ (β - 3) := by
    calc
      y * y ^ (β - 4) = y ^ 1 * y ^ (β - 4) := by simp
      _ = _ := (Real.rpow_add hyp _ _).symm
      _ = y ^ (β - 3) := by ring
  nlinarith

/-- The full positive first moment is nonnegative for a nonnegative density. -/
theorem bellmanAngularFirstMoment_total_nonneg (f : ℝ → ℝ)
    (hf : ∀ᵐ z ∂volume, 0 ≤ f z) : 0 ≤ ∫ z in Ioi 0, z * f z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hf] with z hz hfz
  simp_all

/-- The first moment tends to zero at the angular origin. -/
theorem bellmanAngularFirstMoment_tendsto_zero (f : ℝ → ℝ)
    (hf : LocallyIntegrable f volume) :
    Tendsto (bellmanAngularFirstMoment f) (𝓝 0) (𝓝 0) := by
  have hi : LocallyIntegrable (fun z => z * f z) volume := by
    simpa using bellman_polynomial_locallyIntegrable f hf 1
  change Tendsto (fun y => ∫ z in 0..y, z * f z) (𝓝 0) (𝓝 0)
  simpa using (bellman_lebesguePrimitive_continuous _ hi).tendsto 0

/-- On the negative side minus the second moment is bounded by minus y times the first moment. -/
theorem bellmanAngularSecondMoment_negative_bound {f : ℝ → ℝ}
    (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z)
    {y : ℝ} (hy : y ≤ 0) :
    -bellmanAngularSecondMoment f y ≤ -y * bellmanAngularFirstMoment f y := by
  rw [bellmanAngularSecondMoment, bellmanAngularFirstMoment,
    intervalIntegral.integral_symm ,
    intervalIntegral.integral_symm (b := 0), neg_neg]
  have he : -y * (-(∫ z in y..0, z * f z)) = ∫ z in y..0, y * (z * f z) := by
    simp
  rw [he]
  have hfirst : IntervalIntegrable (fun z => z * f z) volume y 0 := by
    simpa using bellmanAngularMoment_intervalIntegrable hi y 0 1
  apply intervalIntegral.integral_mono_ae_restrict hy
    (bellmanAngularMoment_intervalIntegrable hi y 0 2) (hfirst.const_mul y)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hf] with z hz
  intro hzy
  nlinarith [mul_nonneg (sub_nonneg.mpr hzy.1) (mul_nonneg (neg_nonneg.mpr hzy.2) hz)]

/-- The second moment divided by its endpoint is bounded in norm by the first moment. -/
theorem bellmanAngularSecondMoment_div_norm_le {f : ℝ → ℝ}
    (hi : LocallyIntegrable f volume) (hf : ∀ᵐ z ∂volume, 0 ≤ f z) (y : ℝ) :
    ‖bellmanAngularSecondMoment f y / y‖ ≤ bellmanAngularFirstMoment f y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hb := bellmanAngularSecondMoment_negative_bound hi hf hy.le
    -- The oriented second moment is nonpositive on the negative half-line.
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg_of_nonpos (by
        rw [bellmanAngularSecondMoment, intervalIntegral.integral_symm]
        apply neg_nonpos.mpr
        apply intervalIntegral.integral_nonneg_of_ae hy.le
        filter_upwards [hf] with z hz
        positivity) hy.le)]
    apply (div_le_iff_of_neg hy).mpr
    linarith
  · subst y
    simp only [div_zero, norm_zero, bellmanAngularFirstMoment, intervalIntegral.integral_same]
    exact le_rfl
  · have hb := bellmanAngularSecondMoment_le hi hf hy.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (bellmanAngularSecondMoment_nonneg hf hy.le) hy.le)]
    exact (div_le_iff₀ hy).mpr (by linarith)

/-- At degree at least three, finite tails force the positive angular density and origin flux
to vanish. -/
theorem angular_positive_vanishes (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y))
    (he : ∀ y , h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y | 2 < |y|} volume) :
    h 0 = 0 ∧ J 0 = 0 ∧ (∀ᵐ y ∂volume.restrict (Ioi 0), f y = 0) := by
  have hf := hd.2.2.1
  have hn := hd.2.2.2.1
  have hac := hd.2.2.2.2.1
  have hcomp := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)
  have hh := bellmanAngularDensity_nonneg hac hn (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1))
  -- Actual angular densities of degree at least three satisfy the source positive-tail limit.
  obtain ⟨L, _, hI, _, hj, hlower⟩ : ∃ L , 0 ≤ L ∧ Tendsto (bellmanAngularFirstMoment f) atTop (𝓝 L) ∧
          Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) ∧
          J 0 = ((β - 2) / 3) * L ∧ ∀ y , 0 < y → h 0 ≤ h y := by
      have hi := bellmanAngularFirstMoment_integrable β f h J hβ hd.2.2.1 hd.2.2.2.1 (bellmanAngularDensity_nonneg hd.right.right.right.right.left hd.right.right.right.left (Eventually.mono hd.right.right.right.right.right.right.left fun x hx => hx.left)) he
      let L := ∫ z in Ioi 0, z * f z
      have hI := bellmanAngularFirstMoment_tendsto f hi
      -- Finite positive first moment forces the second moment divided by y to vanish.
      have bellmanAngularSecondMoment_div_tendsto : Tendsto (fun y => bellmanAngularSecondMoment f y / y) atTop (𝓝 0) := by
        let G := fun y => (Iic y).indicator (fun z => (z / y) * (z * f z))
        have hmeas : ∀ᶠ y in atTop,
            AEStronglyMeasurable (G y) (volume.restrict (Ioi 0)) := by
          apply Eventually.of_forall
          intro y
          exact ((measurable_id.div_const y).aestronglyMeasurable.mul
            hi.aestronglyMeasurable).indicator measurableSet_Iic
        have hbound : ∀ᶠ y in atTop, ∀ᵐ z ∂volume.restrict (Ioi 0),
            ‖G y z‖ ≤ ‖z * f z‖ := by
          filter_upwards [eventually_ge_atTop 1] with y hy
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
          by_cases hzy : z ≤ y
          · rw [show G y z = (z / y) * (z * f z) from indicator_of_mem (show z ∈ Iic y from hzy) _]
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hz.le (by linarith))]
            apply mul_le_of_le_one_left (norm_nonneg _)
            exact (div_le_one (by linarith)).mpr hzy
          · rw [show G y z = 0 from indicator_of_notMem (show z ∉ Iic y from hzy) _]
            simpa using norm_nonneg (z * f z)
        have hlim : ∀ᵐ z ∂volume.restrict (Ioi 0),
            Tendsto (fun y => G y z) atTop (𝓝 0) := by
          apply ae_of_all
          intro z
          have he : (fun y => G y z) =ᶠ[atTop] (fun y => (z / y) * (z * f z)) := by
            filter_upwards [eventually_ge_atTop z] with y hy
            exact indicator_of_mem (show z ∈ Iic y from hy) _
          have hr : Tendsto (fun y : ℝ => z / y) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_id
          have ht := hr.mul_const (z * f z)
          simpa using ht.congr' he.symm
        have ht := tendsto_integral_filter_of_dominated_convergence
          (fun z => ‖z * f z‖) hmeas hbound hi.norm hlim
        simp at ht
        apply ht.congr'
        filter_upwards [eventually_ge_atTop 1] with y hy
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          show Iic y ∩ Ioi (0 : ℝ) = Ioc 0 y from
            Set.ext (fun z => by grind),
          bellmanAngularSecondMoment, intervalIntegral.integral_of_le (by linarith)]
        rw [← integral_div]
        grind
      have hM := bellmanAngularSecondMoment_div_tendsto
      have h0 : Tendsto (fun y : ℝ => h 0 / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hdiv : Tendsto (fun y => h y / y) atTop (𝓝 (J 0 - ((β - 2) / 3) * L)) := by
        have ht := ((h0.add (tendsto_const_nhds (x := J 0))).sub
          (hI.const_mul ((β - 2) / 3))).add (hM.const_mul ((β - 3) / 3))
        simp at ht
        apply ht.congr'
        filter_upwards [eventually_gt_atTop 0] with y hy
        grind
      have hlower : 0 ≤ J 0 - ((β - 2) / 3) * L := by
        apply ge_of_tendsto hdiv
        filter_upwards [eventually_ge_atTop 0] with y hy
        exact div_nonneg ((bellmanAngularDensity_nonneg hd.right.right.right.right.left hd.right.right.right.left (Eventually.mono hd.right.right.right.right.right.right.left fun x hx => hx.left)) y) hy
      have hz : J 0 - ((β - 2) / 3) * L = 0 := by
        by_contra hne
        exact bellmanAngularTail_no_positive_linear_limit R β hR hβ f h htail (Eventually.mono hd.right.right.right.right.right.right.left fun x hx => hx.right) _ (lt_of_le_of_ne hlower (Ne.symm hne)) hdiv
      have hj : J 0 = ((β - 2) / 3) * L := by linarith
      refine ⟨L, bellmanAngularFirstMoment_total_nonneg f hd.2.2.2.1, hI, hM, hj, ?_⟩
      intro y hy
      have hIy : bellmanAngularFirstMoment f y ≤ L := by
        rw [bellmanAngularFirstMoment, intervalIntegral.integral_of_le hy.le]
        apply setIntegral_mono_set hi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hd.2.2.2.1] with z hz hnz
          exact mul_nonneg hz.le hnz
        · exact Eventually.of_forall (fun z hz => hz.1)
      have hMy := bellmanAngularSecondMoment_nonneg hd.2.2.2.1 hy.le
      rw [he y, hj]
      have hc : 0 ≤ (β - 2) / 3 := by linarith
      have hp := mul_nonneg (mul_nonneg hc hy.le) (sub_nonneg.mpr hIy)
      nlinarith
  -- A nonnegative angular density bounded below by its value at zero must vanish there.
  have bellmanAngularDensity_zero_at_origin : h 0 = 0 := by
    by_contra hn
    have hRp : 0 < R := by linarith
    apply bellmanAngularTail_not_power_lower_bound f β 2 (h 0 / R) (β - 4)
      htail le_rfl (div_pos (lt_of_le_of_ne (hh 0) (Ne.symm hn)) hRp) (by linarith)
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hcomp] with y hy hc
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hRp).mpr (by simpa [mul_comm] using (hlower y (by grind)).trans hc)) (Real.rpow_nonneg (by grind) _)
  have h0 := bellmanAngularDensity_zero_at_origin
  -- Nonnegativity on both sides and the integrated identity force the flux at zero to vanish.
  have bellmanAngularFlux_zero_at_origin : J 0 = 0 := by
    have ht : Tendsto (fun y => J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y +
        ((β - 3) / 3) * (bellmanAngularSecondMoment f y / y)) (𝓝 0) (𝓝 (J 0)) := by
      -- The normalized second moment tends to zero at the origin without pointwise regularity of
      -- f.
      have bellmanAngularSecondMoment_div_tendsto_zero : Tendsto (fun y => bellmanAngularSecondMoment f y / y) (𝓝 0) (𝓝 0) := by
        apply squeeze_zero_norm
          (bellmanAngularSecondMoment_div_norm_le hf hn)
          (bellmanAngularFirstMoment_tendsto_zero f hf)
      simpa using
        (tendsto_const_nhds.sub ((bellmanAngularFirstMoment_tendsto_zero f hf).const_mul ((β - 2) / 3))).add
          ((bellmanAngularSecondMoment_div_tendsto_zero).const_mul ((β - 3) / 3))
    have heq (y : ℝ) (hy : y ≠ 0) : h y / y =
        J 0 - ((β - 2) / 3) * bellmanAngularFirstMoment f y +
          ((β - 3) / 3) * (bellmanAngularSecondMoment f y / y) := by
      grind
    have hp : 0 ≤ J 0 := by
      apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← heq y hy.ne']
      exact div_nonneg (hh y) hy.le
    have hm : J 0 ≤ 0 := by
      apply le_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ))))
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← heq y hy.ne]
      exact div_nonpos_of_nonneg_of_nonpos (hh y) hy.le
    linarith
  have hj0 := bellmanAngularFlux_zero_at_origin
  have hL0 : L = 0 := by
    have hc : 0 < (β - 2) / 3 := by linarith
    grind
  have hi := bellmanAngularFirstMoment_integrable β f h J hβ hf hn hh he
  have htotal : (∫ z in Ioi 0, z * f z) = 0 := by
    have heq := tendsto_nhds_unique hI (bellmanAngularFirstMoment_tendsto f hi)
    linarith
  have hzn : ∀ᵐ z ∂volume.restrict (Ioi 0), 0 ≤ z * f z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hn] with z hz hnz
    exact mul_nonneg hz.le hnz
  have hz := (integral_eq_zero_iff_of_nonneg_ae hzn hi).mp htotal
  have hfzero : ∀ᵐ z ∂volume.restrict (Ioi 0), f z = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with z hz hpos
    exact (mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hhzero : h =ᵐ[volume.restrict (Ioi 0)] (fun _ => 0) := by
    filter_upwards [hfzero, ae_restrict_of_ae hcomp] with z hz hc
    rw [hz, mul_zero] at hc
    exact le_antisymm hc (hh z)
  have heq := Measure.eqOn_open_of_ae_eq hhzero isOpen_Ioi
    (bellman_locallyAC_continuous hac).continuousOn continuous_const.continuousOn
  tauto

/-- Reflection preserves the two-sided density-tail integrability condition. -/
theorem bellmanAngularTail_reflect (β : ℝ) (f : ℝ → ℝ)
    (ht : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume) :
    IntegrableOn (fun y => f (-y) * |y| ^ (β - 4)) {y : ℝ | 2 < |y|} volume := by
  have hi := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr ht
  have he : (fun y : ℝ => -y) ⁻¹' {y : ℝ | 2 < |y|} = {y : ℝ | 2 < |y|} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, abs_neg]
  rw [he] at hi
  apply hi.congr_fun _ (by measurability)
  intro y _
  change f (-y) * |-y| ^ (β - 4) = f (-y) * |y| ^ (β - 4)
  rw [abs_neg]

/-- The integrated angular identity gives the source negative linear lower bound. -/
theorem bellmanAngularDensity_negative_lower (β : ℝ) (f h J : ℝ → ℝ)
    (hβ : 3 ≤ β) (hf : LocallyIntegrable f volume) (hn : ∀ᵐ z ∂volume, 0 ≤ f z)
    (h0 : h 0 = 0) (hj0 : J 0 = 0)
    (he : ∀ y , h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (y : ℝ) (hy : y ≤ 0) :
    (-y / 3) * bellmanAngularFirstMoment f y ≤ h y := by
  have hb := bellmanAngularSecondMoment_negative_bound hf hn hy
  rw [he y, h0]
  nlinarith

/-- A vanishing first moment on the negative half-line forces its density to vanish there. -/
theorem bellmanAngularDensity_negative_zero (f : ℝ → ℝ)
    (hf : LocallyIntegrable f volume)
    (hz : ∀ y , y < 0 → bellmanAngularFirstMoment f y = 0) :
    ∀ᵐ y ∂volume.restrict (Iio 0), f y = 0 := by
  have hi : LocallyIntegrable (fun z => z * f z) volume := by
    simpa using bellman_polynomial_locallyIntegrable f hf 1
  filter_upwards [ae_restrict_of_ae (_root_.LocallyIntegrable.ae_hasDerivAt_integral hi), ae_restrict_mem measurableSet_Iio] with y hdy hy
  have he : bellmanAngularFirstMoment f =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [isOpen_Iio.mem_nhds hy] with z hz'
    grind
  have heder := he.deriv_eq
  rw [deriv_const] at heder
  have hder : deriv (bellmanAngularFirstMoment f) y = y * f y := (hdy 0).deriv
  grind

/-- At degree at least three every angular pair with actual densities and finite tails
vanishes. -/
theorem bellmanAngularMeasures_eq_zero (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (F H : Measure ℝ) (f h J : ℝ → ℝ)
    (hd :
    F = volume.withDensity (fun y => ENNReal.ofReal (f y)) ∧
    H = volume.withDensity (fun y => ENNReal.ofReal (h y)) ∧
    LocallyIntegrable f volume ∧ (∀ᵐ y ∂volume, 0 ≤ f y) ∧
    (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval h a b) ∧
    (∀ a b , a ≤ b → AbsolutelyContinuousOnInterval J a b) ∧
    (∀ᵐ y ∂volume, f y ≤ h y ∧ h y ≤ R * f y) ∧
    (∀ᵐ y ∂volume, deriv h y = J y - y ^ 2 * f y / 3) ∧
    (∀ᵐ y ∂volume, deriv J y = -(β - 2) / 3 * y * f y))
    (he : ∀ y , h y = h 0 + J 0 * y - ((β - 2) / 3) * y *
      bellmanAngularFirstMoment f y + ((β - 3) / 3) * bellmanAngularSecondMoment f y)
    (htail : IntegrableOn (fun y => f y * |y| ^ (β - 4)) {y | 2 < |y|} volume) :
    F = 0 ∧ H = 0 := by
  obtain ⟨h0, hj0, hpos⟩ := angular_positive_vanishes R β hR hβ F H f h J hd he htail
  have hf := hd.2.2.1
  have hn := hd.2.2.2.1
  have hcomp := hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.2)
  have hfn : ∀ᵐ y ∂volume, f y = 0 := by
    -- Finite tails force every negative first moment to vanish once the value and flux at zero
    -- vanish.
    filter_upwards [((ae_restrict_iff' measurableSet_Ioi).mp hpos), ((ae_restrict_iff' measurableSet_Iio).mp (bellmanAngularDensity_negative_zero f hf (by
        intro a ha
        by_contra hne
        -- The oriented first moment stays nonnegative on the negative half-line.
        have hIp := lt_of_le_of_ne (by
            rw [bellmanAngularFirstMoment, intervalIntegral.integral_of_ge ha.le]
            apply neg_nonneg.mpr
            apply integral_nonpos_of_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with z hz hfz
            exact mul_nonpos_of_nonpos_of_nonneg hz.2 hfz) (Ne.symm hne)
        have hRp : 0 < R := by linarith
        let b := max 2 (-a)
        have hc : 0 < bellmanAngularFirstMoment f a / (3 * R) := div_pos hIp (by positivity)
        apply bellmanAngularTail_not_power_lower_bound (fun y => f (-y)) β b
          (bellmanAngularFirstMoment f a / (3 * R)) (β - 3)
          (bellmanAngularTail_reflect β f htail) (le_max_left _ _) hc (by linarith)
        -- An almost everywhere comparison on the real line holds after reflection.
        filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae ((Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hcomp)] with y hy hcy
        have hyp : 0 < y := by grind
        -- The negative first moment grows as the endpoint moves to the left.
        have bellmanAngularFirstMoment_negative_mono : bellmanAngularFirstMoment f a ≤ bellmanAngularFirstMoment f (-y) := by
          have hi (u v : ℝ) : IntervalIntegrable (fun z => z * f z) volume u v := by
            simpa using bellmanAngularMoment_intervalIntegrable hf u v 1
          have he := intervalIntegral.integral_add_adjacent_intervals (hi (-y) a) (hi a 0)
          have hnon : (∫ z in (-y)..a, z * f z) ≤ 0 := by
            rw [intervalIntegral.integral_of_le (by grind)]
            apply integral_nonpos_of_ae
            filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with z hz hfz
            exact mul_nonpos_of_nonpos_of_nonneg (hz.2.trans ha.le) hfz
          rw [bellmanAngularFirstMoment, bellmanAngularFirstMoment,
            intervalIntegral.integral_symm ,
            intervalIntegral.integral_symm (b := 0)]
          linarith
        have hm := bellmanAngularFirstMoment_negative_mono
        have hl := bellmanAngularDensity_negative_lower β f h J hβ hf hn h0 hj0 he (-y)
          (by linarith)
        have hfy : (bellmanAngularFirstMoment f a / (3 * R)) * y ≤ f (-y) := by
          have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ y / 3)
          simp at hl
          apply le_of_mul_le_mul_left _ hRp
          have heq : R * ((bellmanAngularFirstMoment f a / (3 * R)) * y) =
              (y / 3) * bellmanAngularFirstMoment f a := by field_simp
          linarith
        have hm := mul_le_mul_of_nonneg_right hfy (Real.rpow_nonneg hyp.le (β - 4))
        have hp : y * y ^ (β - 4) = y ^ (β - 3) := by
          calc
            y * y ^ (β - 4) = y ^ 1 * y ^ (β - 4) := by simp
            _ = _ := (Real.rpow_add hyp _ _).symm
            _ = y ^ (β - 3) := by ring
        nlinarith))), (Measure.ae_ne volume 0)] with y hypos hyneg hyne
    grind
  have hh := bellmanAngularDensity_nonneg hd.2.2.2.2.1 hn
    (hd.2.2.2.2.2.2.1.mono (fun _ hx => hx.1))
  have hhn : ∀ᵐ y ∂volume, h y = 0 := by
    filter_upwards [hfn, hcomp] with y hy hc
    grind
  constructor
  · rw [hd.1]
    calc
      _ = volume.withDensity (fun _ => 0) := by
        apply withDensity_congr_ae
        filter_upwards [hfn] with y hy
        rw [hy, ENNReal.ofReal_zero]
      _ = 0 := withDensity_zero
  · rw [hd.2.1]
    calc
      _ = volume.withDensity (fun _ => 0) := by
        apply withDensity_congr_ae
        filter_upwards [hhn] with y hy
        rw [hy, ENNReal.ofReal_zero]
      _ = 0 := withDensity_zero

/-- A homogeneous stationary pair of degree at least three has no mass on positive position. -/
theorem bellmanAdjointPair_positive_position_zero (R β : ℝ) (hR : 1 ≤ R) (hβ : 3 ≤ β)
    (μ η : Measure BellmanPuncturedPlane) (hp : IsBellmanAdjointPair 1 R β μ η) :
    μ {q | 0 < q.val.1} = 0 ∧ η {q | 0 < q.val.1} = 0 := by
  obtain ⟨F, H, f, h, J, hrep, hd, ht⟩ := exists_angular_densities_tail R β hR μ η hp
  obtain ⟨hF, hH⟩ := bellmanAngularMeasures_eq_zero R β hR hβ F H f h J hd (angular_integrated R β F H f h J hd) ht
  have hμ : μ.restrict {q | 0 < q.val.1} = 0 := by
    rw [hrep.1, hF, bellmanAngularRep, Measure.prod_zero, Measure.map_zero]
  have hη : η.restrict {q | 0 < q.val.1} = 0 := by
    grind
  constructor
  · simpa using
      congrArg (fun ν => ν univ) hμ
  · simpa using
      congrArg (fun ν => ν univ) hη

/-- Multiplication by position has the literal product-rule jet. -/
theorem bellman_position_mul_fderiv (g : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (q e : ℝ × ℝ) :
    fderiv ℝ (fun z => z.1 * g z) q e = q.1 * fderiv ℝ g q e + e.1 * g q := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).smul
    (hg.differentiable (by simp) q).hasFDerivAt
  change HasFDerivAt (fun z => z.1 * g z) _ q at hd
  rw [hd.fderiv]
  change q.1 * fderiv ℝ g q e + e.1 * g q = _
  rfl

/-- The second velocity jet retains the normal position factor. -/
theorem bellman_position_mul_second_velocity (g : ℝ × ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1)) q (0, 1) =
      q.1 * fderiv ℝ (fun z => fderiv ℝ g z (0, 1)) q (0, 1) := by
  have he : (fun z => fderiv ℝ (fun w => w.1 * g w) z (0, 1)) =
      (fun z => z.1 * fderiv ℝ g z (0, 1)) := by
    funext z
    rw [bellman_position_mul_fderiv g hg z (0, 1)]
    simp only [zero_mul, add_zero]
  rw [he, bellman_position_mul_fderiv _ (bellman_contDiff_direction hg (0, 1))]
  simp only [zero_mul, add_zero]

/-- A normal-factor test isolates the nonnegative velocity-weighted first measure on the axis. -/
theorem bellman_axis_velocity_test_zero (μ η : Measure BellmanPuncturedPlane)
    (hstationary : IsBellmanStationaryAdjointPair μ η)
    (haxisμ : μ {q | q.val.1 ≠ 0} = 0) (haxisη : η {q | q.val.1 ≠ 0} = 0)
    (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ {q | q ≠ (0, 0)}) :
    (∫ q , q.val.2 ^ 2 * χ q.val ∂μ) = 0 := by
  let g := fun q => q.2 * χ q
  let φ := fun q => q.1 * g q
  have hg := contDiff_snd.mul hχ
  have he := hstationary φ (contDiff_fst.mul hg) (hc.mul_left).mul_left (tsupport_mul_subset_right.trans (tsupport_mul_subset_right.trans hs))
  have h1 : (∫ q ,
      q.val.2 * fderiv ℝ φ q.val (1, 0) ∂μ) =
      ∫ q , q.val.2 ^ 2 * χ q.val ∂μ := by
    apply integral_congr_ae
    filter_upwards [(by assumption)] with q hq
    rw [bellman_position_mul_fderiv g hg, hq]
    ring
  have h2 : (∫ q ,
      fderiv ℝ (fun z => fderiv ℝ φ z (0, 1)) q.val (0, 1) ∂η) = 0 := by
    calc
      _ = ∫ _q , 0 ∂η := by
        apply integral_congr_ae
        filter_upwards [(by assumption)] with q hq
        rw [bellman_position_mul_second_velocity g hg, hq, zero_mul]
      _ = 0 := integral_zero _ _
  linarith

/-- Every degree of a genuine normalized stationary homogeneous Radon pair is below three. -/
theorem admissible_degree_lt_three (R : ℝ) (hR : 1 ≤ R) (β : ℝ)
    (hβ : β ∈ bellmanAdmissibleDegrees R) : β < 3 := by
  by_contra hn
  have hge : 3 ≤ β := le_of_not_gt hn
  obtain ⟨μ, η, hp⟩ := (mem_bellmanAdmissibleDegrees_iff R β).mp hβ
  -- A genuine stationary homogeneous pair of degree at least three is supported on the
  -- position axis.
  have adjoint_vanishes_off_position_axis : μ {q | q.val.1 ≠ 0} = 0 ∧ η {q | q.val.1 ≠ 0} = 0 := by
    have hpos := bellmanAdjointPair_positive_position_zero R β hR hge μ η hp
    have hneg := bellmanAdjointPair_positive_position_zero R β hR hge
      (Measure.map bellmanReflection μ) (Measure.map bellmanReflection η) hp.reflect
    have hm : MeasurableSet {q : BellmanPuncturedPlane | 0 < q.val.1} := by measurability
    rw [Measure.map_apply bellmanReflection.measurable hm,
      Measure.map_apply bellmanReflection.measurable hm] at hneg
    have he : bellmanReflection ⁻¹' {q : BellmanPuncturedPlane | 0 < q.val.1} =
        {q : BellmanPuncturedPlane | q.val.1 < 0} := by
      ext q
      change (0 < -q.val.1) ↔ q.val.1 < 0
      exact neg_pos
    rw [he] at hneg
    have hunion : {q : BellmanPuncturedPlane | q.val.1 ≠ 0} =
        {q | 0 < q.val.1} ∪ {q | q.val.1 < 0} := by
      ext q
      simp only [mem_ofPred_eq, mem_union]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim LT.lt.ne' LT.lt.ne⟩
    rw [hunion]
    exact ⟨measure_union_null hpos.1 hneg.1, measure_union_null hpos.2 hneg.2⟩
  have haxis := adjoint_vanishes_off_position_axis
  have hlo : μ ≤ η := by
    simpa only [ENNReal.ofReal_one, one_smul] using hp.2.2.2.1
  -- Axis-supported stationarity and ellipticity force both measures to vanish on the punctured
  -- plane.
  obtain ⟨hμ, _⟩ : μ = 0 ∧ η = 0 := by
    let := hp.1.1
    let := hp.1.2
    -- Ellipticity passes zero off-axis mass from the first measure to the second.
    have bellman_axis_support_comparison : η {q | q.val.1 ≠ 0} = 0 := by
      have he := hp.2.2.2.2.1 {q | q.val.1 ≠ 0}
      simp_all
    have hηaxis := bellman_axis_support_comparison
    have hzero : μ = 0 := by
      apply Measure.support_eq_empty_iff.mp
      rw [eq_empty_iff_forall_notMem]
      intro q
      by_cases hqx : q.val.1 = 0
      · have hqv : q.val.2 ≠ 0 := by
          intro hv
          apply q.property
          exact Prod.ext hqx hv
        have ho : IsOpen {p : ℝ × ℝ | p ≠ (0, 0)} := isClosed_singleton.isOpen_compl
        obtain ⟨χ, hsχ, hcχ, hχ, hrχ, hχq⟩ :=
          exists_contDiff_tsupport_subset (ho.mem_nhds q.property)
        let w := fun p => p.2 ^ 2 * χ p
        have hw := (continuous_snd.pow 2).mul hχ.continuous
        have hcw : HasCompactSupport w := hcχ.mul_left
        have hsw : tsupport w ⊆ {p : ℝ × ℝ | p ≠ (0, 0)} :=
          tsupport_mul_subset_right.trans hsχ
        have hcwP :=
          bellman_test_compact_subtype hcw hsw
        have hi : Integrable (fun p : BellmanPuncturedPlane => w p.val) μ :=
          (hw.comp continuous_subtype_val).integrable_of_hasCompactSupport hcwP
        have hn : ∀ᵐ p ∂μ, 0 ≤ w p.val := by
          apply ae_of_all
          intro p
          exact mul_nonneg (sq_nonneg p.val.2) (hrχ ⟨p.val, rfl⟩).1
        have hz :=
          bellman_axis_velocity_test_zero μ η hp.2.2.2.2.2.1 haxis.1 hηaxis χ hχ hcχ hsχ
        have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
        let U : Set BellmanPuncturedPlane := {p | w p.val ≠ 0}
        have hU : IsOpen U := isOpen_ne_fun (hw.comp continuous_subtype_val) continuous_const
        have hqU : q ∈ U := by
          change q.val.2 ^ 2 * χ q.val ≠ 0
          rw [hχq, mul_one]
          exact pow_ne_zero 2 hqv
        have hμU : μ U = 0 := by
          have ha' := ha
          exact ae_iff.mp ha'
        exact Measure.notMem_support_iff_exists.mpr ⟨U, hU.mem_nhds hqU, hμU⟩
      · have ho : IsOpen {p : BellmanPuncturedPlane | p.val.1 ≠ 0} :=
          isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const
        exact Measure.notMem_support_iff_exists.mpr
          ⟨{p | p.val.1 ≠ 0}, ho.mem_nhds hqx, haxis.1⟩
    refine ⟨hzero, le_antisymm ?_ bot_le⟩
    simpa only [hzero, smul_zero] using hp.2.2.2.2.1
  exact hp.left_ne_zero hμ

/-- Well-definedness: the supremum is a unique real least upper bound.
Nonemptiness and boundedness are proof steps, never additional hypotheses. -/
theorem existsUnique_bellmanAdjointExponent (ratio : ℝ) (hRatio : 1 ≤ ratio) :
    ∃! β : ℝ, IsLUB (bellmanAdmissibleDegrees ratio) β := by
  -- Proof of the existence and uniqueness of the real least upper bound.
  have hn : (bellmanAdmissibleDegrees ratio).Nonempty :=
    ⟨2, two_mem_bellmanAdmissibleDegrees ratio hRatio⟩
  have hb : BddAbove (bellmanAdmissibleDegrees ratio) :=
    ⟨3, fun β hβ => (admissible_degree_lt_three ratio hRatio β hβ).le⟩
  have hsup := isLUB_csSup hn hb
  exact ⟨sSup (bellmanAdmissibleDegrees ratio), hsup, fun _ h => h.unique hsup⟩

/-- Full characteristic property and uniqueness of the same chosen real exponent.
This does not assert that the supremal degree is attained by an admissible pair. -/
theorem bellmanAdjointExponent_characterization (ratio : ℝ) (hRatio : 1 ≤ ratio) :
    IsLUB (bellmanAdmissibleDegrees ratio) (bellmanAdjointExponent ratio) ∧
      ∀ β : ℝ, IsLUB (bellmanAdmissibleDegrees ratio) β →
        β = bellmanAdjointExponent ratio := by
  obtain ⟨β, hβ, huniq⟩ := existsUnique_bellmanAdjointExponent ratio hRatio
  have h : bellmanAdjointExponent ratio = β := hβ.csSup_eq hβ.nonempty
  rw [h]
  exact ⟨hβ, huniq⟩

/-- Degree two provides the lower bound for the chosen exponent. -/
theorem bellmanAdjointExponent_two_le (R : ℝ) (hR : 1 ≤ R) :
    2 ≤ bellmanAdjointExponent R :=
  (bellmanAdjointExponent_characterization R hR).1.1
    (two_mem_bellmanAdmissibleDegrees R hR)

/-- The polynomial whose sixth root is the source gauge. -/
def bellmanGaugePower (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 6

/-- The source gauge, with homogeneous dimension four. -/
def bellmanGauge (q : ℝ × ℝ) : ℝ := bellmanGaugePower q ^ (1 / 6 : ℝ)

/-- The unit sphere of the source gauge. -/
abbrev BellmanSphere := {q // bellmanGauge q = 1}

/-- The gauge polynomial is continuous. -/
theorem bellmanGaugePower_continuous : Continuous bellmanGaugePower := (continuous_fst.pow 2).add (continuous_snd.pow 6)

/-- The source gauge is continuous, including at the origin. -/
theorem bellmanGauge_continuous : Continuous bellmanGauge := (Real.continuous_rpow_const (by norm_num)).comp
    bellmanGaugePower_continuous

/-- The gauge polynomial is nonnegative. -/
theorem bellmanGaugePower_nonneg (q : ℝ × ℝ) : 0 ≤ bellmanGaugePower q := add_nonneg (sq_nonneg q.1) (Even.pow_nonneg (by decide) q.2)

/-- Raising the gauge to the sixth power recovers its polynomial. -/
theorem bellmanGauge_pow_six (q : ℝ × ℝ) :
    bellmanGauge q ^ 6 = bellmanGaugePower q := by
  simpa [bellmanGauge, one_div] using
    Real.rpow_inv_natCast_pow (bellmanGaugePower_nonneg q) (by decide : (6 : ℕ) ≠ 0)

/-- The source sphere is a compact subset of the literal product plane. -/
theorem bellmanSphere_isCompact : IsCompact {q | bellmanGauge q = 1} := by
  apply ((isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))).of_isClosed_subset (isClosed_eq bellmanGauge_continuous continuous_const)
  intro q hq
  have hp : q.1 ^ 2 + q.2 ^ 6 = 1 := by
    have h := bellmanGauge_pow_six q
    rw [hq] at h
    simpa [one_pow, bellmanGaugePower] using h.symm
  have hx : q.1 ^ 2 ≤ 1 := by
    nlinarith only [hp, Even.pow_nonneg (by decide : Even 6) q.2]
  have hv : q.2 ^ 6 ≤ 1 := by nlinarith
  have hv2 : q.2 ^ 2 ≤ 1 := by
    by_contra h
    have ht : 1 < (q.2 ^ 2) ^ 3 := one_lt_pow₀ (lt_of_not_ge h) (by decide)
    grind
  exact ⟨⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩⟩

/-- The anisotropic unit sphere carries its proved compact topology. -/
instance : CompactSpace BellmanSphere :=
  isCompact_iff_compactSpace.mp bellmanSphere_isCompact

/-- Vague convergence tests every continuous function of compact support on the actual carrier. -/
def IsBellmanVagueLimit (mu : ℕ → Measure BellmanPuncturedPlane)
    (nu : Measure BellmanPuncturedPlane) : Prop :=
  ∀ f : BellmanPuncturedPlane → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ q, f q ∂mu n) atTop (𝓝 (∫ q, f q ∂nu))

/-- Finite scalar multiplication preserves the literal Radon conditions. -/
theorem IsBellmanRadon.smul {μ : Measure BellmanPuncturedPlane}
    (hμ : IsBellmanRadon μ) (c : ENNReal) (hc : c ≠ ⊤) : IsBellmanRadon (c • μ) := by
  let := hμ.1
  let := hμ.2
  exact ⟨IsFiniteMeasureOnCompacts.smul μ hc, inferInstance⟩

/-- The source's closed unit annulus on the punctured carrier. -/
def bellmanUnitAnnulus : Set BellmanPuncturedPlane :=
  {q | 1 ≤ bellmanGauge q.val ∧ bellmanGauge q.val ≤ 2}

/-- A compact ambient cutoff away from the origin remains compact on the punctured carrier. -/
theorem bellman_annular_test_compact (chi : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport chi)
    (hs : tsupport chi ⊆ {q | 1 / 2 < bellmanGauge q ∧ bellmanGauge q < 4}) :
    HasCompactSupport (fun q : BellmanPuncturedPlane => chi q.val) := by
  apply bellman_test_compact_subtype hc
  intro q hq he
  have h := (hs hq).1
  rw [he] at h
  norm_num [bellmanGauge, bellmanGaugePower] at h

end KineticAleksandrovChallenge
