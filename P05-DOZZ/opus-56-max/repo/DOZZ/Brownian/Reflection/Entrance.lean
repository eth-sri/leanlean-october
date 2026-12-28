module

public import DOZZ.Brownian.Coupling.RadialTiltDensity
public import DOZZ.Brownian.Coupling.GaussianRadius
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.GFF.AnnularEnergyConvergence
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import DOZZ.GFF.EnergyPositivity
import DOZZ.GFF.Potential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import DOZZ.Statements.Complex.ComplexPolydisc
import DOZZ.GFF.RadialEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Distribution.TestFunction
import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

variable (p : BrownianPath) (θ : ℝ) {ν ν₁ b ν₂ a : ℝ} (V : BrownianTriple) (ν₀ : ℝ) {y : ℝ}
  (n : ℝ≥0) (hν : 0 ≤ ν) (ha : 0 < a) (hν₁ : 0 < ν₁) (hθ : 0 ≤ θ) {t : ℝ≥0} (u : ℝ≥0) (hy : 0 < y)
  (ht : 0 < t)

/-- Every value of a negative conditioned path is nonpositive, almost surely and simultaneously
for all times. -/
theorem isNegativeConditionedBrownianLaw_ae_nonpos {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) : ∀ᵐ p ∂Q, ∀ t , p t ≤ 0 := by
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ, negativeRogersPitmanWienerMeasure,
    negativeRogersPitmanEntranceMeasure, ae_map_iff (measurable_negativeRogersPitmanPath ν).aemeasurable (show IsClosed _ by
      rw [show {p : BrownianPath | ∀ t : ℝ≥0, p t ≤ 0} =
          ⋂ t : ℝ≥0, {p : BrownianPath | p t ≤ 0} by
          ext p
          simp]
      exact isClosed_iInter fun t =>
        isClosed_le (continuous_eval_const t) continuous_const).measurableSet]
  refine ae_of_all _ fun V t => ?_
  simpa [negativeRogersPitmanPath] using   by
      change 0 ≤ ‖rogersPitmanVectorAt ..‖
      positivity 

/-- The elementary bound `sinh x ≤ x e^x`. -/
theorem entranceExp_sinh_le_mul_exp {x : ℝ} : Real.sinh x ≤ x * Real.exp x := by
  have h1  := Real.one_sub_le_exp_neg (2 * x)
  have h3 : Real.exp x * (1 - Real.exp _) ≤ _ * (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.sinh_eq, show Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) by
      rw [← Real.exp_add]
      ring_nf]
  linarith

include hν in
/-- The entrance density has a Gaussian envelope centred at the drifted position. -/
theorem conditionedPositiveEntranceDensity_le_gaussian (t : ℝ) (ht : 0 < t) (hy : 0 ≤ y) :
    conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 *
        Real.exp (-(y - ν * t) ^ 2 / (2 * t)) := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp [conditionedPositiveEntranceDensity]
  · have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
    have hT : 0 < t ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    unfold conditionedPositiveEntranceDensity
    simp only [hν, ht, hy', and_self, ite_true]
    rcases hν.eq_or_lt with rfl | hν'
    · simp only [ite_true, zero_mul, sub_zero]
      rw [Real.rpow_neg ht.le]
      grind
    · simp only [hν'.ne', ite_false]
      have hsinh : Real.sinh (ν * y) / ν ≤ y * Real.exp (ν * y) := by
        rw [div_le_iff₀ hν']
        exact (entranceExp_sinh_le_mul_exp).trans_eq (by ring)
      have hexp : Real.exp (ν * y) * Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2) =
          Real.exp (-(y - ν * t) ^ 2 / (2 * t)) := by
        rw [← Real.exp_add]
        grind
      generalize Real.sqrt _ = K at *
      generalize t ^ (-(3 / 2 : ℝ)) = T at *
      calc _
          = K * T * y * (Real.sinh (ν * y) / ν) *
              Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2) := by ring
        _ ≤ K * T * y * (y * Real.exp (ν * y)) *
              Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2) := by
          gcongr
        _ = K * T * y ^ 2 *
              (Real.exp (ν * y) * Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2)) := by
          ring
        _ = _ := by grind

/-- Maxwell envelope of the entrance density, uniform in the drift. -/
theorem conditionedPositiveEntranceDensity_le_maxwell (t : ℝ) (ht : 0 < t) :
    conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 := by
  by_cases h : 0 ≤ ν ∧ 0 < y
  · exact (conditionedPositiveEntranceDensity_le_gaussian h.1 t ht h.2.le).trans ((mul_le_mul_of_nonneg_left (by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (y - ν * t) ^ 2 / (2 * t) := by positivity
        grind) (by positivity)).trans_eq (mul_one _))
  · rw [show conditionedPositiveEntranceDensity .. = 0 by
        unfold conditionedPositiveEntranceDensity
        grind]
    positivity

/-- The Gamma integral `∫_0^∞ y² e^{-b y} dy = 2 / b³` as a lower integral. -/
theorem entranceExp_lintegral_sq_mul_exp_neg (hb : 0 < b) :
     ∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ 2 * Real.exp (-(b * y)))  =
      ENNReal.ofReal (2 / b ^ 3) := by
  rw [← show ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.exp (-(b * y)) = 2 / b ^ 3 by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := b) (by norm_num) hb
      rw [show Real.Gamma 3 = 2 by simp, show (1 / b) ^ (3 : ℝ) = 1 / b ^ 3 by simp] at h
      rw [show 2 / b ^ 3 = 1 / b ^ 3 * 2 by ring, ← h]
      norm_num,
    ← ofReal_integral_eq_lintegral_ofReal (by
      refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := b)
      (by norm_num) one_pos hb).congr_fun (fun y _ => ?_) measurableSet_Ioi
      simp)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  positivity

include ht

/-- The exponential moment of a negative conditioned path is an integral against the entrance
density over the positive half-line. -/
theorem entranceExp_lintegral_eq_entrance {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) :
     ∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q  =
      ∫⁻ y in Ioi 0, ENNReal.ofReal
        (Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν t y) := by
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ,
    negativeRogersPitmanWienerMeasure_lintegral_eval ν hQ.1 (fun x => ENNReal.ofReal (Real.exp (a * x))) ht (by fun_prop),
    ← lintegral_entranceDensity_Ioi]
  simp [ENNReal.ofReal_mul (Real.exp_nonneg _)]

include ha

/-- One-time exponential moment of the negative conditioned path: decay `t^{-3/2}`, uniformly in
the drift. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) :
     ∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q  ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (2 / a ^ 3) * t ^ (-(3 / 2 : ℝ))) := by
  have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hT : 0 < (t : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  rw [entranceExp_lintegral_eq_entrance ht hQ]
  calc _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(3 / 2 : ℝ)) * (y ^ 2 * Real.exp (-(a * y)))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y _ => ?_
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_mul_of_nonneg_left
                (conditionedPositiveEntranceDensity_le_maxwell (ν := ν) (y := y) t ht) (Real.exp_nonneg _)).trans_eq (by ring)
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(3 / 2 : ℝ))) *
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2 * Real.exp (-(a * y))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_all
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-(3 / 2 : ℝ))) *
        ENNReal.ofReal (2 / a ^ 3) := by rw [entranceExp_lintegral_sq_mul_exp_neg ha]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf

omit ht ha

/-- The same moment never exceeds one. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_one (ha : 0 ≤ a) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) :
     ∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q  ≤ 1 := by
  have  := hQ.2.1
  calc _ ≤ ∫⁻ _, 1 ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [isNegativeConditionedBrownianLaw_ae_nonpos hQ] with p hp
        grind [ENNReal.ofReal_le_one, Real.exp_le_one_iff, mul_nonpos_of_nonneg_of_nonpos]
    _ = 1 := by simp

include hν hy

/-- Below half the drifted position the weighted entrance density is exponentially small. -/
theorem entranceExp_mul_density_le_of_le_half {t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (hyM : y ≤ ν * t / 2) :
    Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * (ν * t / 2) ^ 2 * Real.exp (-(ν ^ 2 * t / 8)) := by
  have h2 : t ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have h4 : Real.exp (-(y - ν * t) ^ 2 / (2 * t)) ≤ Real.exp (-(ν ^ 2 * t / 8)) := by
    apply Real.exp_le_exp.mpr
    have hsq : (ν * t / 2) ^ 2 ≤ (y - ν * t) ^ 2 := by
      nlinarith
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ Real.sqrt (2 / Real.pi) * 1 * (ν * t / 2) ^ 2 * Real.exp (-(ν ^ 2 * t / 8)) := ((mul_le_mul_of_nonneg_left (conditionedPositiveEntranceDensity_le_gaussian hν t (by linarith) hy.le) (Real.exp_nonneg _)).trans (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by simp_all)) (by positivity))).trans ((one_mul _).trans_le (by gcongr))
    _ = _ := by ring

omit hν

/-- Above half the drifted position the weighted entrance density has a Gamma-integrable bound
with an exponential prefactor. -/
theorem entranceExp_mul_density_le_of_ge_half {t : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (hyM : ν * t / 2 ≤ y) :
    Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4)) *
        (y ^ 2 * Real.exp (-( a / 2  * y))) := by
  have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have h2 : t ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have h1 : Real.exp (-(a * y)) ≤ Real.exp (-(a * ν * t / 4)) * Real.exp (-( a / 2  * y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hD : Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 ≤
      Real.sqrt (2 / Real.pi) * y ^ 2 := by
    bound
  exact (mul_le_mul_of_nonneg_left ((conditionedPositiveEntranceDensity_le_maxwell (ν := ν) (y := y) t (by linarith)).trans hD) (Real.exp_nonneg _)).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring))

omit hy

include ha

/-- Splitting the entrance integral at half the drifted position bounds the exponential moment by a
polynomial-times-Gaussian term and an exponentially decaying Gamma term. -/
theorem entranceExp_exp_eval_le_split (hν : 0 < ν) {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (ht : 1 ≤ (t : ℝ)) :
     ∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q  ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (ν * t / 2) ^ 3 *
          Real.exp (-(ν ^ 2 * t / 8))) +
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4)) *
          (16 / a ^ 3)) := by
  have hMpos : 0 < ν * t / 2 := by positivity
  rw [entranceExp_lintegral_eq_entrance  (by
      have h : (0 : ℝ) < t := by linarith
      assumption) hQ,
    ← Ioc_union_Ioi_eq_Ioi hMpos.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine add_le_add ?_ ?_
  · calc _ ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (ν * t / 2) ^ 2 *
            Real.exp (-(ν ^ 2 * t / 8))) * ENNReal.ofReal (ν * t / 2) := (setLIntegral_mono' measurableSet_Ioc fun y hy =>
            ENNReal.ofReal_le_ofReal
              (entranceExp_mul_density_le_of_le_half hν.le hy.1 ha.le ht hy.2)).trans_eq (by simp)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf
  · calc _ ≤ ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4))) *
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2 * Real.exp (-( a / 2  * y))) := ((setLIntegral_mono' measurableSet_Ioi fun y hy =>
ENNReal.ofReal_le_ofReal
(entranceExp_mul_density_le_of_ge_half (hMpos.trans hy) ha.le ht (le_of_lt hy))).trans (lintegral_mono_set (Ioi_subset_Ioi hMpos.le))).trans_eq (by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
            rw [ENNReal.ofReal_mul (by positivity)])
      _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4))) *
          ENNReal.ofReal (2 / (a / 2) ^ 3) := by
        grind [entranceExp_lintegral_sq_mul_exp_neg]
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        ring_nf

include hν₁

/-- The two terms of the split bound are dominated by two exponentials, uniformly for drifts in
`[ν₁, ν₂]` and times `n ≥ 1`. -/
theorem entranceExp_split_terms_le {K n ε ρ : ℝ} (hK : 0 ≤ K) (hε : ε = ν₁ ^ 2 / 16) (hρ : ρ = a * ν₁ / 4) (h1 : ν₁ ≤ ν) (h2 : ν ≤ ν₂) (hn : 1 ≤ n) :
    K * (ν * n / 2) ^ 3 * Real.exp (-(ν ^ 2 * n / 8)) +
        K * Real.exp (-(a * ν * n / 4)) * (16 / a ^ 3) ≤
      K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) * Real.exp (-(ε * n)) +
        K * (16 / a ^ 3) * Real.exp (-(ρ * n)) := by
  have hν0  := lt_of_lt_of_le hν₁ h1
  have hn0 : 0 ≤ n := by linarith
  refine add_le_add ?_ ?_
  · have e1 : ν * n / 2 ≤ |ν₂| * n / 2 := by
      have h  := h2.trans (le_abs_self ν₂)
      gcongr
    have e3 : Real.exp (-(ν ^ 2 * n / 8)) ≤ Real.exp (-(2 * ε * n)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν₁.le h1 2) hn0
      rw [hε]
      linarith
    calc _
        ≤ K * (|ν₂| * n / 2) ^ 3 * Real.exp (-(2 * ε * n)) := by gcongr
      _ = K * (|ν₂| / 2) ^ 3 * (n ^ 3 * Real.exp (-(2 * ε * n))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by
        have hε : 0 < ε :=  by rw [hε]; positivity 
        have h := Real.pow_div_factorial_le_exp (ε * n) (by positivity) 3
        have hsplit : Real.exp (-(2 * ε * n)) = Real.exp (-(ε * n)) * Real.exp (-(ε * n)) := by
          rw [← Real.exp_add]
          ring_nf
        have hmul : Real.exp (ε * n) * Real.exp (-(ε * n)) = 1 := by
          rw [← Real.exp_add]
          simp
        have hE : 0 ≤ Real.exp (-(ε * n)) := Real.exp_nonneg _
        have h7 : ε ^ 3 * (n ^ 3 * Real.exp (-(ε * n))) ≤ 6 := by
          nlinarith
        have h8 : n ^ 3 * Real.exp (-(ε * n)) ≤ 6 / ε ^ 3 := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact Eq.trans_le (by grind) (mul_le_mul_of_nonneg_right h8 hE)) (by positivity)).trans_eq (by ring)
  · have e : Real.exp (-(a * ν * n / 4)) ≤ Real.exp (-(ρ * n)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha.le) hn0
      rw [hρ]
      linarith
    calc _
        = K * (16 / a ^ 3) * Real.exp (-(a * ν * n / 4)) := by ring
      _ ≤ _ := by gcongr

/-- At positive drift the moment decays exponentially along integer times, uniformly on a compact
drift range bounded away from zero. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_exp :
    ∃ C c , 0 ≤ C ∧ 0 < c ∧ ∀ ν , ν₁ ≤ ν → ν ≤ ν₂ → ∀ Q ,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
         ∫⁻ p, ENNReal.ofReal (Real.exp (a * p n)) ∂Q  ≤
          ENNReal.ofReal (C * Real.exp (-c * n)) := by
  have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  obtain ⟨K, hKdef⟩ : ∃ K, K = Real.sqrt (2 / Real.pi) := ⟨_, rfl⟩
  rw [← hKdef] at hK
  obtain ⟨ε, hε⟩ : ∃ ε , ε = ν₁ ^ 2 / 16 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ , ρ = a * ν₁ / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hCA : 0 ≤ K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) := by positivity
  have hCB : 0 ≤ K * (16 / a ^ 3) := by positivity
  refine ⟨1 + K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) + K * (16 / a ^ 3), min ε ρ, by positivity,
    lt_min hε0 (by rw [hρ]; positivity), ?_⟩
  intro ν hν₁' hν₂' Q hQ n
  have hν0  := lt_of_lt_of_le hν₁ hν₁'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (isNegativeConditionedBrownianLaw_exp_eval_le_one ha.le hQ).trans ?_
    rw [ENNReal.one_le_ofReal]
    bound
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsplit := entranceExp_exp_eval_le_split (t := n) ha hν0 hQ (by assumption)
    rw [NNReal.coe_natCast, ← hKdef] at hsplit
    refine hsplit.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmain := entranceExp_split_terms_le ha hν₁ hK hε hρ hν₁' hν₂' hn1
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have e1  :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ε ρ) hn0))
    have e2 : Real.exp (-(ρ * n)) ≤ Real.exp (-(min ε ρ * n)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by simp) hn0))
    have hE : 0 ≤ Real.exp (-(min ε ρ * n)) := Real.exp_nonneg _
    rw [neg_mul]
    nlinarith

omit ha hν₁

/-- The path value at any time of the unit window is bounded by the window norm. -/
theorem abs_apply_le_brownianUnitNorm (ht : t ≤ 1) :
    |p t| ≤ brownianUnitNorm p := (p.restrict (Icc 0 (1 : ℝ≥0))).norm_coe_le_norm ⟨t, zero_le, ht⟩

/-- A uniform bound on the absolute path values of the unit window bounds the window norm. -/
theorem brownianUnitNorm_le_of_forall_abs_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ t , t ≤ 1 → |p t| ≤ M) : brownianUnitNorm p ≤ M := by
  refine (ContinuousMap.norm_le _ hM).mpr fun t => ?_
  rw [Real.norm_eq_abs]
  exact h t t.2.2

/-- The Euclidean norm is bounded by the sum of the absolute coordinates. -/
theorem euclideanSpace_norm_le_sum_abs {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} :
    ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  apply Finset.sum_sq_le_sq_sum_of_nonneg <;> grind

/-- The drifted first coordinate increment after time `n` is the shifted coordinate path plus the
linear drift. -/
theorem rogersPitmanVectorAt_shift_sub_apply_zero :
    (rogersPitmanVectorAt ν V (n + u) - rogersPitmanVectorAt ν V n) 0 =
      brownianShiftPath n (V 0) u + ν * u := by
  simp [rogersPitmanVectorAt, brownianShiftPath]
  ring

/-- The undrifted coordinate increments after time `n` are the shifted coordinate paths. -/
theorem rogersPitmanVectorAt_shift_sub_apply_of_ne_zero {i : Fin 3} (hi : i ≠ 0) :
    (rogersPitmanVectorAt ν V (n + u) - rogersPitmanVectorAt ν V n) i =
      brownianShiftPath n (V i) u := by
  simp [rogersPitmanVectorAt, brownianShiftPath, hi]

/-- The shifted negative radial path has the radial oscillation as its absolute value. -/
theorem abs_brownianShiftPath_negativeRogersPitmanPath :
    |brownianShiftPath n (negativeRogersPitmanPath ν V) u| =
      |‖rogersPitmanVectorAt ν V (n + u)‖ - ‖rogersPitmanVectorAt ν V n‖| := by
  change |-‖rogersPitmanVectorAt ..‖ - -‖rogersPitmanVectorAt ..‖| = _
  grind

/-- Three-term AM--GM in the weak form `a b c ≤ a ^ 3 + b ^ 3 + c ^ 3` for nonnegative reals. -/
theorem mul_mul_le_pow_three_add {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
    mul_nonneg (mul_nonneg ha hb) hc]

include hθ in
/-- Three-term AM--GM turns the exponential of a drift plus three oscillations into the sum of the
three triple-order exponentials, without any independence between the oscillations. -/
theorem exp_mul_add_sum_fin_three_le (hν : ν ≤ ν₀) {x : Fin 3 → ℝ} :
    Real.exp (θ * (ν + ∑ i, x i)) ≤ Real.exp (θ * ν₀) * ∑ i, Real.exp (3 * θ * x i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hexp : ∀ y : ℝ, Real.exp (3 * θ * y) = Real.exp (θ * y) ^ 3 := fun y => by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hexp, hexp, hexp, show Real.exp _ =
      Real.exp (θ * ν) * (Real.exp (θ * x 0) * Real.exp (θ * x 1) * Real.exp (θ * x 2)) by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      ring_nf]
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hν hθ))
    (mul_mul_le_pow_three_add (by positivity) (by positivity) (by positivity))
    (by positivity)
    (by positivity)

/-- The shifted unit-window exponential is a measurable function of the path. -/
theorem measurable_ofReal_exp_mul_brownianUnitNorm_shift :
    Measurable  fun p  =>
      ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n p)))  := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                                                               (measurable_const.mul (continuous_brownianUnitNorm.measurable.comp (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)))))

include hθ

/-- After any deterministic time, the unit-window oscillation of a negative conditioned entrance
path has exponential moments of every order, uniformly over bounded drifts. -/
theorem isNegativeConditionedBrownianLaw_unitIncrement_exp_le :
    ∃ C , C < ⊤ ∧ ∀ ν , ν ≤ ν₀ → ∀ Q ,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n ,
         ∫⁻ p, ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n p))) ∂Q  ≤ C := by
  refine ⟨ENNReal.ofReal (Real.exp (θ * ν₀)) *
    (3 * brownianWindowExponentialConstant _), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                                                 (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num)
                                                                                (summable_brownianWindow_exponential_series (3 * θ)).tsum_ofReal_lt_top)), ?_⟩
  · intro ν hν Q hQ n
    have hQeq : Q = wienerTripleMeasure.map _ :=
      negativeConditionedBrownianLaw_eq_wiener ν hQ
    rw [hQeq, lintegral_map (measurable_ofReal_exp_mul_brownianUnitNorm_shift ..)
      (measurable_negativeRogersPitmanPath ν)]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3,
          ∫⁻ V, ENNReal.ofReal
            (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i))))
            ∂wienerTripleMeasure := (lintegral_mono fun V =>
            (show ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n (negativeRogersPitmanPath ν V)))) ≤ ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3, ENNReal.ofReal (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i)))) by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left
            (show brownianUnitNorm _ ≤ ν + ∑ i : Fin 3, brownianUnitNorm (brownianShiftPath n (V i)) by
            refine brownianUnitNorm_le_of_forall_abs_le _ (add_nonneg hQ.1 (Finset.sum_nonneg fun i _ => norm_nonneg _)) fun u hu => ?_
            rw [abs_brownianShiftPath_negativeRogersPitmanPath]
            refine (abs_norm_sub_norm_le ..).trans ((euclideanSpace_norm_le_sum_abs).trans ?_)
            rw [Fin.sum_univ_three, Fin.sum_univ_three, rogersPitmanVectorAt_shift_sub_apply_zero,
              rogersPitmanVectorAt_shift_sub_apply_of_ne_zero  V n u (by simp),
              rogersPitmanVectorAt_shift_sub_apply_of_ne_zero  V n u (by simp)]
            have hd : ν * (u : ℝ) ≤ ν := mul_le_of_le_one_right hQ.1 (by assumption)
            have h0 := abs_apply_le_brownianUnitNorm (brownianShiftPath n (V 0)) hu
            have h1 := abs_apply_le_brownianUnitNorm (brownianShiftPath n (V 1)) hu
            have h2 := abs_apply_le_brownianUnitNorm (brownianShiftPath n (V 2)) hu
            have ha := abs_add_le (brownianShiftPath n (V 0) u) (ν * (u : ℝ))
            rw [abs_of_nonneg (mul_nonneg hQ.1 u.coe_nonneg)] at ha
            linarith) hθ)).trans ?_)
        exact exp_mul_add_sum_fin_three_le θ ν₀ hθ hν)).trans_eq (by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            exact lintegral_finsetSum _ fun i _ =>
              (measurable_ofReal_exp_mul_brownianUnitNorm_shift ..).comp
                (measurable_pi_apply i))
      _ ≤ ENNReal.ofReal (Real.exp (θ * ν₀)) *
          ∑ i : Fin 3, brownianWindowExponentialConstant (3 * θ) := by
        gcongr with i
        exact ((lintegral_map (measurable_ofReal_exp_mul_brownianUnitNorm_shift ..) (measurable_pi_apply i)).symm.trans (by rw [(show HasLaw (fun V : BrownianTriple => V i) wienerPathMeasure wienerTripleMeasure from brownianTriple_coordinatePath_hasLaw wienerPathMeasure i).map_eq])).trans_le (show (∫⁻ p, ENNReal.ofReal _ ∂wienerPathMeasure) ≤ brownianWindowExponentialConstant _ by
            have hm : Measurable  fun p : BrownianPath =>
                ENNReal.ofReal (Real.exp ((3 * θ) * _))  := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
                                                                   (measurable_const.mul continuous_brownianUnitNorm.measurable))
            have hs : Measurable (brownianShiftPath n) :=
              continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
            have he := lintegral_map hm hs (μ := wienerPathMeasure)
            rw [brownianPath_deterministic_shift_map wienerPathMeasure_isBrownian n] at he
            rw [← he]
            let f (n : ℕ) (p : BrownianPath) := ENNReal.ofReal (Real.exp ((3 * θ) * (n + 1))) *
                                                   {p : BrownianPath | n ≤ brownianUnitNorm p}.indicator (fun _ => 1) p 
            calc
              _ ≤ ∑' n : ℕ, 4 * ENNReal.ofReal
                  (Real.exp ((3 * θ) * (n + 1) - n ^ 2 / 2)) := ((show  ∫⁻ p, ENNReal.ofReal _ ∂wienerPathMeasure  ≤
                ∫⁻ p, ∑' n, f n p ∂wienerPathMeasure by
                apply lintegral_mono
                intro p
                exact ennreal_exp_le_integer_levels _ _ (norm_nonneg _) (by positivity)).trans_eq (lintegral_tsum fun n => ((fun n => measurable_const.mul
                                                                 (measurable_const.indicator
                                                                   (measurableSet_le measurable_const continuous_brownianUnitNorm.measurable))) n).aemeasurable)).trans (by
                    apply ENNReal.tsum_le_tsum
                    intro n
                    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator
                      (measurableSet_le measurable_const continuous_brownianUnitNorm.measurable),
                      setLIntegral_const, one_mul]
                    exact (mul_le_mul' le_rfl (show wienerPathMeasure {p | (n : ℝ) ≤ brownianUnitNorm p} ≤ 4 * ENNReal.ofReal (Real.exp (-(n : ℝ) ^ 2 / 2)) by
                        by_cases hn : n = 0
                        · subst n
                          let _ := (wienerPathMeasure_isBrownian.hasLaw_eval 0).isProbabilityMeasure
                          exact prob_le_one.trans (by simp)
                        · exact brownianUnitNorm_tail_le wienerPathMeasure_isBrownian (by positivity))).trans_eq (by
                        rw [← mul_assoc, mul_comm _ (4 : ℝ≥0∞), mul_assoc,
                          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, sub_eq_add_neg, neg_div]))
              _ = _ := by rw [ENNReal.tsum_mul_left]; rfl)
      _ = _ := by simp

end DOZZ.Proofs
