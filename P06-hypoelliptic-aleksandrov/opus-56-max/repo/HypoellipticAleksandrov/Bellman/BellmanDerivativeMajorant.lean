module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology MatrixOrder ProbabilityTheory CompactlySupported NNReal

namespace KineticAleksandrovChallenge

/-- Every physical terminal measure, including the harmless negative-time extension, is finite. -/
instance instIsFiniteMeasureKphysical {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (t : ℝ) (z : Z):
    IsFiniteMeasure (Kphysical A t z) := by
  unfold Kphysical
  split
  · let : IsFiniteMeasure ((fullSpaceEvolution A).2.master
        (wholeSpaceQuery 0 t ‹0 ≤ t› (physicalState z).2 (physicalState z).1)) :=
      ⟨((fullSpaceEvolution A).2.mass_le_one _).trans_lt
        ENNReal.one_lt_top⟩
    infer_instance
  · infer_instance

/-- Restricting an actual measurable measure family remains measurable. -/
theorem nested_measurable_family_restrict {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (k : X → Measure Y) (hk : Measurable k) (S : Set Y) (hS : MeasurableSet S) :
    Measurable (fun x => (k x).restrict S) := by
  apply Measure.measurable_measure.mpr
  intro B hB
  rw [funext (fun x => Measure.restrict_apply hB)]
  exact (Measure.measurable_coe (hB.inter hS)).comp hk

/-- The native strip Green kernel restricted to the source closed core. -/
def belowFour_coreGreenKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (T : ℝ):
    Kernel (StripPole H T) Point where
  toFun e := (stripGreen A H T e).restrict {z | z.velocity 0 ∈ c.core}
  measurable' := nested_measurable_family_restrict _
    (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply A H T B hB)) _
    (isClosed_Icc.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Uniform quadratic strip mass makes the native core Green family a finite kernel. -/
instance belowFour_coreGreenKernel_isFinite {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (H : Interval) (T : ℝ):
    IsFiniteKernel (belowFour_coreGreenKernel A c H T) := by
  have hlam := A.hlam
  have hLam := A.hLam
  refine ⟨ENNReal.ofReal ((H.hi - H.lo) ^ 2 / (2 * lam)), ENNReal.ofReal_lt_top, ?_⟩
  intro e
  apply (Measure.restrict_le_self
     univ).trans
  apply (stripGreen_quadratic_mass A H T e).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff_of_pos_right (by linarith)).2
  nlinarith only [sq_nonneg (H.hi - e.1.velocity 0), sq_nonneg (H.hi - H.lo)]

/-- The scalar autonomous lift is Borel on the literal kinetic carrier. -/
theorem autonomous_lift_measurable {a : ℝ → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) :
    Measurable (fullKineticCoefficientAt (autonomousCoefficient a)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ha.comp (((continuous_apply 0).comp continuous_position).measurable.prodMk
    (((continuous_apply 0).comp continuous_velocity).measurable))

/-- The one-dimensional lift is symmetric at every point. -/
theorem autonomous_lift_symm (a : ℝ → ℝ → ℝ) (P : Point) :
    (fullKineticCoefficientAt (autonomousCoefficient a) P).IsSymm := by
  aesop

/-- The scalar range gives pointwise matrix ellipticity without an exceptional set. -/
theorem autonomous_lift_elliptic {a : ℝ → ℝ → ℝ} {lam Lam : ℝ}
    (hb : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam) (P : Point) :
    lam • 1 ≤ fullKineticCoefficientAt (autonomousCoefficient a) P ∧
      fullKineticCoefficientAt (autonomousCoefficient a) P ≤ Lam • 1 := by
  have he : fullKineticCoefficientAt (autonomousCoefficient a) P =
      a (P.position 0) (P.velocity 0) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [fullKineticCoefficientAt, autonomousCoefficient]
  simp_all

/-- The full backward operator is the autonomous scalar operator in dimension one. -/
theorem backwardOperator_autonomous (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) :
    backwardOperator (autonomousCoefficient a) u p = autonomousScalarOperator a u p := by
  simp only [backwardOperator, autonomousScalarOperator, autonomousCoefficient,
    fullKineticCoefficientAt, matrixContraction, vecDot, Fin.sum_univ_one]

/-- Positive Radon measure on the actual punctured plane. -/
def IsBellmanRadon (μ : Measure BellmanPuncturedPlane) : Prop :=
  IsFiniteMeasureOnCompacts μ ∧ Measure.InnerRegular μ

/-- The source's unnormalized homogeneous adjoint pair, without a density assumption. -/
def IsBellmanAdjointPair (lam Lam β : ℝ) (μ η : Measure BellmanPuncturedPlane) : Prop :=
  IsBellmanRadon μ ∧ IsBellmanRadon η ∧ (μ ≠ 0 ∨ η ≠ 0) ∧
    ENNReal.ofReal lam • μ ≤ η ∧ η ≤ ENNReal.ofReal Lam • μ ∧
    IsBellmanStationaryAdjointPair μ η ∧
    HasBellmanDensityDegree β μ ∧ HasBellmanDensityDegree β η

/-- The normalized pair condition is exactly membership in the degree set. -/
theorem mem_bellmanAdmissibleDegrees_iff (ratio β : ℝ) :
    β ∈ bellmanAdmissibleDegrees ratio ↔
      ∃ μ η : Measure BellmanPuncturedPlane, IsBellmanAdjointPair 1 ratio β μ η := by
  simp only [bellmanAdmissibleDegrees, Set.mem_ofPred_eq, IsBellmanAdjointPair,
    IsBellmanRadon, ENNReal.ofReal_one, one_smul, and_assoc]

/-- Lebesgue measure on the actual punctured position-velocity plane. -/
def bellmanPuncturedVolume : Measure BellmanPuncturedPlane :=
  Measure.comap Subtype.val (volume : Measure (ℝ × ℝ))

/-- The Gaussian is defined only at strictly positive times. -/
abbrev BellmanPositiveTime := {t : ℝ // 0 < t}

/-- The exponent of the diffusivity-one joint position-velocity kernel. -/
def bellmanGaussianExponent (t : BellmanPositiveTime) (q : ℝ × ℝ) : ℝ :=
  -3 * q.1 ^ 2 / t.val ^ 3 + 3 * q.1 * q.2 / t.val ^ 2 - q.2 ^ 2 / t.val

/-- The covariance-normalized diffusivity-one Kolmogorov kernel. -/
def bellmanGaussianKernel (t : BellmanPositiveTime) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) * Real.exp (bellmanGaussianExponent t q)

/-- Lebesgue measure restricted to positive time, on its actual subtype. -/
def bellmanPositiveTimeVolume : Measure BellmanPositiveTime :=
  Measure.comap Subtype.val (volume.restrict (Ioi (0 : ℝ)))

/-- The positive-time measure is finite on compact subsets. -/
instance bellmanPositiveTimeVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanPositiveTimeVolume := by
  exact IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- The positive-time measure is sigma finite. -/
instance bellmanPositiveTimeVolume_sigmaFinite : SigmaFinite bellmanPositiveTimeVolume := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- The source's nonnegative time-integrated Gaussian density, without a finiteness premise. -/
def bellmanFundamentalDensity (q : BellmanPuncturedPlane) : ENNReal :=
  ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel t q.val) ∂bellmanPositiveTimeVolume

/-- The literal constant-diffusion fundamental measure on the punctured plane. -/
def bellmanFundamentalMeasure : Measure BellmanPuncturedPlane :=
  bellmanPuncturedVolume.withDensity bellmanFundamentalDensity

/-- Lebesgue measure pulled back to the punctured plane is finite on compact sets. -/
instance bellmanPuncturedVolume_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanPuncturedVolume := by
  apply IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
  exact MeasurableEmbedding.subtype_coe (isOpen_compl_singleton.measurableSet)

/-- Time decomposition of the Gaussian bound, for a squared-distance lower bound a. -/
def bellmanTimeMajorant (a : ℝ) (t : ℝ) : ℝ :=
  (Ioc 0 1).indicator
    (fun _ => 64 * Real.sqrt 3 / (Real.pi * a ^ 2)) t +
  (Ioi 1).indicator (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ)) t

/-- Squared Euclidean distance is positive on the actual punctured plane. -/
theorem bellmanPunctured_sq_pos (q : BellmanPuncturedPlane) :
    0 < q.val.1 ^ 2 + q.val.2 ^ 2 := by
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  apply q.property
  have hx : q.val.1 = 0 := by nlinarith only [h]
  have hv : q.val.2 = 0 := by grind
  grind

/-- A punctured compact set has a positive uniform squared-distance lower bound. -/
theorem bellmanPunctured_compact_lower_bound (K : Set BellmanPuncturedPlane)
    (hK : IsCompact K) : ∃ a , 0 < a ∧ ∀ q ∈ K, a ≤ q.val.1 ^ 2 + q.val.2 ^ 2 := by
  by_cases hne : K.Nonempty
  · have hc : Continuous (fun q : BellmanPuncturedPlane => q.val.1 ^ 2 + q.val.2 ^ 2) := by
      fun_prop
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨_, bellmanPunctured_sq_pos q, fun z hz => hmin hz⟩
  · refine ⟨1, by norm_num, ?_⟩
    tauto

/-- Completion of the square identifies the Gaussian decay. -/
theorem bellmanGaussianExponent_eq (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianExponent t q =
      -3 / t.val ^ 3 * (q.1 - t.val * q.2 / 2) ^ 2 - q.2 ^ 2 / (4 * t.val) := by
  dsimp [bellmanGaussianExponent]
  grind

/-- The kernel is bounded by its Gaussian prefactor. -/
theorem bellmanGaussianKernel_le (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianKernel t q ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) := by
  -- The exponent is nonpositive.
  calc
    _ ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (by
            rw [bellmanGaussianExponent_eq]
            have h₁ : 0 ≤ 3 / t.val ^ 3 :=
              div_nonneg (by norm_num) (pow_nonneg t.property.le 3)
            have h₂ : 0 ≤ q.2 ^ 2 / (4 * t.val) :=
              div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) t.property.le)
            rw [neg_div]
            nlinarith)) (by positivity)
    _ = _ := mul_one _

/-- A uniform quadratic lower bound for the Gaussian precision at small positive time. -/
theorem bellmanGaussianExponent_le_smallTime (t : BellmanPositiveTime) (ht : t.val ≤ 1)
    (q : ℝ × ℝ) :
    bellmanGaussianExponent t q ≤ -(q.1 ^ 2 + q.2 ^ 2) / (8 * t.val) := by
  have ht2 : t.val ^ 2 ≤ 1 := by nlinarith only [t.property, ht]
  have hcoeff : 0 ≤ 24 - 7 * t.val ^ 2 := by linarith
  have hQ : 0 ≤ (24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
      7 * t.val ^ 2 * q.2 ^ 2 := by
    nlinarith only [sq_nonneg (12 * q.1 - 7 * t.val * q.2),
      mul_nonneg hcoeff (sq_nonneg q.1)]
  have hidentity : bellmanGaussianExponent t q +
      (q.1 ^ 2 + q.2 ^ 2) / (8 * t.val) =
      -((24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
        7 * t.val ^ 2 * q.2 ^ 2) / (8 * t.val ^ 3) := by
    dsimp [bellmanGaussianExponent]
    field_simp
    ring
  have hneg : -((24 - t.val ^ 2) * q.1 ^ 2 - 24 * t.val * q.1 * q.2 +
      7 * t.val ^ 2 * q.2 ^ 2) / (8 * t.val ^ 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hQ)
      (mul_nonneg (by norm_num) (pow_nonneg t.property.le 3))
  grind

/-- Exponential decay dominates the quadratic inverse-power singularity. -/
theorem bellman_exp_neg_le_inv_sq (y : ℝ) (hy : 0 < y) :
    Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp y hy.le 2) (Real.exp_pos (-y)).le
  have hexp : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp] at hm
  norm_num at hm
  apply (le_div_iff₀ (pow_pos hy 2)).mpr
  linarith

/-- At small time the kernel is uniformly bounded on each plane set away from the origin. -/
theorem bellmanGaussianKernel_le_smallTime (t : BellmanPositiveTime) (ht : t.val ≤ 1)
    (q : ℝ × ℝ) (a : ℝ) (ha : 0 < a) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) :
    bellmanGaussianKernel t q ≤ 64 * Real.sqrt 3 / (Real.pi * a ^ 2) := by
  have hE : bellmanGaussianExponent t q ≤ -a / (8 * t.val) := by
    refine (bellmanGaussianExponent_le_smallTime t ht q).trans ?_
    exact div_le_div_of_nonneg_right (neg_le_neg hq)
      (mul_nonneg (by norm_num) t.property.le)
  have he : Real.exp (bellmanGaussianExponent t q) ≤
      2 / (a / (8 * t.val)) ^ 2 := by
    refine (Real.exp_le_exp.mpr hE).trans ?_
    rw [neg_div] at *
    exact bellman_exp_neg_le_inv_sq _
      (div_pos ha (mul_pos (by norm_num) t.property))
  have hc : 0 ≤ Real.sqrt 3 / (2 * Real.pi * t.val ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hm := mul_le_mul_of_nonneg_left he hc
  refine hm.trans_eq ?_
  grind

/-- The same time majorant bounds every point with squared distance at least a. -/
theorem bellmanGaussianKernel_le_timeMajorant (a : ℝ) (ha : 0 < a)
    (q : ℝ × ℝ) (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) (t : BellmanPositiveTime) :
    bellmanGaussianKernel t q ≤ bellmanTimeMajorant a t.val := by
  by_cases ht : t.val ≤ 1
  · simp [bellmanTimeMajorant, indicator_of_mem (show t.val ∈ Ioc (0 : ℝ) 1
      from ⟨t.property, ht⟩), indicator_of_notMem (show t.val ∉ Ioi (1 : ℝ)
      from not_lt.mpr ht), add_zero]
    exact bellmanGaussianKernel_le_smallTime t ht q a ha hq
  · simp only [bellmanTimeMajorant, indicator_of_notMem
      (show t.val ∉ Ioc (0 : ℝ) 1 from fun h => ht h.2),
      indicator_of_mem (show t.val ∈ Ioi (1 : ℝ) from (lt_of_not_ge ht)), zero_add]
    convert bellmanGaussianKernel_le t q using 1
    rw [Real.rpow_neg t.property.le, Real.rpow_two]
    ring

/-- The time majorant is integrable on the positive half-line. -/
theorem integrable_bellmanTimeMajorant (a : ℝ) :
    Integrable (fun t => bellmanTimeMajorant a t.val)
      bellmanPositiveTimeVolume := by
  have hsmall : IntegrableOn (fun _ : ℝ => 64 * Real.sqrt 3 / (Real.pi * a ^ 2))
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
  have h : Integrable (bellmanTimeMajorant a)
      (Measure.map Subtype.val bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact hi.restrict
  exact (MeasurableEmbedding.subtype_coe
    measurableSet_Ioi).integrable_map_iff.mp h

/-- The majorant is nonnegative at positive time. -/
theorem bellmanTimeMajorant_nonneg (a : ℝ) (t : BellmanPositiveTime) :
    0 ≤ bellmanTimeMajorant a t.val := by
  apply add_nonneg
  · exact indicator_nonneg (fun _ _ => by positivity) _
  · apply indicator_nonneg _ _
    intro s hs
    have hspos : 0 < s := lt_trans (by norm_num) hs
    positivity

/-- The time-integrated fundamental measure is finite on punctured compact sets. -/
instance bellmanFundamentalMeasure_finiteOnCompacts :
    IsFiniteMeasureOnCompacts bellmanFundamentalMeasure where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha, hbound⟩ := bellmanPunctured_compact_lower_bound K hK
    let C := ∫⁻ t ,
      ENNReal.ofReal (bellmanTimeMajorant a t.val) ∂bellmanPositiveTimeVolume
    -- The integrated majorant is a finite uniform bound.
    have bellmanTimeMajorant_lintegral_ne_top : (∫⁻ t , ENNReal.ofReal (bellmanTimeMajorant a t.val)
          ∂bellmanPositiveTimeVolume) ≠ ⊤ := by
      have h := integrable_bellmanTimeMajorant a
      exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
        (ae_of_all _ (bellmanTimeMajorant_nonneg a))).mpr h
    calc
      bellmanFundamentalMeasure K = ∫⁻ q in K, bellmanFundamentalDensity q
          ∂bellmanPuncturedVolume := withDensity_apply _ hK.measurableSet
      _ ≤ ∫⁻ _q in K, C ∂bellmanPuncturedVolume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
        -- Uniform bound on the actual time-integrated density away from the origin.
        exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal
            (bellmanGaussianKernel_le_timeMajorant a ha q.val (hbound q hq) t)
      _ = C * bellmanPuncturedVolume K := by simp
      _ < ⊤ := ENNReal.mul_lt_top (bellmanTimeMajorant_lintegral_ne_top).lt_top hK.measure_lt_top

/-- Inner regularity follows from local finiteness on the locally compact punctured plane. -/
instance bellmanFundamentalMeasure_innerRegular :
    Measure.InnerRegular bellmanFundamentalMeasure := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  infer_instance

/-- Punctured Lebesgue measure is sigma-finite on its locally compact carrier. -/
instance bellmanPuncturedVolume_sigmaFinite : SigmaFinite bellmanPuncturedVolume := by
  let : LocallyCompactSpace BellmanPuncturedPlane :=
    isOpen_compl_singleton.locallyCompactSpace
  infer_instance

/-- Both source Radon requirements hold for the actual time-integrated measure. -/
theorem bellmanFundamentalMeasure_radon : IsBellmanRadon bellmanFundamentalMeasure :=
  ⟨inferInstance, inferInstance⟩

/-- Joint continuity of the kernel in strictly positive time and spatial position. -/
theorem continuous_bellmanGaussianKernel :
    Continuous (fun w : BellmanPositiveTime × (ℝ × ℝ) =>
      bellmanGaussianKernel w.1 w.2) := by
  have ht : ∀ w : BellmanPositiveTime × (ℝ × ℝ), w.1.val ≠ 0 :=
    fun w => ne_of_gt w.1.property
  unfold bellmanGaussianKernel bellmanGaussianExponent
  fun_prop (disch := aesop)

/-- Measurability of the time-integrated density follows from Tonelli measurability. -/
theorem measurable_bellmanFundamentalDensity : Measurable bellmanFundamentalDensity := by
  have h : Measurable (fun w : BellmanPuncturedPlane × BellmanPositiveTime =>
      ENNReal.ofReal (bellmanGaussianKernel w.2 w.1.val)) := by
    apply ENNReal.measurable_ofReal.comp
    exact continuous_bellmanGaussianKernel.measurable.comp
      (measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))
  exact h.lintegral_prod_right'

/-- The kernel is strictly positive. -/
theorem bellmanGaussianKernel_pos (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    0 < bellmanGaussianKernel t q := mul_pos (div_pos (Real.sqrt_pos.2 (by norm_num))
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos t.property 2)))
    (Real.exp_pos _)

/-- Positive-time Lebesgue measure has infinite total mass. -/
theorem bellmanPositiveTimeVolume_univ : bellmanPositiveTimeVolume univ = ⊤ := by
  calc
    _ = (volume.restrict (Ioi (0 : ℝ)))
        (Subtype.val '' univ) := by
      convert! (MeasurableEmbedding.subtype_coe
        measurableSet_Ioi).comap_apply (volume.restrict (Ioi (0 : ℝ))) univ using 1
    _ = ⊤ := by
      simp only [image_univ, Subtype.range_val_subtype]
      change (volume.restrict (Ioi 0)) (Ioi 0) = ⊤
      simp

/-- Punctured-plane Lebesgue measure retains the infinite mass of the whole plane. -/
theorem bellmanPuncturedVolume_univ : bellmanPuncturedVolume univ = ⊤ := by
  calc
    _ = volume
        (Subtype.val '' univ) := by
      convert! (MeasurableEmbedding.subtype_coe
        (s := ({(0, 0)} : Set (ℝ × ℝ))ᶜ)
        isOpen_compl_singleton.measurableSet).comap_apply volume univ using 1
    _ = ⊤ := by
      simp
      have h := measure_add_measure_compl
        (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_singleton (0, 0))
      have h0 : (volume : Measure (ℝ × ℝ)) {(0, 0)} = 0 := by
        rw [Measure.volume_eq_prod]
        simp
      have hu : (volume : Measure (ℝ × ℝ)) univ = ⊤ := by
        rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod,
          Real.volume_univ, ENNReal.top_mul_top]
      rwa [h0, zero_add, hu] at h

/-- The actual fundamental measure is nonzero, without assuming a solution exists. -/
theorem bellmanFundamentalMeasure_ne_zero : bellmanFundamentalMeasure ≠ 0 := by
  intro h
  have hz : ∫⁻ q, bellmanFundamentalDensity q ∂bellmanPuncturedVolume = 0 := by
    simpa [bellmanFundamentalMeasure, Pi.zero_apply] using congrArg (fun μ => μ univ) h
  have hs : Function.support bellmanFundamentalDensity = univ := by
    apply eq_univ_of_forall
    intro q
    -- The time-integrated Gaussian density is strictly positive off its pole.
    have bellmanFundamentalDensity_pos : 0 < bellmanFundamentalDensity q := by
      have hf : Measurable (fun t : BellmanPositiveTime =>
          ENNReal.ofReal (bellmanGaussianKernel t q.val)) :=
        ENNReal.measurable_ofReal.comp
          (continuous_bellmanGaussianKernel.comp
            (continuous_id.prodMk continuous_const)).measurable
      have hs : Function.support (fun t =>
          ENNReal.ofReal (bellmanGaussianKernel t q.val)) = univ := by
        apply eq_univ_of_forall
        intro t
        exact (ENNReal.ofReal_pos.mpr (bellmanGaussianKernel_pos t q.val)).ne'
      apply (lintegral_pos_iff_support hf).mpr
      rw [hs, bellmanPositiveTimeVolume_univ]
      exact ENNReal.zero_lt_top
    exact (bellmanFundamentalDensity_pos).ne'
  exact ((lintegral_pos_iff_support measurable_bellmanFundamentalDensity).mpr
    (by
      rw [hs, bellmanPuncturedVolume_univ]; exact ENNReal.zero_lt_top)).ne' hz

/-- The anisotropic position-velocity dilation on the ambient plane. -/
def bellmanPlaneDilation (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (r ^ 3 * q.1, r * q.2)

/-- Kinetic dilations compose multiplicatively. -/
theorem bellmanPlaneDilation_comp (r s : ℝ) (q : ℝ × ℝ) :
    bellmanPlaneDilation r (bellmanPlaneDilation s q) = bellmanPlaneDilation (r * s) q := by
  apply Prod.ext <;> dsimp [bellmanPlaneDilation] <;> ring

/-- Positive kinetic dilation is a homeomorphism of the actual punctured plane. -/
def bellmanDilationHomeomorph (r : ℝ) (hr : 0 < r) :
    BellmanPuncturedPlane ≃ₜ BellmanPuncturedPlane where
  toFun := bellmanDilation r hr
  invFun := bellmanDilation r⁻¹ (inv_pos.mpr hr)
  left_inv q := by
    apply Subtype.ext
    change bellmanPlaneDilation r⁻¹ (bellmanPlaneDilation r q.val) = q.val
    rw [bellmanPlaneDilation_comp, inv_mul_cancel₀ hr.ne']
    simp [bellmanPlaneDilation, Prod.eta]
  right_inv q := by
    apply Subtype.ext
    change bellmanPlaneDilation r (bellmanPlaneDilation r⁻¹ q.val) = q.val
    rw [bellmanPlaneDilation_comp, mul_inv_cancel₀ hr.ne']
    simp [bellmanPlaneDilation, one_pow]
  continuous_toFun := by unfold bellmanDilation; fun_prop
  continuous_invFun := by unfold bellmanDilation; fun_prop

/-- Parabolic rescaling of positive time. -/
def bellmanScaledTime (r : ℝ) (hr : 0 < r) (t : BellmanPositiveTime) :
    BellmanPositiveTime := ⟨r ^ 2 * t.val, mul_pos (pow_pos hr 2) t.property⟩

/-- The positive-time scaling map is measurable. -/
theorem measurable_bellmanScaledTime (r : ℝ) (hr : 0 < r) :
    Measurable (bellmanScaledTime r hr) := by
  apply Continuous.measurable
  unfold bellmanScaledTime
  fun_prop

/-- Ambient and punctured dilation are the same literal map. -/
theorem bellmanDilation_val (r : ℝ) (hr : 0 < r) (q : BellmanPuncturedPlane) :
    (bellmanDilation r hr q).val = bellmanPlaneDilation r q.val := rfl

/-- The exponent is invariant under the joint time and kinetic dilation. -/
theorem bellmanGaussianExponent_scaling (r : ℝ) (hr : 0 < r)
    (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianExponent (bellmanScaledTime r hr t) (bellmanPlaneDilation r q) =
      bellmanGaussianExponent t q := by
  dsimp [bellmanGaussianExponent, bellmanScaledTime, bellmanPlaneDilation]
  field_simp

/-- The explicit kernel scales with the position-velocity homogeneous dimension four. -/
theorem bellmanGaussianKernel_scaling (r : ℝ) (hr : 0 < r)
    (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    bellmanGaussianKernel (bellmanScaledTime r hr t) (bellmanPlaneDilation r q) =
      r⁻¹ ^ 4 * bellmanGaussianKernel t q := by
  simp [bellmanGaussianKernel, bellmanGaussianExponent_scaling]
  dsimp [bellmanScaledTime]
  ring

/-- The positive-time subtype volume pushes forward to restricted real volume. -/
theorem map_bellmanPositiveTimeVolume_coe :
    Measure.map Subtype.val bellmanPositiveTimeVolume =
      volume.restrict (Ioi 0) := by
  convert! map_comap_subtype_coe measurableSet_Ioi
    (volume.restrict (Ioi (0 : ℝ))) using 1
  simp

/-- Positive scaling preserves the positive half-line and rescales its volume. -/
theorem map_positiveVolume_mul (s : ℝ) (hs : 0 < s) :
    Measure.map (fun t => s * t) (volume.restrict (Ioi 0)) =
      ENNReal.ofReal s⁻¹ • volume.restrict (Ioi 0) := by
  have hp : (fun t => s * t) ⁻¹' Ioi 0 = Ioi 0 := by
    simp_all
  calc
    _ = (Measure.map (fun t => s * t) volume).restrict (Ioi 0) := by
      rw [Measure.restrict_map (by fun_prop) measurableSet_Ioi, hp]
    _ = _ := by
      rw [Real.map_volume_mul_left hs.ne', Measure.restrict_smul,
        abs_of_pos (inv_pos.mpr hs)]

/-- Time volume scales by the inverse square of the kinetic dilation factor. -/
theorem map_bellmanPositiveTimeVolume_scaled (r : ℝ) (hr : 0 < r) :
    Measure.map (bellmanScaledTime r hr) bellmanPositiveTimeVolume =
      ENNReal.ofReal ((r ^ 2)⁻¹) • bellmanPositiveTimeVolume := by
  have hcoe : MeasurableEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  apply hcoe.map_injective
  rw [Measure.map_map hcoe.measurable (measurable_bellmanScaledTime r hr)
    ]
  change Measure.map ((fun t => r ^ 2 * t) ∘
      Subtype.val) bellmanPositiveTimeVolume = _
  rw [← Measure.map_map (by fun_prop) measurable_subtype_coe,
    map_bellmanPositiveTimeVolume_coe, map_positiveVolume_mul _ (pow_pos hr 2),
    Measure.map_smul _ hcoe.measurable.aemeasurable, map_bellmanPositiveTimeVolume_coe]

/-- The actual fundamental density has degree two under positive kinetic dilation. -/
theorem bellmanFundamentalDensity_dilation (r : ℝ) (hr : 0 < r)
    (q : BellmanPuncturedPlane) :
    bellmanFundamentalDensity (bellmanDilation r hr q) =
      ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalDensity q := by
  have hc : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2),
      mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r⁻¹ ^ 4) =
      ENNReal.ofReal (r⁻¹ ^ 2) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2)]
    congr 1
    field_simp
  calc
    _ = (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 2)⁻¹)) *
        bellmanFundamentalDensity (bellmanDilation r hr q) := by grind
    _ = ENNReal.ofReal (r ^ 2) *
        (ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalDensity q) := by
      -- Time change of variables combines degree four of the kernel with degree two of time.
      have bellmanFundamentalDensity_scaled_identity : ENNReal.ofReal ((r ^ 2)⁻¹) * bellmanFundamentalDensity (bellmanDilation r hr q) =
            ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalDensity q := by
        calc
          _ = ∫⁻ t, ENNReal.ofReal (bellmanGaussianKernel t (bellmanDilation r hr q).val)
              ∂(Measure.map (bellmanScaledTime r hr) bellmanPositiveTimeVolume) := by
            rw [map_bellmanPositiveTimeVolume_scaled, lintegral_smul_measure]
            rfl
          _ = _ :=
            lintegral_map (ENNReal.measurable_ofReal.comp
            (continuous_bellmanGaussianKernel.comp
              (continuous_id.prodMk continuous_const)).measurable) (measurable_bellmanScaledTime r hr)
          _ = _ := by
            simp only [bellmanDilation_val, bellmanGaussianKernel_scaling,
              ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) 4)]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [mul_assoc, bellmanFundamentalDensity_scaled_identity]
    _ = _ := by rw [← mul_assoc, hp]

/-- Product-plane Lebesgue measure has no point masses. -/
instance bellmanPlaneVolume_nullSingleton : NullSingletonClass (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- Removing the origin does not change ambient Lebesgue measure. -/
theorem map_bellmanPuncturedVolume_coe :
    Measure.map Subtype.val bellmanPuncturedVolume =
      volume := by
  have hm : MeasurableSet {q : ℝ × ℝ | q ≠ (0, 0)} :=
    isOpen_compl_singleton.measurableSet
  calc
    _ = (volume : Measure (ℝ × ℝ)).restrict {q | q ≠ (0, 0)} := by
      convert! map_comap_subtype_coe hm volume using 1
    _ = _ := by
      apply Measure.restrict_eq_self_of_ae_mem
      apply ae_iff.mpr
      simp

/-- Positive kinetic dilation of the punctured plane is measurable. -/
theorem measurable_bellmanDilation (r : ℝ) (hr : 0 < r) :
    Measurable (bellmanDilation r hr) := by
  apply Continuous.measurable
  unfold bellmanDilation
  fun_prop

/-- The degree-two mass scaling is proved for all measurable punctured-plane sets. -/
theorem bellmanFundamentalMeasure_densityDegree :
    HasBellmanDensityDegree 2 bellmanFundamentalMeasure := by
  intro r hr E hE
  let D := bellmanDilationHomeomorph r hr
  have hm := D.measurableEmbedding.measurableSet_image.mpr hE
  have hscale : ENNReal.ofReal (r⁻¹ ^ 4) * bellmanFundamentalMeasure (D '' E) =
      ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalMeasure E := by
    calc
      _ = ∫⁻ q in D '' E, bellmanFundamentalDensity q
          ∂(Measure.map D bellmanPuncturedVolume) := by
        -- Punctured-plane volume has the same determinant scaling as ambient volume.
        have map_bellmanPuncturedVolume_dilation : Measure.map (bellmanDilation r hr) bellmanPuncturedVolume =
              ENNReal.ofReal (r⁻¹ ^ 4) • bellmanPuncturedVolume := by
          have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
            MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
          apply he.map_injective
          rw [Measure.map_map he.measurable (measurable_bellmanDilation r hr)]
          change Measure.map ((bellmanPlaneDilation r) ∘
            Subtype.val) bellmanPuncturedVolume = _
          -- The ambient dilation has determinant r to the fourth power.
          have map_bellmanPlaneDilation_volume : Measure.map (bellmanPlaneDilation r) volume =
                ENNReal.ofReal (r⁻¹ ^ 4) • volume := by
            rw [Measure.volume_eq_prod]
            change Measure.map (Prod.map (fun x => r ^ 3 * x) (fun v => r * v))
              (volume.prod volume) = _
            rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
              Real.map_volume_mul_left (pow_ne_zero 3 hr.ne'), Real.map_volume_mul_left hr.ne',
              Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
              ← ENNReal.ofReal_mul (abs_nonneg _)]
            grind
          rw [← Measure.map_map (by unfold bellmanPlaneDilation; fun_prop) he.measurable,
            map_bellmanPuncturedVolume_coe, map_bellmanPlaneDilation_volume,
            Measure.map_smul _ he.measurable.aemeasurable, map_bellmanPuncturedVolume_coe]
        rw [show Measure.map D bellmanPuncturedVolume =
          ENNReal.ofReal (r⁻¹ ^ 4) • bellmanPuncturedVolume from
            map_bellmanPuncturedVolume_dilation, setLIntegral_smul_measure,
          bellmanFundamentalMeasure, withDensity_apply _ hm]
        rfl
      _ = ∫⁻ q in E, bellmanFundamentalDensity (D q) ∂bellmanPuncturedVolume := by
        rw [setLIntegral_map hm measurable_bellmanFundamentalDensity D.measurable, D.injective.preimage_image E]
      _ = _ := by
        change (∫⁻ q in E, bellmanFundamentalDensity (bellmanDilation r hr q)
          ∂bellmanPuncturedVolume) = _
        simp [bellmanFundamentalDensity_dilation]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          bellmanFundamentalMeasure, withDensity_apply _ hE]
  have hc : ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 4) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 4)]
    simp only [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, ENNReal.ofReal_one]
  have hp : ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 2) =
      ENNReal.ofReal (r ^ (4 - (2 : ℝ))) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 4)]
    norm_num only [Real.rpow_two]
    congr 1
    field_simp
  calc
    _ = (ENNReal.ofReal (r ^ 4) * ENNReal.ofReal (r⁻¹ ^ 4)) *
        bellmanFundamentalMeasure (D '' E) := by rw [hc, one_mul]; rfl
    _ = ENNReal.ofReal (r ^ 4) *
        (ENNReal.ofReal (r⁻¹ ^ 2) * bellmanFundamentalMeasure E) := by
      rw [mul_assoc, hscale]
    _ = _ := by rw [← mul_assoc, hp]

/-- A fixed directional derivative of a smooth function is smooth. -/
theorem bellman_contDiff_direction {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : ℝ × ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ f q v) := (hf.contDiff_fderiv_apply (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

/-- A continuous real weight preserves finiteness on compact sets. -/
theorem bellman_withDensity_finiteOnCompacts {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space A] (μ : Measure A)
    [IsFiniteMeasureOnCompacts μ] (f : A → ℝ) (hf : Continuous f) :
    IsFiniteMeasureOnCompacts (μ.withDensity (fun q => ENNReal.ofReal (f q))) where
  lt_top_of_isCompact K hK := by
    obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
    calc
      μ.withDensity (fun q => ENNReal.ofReal (f q)) K =
          ∫⁻ q in K, ENNReal.ofReal (f q) ∂μ := withDensity_apply _ hK.measurableSet
      _ ≤ ∫⁻ _q in K, ENNReal.ofReal M ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with q hq
        exact ENNReal.ofReal_le_ofReal (hM ⟨q, hq, rfl⟩)
      _ = ENNReal.ofReal M * μ K := by
        simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hK.measure_lt_top

open Measure in
/-- The multiplicatively invariant reference radial measure is literally ds/s. -/
def bellmanRadialHaar : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (fun s => ENNReal.ofReal s.val⁻¹)

open Measure in
/-- The reference measure is finite on compact subsets of the positive radial carrier. -/
instance bellmanRadialHaar_finiteOnCompacts : IsFiniteMeasureOnCompacts bellmanRadialHaar := by
  apply bellman_withDensity_finiteOnCompacts
  exact continuous_subtype_val.inv₀ (fun s => s.property.ne')

open Measure in
/-- The reference radial measure is sigma finite. -/
instance bellmanRadialHaar_sigmaFinite : SigmaFinite bellmanRadialHaar := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

/-- The source radial measure for density degree β, with no angular density assumption. -/
def bellmanRadialWeight (β : ℝ) : Measure BellmanPositiveTime :=
  bellmanPositiveTimeVolume.withDensity (fun s => ENNReal.ofReal (s.val ^ (3 - β)))

open Measure in
/-- The literal radial weight is finite on compact subsets of positive radius. -/
instance bellmanRadialWeight_finiteOnCompacts (β : ℝ) :
    IsFiniteMeasureOnCompacts (bellmanRadialWeight β) := by
  apply bellman_withDensity_finiteOnCompacts
  apply Continuous.rpow_const continuous_subtype_val
  intro s
  exact Or.inl s.property.ne'

open Measure in
/-- The literal radial weight is sigma finite. -/
instance bellmanRadialWeight_sigmaFinite (β : ℝ) : SigmaFinite (bellmanRadialWeight β) := by
  let : LocallyCompactSpace BellmanPositiveTime := isOpen_Ioi.locallyCompactSpace
  infer_instance

open Measure in
/-- Positive radial Lebesgue measure gives positive mass to every nonempty open radial set. -/
instance bellmanPositiveTimeVolume_isOpenPosMeasure :
    IsOpenPosMeasure bellmanPositiveTimeVolume := by
  constructor
  intro U hU hUne
  have he : Topology.IsOpenEmbedding (Subtype.val : BellmanPositiveTime → ℝ) :=
    isOpen_Ioi.isOpenEmbedding_subtypeVal
  have ho : IsOpen (Subtype.val '' U : Set ℝ) := he.isOpen_iff_image_isOpen.mp hU
  rw [bellmanPositiveTimeVolume, he.measurableEmbedding.comap_apply,
    Measure.restrict_apply ho.measurableSet]
  have hs : (Subtype.val '' U : Set ℝ) ⊆ Ioi (0 : ℝ) := by
    rintro s ⟨t, _, rfl⟩
    exact t.property
  rw [inter_eq_left.mpr hs]
  exact (ho.measure_pos volume (hUne.image Subtype.val)).ne'

open Measure in
/-- The source radial measure is positive on every nonempty open radial set. -/
instance bellmanRadialWeight_isOpenPosMeasure (β : ℝ) :
    IsOpenPosMeasure (bellmanRadialWeight β) := by
  have hm : Measurable (fun s : BellmanPositiveTime =>
      ENNReal.ofReal (s.val ^ (3 - β))) := by fun_prop
  have hn : ∀ᵐ s ∂bellmanPositiveTimeVolume,
      ENNReal.ofReal (s.val ^ (3 - β)) ≠ 0 :=
    ae_of_all _ fun s => (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos s.property _)).ne'
  have hac := withDensity_absolutelyContinuous' hm.aemeasurable hn
  constructor
  intro U hU hUne hz
  exact (hU.measure_pos bellmanPositiveTimeVolume hUne).ne'
    (hac hz)

/-- The scalar time chart of the literal positive-time Gaussian. -/
def bellmanGaussianTimeChart (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
    Real.exp (-3 * q.1 ^ 2 / s ^ 3 + 3 * q.1 * q.2 / s ^ 2 - q.2 ^ 2 / s)

/-- The coefficient of the Gaussian in its time derivative. -/
def bellmanGaussianTimeCoefficient (s : ℝ) (q : ℝ × ℝ) : ℝ :=
  9 * q.1 ^ 2 / s ^ 4 - 6 * q.1 * q.2 / s ^ 3 + q.2 ^ 2 / s ^ 2 - 2 / s

/-- The kernel's position derivative with the explicit transport sign. -/
theorem hasDerivAt_bellmanGaussianKernel_position (t : BellmanPositiveTime) (X v : ℝ) :
    HasDerivAt (fun x => bellmanGaussianKernel t (x, v))
      ((-6 * X / t.val ^ 3 + 3 * v / t.val ^ 2) *
        bellmanGaussianKernel t (X, v)) X := by
  -- The exponent's position derivative.
  have hasDerivAt_bellmanGaussianExponent_position : HasDerivAt (fun x => bellmanGaussianExponent t (x, v))
        (-6 * X / t.val ^ 3 + 3 * v / t.val ^ 2) X := by
    convert ((((hasDerivAt_id X).pow 2).const_mul (-3)).div_const (t.val ^ 3)).add
      ((((hasDerivAt_id X).const_mul 3).mul_const v).div_const (t.val ^ 2)) |>.sub
        (hasDerivAt_const X (v ^ 2 / t.val)) using 1
    · funext x
      rfl
    · dsimp
      ring
  convert (hasDerivAt_bellmanGaussianExponent_position).exp.const_mul
    (Real.sqrt 3 / (2 * Real.pi * t.val ^ 2)) using 1
  all_goals simp [bellmanGaussianKernel]
  ring

/-- The explicit Gaussian is smooth in the spatial variables. -/
theorem contDiff_bellmanGaussianKernel (t : BellmanPositiveTime) :
    ContDiff ℝ (⊤ : ℕ∞) (bellmanGaussianKernel t) := by
  unfold bellmanGaussianKernel bellmanGaussianExponent
  fun_prop

/-- The Fréchet position derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_position (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    fderiv ℝ (bellmanGaussianKernel t) q (1, 0) =
      (-6 * q.1 / t.val ^ 3 + 3 * q.2 / t.val ^ 2) *
        bellmanGaussianKernel t q := by
  have h := (((contDiff_bellmanGaussianKernel t).differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h.unique (hasDerivAt_bellmanGaussianKernel_position t q.1 q.2)

/-- The kernel's velocity derivative. -/
theorem hasDerivAt_bellmanGaussianKernel_velocity (t : BellmanPositiveTime) (X v : ℝ) :
    HasDerivAt (fun y => bellmanGaussianKernel t (X, y))
      ((3 * X / t.val ^ 2 - 2 * v / t.val) * bellmanGaussianKernel t (X, v)) v := by
  -- The exponent's velocity derivative.
  have hasDerivAt_bellmanGaussianExponent_velocity : HasDerivAt (fun y => bellmanGaussianExponent t (X, y))
        (3 * X / t.val ^ 2 - 2 * v / t.val) v := by
    convert ((hasDerivAt_const v (-3 * X ^ 2 / t.val ^ 3)).add
      (((hasDerivAt_id v).const_mul (3 * X)).div_const (t.val ^ 2))).sub
        (((hasDerivAt_id v).pow 2).div_const t.val) using 1
    · funext x
      rfl
    · dsimp
      ring
  convert (hasDerivAt_bellmanGaussianExponent_velocity).exp.const_mul
    (Real.sqrt 3 / (2 * Real.pi * t.val ^ 2)) using 1
  all_goals simp [bellmanGaussianKernel]
  ring

/-- The pointwise first velocity derivative, as a function identity. -/
theorem deriv_bellmanGaussianKernel_velocity (t : BellmanPositiveTime) (X v : ℝ) :
    deriv (fun y => bellmanGaussianKernel t (X, y)) v =
      (3 * X / t.val ^ 2 - 2 * v / t.val) * bellmanGaussianKernel t (X, v) :=
  (hasDerivAt_bellmanGaussianKernel_velocity t X v).deriv

/-- The kernel's second velocity derivative. -/
theorem hasDerivAt_deriv_bellmanGaussianKernel_velocity (t : BellmanPositiveTime)
    (X v : ℝ) :
    HasDerivAt (fun y => deriv (fun z => bellmanGaussianKernel t (X, z)) y)
      (((3 * X / t.val ^ 2 - 2 * v / t.val) ^ 2 - 2 / t.val) *
        bellmanGaussianKernel t (X, v)) v := by
  have hcoeff : HasDerivAt (fun y => 3 * X / t.val ^ 2 - 2 * y / t.val)
      (-2 / t.val) v := by
    convert (hasDerivAt_const v (3 * X / t.val ^ 2)).sub
      (((hasDerivAt_id v).const_mul 2).div_const t.val) using 1
    · funext y
      rfl
    · ring
  simp [deriv_bellmanGaussianKernel_velocity]
  convert hcoeff.mul (hasDerivAt_bellmanGaussianKernel_velocity t X v) using 1
  ring

/-- The Fréchet velocity derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_velocity (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    fderiv ℝ (bellmanGaussianKernel t) q (0, 1) =
      (3 * q.1 / t.val ^ 2 - 2 * q.2 / t.val) * bellmanGaussianKernel t q := by
  have h := (((contDiff_bellmanGaussianKernel t).differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  exact h.unique (hasDerivAt_bellmanGaussianKernel_velocity t q.1 q.2)

/-- The second Fréchet velocity derivative equals the computed scalar derivative. -/
theorem bellmanGaussianKernel_fderiv_velocity_twice
    (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (bellmanGaussianKernel t) z (0, 1)) q (0, 1) =
      ((3 * q.1 / t.val ^ 2 - 2 * q.2 / t.val) ^ 2 - 2 / t.val) *
        bellmanGaussianKernel t q := by
  have h := (((bellman_contDiff_direction (contDiff_bellmanGaussianKernel t) (0, 1))
    |>.differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have he : (fun y => fderiv ℝ (bellmanGaussianKernel t) (q.1, y) (0, 1)) =
      (deriv (fun z => bellmanGaussianKernel t (q.1, z))) := by
    funext y
    rw [bellmanGaussianKernel_fderiv_velocity, deriv_bellmanGaussianKernel_velocity]
  change HasDerivAt (fun y => fderiv ℝ (bellmanGaussianKernel t) (q.1, y) (0, 1)) _ _ at h
  rw [he] at h
  exact h.unique (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2)

/-- A compact test supported away from the origin remains compact on the punctured plane. -/
theorem bellman_test_compact_subtype {f : ℝ × ℝ → ℝ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    HasCompactSupport (fun q : BellmanPuncturedPlane => f q.val) := by
  have hK : IsCompact ((Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) ⁻¹' tsupport f) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hc
    aesop
  exact hK.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_comp_subset_preimage f continuous_subtype_val)

/-- Compactly supported continuous tests are integrable for the actual fundamental measure. -/
theorem bellman_integrable_fundamental_test {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    Integrable (fun q => f q.val) bellmanFundamentalMeasure :=
  (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (bellman_test_compact_subtype hc hs)

/-- Away from the pole, the time integral defining the fundamental density is finite. -/
theorem integrable_bellmanGaussianKernel_time (q : BellmanPuncturedPlane) :
    Integrable (fun t => bellmanGaussianKernel t q.val) bellmanPositiveTimeVolume := by
  let f := fun s => Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
    Real.exp (-3 * q.val.1 ^ 2 / s ^ 3 + 3 * q.val.1 * q.val.2 / s ^ 2 - q.val.2 ^ 2 / s)
  have hf : Measurable f := by fun_prop
  have ha : 0 < q.val.1 ^ 2 + q.val.2 ^ 2 := by
    refine lt_of_le_of_ne (add_nonneg (sq_nonneg q.val.1) (sq_nonneg q.val.2)) ?_
    intro h
    apply q.property
    have hx : q.val.1 = 0 := by nlinarith only [h]
    have hv : q.val.2 = 0 := by grind
    grind
  let C := Real.sqrt 3 / (2 * Real.pi)
  let M := 64 * Real.sqrt 3 / (Real.pi * (q.val.1 ^ 2 + q.val.2 ^ 2) ^ 2)
  have hsmall : IntegrableOn f (Ioc 0 1) := by
    refine (integrableOn_const measure_Ioc_lt_top.ne (C := M)).mono'
      hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change ‖bellmanGaussianKernel ⟨s, hs.1⟩ q.val‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_pos (bellmanGaussianKernel_pos ⟨s, hs.1⟩ q.val)]
    exact bellmanGaussianKernel_le_smallTime ⟨s, hs.1⟩ hs.2 q.val
      (q.val.1 ^ 2 + q.val.2 ^ 2) ha le_rfl
  have hlarge : IntegrableOn f (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hspos : 0 < s := lt_trans (by norm_num) hs
    change ‖bellmanGaussianKernel ⟨s, hspos⟩ q.val‖ ≤ C * s ^ (-2)
    rw [Real.norm_eq_abs, abs_of_pos (bellmanGaussianKernel_pos ⟨s, hspos⟩ q.val)]
    convert (bellmanGaussianKernel_le ⟨s, hspos⟩ q.val) using 1
    rw [Real.rpow_neg hspos.le, Real.rpow_two]
    ring
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    simp
  have hall : IntegrableOn f (Ioi 0) := by
    rw [← hunion]
    exact hsmall.union hlarge
  have hmap : Measure.map Subtype.val
      bellmanPositiveTimeVolume = volume.restrict (Ioi 0) := by
    convert! map_comap_subtype_coe measurableSet_Ioi
      (volume.restrict (Ioi (0 : ℝ))) using 1
    simp
  have hfi : Integrable f (Measure.map Subtype.val
      bellmanPositiveTimeVolume) := by
    rw [hmap]
    exact hall
  exact (MeasurableEmbedding.subtype_coe
    measurableSet_Ioi).integrable_map_iff.mp hfi

/-- The literal fundamental density is finite at every punctured-plane point. -/
theorem bellmanFundamentalDensity_ne_top (q : BellmanPuncturedPlane) :
    bellmanFundamentalDensity q ≠ ⊤ := by
  have h := integrable_bellmanGaussianKernel_time q
  exact (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (ae_of_all _ (fun t => (bellmanGaussianKernel_pos t q.val).le))).mpr h

/-- The literal density's real value is the Bochner integral of the positive kernel. -/
theorem bellmanFundamentalDensity_toReal (q : BellmanPuncturedPlane) :
    (bellmanFundamentalDensity q).toReal =
      ∫ t, bellmanGaussianKernel t q.val ∂bellmanPositiveTimeVolume := (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => (bellmanGaussianKernel_pos t q.val).le)
    (integrable_bellmanGaussianKernel_time q).aestronglyMeasurable).symm

/-- Fundamental-measure integration is the time integral of the literal Gaussian pairing. -/
theorem bellmanFundamentalMeasure_integral_test {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ {q | q ≠ (0, 0)}) :
    (∫ q , f q.val ∂bellmanFundamentalMeasure) =
      ∫ t , (∫ q , bellmanGaussianKernel t q * f q)
        ∂bellmanPositiveTimeVolume := by
  have he : MeasurableEmbedding (Subtype.val : BellmanPuncturedPlane → ℝ × ℝ) :=
    MeasurableEmbedding.subtype_coe isOpen_compl_singleton.measurableSet
  rw [bellmanFundamentalMeasure, integral_withDensity_eq_integral_toReal_smul
    measurable_bellmanFundamentalDensity
    (ae_of_all _ fun q => (bellmanFundamentalDensity_ne_top q).lt_top)]
  simp [bellmanFundamentalDensity_toReal, ← integral_mul_const]
  -- Absolute spacetime integrability of the Gaussian against a compact punctured test.
  have bellman_integrable_gaussian_test : Integrable (fun w =>
        bellmanGaussianKernel w.1 w.2.val * f w.2.val)
        (bellmanPositiveTimeVolume.prod bellmanPuncturedVolume) := by
    have hcp := bellman_test_compact_subtype hc hs
    obtain ⟨a, ha, hb⟩ := bellmanPunctured_compact_lower_bound _ hcp
    have hm : Measurable (fun w : BellmanPositiveTime × BellmanPuncturedPlane =>
        bellmanGaussianKernel w.1 w.2.val * f w.2.val) := by
      apply Continuous.measurable
      exact (continuous_bellmanGaussianKernel.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).mul
        (hf.comp (continuous_subtype_val.comp continuous_snd))
    refine ((integrable_bellmanTimeMajorant a).mul_prod ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport hcp).abs).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_pos (bellmanGaussianKernel_pos w.1 w.2.val)]
    by_cases hq : w.2 ∈ tsupport (fun q => f q.val)
    · exact mul_le_mul_of_nonneg_right
        (bellmanGaussianKernel_le_timeMajorant a ha w.2.val (hb _ hq) w.1) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hq]
  rw [integral_integral_swap
    (f := fun q : BellmanPuncturedPlane => fun t : BellmanPositiveTime =>
      bellmanGaussianKernel t q.val * f q.val)
    (bellman_integrable_gaussian_test).swap]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [← map_bellmanPuncturedVolume_coe, he.integral_map]

/-- The time chart has the polynomial Gaussian derivative on positive time. -/
theorem hasDerivAt_bellmanGaussianTimeChart (t : BellmanPositiveTime) (q : ℝ × ℝ) :
    HasDerivAt (fun s => bellmanGaussianTimeChart s q)
      (bellmanGaussianTimeCoefficient t.val q * bellmanGaussianKernel t q) t.val := by
  -- The positive-time Gaussian solves the forward Kolmogorov equation.
  have hasDerivAt_bellmanGaussianKernel_time : HasDerivAt (fun s => Real.sqrt 3 / (2 * Real.pi * s ^ 2) *
        Real.exp (-3 * q.1 ^ 2 / s ^ 3 + 3 * q.1 * q.2 / s ^ 2 - q.2 ^ 2 / s))
        (-q.2 * deriv (fun x => bellmanGaussianKernel t (x, q.2)) q.1 +
          deriv (fun y => deriv (fun z => bellmanGaussianKernel t (q.1, z)) y) q.2) t.val := by
    -- The time derivative of the exponent, computed at a strictly positive time.
    have hasDerivAt_bellmanGaussianExponent_time : HasDerivAt (fun s => -3 * q.1 ^ 2 / s ^ 3 + 3 * q.1 * q.2 / s ^ 2 - q.2 ^ 2 / s)
          (9 * q.1 ^ 2 / t.val ^ 4 - 6 * q.1 * q.2 / t.val ^ 3 + q.2 ^ 2 / t.val ^ 2) t.val := by
      have ht := ne_of_gt t.property
      convert (((hasDerivAt_const t.val (-3 * q.1 ^ 2)).div
        ((hasDerivAt_id t.val).pow 3) (pow_ne_zero 3 ht)).add
          ((hasDerivAt_const t.val (3 * q.1 * q.2)).div
            ((hasDerivAt_id t.val).pow 2) (pow_ne_zero 2 ht))).sub
              ((hasDerivAt_const t.val (q.2 ^ 2)).div (hasDerivAt_id t.val) ht) using 1
      · rfl
      · dsimp
        field_simp
        ring
    convert (((hasDerivAt_const t.val (Real.sqrt 3)).div
      (((hasDerivAt_id t.val).pow 2).const_mul (2 * Real.pi))
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 (ne_of_gt t.property)))).mul (hasDerivAt_bellmanGaussianExponent_time).exp) using 1
    · rfl
    · rw [(hasDerivAt_bellmanGaussianKernel_position t q.1 q.2).deriv,
        (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2).deriv]
      simp only [bellmanGaussianKernel, bellmanGaussianExponent]
      dsimp
      field_simp
      ring
  convert hasDerivAt_bellmanGaussianKernel_time using 1
  · rfl
  · rw [(hasDerivAt_bellmanGaussianKernel_position t q.1 q.2).deriv,
      (hasDerivAt_deriv_bellmanGaussianKernel_velocity t q.1 q.2).deriv]
    dsimp [bellmanGaussianTimeCoefficient]
    ring

/-- The scalar time chart vanishes at infinite time. -/
theorem bellmanGaussianTimeChart_tendsto_atTop (q : ℝ × ℝ) :
    Tendsto (fun s => bellmanGaussianTimeChart s q) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioi_mem_atTop 0] with s hs
    exact (bellmanGaussianKernel_pos ⟨s, hs⟩ q).le
  · filter_upwards [Ioi_mem_atTop 0] with s hs
    have hspos := hs
    calc
      bellmanGaussianTimeChart s q = bellmanGaussianKernel ⟨s, hspos⟩ q := rfl
      _ ≤ _ := bellmanGaussianKernel_le _ _
      _ = _ := by
        rw [Real.rpow_neg hspos.le, Real.rpow_two]
        ring

/-- Sixth-order exponential decay dominates the inverse-power singularity. -/
theorem bellman_exp_neg_le_inv_six (y : ℝ) (hy : 0 < y) :
    Real.exp (-y) ≤ 720 / y ^ 6 := by
  have hm := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp y hy.le 6) (Real.exp_pos (-y)).le
  have hexp : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp] at hm
  norm_num at hm
  apply (le_div_iff₀ (pow_pos hy 6)).mpr
  linarith

/-- On sets away from the pole, the small-time Gaussian is bounded by a fourth power. -/
theorem bellmanGaussianKernel_le_smallTime_four (t : BellmanPositiveTime)
    (ht : t.val ≤ 1) (q : ℝ × ℝ) (a : ℝ) (ha : 0 < a)
    (hq : a ≤ q.1 ^ 2 + q.2 ^ 2) :
    bellmanGaussianKernel t q ≤
      (360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)) * t.val ^ 4 := by
  have htp := t.property
  have hE : bellmanGaussianExponent t q ≤ -a / (8 * t.val) := by
    refine (bellmanGaussianExponent_le_smallTime t ht q).trans ?_
    gcongr
  have he : Real.exp (bellmanGaussianExponent t q) ≤
      720 / (a / (8 * t.val)) ^ 6 := by
    refine (Real.exp_le_exp.mpr hE).trans ?_
    rw [neg_div]
    exact bellman_exp_neg_le_inv_six _ (by positivity)
  refine (mul_le_mul_of_nonneg_left he
    (by positivity)).trans_eq ?_
  grind

/-- At the pole-free initial endpoint, the time chart is right-continuous. -/
theorem bellmanGaussianTimeChart_continuousWithinAt_zero (q : BellmanPuncturedPlane) :
    ContinuousWithinAt (fun s => bellmanGaussianTimeChart s q.val) (Ici 0) 0 := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  -- The scalar time chart vanishes at the initial endpoint away from the pole.
  have bellmanGaussianTimeChart_tendsto_zero : Tendsto (fun s => bellmanGaussianTimeChart s q.val) (𝓝[>] 0) (𝓝 0) := by
    let a := q.val.1 ^ 2 + q.val.2 ^ 2
    let C := 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)
    have hlim : Tendsto (fun s => C * s ^ 4) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ((tendsto_id.mono_left inf_le_left).pow 4) :
        Tendsto (fun s : ℝ => C * s ^ 4) (𝓝[>] 0) (𝓝 (C * 0 ^ 4)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (bellmanGaussianKernel_pos ⟨s, hs⟩ q.val).le
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with s hs h1
      exact bellmanGaussianKernel_le_smallTime_four ⟨s, hs⟩ h1.le q.val a (bellmanPunctured_sq_pos q) le_rfl
  simpa [ContinuousWithinAt, bellmanGaussianTimeChart] using
    bellmanGaussianTimeChart_tendsto_zero

/-- A continuous polynomial bound for the time-derivative coefficient. -/
def bellmanGaussianTimeWeight (q : ℝ × ℝ) : ℝ :=
  9 * q.1 ^ 2 + 6 * |q.1 * q.2| + q.2 ^ 2 + 2

/-- Time decomposition of the Gaussian derivative bound, for a squared-distance lower bound a. -/
def bellmanDerivativeMajorant (a : ℝ) (t : ℝ) : ℝ :=
  (Ioc 0 1).indicator
    (fun _ => 360 * 8 ^ 6 * Real.sqrt 3 / (Real.pi * a ^ 6)) t +
  (Ioi 1).indicator (fun s => Real.sqrt 3 / (2 * Real.pi) * s ^ (-2 : ℝ)) t

end KineticAleksandrovChallenge
