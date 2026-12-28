module

public import DOZZ.GFF.Field
public import DOZZ.Brownian.ReflectionExponentBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Brownian.Williams.ConditionedBandFinite
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Brownian.Williams.ThinBand
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import Mathlib.MeasureTheory.Constructions.Pi
public import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.ConditionedEntranceProbability
import DOZZ.Brownian.ConditionedKernelGridComparison
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DOZZ.Brownian.ConditionedKernelProbability
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DOZZ.GFF.AnnularEnergyConvergence
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.GFF.EnergyPositivity
public import DOZZ.GFF.Potential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GFF.RadialEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.Distribution.TestFunction
public import DOZZ.GMC.Construction.CircleAverageJointVersion
public import DOZZ.GFFStructure.CircleCovariance
import DOZZ.GFFStructure.HolderVersions
import DOZZ.GFFStructure.GaussianClosure
import Mathlib.Probability.Independence.Basic
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.GMC.Construction.RootedMarkedL1Limit

@[expose] public noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Classical Distributions

namespace DOZZ.Proofs

variable {ν : ℝ} (x : ℝ) {c : ℝ} (t : ℝ≥0) (hν : 0 < ν)

include hν in
/-- From states tending to infinity, a positive-drift conditioned path avoids a fixed lower level
with probability tending to one. -/
theorem lastExitAvoidanceFactor_tendsto_one_atTop :
    Tendsto (fun y  => lastExitAvoidanceFactor ν c y) atTop (𝓝 1) := by
  have hcoef : -2 * ν < 0 := by nlinarith
  have harg : Tendsto (fun y  => -2 * ν * (y - c)) atTop atBot := by
    have hshift := tendsto_atBot_add_const_right _ (2 * ν * c) (tendsto_id.const_mul_atTop_of_neg hcoef)
    grind
  have harg'  :=
    tendsto_id.const_mul_atTop_of_neg hcoef
  have hnum : Tendsto (fun y  => 1 - Real.exp (-2 * ν * (y - c))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp harg)
  have hden : Tendsto (fun y  => 1 - Real.exp (-2 * ν * y)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp harg')
  exact (show Tendsto .. by
      convert hnum.div hden (by norm_num) using 1
      simp).congr' (show (lastExitAvoidanceFactor ν c) =ᶠ[atTop]
      (fun y => (1 - Real.exp _) /
        (1 - Real.exp _)) by
      filter_upwards [eventually_gt_atTop c] with y hy
      grind [lastExitAvoidanceFactor, conditionedH]).symm

/-- A path lies strictly below a fixed upper level at every nonnegative time. -/
def brownianPathStrictlyBelow (x : ℝ) : Set BrownianPath :=
  {q | ∀ t : ℝ≥0, q t < x}

/-- Reflect an upper-conditioned negative-drift path to a positive path started at `x`. -/
def brownianUpperConditionedPositivePath (x : ℝ) (q : BrownianPath) : BrownianPath :=
  ⟨fun t => x - q t, continuous_const.sub q.continuous⟩

include hν

theorem conditionedH_pos_of_pos_LastExitBrownianReferenceShift (hx : 0 < x) :
    0 < conditionedH ν x := by
  rw [conditionedH, ite_eq_right hν.ne']
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith

/-- For the actual Brownian reference law, strict avoidance of `c` by the positive path started
at `x` has mass `a_c(x)`, and after shifting down by `c` its entire future path law is the same
upper-conditioned reference law started at `x-c`. The identity is for every measurable
nonnegative full-path test. -/
theorem brownianBelowConditionedLaw_avoidance_shift_integral {B : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) B) (hc : 0 < c) (hcx : c < x) {F : BrownianPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ q in brownianPathStrictlyBelow (x - c),
        F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν x) =
      ENNReal.ofReal (lastExitAvoidanceFactor ν c x) *
        ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
          brownianBelowConditionedLaw B ν (x - c) := by
  let hx  := conditionedH ν x
  let hxc  := conditionedH ν (x - c)
  have hxcpos : 0 < hxc := conditionedH_pos_of_pos_LastExitBrownianReferenceShift _ hν (sub_pos.mpr hcx)
  have hset : MeasurableSet (brownianPathStrictlyBelow (x - c)) :=
    measurableSet_brownianPath_below _
  have hF' : Measurable (fun q : BrownianPath =>
      F (brownianUpperConditionedPositivePath (x - c) q)) :=
    hF.comp (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      exact measurable_const.sub (ContinuousMap.measurable_eval t))
  have hraw a : MeasurableSet
      {p  | ∀ t : _, driftedBrownianPath (-ν) p t < a} :=
    (measurableSet_brownianPath_below a).preimage (continuous_driftedBrownianPath.measurable.comp
                                                     (measurable_const.prodMk measurable_id))
  have hrawIntegrand :
      ({p  | ∀ t : ℝ≥0,
          driftedBrownianPath (-ν) p t < x}).indicator
        (fun p => (brownianPathStrictlyBelow (x - c)).indicator
          (fun q => F (brownianUpperConditionedPositivePath (x - c) q))
          (driftedBrownianPath (-ν) p)) =
      ({p  | ∀ t : ℝ≥0,
          driftedBrownianPath (-ν) p t < x - c}).indicator
        (fun p => F (brownianUpperConditionedPositivePath (x - c)
          (driftedBrownianPath (-ν) p))) := by
    funext p
    by_cases hp : p ∈ {p  | ∀ t : ℝ≥0,
        driftedBrownianPath (-ν) p t < x - c}
    · have hp'  := (show {p  | ∀ t : ℝ≥0,
      driftedBrownianPath _ p t < x - c} ⊆
      {p  | ∀ t : ℝ≥0,
        driftedBrownianPath (-ν) p t < x} by grind) hp
      have hq : driftedBrownianPath (-ν) p ∈ brownianPathStrictlyBelow (x - c) := by
        assumption
      simp_all
    · simp [hp, show driftedBrownianPath (-ν) p ∉ brownianPathStrictlyBelow (x - c) by assumption]
  have hcoeff : ENNReal.ofReal (hxc / hx) * (ENNReal.ofReal hxc)⁻¹ =
      (ENNReal.ofReal hx)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (conditionedH_pos_of_pos_LastExitBrownianReferenceShift _ hν (by linarith)), div_eq_mul_inv]
    calc
      (ENNReal.ofReal hxc * (ENNReal.ofReal hx)⁻¹) *
          (ENNReal.ofReal hxc)⁻¹ =
        (ENNReal.ofReal hx)⁻¹ *
          (ENNReal.ofReal hxc * (ENNReal.ofReal hxc)⁻¹) := by ac_rfl
      _ = _ := by
        rw [ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
  calc
    _ =
        ∫⁻ q, (brownianPathStrictlyBelow (x - c)).indicator
        (fun q => F (brownianUpperConditionedPositivePath (x - c) q)) q ∂
          brownianBelowConditionedLaw B ν x := by
        rw [lintegral_indicator hset]
    _ = (ENNReal.ofReal hx)⁻¹ *
        ∫⁻ p in {p  | ∀ t : ℝ≥0,
          driftedBrownianPath (-ν) p t < x - c},
            F (brownianUpperConditionedPositivePath (x - c)
              (driftedBrownianPath (-ν) p)) ∂B := by
        rw [lintegral_brownianBelowConditionedLaw B ν x (hF'.indicator hset), ← lintegral_indicator (hraw x)]
        congr 1
        simp_all
    _ = (ENNReal.ofReal hx)⁻¹ *
        ((ENNReal.ofReal hxc) *
          ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
            brownianBelowConditionedLaw B ν (x - c)) := by
        grind [brownianPath_below_lintegral_eq_conditioned]
    _ = _ := by
        rw [show lastExitAvoidanceFactor .. = hxc / hx by grind [lastExitAvoidanceFactor]]
        calc
          _ =
            ((ENNReal.ofReal hx)⁻¹ * ENNReal.ofReal hxc) *
                ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
                  brownianBelowConditionedLaw B ν (x - c) := by ac_rfl
          _ = _ := by
            calc
              _ =
                ((ENNReal.ofReal (hxc / hx) * (ENNReal.ofReal hxc)⁻¹) *
                    ENNReal.ofReal hxc) *
                  ∫⁻ q, F (brownianUpperConditionedPositivePath (x - c) q) ∂
                    brownianBelowConditionedLaw B ν (x - c) := by grind
              _ = _ := by
                congr 1
                calc
                  _ =
                    ENNReal.ofReal (hxc / hx) *
                      ((ENNReal.ofReal hxc)⁻¹ * ENNReal.ofReal hxc) := by ac_rfl
                  _ = _ := by
                    rw [ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]

end DOZZ.Proofs

section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

attribute [local instance] Measure.Subtype.measureSpace

namespace DOZZ.Proofs

abbrev ConditionedUnitInput := Set.Ioo (0 : ℝ) 1

abbrev ConditionedPositiveState := Set.Ioi (0 : ℝ)

abbrev ConditionedEntranceGridPath (n : ℕ) := Fin (n + 1) → ConditionedPositiveState

/-- The entrance quantile as a positive subtype-valued function of one uniform input. -/
def conditionedPositiveEntranceQuantileOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (u : ConditionedUnitInput) :
    ConditionedPositiveState :=
  ⟨cdfGeneralizedQuantile
      (ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t)) u.1,
    conditionedPositiveEntranceQuantile_pos hν ht u.2.1 u.2.2⟩

/-- One fresh uniform input produces the positive subtype version of the explicit transition
quantile. -/
def conditionedPositiveTransitionQuantileOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (x : ConditionedPositiveState)
    (u : ConditionedUnitInput) : ConditionedPositiveState :=
  ⟨conditionedTransitionQuantile ν t x.1 u.1,
    conditionedPositiveTransitionQuantile_pos hν ht x.2 u.2.1 u.2.2⟩

/-- The jointly measurable positive-subtype transition sampler in its start and uniform input. -/
def conditionedPositiveTransitionQuantilePairOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t)
    (z : ConditionedPositiveState × ConditionedUnitInput) : ConditionedPositiveState :=
  ⟨conditionedTransitionQuantile ν t z.1.1 z.2.1,
    conditionedPositiveTransitionQuantile_pos hν ht z.1.2 z.2.2.1 z.2.2.2⟩

theorem measurable_conditionedPositiveTransitionQuantilePairOnSubtype
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) :
    Measurable (conditionedPositiveTransitionQuantilePairOnSubtype ν t hν ht) := (measurable_conditionedTransitionQuantileOn hν ht).subtype_mk

/-- The subtype-valued transition law obtained from one fresh uniform coordinate. -/
def conditionedPositiveTransitionSubtypeMeasure
    (ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (x : ConditionedPositiveState) :
    Measure ConditionedPositiveState :=
  (volume : Measure ConditionedUnitInput).map
    (conditionedPositiveTransitionQuantileOnSubtype ν t hν ht x)

/-- Add the next transition state to a finite positive path. -/
def conditionedPositiveEntranceGridStep
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (x : ConditionedEntranceGridPath n) (u : ConditionedUnitInput) :
    ConditionedPositiveState :=
  conditionedPositiveTransitionQuantilePairOnSubtype ν (dt n) hν (hdt n)
    (x (Fin.last n), u)

theorem measurable_conditionedPositiveEntranceGridStep
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) :
    Measurable  fun z : ConditionedEntranceGridPath n × ConditionedUnitInput =>
      conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2  := (measurable_conditionedPositiveTransitionQuantilePairOnSubtype
                                                            ν _ hν (hdt n)).comp (by fun_prop)

/-- Append one positive state to a finite grid path. -/
def conditionedPositiveEntranceGridAppend
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (z : ConditionedEntranceGridPath n × ConditionedUnitInput) :
    ConditionedEntranceGridPath (n + 1) :=
  fun i => Fin.lastCases
    (conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2) z.1 i

theorem conditionedPositiveEntranceGridAppend_last
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (z : ConditionedEntranceGridPath n × ConditionedUnitInput) :
    conditionedPositiveEntranceGridAppend ν dt hν hdt n z (Fin.last (n + 1)) =
      conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2 := by
  simp [conditionedPositiveEntranceGridAppend]

theorem conditionedPositiveEntranceGridAppend_castSucc
    (ν : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (hdt : ∀ n, 0 < dt n)
    (n : ℕ) (z : ConditionedEntranceGridPath n × ConditionedUnitInput)
    (i : Fin (n + 1)) :
    conditionedPositiveEntranceGridAppend ν dt hν hdt n z i.castSucc = z.1 i := by
  simp [conditionedPositiveEntranceGridAppend]

/-- The finite path law is defined recursively by adding one independent uniform coordinate and
applying the explicit entrance or transition quantile. -/
def conditionedPositiveEntranceGridMeasure
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) :
    (n : ℕ) → Measure (ConditionedEntranceGridPath n)
  | 0 => (volume : Measure ConditionedUnitInput).map (fun u =>
      fun _ : Fin 1 => conditionedPositiveEntranceQuantileOnSubtype ν t₀ hν ht₀ u)
  | n + 1 =>
      ((conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n).prod
        (volume : Measure ConditionedUnitInput)).map (fun z =>
          conditionedPositiveEntranceGridAppend ν dt hν hdt n z)

theorem conditionedPositiveEntranceGridMeasure_zero
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) :
    conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt 0 =
      (volume : Measure ConditionedUnitInput).map (fun u =>
        fun _ : Fin 1 => conditionedPositiveEntranceQuantileOnSubtype ν t₀ hν ht₀ u) := rfl

theorem conditionedPositiveEntranceGridMeasure_succ
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) (n : ℕ) :
    conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt (n + 1) =
      ((conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n).prod
        volume).map  fun z =>
          conditionedPositiveEntranceGridAppend ν dt hν hdt n z  := rfl

/-- The base coordinate of the finite entrance chain has the entrance law. -/
theorem conditionedPositiveEntranceGridMeasure_initial_law
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) :
      (conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt 0).map
  (fun p => (p 0).1) = conditionedPositiveEntranceMeasure ν t₀ := by
  rw [conditionedPositiveEntranceGridMeasure_zero, Measure.map_map (by fun_prop) (by
      apply measurable_pi_iff.mpr
      intro i
      let  := isProbabilityMeasure_conditionedPositiveEntranceMeasure hν ht₀
      exact (show Measurable _ by
          apply Monotone.measurable
          intro u v huv
          exact cdfGeneralizedQuantile_monoOn_Ioo _ u.2 v.2 huv).subtype_mk)]
  change (volume : _).map
      (fun u => (conditionedPositiveEntranceQuantileOnSubtype ν t₀ hν ht₀ u).1) = _
  rw [← show (fun u : ConditionedUnitInput =>
        (conditionedPositiveEntranceQuantileWalkOn ν t₀ dt (fun _ => u)
          hν ht₀ hdt 0).1) =
       fun u => (conditionedPositiveEntranceQuantileOnSubtype ν t₀ hν ht₀ u).1  by rfl]
  let μ := conditionedPositiveEntranceMeasure ν t₀
  let q  :=  cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) 
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_conditionedPositiveEntranceMeasure hν ht₀
  have hqUniform : AEMeasurable q uniformOpenUnit := aemeasurable_cdfGeneralizedQuantile_Ioo μ 
  have hcoe :
      (volume : Measure (Set.Ioo (0 : ℝ) 1)).map Subtype.val = uniformOpenUnit := by
    rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
  calc
    _ = uniformOpenUnit.map q := (AEMeasurable.map_map_of_aemeasurable (by
      rw [hcoe]
      assumption) measurable_subtype_coe.aemeasurable).symm.trans (by grind)
    _ = μ := by
      grind [cdfGeneralizedQuantile_map_uniformOpenUnit]

/-- At every deterministic grid step, the finite entrance-chain law satisfies the Markov
rectangle formula with the explicit positive Doob transition kernel. -/
theorem conditionedPositiveEntranceGridMeasure_markov_rect
    (ν t₀ : ℝ) (dt : ℕ → ℝ) (hν : 0 ≤ ν) (ht₀ : 0 < t₀)
    (hdt : ∀ n, 0 < dt n) (n : ℕ)
    (A : Set (ConditionedEntranceGridPath n)) (B : Set ConditionedPositiveState)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt (n + 1)).map
       fun p => (Fin.init p, p (Fin.last (n + 1))) ) (A ×ˢ B) =
        ∫⁻ x in A,
          conditionedPositiveTransitionSubtypeMeasure ν (dt n) hν (hdt n)
            (x (Fin.last n)) B ∂
          conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n := by
  let μ := conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt n
  let   : IsProbabilityMeasure (volume : Measure ConditionedUnitInput) := by
      refine ⟨?_⟩
      have hcoe :
          (volume : Measure ConditionedUnitInput).map Subtype.val = uniformOpenUnit := by
        rw [MeasurableSet.map_coe_volume measurableSet_Ioo, uniformOpenUnit]
      calc
        _ =
            ((volume : Measure ConditionedUnitInput).map Subtype.val) Set.univ := by
              simp [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
        _ = uniformOpenUnit Set.univ := by grind
        _ = 1 := by simp
  let f (z : ConditionedEntranceGridPath n × ConditionedUnitInput) := conditionedPositiveEntranceGridStep ν dt hν hdt n z.1 z.2
  rw [show (conditionedPositiveEntranceGridMeasure ν t₀ dt hν ht₀ hdt _).map
          _ =
        (μ.prod volume).map  fun z => (z.1, f z)  by
      rw [conditionedPositiveEntranceGridMeasure_succ, Measure.map_map (by fun_prop)
        (by
          apply measurable_pi_iff.mpr
          intro i
          induction i using Fin.lastCases with
          | last =>
              exact (by
                  funext z
                  exact conditionedPositiveEntranceGridAppend_last ν dt hν hdt n z) ▸ measurable_conditionedPositiveEntranceGridStep ν dt hν hdt n
          | cast j =>
              exact (by
                  funext z
                  exact conditionedPositiveEntranceGridAppend_castSucc ν dt hν hdt n z j) ▸ (measurable_pi_apply j).comp measurable_fst)]
      exact congrArg  (μ.prod volume).map  (by
          funext z
          apply Prod.ext
          · funext i
            apply conditionedPositiveEntranceGridAppend_castSucc <;> assumption
          grind [conditionedPositiveEntranceGridAppend_last])]
  exact map_prod_graph_apply_rect μ volume f (measurable_conditionedPositiveEntranceGridStep ν dt hν hdt n)
    _ (by intro x; rfl) A B hA hB

end DOZZ.Proofs

end

namespace DOZZ.Proofs

/-- Radius after fixing the longitudinal coordinate and the transverse radius. -/
def cylindricalRadius (x ρ : ℝ) : ℝ := Real.sqrt (x ^ 2 + ρ ^ 2)

variable {z : Fin 3 → ℝ} (x a : ℝ) {F : ℝ → ℝ≥0∞} {c : ℝ} {H : ℝ → ℝ≥0∞} {ρ : ℝ} (t : ℝ≥0)
  (hF : Measurable F) (b : ℝ) (hc : c ≠ 0) (hρ : 0 < ρ)

theorem continuous_cylindricalRadius : Continuous (cylindricalRadius x) := by
  unfold cylindricalRadius
  fun_prop

include hρ in
theorem cylindricalRadius_pos :
    0 < cylindricalRadius x ρ := by
  apply Real.sqrt_pos.2
  positivity

theorem cylindricalRadius_sq :  cylindricalRadius x ρ  ^ 2 = x ^ 2 + ρ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Every radius greater than the longitudinal magnitude has a unique positive transverse radius. -/
theorem cylindricalRadius_image_Ioi : cylindricalRadius x '' Ioi 0 = Ioi |x| := by
  ext y
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    show |x| < cylindricalRadius ..
    nlinarith only [sq_abs x, sq_pos_of_pos hρ,  cylindricalRadius_pos x hρ ,  cylindricalRadius_sq (ρ := ρ) x ]
  · intro hy
    change _ < y at hy
    have hsq : 0 < y ^ 2 - x ^ 2 := by
      nlinarith only [hy, abs_nonneg x, sq_abs x]
    refine ⟨Real.sqrt _, Real.sqrt_pos.2 hsq, ?_⟩
    unfold cylindricalRadius
    rw [Real.sq_sqrt hsq.le, show x ^ 2 + (y ^ 2 - x ^ 2) = y ^ 2 by ring, Real.sqrt_sq ((abs_nonneg x).trans_lt hy).le]

include hρ in
/-- The cylindrical radial substitution has derivative `ρ / sqrt(x²+ρ²)`. -/
theorem hasDerivAt_cylindricalRadius :
    HasDerivAt (cylindricalRadius x) (ρ / cylindricalRadius x ρ) ρ := by
  have hnonzero : x ^ 2 + ρ ^ 2 ≠ 0 := by
    positivity
  have hder := (((hasDerivAt_id ρ).pow 2).const_add _).sqrt hnonzero
  simp at hder
  change HasDerivAt (cylindricalRadius x) (2 * ρ / (2 * cylindricalRadius ..)) ρ at hder
  grind

/-- The one-dimensional Jacobian cancels the radial weight, including arbitrary nonnegative tests. -/
theorem lintegral_cylindricalRadius :
     ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F (cylindricalRadius x ρ)  =
      ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y := by
  have hchange := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun ρ hρ => (hasDerivAt_cylindricalRadius x hρ).hasDerivWithinAt)
    (show StrictMonoOn (cylindricalRadius x) _ by
      intro a ha b hb hab
      change 0 < a at ha
      have hsa := cylindricalRadius_sq (ρ := a) x
      have hsb := cylindricalRadius_sq (ρ := b) x
      have hpb := cylindricalRadius_pos x hb
      nlinarith).injOn fun y => ENNReal.ofReal y * F y
  rw [cylindricalRadius_image_Ioi] at hchange
  rw [hchange]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro ρ hρ
  have hy := cylindricalRadius_pos x hρ
  dsimp only
  rw [abs_of_pos (div_pos hρ hy), ← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hρ.le hy.le),
    div_mul_cancel₀ _ hy.ne']

include hF in
/-- Ordinary complex-plane polar integration contributes the transverse angular factor `2π`. -/
theorem lintegral_complex_cylindricalRadius :
     ∫⁻ w : ℂ, F (cylindricalRadius x ‖w‖)  =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ρ in Ioi 0, ENNReal.ofReal ρ * F (cylindricalRadius x ρ) := by
  have hm : Measurable  fun p : ℝ × ℝ => _ * F (cylindricalRadius x p.1)  :=
    measurable_fst.ennreal_ofReal.mul (hF.comp ((continuous_cylindricalRadius x).measurable.comp
      measurable_fst))
  exact (Complex.lintegral_comp_polarCoord_symm _).symm.trans ((Eq.trans (by
apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
intro p hp
simp [abs_of_pos hp.1]) (setLIntegral_prod _ hm.aemeasurable)).trans (Eq.trans (by
grind [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, lintegral_mul_const', ENNReal.ofReal_ne_top]) (mul_comm ..)))

/-- The triangular longitudinal/radial region after the positive-radius substitution. -/
def cylindricalStrip (F H : ℝ → ℝ≥0∞) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if |p.1| < p.2 then ENNReal.ofReal p.2 * F p.2 * H p.1 else 0

/-- Vertical sections are exactly the radial tails `y > |x|`. -/
theorem lintegral_cylindricalStrip_right :
     ∫⁻ y, cylindricalStrip F H (x, y)  =
      ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y * H x := by
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro y
  rfl

include hF in
/-- Cylindrical integration on `ℝ × ℂ`: an arbitrary longitudinal weight is integrated on each
radial cross-section, without spherical coordinates or an angular disintegration theorem. -/
theorem lintegral_radial_longitudinal (hH : Measurable H) :
     ∫⁻ p : ℝ × ℂ, F (cylindricalRadius p.1 ‖p.2‖) * H p.1  =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ y in Ioi 0,  ENNReal.ofReal y * F y  * ∫⁻ x in Ioo (-y) y, H x := by
  have hradius : Continuous  fun p : ℝ × ℂ => cylindricalRadius p.1 ‖p.2‖  := by
    unfold cylindricalRadius
    fun_prop
  have hmeas : Measurable  fun p : ℝ × ℂ => F _ * H p.1  :=
    (hF.comp hradius.measurable).mul (hH.comp measurable_fst)
  have hsection (x : ℝ) :
       ∫⁻ w : ℂ, F (cylindricalRadius x ‖w‖) * H x  =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ y in Ioi |x|, ENNReal.ofReal y * F y * H x := by
    rw [lintegral_mul_const _ (show Measurable  fun w  => F (cylindricalRadius ..)  from
      hF.comp ((continuous_cylindricalRadius x).comp continuous_norm).measurable), show  ∫⁻ w : ℂ, F _  = ENNReal.ofReal _ * ∫⁻ y in Ioi _, ENNReal.ofReal y * F y by rw [lintegral_complex_cylindricalRadius x hF, lintegral_cylindricalRadius], lintegral_mul_const _ (by fun_prop), mul_assoc]
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  simp_rw [hsection]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show  ∫⁻ x, ∫⁻ y in Ioi _, ENNReal.ofReal y * F y * H x  = ∫⁻ y in Ioi (0 : ℝ),  ENNReal.ofReal y * F y  * ∫⁻ x in Ioo _ y, H x by
      calc
        _ = ∫⁻ y, ∫⁻ x, cylindricalStrip F H (x, y) := Eq.trans (by simp_rw [lintegral_cylindricalStrip_right]) (lintegral_lintegral_swap (((measurable_snd.ennreal_ofReal.mul (hF.comp measurable_snd)).mul
                                                                                                                                       (hH.comp measurable_fst)).ite
                                                                                                                                         (measurableSet_lt  continuous_fst.abs.measurable  measurable_snd) measurable_const).aemeasurable)
        _ = ∫⁻ y,  ENNReal.ofReal y * F y  * ∫⁻ x in Ioo (-y) y, H x := by
          simp_rw [show ∀ (y : ℝ),  ∫⁻ x, cylindricalStrip F H (x, y)  =  ENNReal.ofReal y * F y  * ∫⁻ x in Ioo (-y) y, H x from fun y => (Eq.trans (by
           simp [cylindricalStrip, indicator, abs_lt]) (lintegral_indicator measurableSet_Ioo _)).trans (lintegral_const_mul _ hH)]
        _ = _ := by
          symm
          apply setLIntegral_eq_of_support_subset
          intro y hy
          simp_all]

include hc in
/-- Explicit longitudinal exponential integral, allowing either sign of the tilt. -/
theorem integral_exp_longitudinal {y : ℝ} (hy : 0 ≤ y) :
     ∫ x in Ioo (-y) y, Real.exp (c * x)  = 2 * Real.sinh (c * y) / c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_mul_left Real.exp hc, integral_exp, Real.sinh_eq]
  ring_nf

/-- The longitudinal/transverse coordinate equivalence for the actual three-real carrier. -/
def cylindricalCoordinates : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℂ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi.symm)

/-- Cylindrical coordinates preserve three-dimensional Lebesgue volume. -/
theorem cylindricalCoordinates_measurePreserving : MeasurePreserving cylindricalCoordinates := ((MeasurePreserving.id volume).prod
                                                                                           Complex.volume_preserving_equiv_pi.symm).comp
                                                                                             (volume_preserving_piFinSuccAbove _ 0)

/-- The longitudinal component is the first Cartesian component. -/
theorem cylindricalCoordinates_fst : (cylindricalCoordinates z).1 = z 0 := rfl

/-- Cartesian Euclidean norm equals the cylindrical radius. -/
theorem cylindricalCoordinates_radius :
    cylindricalRadius (cylindricalCoordinates z).1 ‖(cylindricalCoordinates z).2‖ =
      ‖WithLp.toLp 2 z‖ := by
  rw [cylindricalRadius, cylindricalCoordinates_fst, show  z 0  ^ 2 + ‖(cylindricalCoordinates z).2‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 by
      rw [show ‖(cylindricalCoordinates z).2‖ ^ 2 =  z 1  ^ 2 +  z 2  ^ 2 by
          change ‖Complex.measurableEquivPi.symm _‖ ^ 2 = _
          rw [Complex.sq_norm]
          simp [Complex.normSq_apply, Fin.tail, pow_two]]
      simpa [Fin.sum_univ_succ] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 z)).symm, Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegative integrals transport directly to the three-real Cartesian carrier. -/
theorem lintegral_cylindricalCoordinates (f : ℝ × ℂ → ℝ≥0∞) :
     ∫⁻ z , f (cylindricalCoordinates z)  = ∫⁻ p , f p :=
  cylindricalCoordinates_measurePreserving.lintegral_comp_emb
    cylindricalCoordinates.measurableEmbedding f

include hF hc

/-- Weighted radial identity on the exact Euclidean three-coordinate carrier. -/
theorem lintegral_three_radial_exp :
     ∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖ * ENNReal.ofReal (Real.exp (c * z 0))  =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi 0,
        F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) := by
  rw [← show  ∫⁻ p : ℝ × ℂ, F _ * ENNReal.ofReal _  = ENNReal.ofReal _ * ∫⁻ y in Ioi _, F y * ENNReal.ofReal _ by
      have hH : Measurable  fun x  => ENNReal.ofReal (Real.exp (c * x))  := by fun_prop
      rw [lintegral_radial_longitudinal hF hH, show  ∫⁻ y in Ioi _,  ENNReal.ofReal y * F y  *
          ∫⁻ x in Ioo _ y, ENNReal.ofReal _  =
          ENNReal.ofReal _ * ∫⁻ y in Ioi _,
            F y * ENNReal.ofReal (y * Real.sinh (c * y) / c) by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro y hy
          dsimp only
          rw [show  ∫⁻ x in Ioo _ y, ENNReal.ofReal _  = ENNReal.ofReal _ by
              rw [← ofReal_integral_eq_lintegral_ofReal (((show Continuous _ by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
                (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le),
                integral_exp_longitudinal hc hy.le], show 2 * Real.sinh _ / c = 2 * (Real.sinh _ / c) by ring, show y * Real.sinh _ / c = y * (Real.sinh _ / c) by ring, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul hy.le]
          ring, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      grind, ← lintegral_cylindricalCoordinates]
  grind [cylindricalCoordinates_radius, cylindricalCoordinates_fst]

omit hc

/-- The Maxwell radial integration formula on the same Cartesian carrier. -/
theorem lintegral_three_radial_zero :
     ∫⁻ z : Fin 3 → ℝ, F ‖WithLp.toLp 2 z‖  =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ y in Ioi 0, F y * ENNReal.ofReal (y ^ 2) := by
  rw [← show  ∫⁻ p : ℝ × ℂ, F _  = ENNReal.ofReal _ * ∫⁻ y in Ioi _, F y * ENNReal.ofReal _ by
      have h := lintegral_radial_longitudinal (F := F) (H := fun _ => 1) hF measurable_const
      simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ,
        Real.volume_Ioo] at h
      rw [h, show  ∫⁻ y in Ioi _, ENNReal.ofReal y * F y * ENNReal.ofReal _  =
          ENNReal.ofReal _ * ∫⁻ y in Ioi _, F y * ENNReal.ofReal (y ^ 2) by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro y hy
          dsimp only
          rw [show y - -y = 2 * y by ring, ENNReal.ofReal_mul (by positivity), pow_two,
            ENNReal.ofReal_mul hy.le]
          ring, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf, ← lintegral_cylindricalCoordinates]
  apply lintegral_congr
  intro z
  rw [cylindricalCoordinates_radius]

omit hF

/-- The concrete equator GFF supplies an unconditional Wiener probability law on paths. -/
theorem exists_wienerPathMeasure :
    ∃ W : Measure BrownianPath, IsProbabilityMeasure W ∧
      IsBrownianReal (fun t p => p t) W := by
  obtain ⟨_, _, P, _, hX⟩ := exists_equatorGFF
  have := hX.1
  obtain ⟨Xc, hc⟩ := exists_equatorGFF_circle_average_witness hX
  obtain ⟨Y, hY, _, hYcont, _⟩ :=
    exists_continuous_circleAverage hX hc
  have hYcont := ae_of_all P hYcont
  exact ⟨P.map _,
    by infer_instance, brownianContinuousPath_isBrownian (show IsBrownianReal _ P ∧ IsBrownianReal _ P by
                                                   have hpre := circleAverage_origin_preBrownian hX hY
                                                   exact ⟨brownian_of_preBrownian_circle_path Y
                                                       (fun t  => ((0 : ℂ), t)) (by fun_prop) hpre.1 hYcont,
                                                     brownian_of_preBrownian_circle_path Y
                                                       (fun t  => ((0 : ℂ), -t)) (by fun_prop) hpre.2.1 hYcont⟩).1⟩

/-- A fixed representative of the proved Wiener path law. -/
def wienerPathMeasure : Measure BrownianPath :=
  Classical.choose exists_wienerPathMeasure

instance isProbabilityMeasure_wienerPathMeasure : IsProbabilityMeasure wienerPathMeasure :=
  (Classical.choose_spec exists_wienerPathMeasure).1

/-- The canonical path evaluations under the chosen Wiener law are Brownian. -/
theorem wienerPathMeasure_isBrownian :
    IsBrownianReal (fun t p => p t) wienerPathMeasure :=
  (Classical.choose_spec exists_wienerPathMeasure).2

/-- The three-coordinate probability space for the unconditional radial construction. -/
def wienerTripleMeasure : Measure BrownianTriple :=
  brownianTripleMeasure wienerPathMeasure

instance isProbabilityMeasure_wienerTripleMeasure : IsProbabilityMeasure wienerTripleMeasure :=
  inferInstanceAs (IsProbabilityMeasure (brownianTripleMeasure wienerPathMeasure))

/-- Each of the three coordinate processes is a continuous real Brownian motion. -/
theorem wienerTriple_coordinate_isBrownian (i : Fin 3) :
    IsBrownianReal (fun t V => (V i) t) wienerTripleMeasure :=
  by
  refine { toIsPreBrownianReal := ?_, cont :=  ae_of_all _ fun V => (V i).continuous  }
  · refine ⟨?_⟩
    intro I
    exact (wienerPathMeasure_isBrownian.toIsPreBrownianReal.hasLaw I).comp (brownianTriple_coordinatePath_hasLaw ..)

/-- The coordinate paths are mutually independent as whole random continuous paths. -/
theorem wienerTriple_coordinatePaths_independent :
    iIndepFun (fun i  => fun V  => V i) wienerTripleMeasure :=
  by
  show iIndepFun _ (brownianTripleMeasure wienerPathMeasure)
  rw [brownianTripleMeasure]
  exact iIndepFun_pi fun _ => measurable_id.aemeasurable

/-- All three coordinates start from zero on a single full-probability event. -/
theorem wienerTriple_zero_ae :
    ∀ᵐ V ∂wienerTripleMeasure, ∀ i , V i 0 = 0 := by
  apply ae_all_iff.mpr
  intro i
  exact (wienerTriple_coordinate_isBrownian i).eval_zero_ae_eq_zero

/-- Applying the radial map now gives an unconditional continuous-path probability candidate.
Its entrance FDD characterization is a separate analytic identification. -/
def rogersPitmanWienerMeasure (μ : ℝ) : Measure BrownianPath :=
  rogersPitmanEntranceMeasure μ wienerPathMeasure

instance isProbabilityMeasure_rogersPitmanWienerMeasure (μ : ℝ) :
    IsProbabilityMeasure (rogersPitmanWienerMeasure μ) :=
  inferInstanceAs (IsProbabilityMeasure (rogersPitmanEntranceMeasure μ wienerPathMeasure))

/-- Reflection of the unconditional radial construction. -/
def negativeRogersPitmanWienerMeasure (μ : ℝ) : Measure BrownianPath :=
  negativeRogersPitmanEntranceMeasure μ wienerPathMeasure

instance isProbabilityMeasure_negativeRogersPitmanWienerMeasure (μ : ℝ) :
    IsProbabilityMeasure (negativeRogersPitmanWienerMeasure μ) :=
  inferInstanceAs
    (IsProbabilityMeasure (negativeRogersPitmanEntranceMeasure μ wienerPathMeasure))

/-- The actual radial path candidate starts at zero. -/
theorem rogersPitmanWienerMeasure_zero_ae (μ : ℝ) :
    ∀ᵐ p ∂rogersPitmanWienerMeasure μ, p 0 = 0 := by
  apply (ae_map_iff (measurable_rogersPitmanPath μ).aemeasurable
    ((measurableSet_singleton _).preimage (ContinuousMap.measurable_eval 0))).mpr
  exact wienerTriple_zero_ae.mono (rogersPitmanPath_zero μ)

/-- The drifted Gaussian coordinates at a fixed time remain mutually independent. -/
theorem wienerTriple_drifted_eval_hasLaw :
    HasLaw (fun V  => fun i  =>
      V i t +  if i = 0 then a * t else 0 )
      (Measure.pi  fun i  => gaussianReal (if i = 0 then a * t else 0) t )
      wienerTripleMeasure := by
  apply (wienerTriple_coordinatePaths_independent.comp
(fun i p => p t +  if i = 0 then a * t else 0 )
fun _ => (ContinuousMap.measurable_eval t).add_const _).hasLaw_pi
  intro i
  simpa only [zero_add, Function.comp_def] using gaussianReal_add_const
    ((wienerTriple_coordinate_isBrownian i).hasLaw_eval t)
    _

/-- The unconditional radial evaluation has an explicit Gaussian-norm pushforward law.
Identifying this pushforward with the entrance density is the analytic spherical-integration step. -/
theorem rogersPitmanWienerMeasure_eval_map :
    (rogersPitmanWienerMeasure a).map (fun p => p t) =
      (Measure.pi  fun i : Fin 3 => gaussianReal
        (if i = 0 then a * t else 0) t ).map
           fun z => ‖WithLp.toLp 2 z‖  := by
  rw [rogersPitmanWienerMeasure, rogersPitmanEntranceMeasure,
    Measure.map_map (ContinuousMap.measurable_eval t) (measurable_rogersPitmanPath a)]
  have hmap := (wienerTriple_drifted_eval_hasLaw a t).map_eq
  calc
    _ = (wienerTripleMeasure.map fun V => fun i =>
       V i t +  if i = 0 then a * t else 0 ).map
           fun z => ‖WithLp.toLp 2 z‖  := by
      symm
      exact Measure.map_map (by fun_prop)
        (measurable_pi_iff.mpr fun i =>
           ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).add_const _)
    _ = _ := by grind

/-- Moving the left logarithmic endpoint to log eight puts the entire source annulus in the
reference disk of radius one eighth, whatever the interval length. -/
theorem lateral_shifted_annulus_subset_reference_ball :
    lateralLogAnnulus (a + (Real.log 8 - a)) (b + (Real.log 8 - a)) ⊆
      Metric.ball 0 (1 / 8) := by
  grind [Real.exp_neg, Real.exp_log, lateralLogAnnulus_subset_ball]

/-- The full pointwise positive subcritical range holds for every given lateral chaos.
Translation and radial independence remove all source-ball and annular moment premises. -/
theorem lateralGMC_interval_nonnegative_moment_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ} {Z : Ω → Measure ℝ} (hZ : IsLateralGMCOf P γ Z) {q : ℝ} (hq : 0 ≤ q) (hcrit : q < 4 / γ ^ 2) :
     ∫⁻ ω,  Z ω (Ioc a b)  ^ q ∂P  < ⊤ := by
  rw [← lateralGMC_interval_moment_translation_eq a b q hZ (Real.log 8 - a)]
  obtain ⟨X, M, hS⟩ := hZ.2.2.2.2.2.2.2.2
  exact sourceLateral_interval_moment_finite_of_annular γ _ _ q hZ.2.2.2.1 hS (by
      apply lt_of_le_of_lt _ (gmc_reference_nonnegative_moment_finite hS.1 hZ.1 hq hcrit (by positivity) le_rfl hS.2.1)
      exact lintegral_mono fun ω => ENNReal.rpow_le_rpow
       (measure_mono (lateral_shifted_annulus_subset_reference_ball ..)) hq)

/-- A single fixed chart disk is retained in the unit logarithmic annulus. -/
theorem lateralUnitBlock_retained_disk_subset_annulus :
    Metric.ball ((3 / 4 : ℝ) : ℂ) (1 / 8) ⊆ lateralLogAnnulus 0 1 := by
  have he : Real.exp (-1) ≤  1 / 2  := by
    have h := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ Real.exp 1)
  have hn : ‖((3 / 4 : ℝ) : ℂ)‖ = (3 / 4 : ℝ) := by
    simp
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  apply (mem_lateralLogAnnulus_iff ..).mpr
  have hlo := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) z
  rw [hn, norm_sub_rev] at hlo
  have hhi := norm_add_le (z - (3 / 4 : ℝ)) ((3 / 4 : ℝ) : ℂ)
  rw [sub_add_cancel, hn] at hhi
  constructor
  · linarith
  · simpa using  show ‖z‖ < 1 by linarith

end DOZZ.Proofs
