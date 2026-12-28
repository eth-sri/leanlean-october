module

public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.Brownian.ConditionedEntranceProbability
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import DOZZ.Brownian.ConditionedFDDMeasure
import DOZZ.Brownian.ConditionedKernelProbability
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.CondDistrib
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Brownian.Coupling.RadialTransition
public import DOZZ.Brownian.ReflectionRLimit
public import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.Coupling.GaussianRadius
public import DOZZ.Brownian.ReflectionExponentBounds
import DOZZ.Brownian.LateralUnitBlock.LateralInverse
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
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Algebra.Group.Basic
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Statements.FourPoint.FourPointSExp
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical

namespace DOZZ.Proofs

/-- The conditioned path's positive coordinate escapes every fixed lower interval in real
measure at large deterministic times. -/
theorem conditionedPositiveStateAt_measureReal_Iic_tendsto_zero_atTop {ν : ℝ} {P : Measure BrownianPath} (hP : IsNegativeConditionedBrownianLaw ν P) (hν : 0 < ν) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t  => P.real {p | -(p t) ≤ c})
      atTop (𝓝 0) := by
  apply ((show Tendsto (fun t : ℝ => ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) c) atTop _ by
      have hupper  := by
          simpa only [mul_zero] using
            (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 2 : ℝ))).const_mul
              (Real.sqrt (2 / Real.pi) * c ^ 3)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto ..)
        hupper
        (Filter.Eventually.of_forall fun t =>
          ProbabilityTheory.cdf_nonneg ..)
        ((show ∀ᶠ t  in atTop,
          0 ≤ ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν t) c ∧
          ProbabilityTheory.cdf _ c ≤
            Real.sqrt _ * c ^ 3 * t ^ (-(3 / 2 : ℝ)) by
          filter_upwards [eventually_gt_atTop 0] with t ht
          have hνcdf := conditionedPositiveEntranceDensity_drift_cdf_le (z := c) (ν := 0) (ν' := ν) (by norm_num) hν.le ht
          exact ⟨ProbabilityTheory.cdf_nonneg .., (show ProbabilityTheory.cdf _ c ≤
             ProbabilityTheory.cdf _ c by
               grind [conditionedPositiveEntranceMeasure_cdf_eq_integral]).trans ((show ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure 0 t) c ≤ Real.sqrt (2 / Real.pi) * c ^ 3 / t ^ (3 / 2 : ℝ) by
              let f  := conditionedPositiveEntranceDensity 0 t
              let S  := Set.Ioc 0 c
              let K  := Real.sqrt (2 / Real.pi) * c ^ 2 / t ^ (3 / 2 : ℝ)
              let g  := S.indicator fun _ => K
              have hfg : ∀ y ∈ Set.Iic c, f y ≤ g y := by
                intro y hy
                by_cases hy0 : y ≤ 0
                · have hfy : f y = 0 := by
                    grind [conditionedPositiveEntranceDensity]
                  simp_all [g, S]
                · have hypos : 0 < y := lt_of_not_ge hy0
                  have hdensity : f y =
                      Real.sqrt (2 / Real.pi) * y ^ 2 / t ^ (3 / 2 : ℝ) *
                        Real.exp (-y ^ 2 / (2 * t)) := by
                    grind [conditionedPositiveEntranceDensity]
                  have hexp : Real.exp (-y ^ 2 / (2 * t)) ≤ 1 := by
                    apply Real.exp_le_one_iff.mpr
                    apply div_nonpos_of_nonpos_of_nonneg
                    · exact neg_nonpos.mpr (sq_nonneg y)
                    positivity
                  have hySq : y ^ 2 ≤ c ^ 2 := by
                    bound
                  have hcoeff : 0 ≤ Real.sqrt (2 / Real.pi) * c ^ 2 :=
                    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg c)
                  have hnum : Real.sqrt (2 / Real.pi) * y ^ 2 * Real.exp (-y ^ 2 / (2 * t)) ≤
                      Real.sqrt (2 / Real.pi) * c ^ 2 := by
                    calc
                      _ ≤ Real.sqrt (2 / Real.pi) * c ^ 2 * Real.exp (-y ^ 2 / (2 * t)) := by
                        gcongr
                      _ ≤ _ := by
                        bound
                  have hden : 0 < t ^ (3 / 2 : ℝ) := by positivity
                  have hbound : f y ≤ K := by
                    rw [hdensity]
                    dsimp [K]
                    exact (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden.le))).trans_eq (by ring)
                  grind [Set.indicator_of_mem]
              have hmono := setIntegral_mono_on (integrable_conditionedPositiveEntranceDensity (by norm_num) ht).integrableOn (show Integrable g _ by
                  exact (integrable_indicator_iff measurableSet_Ioc).2
                    (integrableOn_const  measure_Ioc_lt_top.ne )).integrableOn
                measurableSet_Iic hfg
              have hupper :  ∫ y in Set.Iic c, g y  = K * c := by
                change  ∫ y in Set.Iic c, S.indicator _ y  = _
                rw [setIntegral_indicator measurableSet_Ioc,
                  Set.inter_eq_right.mpr (by grind), setIntegral_const, smul_eq_mul]
                change  volume.real (Set.Ioc 0 c)  * K = _
                rw [Real.volume_real_Ioc_of_le hc.le]
                ring
              grind [conditionedPositiveEntranceMeasure_cdf_eq_integral]).trans_eq (by grind [Real.rpow_neg]))⟩).mono fun _ h => h.2)).comp (NNReal.tendsto_coe_atTop.mpr
                (tendsto_id : Tendsto ..))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  have hstate : P.real {p | -(p t) ≤ c} = ProbabilityTheory.cdf (conditionedPositiveEntranceMeasure ν (t : ℝ)) c := by
      let X (p : BrownianPath) := -(p t)
      have hX : Measurable X := (ContinuousMap.measurable_eval t).neg
      have : IsProbabilityMeasure (conditionedPositiveEntranceMeasure ν (t : ℝ)) :=
        isProbabilityMeasure_conditionedPositiveEntranceMeasure hP.1 ht
      change P.real (X ⁻¹' Set.Iic c) = _
      rw [← map_measureReal_apply hX measurableSet_Iic,
        show P.map _ = conditionedPositiveEntranceMeasure .. by
          let X (p : BrownianPath) := -(p t)
          let Y (p : BrownianPath) := -(p (t + 1))
          have hX : Measurable X := (ContinuousMap.measurable_eval t).neg
          have hY : Measurable Y := (ContinuousMap.measurable_eval _).neg
          have hpair : P.map (fun p => (-(p t), -(p (t + (1 : NNReal))))) = conditionedPositiveEntranceMeasure ν (t : ℝ) ⊗ₘ conditionedPositiveTransitionKernelOnReal ν ((1 : NNReal) : ℝ) := by
              have hentrance : Measurable  fun x : ℝ =>
                  ENNReal.ofReal (conditionedPositiveEntranceDensity ν (t : ℝ) x)  :=
                ENNReal.measurable_ofReal.comp
                  (measurable_conditionedPositiveEntranceDensity_arg (ν := ν) _)
              have htransition := measurable_conditionedPositiveTransitionKernelOnReal_density (ν := ν) ((1 : NNReal) : ℝ)
              have hdensity : (fun z : ℝ × ℝ =>
                  ENNReal.ofReal (conditionedPositiveEntranceDensity ν (t : ℝ) z.1) *
                     if 0 < z.1 then
                      ENNReal.ofReal (conditionedPositiveTransitionDensity ν ((1 : NNReal) : ℝ) z.1 z.2)
                    else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 z.2) ) =
                   fun z => ENNReal.ofReal (max 0
                    (conditionedPositiveEntranceDensity ν (t : ℝ) z.1 *
                      conditionedPositiveTransitionDensity ν ((1 : NNReal) : ℝ) z.1 z.2))  := by
                funext z
                by_cases hx : 0 < z.1
                · have he  :=
                    conditionedPositiveEntranceDensity_nonneg hP.1 _ ht z.1
                  simp_all
                · simp [show conditionedPositiveEntranceDensity ν (t : ℝ) z.1 = 0 by grind [conditionedPositiveEntranceDensity]]
              have hcompAux :
                  (volume.withDensity
                      fun x => ENNReal.ofReal (conditionedPositiveEntranceDensity ν t x)) ⊗ₘ
                    ((Kernel.const ℝ volume).withDensity
                      fun x y => if 0 < x then
                       ENNReal.ofReal (conditionedPositiveTransitionDensity ν (1 : NNReal) x y)
                     else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 y)) =
                    (volume.prod volume).withDensity  fun z =>
                      ENNReal.ofReal (conditionedPositiveEntranceDensity ν t z.1) *
                       if 0 < z.1 then
                          ENNReal.ofReal (conditionedPositiveTransitionDensity ν (1 : NNReal) z.1 z.2)
                        else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 z.2)   := by
                grind [Measure.withDensity_compProd_withDensity, Measure.compProd_const]
              have hcomp : conditionedPositiveEntranceMeasure ν t ⊗ₘ
                  conditionedPositiveTransitionKernelOnReal ν (1 : NNReal) =
                    volume.withDensity  fun z =>
                      ENNReal.ofReal (conditionedPositiveEntranceDensity ν t z.1) *
                         if 0 < z.1 then
                          ENNReal.ofReal (conditionedPositiveTransitionDensity ν (1 : NNReal) z.1 z.2)
                        else ENNReal.ofReal (conditionedPositiveEntranceDensity ν 1 z.2)   := by
                assumption
              rw [negativeConditionedLaw_twoTime_positiveFDD hP (1 : NNReal) ht (by norm_num)]
              grind
          have hpair' : P.map (fun p => (X p, Y p)) =
              conditionedPositiveEntranceMeasure ν t ⊗ₘ
                conditionedPositiveTransitionKernelOnReal ν (1 : ℝ) := by
            grind [NNReal.coe_one]
          have : IsMarkovKernel (conditionedPositiveTransitionKernelOnReal ν (1 : ℝ)) :=
            by
              refine ⟨fun x => ?_⟩
              by_cases hx : 0 < x
              · rw [show conditionedPositiveTransitionKernelOnReal ν (1) x = conditionedPositiveTransitionMeasure ν (1) x by
                    rw [conditionedPositiveTransitionKernelOnReal, Kernel.withDensity_apply
                      (Kernel.const ℝ volume)
                      (measurable_conditionedPositiveTransitionKernelOnReal_density  (1)), Kernel.const_apply]
                    simp [conditionedPositiveTransitionMeasure, hx]]
                apply isProbabilityMeasure_conditionedPositiveTransitionMeasure <;> grind
              · rw [show conditionedPositiveTransitionKernelOnReal ν (1) x = conditionedPositiveEntranceMeasure ν 1 by
                    rw [conditionedPositiveTransitionKernelOnReal, Kernel.withDensity_apply
                      (Kernel.const ℝ volume)
                      (measurable_conditionedPositiveTransitionKernelOnReal_density  (1)), Kernel.const_apply]
                    grind [conditionedPositiveEntranceMeasure]]
                apply isProbabilityMeasure_conditionedPositiveEntranceMeasure <;> grind
          have hstate : P.map X = (P.map fun p => (X p, Y p)).fst := by
            rw [Measure.fst_map_prodMk hX hY]
          exact (Eq.trans (by rfl) hstate).trans (Eq.trans (congrArg Measure.fst hpair') (Measure.fst_compProd ..)),
        ProbabilityTheory.cdf_eq_real]
  grind

/-- Stop and hold all three actual coordinate paths at one deterministic time. -/
def wienerTripleStop (s : ℝ≥0) (V : BrownianTriple) : BrownianTriple :=
  fun i => stopBrownianPath (V i) s

/-- Restart all three actual coordinate paths with zero future increments. -/
def wienerTripleShift (s : ℝ≥0) (V : BrownianTriple) : BrownianTriple :=
  fun i => brownianShiftPath s (V i)

variable {n : ℕ} (s t dt : ℝ≥0) (times : Fin n → ℝ≥0) (V : BrownianTriple)

theorem measurable_wienerTripleStop : Measurable (wienerTripleStop s) := by
  apply measurable_pi_iff.mpr
  intro i
  exact  continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))

/-- Centered vector evaluation of the actual coordinate paths. -/
def wienerVectorEval (t : ℝ≥0) (V : BrownianTriple) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => V i t)

theorem measurable_wienerVectorEval : Measurable (wienerVectorEval t) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- Stopping retains the actual vector value at the stopping time. -/
theorem wienerVectorEval_stop :
    wienerVectorEval s (wienerTripleStop s V) = wienerVectorEval s V := by
  apply WithLp.ofLp_injective 2
  funext i
  change V i _ = V i s
  simp

/-- The actual shifted path reconstructs every future vector value from its start and increment. -/
theorem wienerVectorEval_shift_add :
    wienerVectorEval s V + wienerVectorEval dt (wienerTripleShift s V) = wienerVectorEval (s + dt) V := add_eq_of_eq_sub' rfl

/-- The Wiener vector has the actual centered Euclidean Gaussian evaluation law. -/
theorem wienerVectorEval_hasLaw :
    HasLaw (wienerVectorEval t) (radialGaussianVectorMeasure t) wienerTripleMeasure :=
  by
  have hmap : HasLaw (WithLp.toLp 2)
      (radialGaussianVectorMeasure t) _ :=
    ⟨by fun_prop, rfl⟩
  exact hmap.comp ((wienerTriple_coordinatePaths_independent.comp
           _ fun _ => ContinuousMap.measurable_eval t).hasLaw_pi fun i => (wienerTriple_coordinate_isBrownian i).hasLaw_eval t)

/-- Deterministic-time vector Markov identity retains arbitrary measurable tests of the entire stopped past. -/
theorem wienerVector_deterministic_markov_lintegral {G : BrownianTriple × EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hG : Measurable G) :
     ∫⁻ V, G (wienerTripleStop s V, wienerVectorEval (s + dt) V) ∂wienerTripleMeasure  =
      ∫⁻ V, ∫⁻ w, G (wienerTripleStop s V, wienerVectorEval s V + w)
        ∂radialGaussianVectorMeasure dt ∂wienerTripleMeasure := by
  let F := fun p : BrownianTriple × BrownianTriple =>
    G (p.1, wienerVectorEval s p.1 + wienerVectorEval dt p.2)
  have h :  ∫⁻ V, F (wienerTripleStop s V, wienerTripleShift s V) ∂wienerTripleMeasure  = ∫⁻ V, ∫⁻ U, F (wienerTripleStop s V, U) ∂wienerTripleMeasure ∂wienerTripleMeasure := by
      have hF : Measurable F :=  hG.comp (measurable_fst.prodMk (((measurable_wienerVectorEval s).comp measurable_fst).add ((measurable_wienerVectorEval dt).comp measurable_snd))) 
      rw [← lintegral_map hF ((measurable_wienerTripleStop s).prodMk (by
          apply measurable_pi_iff.mpr
          intro i
          exact continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i)))),
        show wienerTripleMeasure.map _ = (wienerTripleMeasure.map (wienerTripleStop s)).prod wienerTripleMeasure by
          let Q := wienerPathMeasure.map  fun p => stopBrownianPath p s 
          have hscalar : wienerPathMeasure.map _ =
              Q.prod wienerPathMeasure :=
            brownianPath_deterministic_restart_joint_map s wienerPathMeasure_isBrownian (measurable_stopBrownianPath_raw s)
          let e := MeasurableEquiv.arrowProdEquivProdArrow BrownianPath BrownianPath (Fin 3)
          let pairs := fun V : BrownianTriple => fun i : Fin 3 => (stopBrownianPath (V i) s, brownianShiftPath s (V i))
          calc
            _ = (wienerTripleMeasure.map pairs).map e := by
              rw [Measure.map_map e.measurable (measurable_pi_iff.mpr fun i =>
                 (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))).prodMk
                  (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i)))  : Measurable pairs)]
              rfl
            _ = _ := Eq.trans (by
                  change ((Measure.pi _).map
                    fun V i => (stopBrownianPath .., brownianShiftPath ..)).map e = _
                  rw [Measure.pi_map_pi (f := fun (_ : Fin 3) (p : BrownianPath) =>
                    (stopBrownianPath p s, brownianShiftPath s p)) fun _ =>
                   ((continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).prodMk
                     (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id))).aemeasurable]
                  grind) ((measurePreserving_arrowProdEquivProdArrow BrownianPath BrownianPath _
           (fun _ => Q) fun _ => wienerPathMeasure).map_eq.trans (by rw [show wienerTripleMeasure.map _ = Measure.pi  fun _  => Q  by
                                                                         exact Measure.pi_map_pi fun _ =>
                                                                          (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable]; rfl)), lintegral_prod _ hF.aemeasurable,
        lintegral_map (by fun_prop)
          (measurable_wienerTripleStop s)]
  simp only [F, wienerVectorEval_stop, wienerVectorEval_shift_add] at h
  rw [h]
  apply lintegral_congr
  intro V
  rw [← (wienerVectorEval_hasLaw dt).map_eq,
    lintegral_map (by fun_prop)
      (measurable_wienerVectorEval dt)]

/-- Radial deterministic-time Markov identity with arbitrary measurable tests of the entire stopped past. -/
theorem wienerRadial_deterministic_markov_lintegral (hs : 0 < s) (ht : 0 < dt) {G : BrownianTriple × ℝ → ℝ≥0∞} (hG : Measurable G) :
     ∫⁻ V, G (wienerTripleStop s V, ‖wienerVectorEval (s + dt) V‖) ∂wienerTripleMeasure  =
      ∫⁻ V, ∫⁻ y, G (wienerTripleStop s V, y) *
        ENNReal.ofReal (conditionedPositiveTransitionDensity 0 dt ‖wienerVectorEval s V‖ y)
          ∂volume ∂wienerTripleMeasure := by
  have hGnorm : Measurable  fun p : BrownianTriple × EuclideanSpace ℝ (Fin 3) => G (p.1, ‖p.2‖)  :=
    hG.comp (measurable_fst.prodMk measurable_snd.norm)
  rw [wienerVector_deterministic_markov_lintegral s dt hGnorm]
  apply lintegral_congr_ae
  filter_upwards [ show ∀ᵐ V ∂wienerTripleMeasure, wienerVectorEval s V ≠ 0 by
      apply (ae_map_iff (measurable_wienerVectorEval s).aemeasurable
        (measurableSet_singleton _).compl).mp
      rw [(wienerVectorEval_hasLaw s).map_eq, ae_iff, show radialGaussianVectorMeasure s = volume.withDensity _ by
          apply Measure.ext_of_lintegral
          intro f hf
          rw [lintegral_radialGaussianVectorMeasure s hs hf,
            lintegral_withDensity_eq_lintegral_mul volume (measurable_radialGaussianVectorDensity s) hf]
          rfl]
      simp ] with V hV
  exact lintegral_radialGaussian_transition dt _ ht (hG.comp (measurable_const.prodMk measurable_id)) hV

/-- Finite radial observations of the actual Wiener triple. -/
def wienerRadialSamples {n : ℕ} (times : Fin n → ℝ≥0) (V : BrownianTriple) : Fin n → ℝ :=
  fun i => ‖wienerVectorEval (times i) V‖

/-- Actual radial skeleton observations are measurable on the original source space. -/
theorem measurable_wienerRadialSamples :
    Measurable (wienerRadialSamples times) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerVectorEval _).norm

/-- Every observation before a stop is retained exactly in the stopped coordinate paths. -/
theorem wienerVectorEval_stop_of_le (ht : t ≤ s) :
    wienerVectorEval t (wienerTripleStop s V) = wienerVectorEval t V := by
  apply WithLp.ofLp_injective 2
  funext i
  change V i _ = V i t
  grind

/-- Finite radial histories before a deterministic time are unchanged by stopping. -/
theorem wienerRadialSamples_stop (ht : ∀ i, times i ≤ s) :
    wienerRadialSamples times (wienerTripleStop s V) = wienerRadialSamples times V := by
  funext i
  exact congrArg norm (wienerVectorEval_stop_of_le s _ V (ht i))

end DOZZ.Proofs
