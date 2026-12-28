module

public import DOZZ.Brownian.Lateral.LawUniqueness
public import DOZZ.Brownian.ConditionedKernelShiftedRatio
public import DOZZ.Brownian.ConditionedFDDUniqueness
import DOZZ.Brownian.Barrier.KilledEndpoint
import DOZZ.Brownian.Coupling.SkeletonDensity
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
public import DOZZ.Statements.GMC.GmcRootedMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import DOZZ.Brownian.Coupling.GaussianRadius
import DOZZ.Brownian.Coupling.RadialTransition
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.Coupling.VectorMarkov
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

variable (n : ℕ) (a : ℝ) (ha : 0 ≤ a) {times : Fin (n + 1) → ℝ≥0} (hpos : ∀ i, 0 < times i)
  (hmono : StrictMono times)

include ha in
/-- Positive-start Doob transitions differ by the angular ratio and Gaussian time factor. -/
theorem conditionedPositiveTransitionDensity_radial_tilt {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    conditionedPositiveTransitionDensity a t x y =
      conditionedPositiveTransitionDensity 0 t x y * Real.exp (-a ^ 2 * t / 2) *
        radialAngularFactor a y / radialAngularFactor a x := by
  by_cases h0 : a = 0
  · simp_all [radialAngularFactor_zero]
  · by_cases hy : 0 < y
    · rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor (lt_of_le_of_ne ha (Ne.symm h0)) ht hx hy,
        conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy,
        radialAngularFactor_of_ne_zero a h0 hx.ne',
        radialAngularFactor_of_ne_zero a h0 hy.ne',
        show -a ^ 2 * t / 2 - x ^ 2 / (2 * t) =
           -a ^ 2 * t / 2  +  -x ^ 2 / (2 * t)  by ring, Real.exp_add]
      field_simp
    simp [conditionedPositiveTransitionDensity, hy]

/-- A nonpositive final state kills every literal positive finite-dimensional density. -/
theorem conditionedPositiveFDDDensity_last_nonpos (times : Fin (n + 1) → ℝ) {x : Fin (n + 1) → ℝ} (hx : x (Fin.last n) ≤ 0) :
    conditionedPositiveFDDDensity a (List.ofFn times) (List.ofFn x) = 0 := by
  cases n with
  | zero =>
    simp_all [conditionedPositiveFDDDensity, conditionedPositiveEntranceDensity]
  | succ n =>
    rw [conditionedPositiveFDDDensity_last_split ..]
    simp [conditionedPositiveTransitionDensity, not_lt.mpr hx]

include ha in
/-- Applying the `max 0` convention preserves the terminal-tilt formula. -/
theorem conditionedPositiveFDDVectorDensity_radial_tilt (times x : Fin (n + 1) → ℝ) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    conditionedPositiveFDDVectorDensity a times x =
      conditionedPositiveFDDVectorDensity 0 times x *
        radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n)) := by
  have hn0 := conditionedPositiveFDDDensity_nonneg (le_refl 0) (List.ofFn times) (List.ofFn x) (by simp)
  simp only [conditionedPositiveFDDVectorDensity, max_eq_right (conditionedPositiveFDDDensity_nonneg ha (List.ofFn times) (List.ofFn x) (by simp)), max_eq_right hn0]
  rw [(show ∀ (n : ℕ) (a : ℝ) (times : Fin _ → ℝ) (x : Fin _ → ℝ), 0 ≤ a → (∀ i, 0 < times i) → StrictMono times → conditionedPositiveFDDDensity a (List.ofFn times) (List.ofFn x) = conditionedPositiveFDDDensity 0 (List.ofFn times) (List.ofFn x) * (Real.exp (-a ^ 2 * times (Fin.last n) / 2) * radialAngularFactor a (x (Fin.last n))) by
      intro n
      induction n with
      | zero =>
        intro a times x ha hpos hmono
        rw [List.ofFn_succ , List.ofFn_succ ]
        simp only [List.ofFn_zero, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity,
          mul_one, Fin.last_zero]
        have ht := (hpos 0)
        by_cases h0 : a = 0
        · simp_all [radialAngularFactor_zero]
        · by_cases hr : 0 < ((x 0) : ℝ)
          · rw [entranceDensity_eq_radialGaussian _ hr (by positivity) ht,
              entranceDensity_zero_eq_radialGaussian hr ht,
              radialAngularFactor_of_ne_zero a h0 hr.ne',
              show -((x 0) : ℝ) ^ 2 / (2 * (times 0)) - a ^ 2 * (times 0) / 2 =
                -((x 0) : ℝ) ^ 2 / (2 * (times 0)) +  -a ^ 2 * (times 0) / 2  by ring, Real.exp_add]
            field_simp
          simp [conditionedPositiveEntranceDensity, hr]
      | succ n ih =>
        intro a times x ha hpos hmono
        rw [conditionedPositiveFDDDensity_last_split ..,
          conditionedPositiveFDDDensity_last_split ..]
        by_cases hx : 0 < x ((Fin.last n).castSucc)
        · rw [conditionedPositiveTransitionDensity_radial_tilt _ ha (sub_pos.mpr (hmono (Fin.castSucc_lt_last _))) hx]
          have hpast := ih a (Fin.init times) (Fin.init x) ha (fun i => hpos i.castSucc)
            (hmono.comp Fin.strictMono_castSucc)
          dsimp only [Fin.init] at hpast
          rw [hpast]
          have hcancel : radialAngularFactor a _ ≠ 0 :=
            (show 0 < radialAngularFactor a _ by
              by_cases h0 : a = 0
              · simp [h0, radialAngularFactor_zero]
              · rw [radialAngularFactor_of_ne_zero a h0 hx.ne']
                positivity).ne'
          have hexp : Real.exp (-a ^ 2 * times (Fin.last n).castSucc / 2) *
              Real.exp (-a ^ 2 * (times (Fin.last (n + 1)) - times (Fin.last n).castSucc) / 2) =
                Real.exp (-a ^ 2 * times (Fin.last (n + 1)) / 2) := by
            rw [← Real.exp_add]
            ring_nf
          grind
        · have hn := le_of_not_gt hx
          rw [conditionedPositiveFDDDensity_last_nonpos n a _ hn,
            conditionedPositiveFDDDensity_last_nonpos n 0 _ hn]
          simp) n a times x ha hpos hmono,
    ENNReal.ofReal_mul hn0]
  by_cases hx : 0 < x (Fin.last n)
  · rw [ENNReal.ofReal_mul (by positivity)]
    rfl
  · rw [conditionedPositiveFDDDensity_last_nonpos n 0 times (le_of_not_gt hx)]
    simp

/-- Finite-dimensional measures are determined by all products of measurable nonnegative tests. -/
theorem finiteRealVector_measure_eq_of_product_tests (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (h : ∀ (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
       ∫⁻ x, ∏ i, f i (x i) ∂μ  = ∫⁻ x, ∏ i, f i (x i) ∂ν) : μ = ν := by
  have huniv := h (fun _ _ => 1) fun _ => measurable_const
  simp at huniv
  apply ext_of_generate_finite _ (generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet) fun _ =>
                                                              ⟨fun _ => univ,  fun _ => by measurability ,
                                                                by ext x; simp⟩).symm (IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet) ?_ huniv
  rintro S ⟨s, hs, rfl⟩
  have hms  := mem_univ_pi.mp hs
  have htest := h (fun i => (s i).indicator fun _ => 1)
    fun i => measurable_const.indicator (hms i)
  have hind x :  ∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i)  =
      (univ.pi s).indicator (fun _ => 1) x := by
    by_cases hx : ∀ i, x i ∈ s i
    · simp_all
    · rw [indicator_of_notMem fun hx' => hx (mem_univ_pi.mp hx')]
      obtain ⟨i, hi⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  simp_rw [hind] at htest
  have hmS : MeasurableSet (univ.pi s) := MeasurableSet.pi (to_countable _)  fun i _ => hms i 
  simp_all

include ha hpos hmono

/-- Every full actual radial skeleton has the literal positive density at every drift. -/
theorem rogersPitman_radial_fdd_positive :
    wienerTripleMeasure.map (fun V i => ‖rogersPitmanVectorAt a V (times i)‖) =
      radialSkeletonDensityMeasure a (fun i => (times i : ℝ)) := by
  apply finiteRealVector_measure_eq_of_product_tests
  intro f hf
  have hprod : Measurable (fun x : _ → ℝ => ∏ i, f i _) :=
    Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [lintegral_map hprod (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp (measurable_rogersPitmanPath a) : Measurable fun V : BrownianTriple => fun i => ‖rogersPitmanVectorAt a V (times i)‖),
    show (∫⁻ V, (∏ i, f i ‖rogersPitmanVectorAt a V (times i)‖) ∂wienerTripleMeasure) = ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * radialTerminalLikelihood a (times (Fin.last n)) ‖wienerVectorEval (times (Fin.last n)) V‖ ∂wienerTripleMeasure by
      have hF : Measurable (fun x : _ → ℝ => ∏ i, f i _) :=
        Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
      rw [rogersPitman_skeleton_terminal_tilt a (hpos _).ne' (fun i => hmono.monotone (Fin.le_last i)) hF]
      let c := ENNReal.ofReal (Real.exp (-a ^ 2 * (times (Fin.last n) : ℝ) / 2))
      have hm : Measurable (fun V : BrownianTriple =>
          _ *
            ENNReal.ofReal (Real.exp (a * V 0 (times (Fin.last n))))) :=
        (measurable_wienerRadial_product times f hf).mul
          (((show Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp _)) from by fun_prop).comp
            ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply _))))
      have hm' : Measurable (fun V : BrownianTriple =>
          _ *
            ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval (times (Fin.last n)) V‖)) :=
        (measurable_wienerRadial_product times f hf).mul
          (((measurable_radialAngularFactor a).comp (measurable_wienerVectorEval _).norm).ennreal_ofReal)
      calc
        _ = c * ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
            ENNReal.ofReal (Real.exp (a * V 0 (times (Fin.last n)))) ∂wienerTripleMeasure := by
          rw [← lintegral_const_mul c hm]
          apply lintegral_congr
          intro V
          dsimp only [brownianGaussianLikelihood, wienerRadialSamples, c]
          rw [show a * V 0 _ - a ^ 2 * (times _ : ℝ) / 2 =
            (-a ^ 2 * (times _ : ℝ) / 2) + a * V 0 _ by ring,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          ac_rfl
        _ = c * ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
            ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval (times (Fin.last n)) V‖)
              ∂wienerTripleMeasure := by
          rw [show (∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * ENNReal.ofReal (Real.exp (a * V 0 (times (Fin.last n)))) ∂wienerTripleMeasure) = ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval (times (Fin.last n)) V‖) ∂wienerTripleMeasure by
              obtain ⟨u, hu, hprofile⟩ := (show ∀ (n : ℕ) (times : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → ℝ → ℝ≥0∞), (∀ i, 0 < times i) → StrictMono times → (∀ i, Measurable (f i)) → ∃ u : ℝ → ℝ≥0∞, Measurable u ∧ ∀ (H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞), Measurable H → (∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * H (wienerVectorEval (times (Fin.last n)) V) ∂wienerTripleMeasure) = ∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ * H z by
                  intro n
                  induction n with
                  | zero =>
                    intro times f hpos hmono hf
                    refine ⟨fun r : ℝ => f 0 r * (ENNReal.ofReal (radialGaussianConstant (times 0)) *
                      ENNReal.ofReal _), (hf 0).mul (measurable_const.mul
                (show Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * (times 0 : ℝ))))) from by fun_prop)), ?_⟩
                    intro H hH
                    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.last_zero]
                    rw [← lintegral_map (show Measurable (fun z : EuclideanSpace ℝ (Fin 3) => f 0 ‖z‖ * H z) from
                      ((hf 0).comp continuous_norm.measurable).mul hH)
                      (measurable_wienerVectorEval _), (wienerVectorEval_hasLaw _).map_eq,
                      lintegral_radialGaussianVectorMeasure _ (hpos 0) (show Measurable (fun z : EuclideanSpace ℝ (Fin 3) => f 0 ‖z‖ * H z) from
                          ((hf 0).comp continuous_norm.measurable).mul hH)]
                    grind
                  | succ n ih =>
                    intro times f hpos hmono hf
                    let past := Fin.init times
                    let fp := Fin.init f
                    let s := times ((Fin.last n).castSucc)
                    let dt := times (Fin.last (n + 1)) - s
                    have hlastlt : s < times _ := hmono (Fin.castSucc_lt_last _)
                    have hdt : 0 < dt := tsub_pos_iff_lt.mpr hlastlt
                    have hsum : s + dt = times _ := add_tsub_cancel_of_le hlastlt.le
                    have hpast : ∀ i, past i ≤ s := fun i =>
                      hmono.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))
                    obtain ⟨u, hu, hprofile⟩ := ih past fp (fun i => hpos i.castSucc)
                      (hmono.comp Fin.strictMono_castSucc) fun i => hf i.castSucc
                    refine ⟨fun r : ℝ => f (Fin.last (n + 1)) r * radialHeatConvolution dt u (radialAxisVector r), (hf _).mul ((show Measurable (radialHeatConvolution dt u) from Measurable.lintegral_prod_right (hu.comp (continuous_fst.add continuous_snd).norm.measurable)).comp (by
                apply (PiLp.continuous_toLp 2 _).measurable.comp
                exact measurable_pi_iff.mpr fun i => by split_ifs <;> fun_prop)), ?_⟩
                    intro H hH
                    let G := fun p : BrownianTriple × EuclideanSpace ℝ _ =>
                      (∏ i, fp i ‖wienerVectorEval (past i) p.1‖) * (f (Fin.last (n + 1)) ‖p.2‖ * H p.2)
                    have hmk := wienerVector_deterministic_markov_lintegral s dt (G := G) (((measurable_wienerRadial_product past fp fun i => hf i.castSucc).comp measurable_fst).mul
                                                                                      (((hf (Fin.last (n + 1))).comp measurable_snd.norm).mul (hH.comp measurable_snd)))
                    dsimp only [G] at hmk
                    simp_rw [(wienerVectorEval_stop_of_le _ _ _ (hpast _)), hsum] at hmk
                    rw [show (∫⁻ V, (∏ i, f i _) *
                        H _ ∂wienerTripleMeasure) =
                        ∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) *
                          (f _ _ *
                            H _) ∂wienerTripleMeasure by
                      apply lintegral_congr
                      intro V
                      rw [Fin.prod_univ_castSucc]
                      exact mul_assoc _ _ _, hmk]
                    let K := fun z  =>
                      ∫⁻ w, f (Fin.last (n + 1)) ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure dt
                    have hpk := hprofile K (Measurable.lintegral_prod_right
                    (((hf _).comp (measurable_fst.add measurable_snd).norm).mul
                      (hH.comp (measurable_fst.add measurable_snd))))
                    change (∫⁻ V, (∏ i, fp i _) * K (wienerVectorEval s V) ∂wienerTripleMeasure) = _ at hpk
                    rw [show (∫⁻ V, ∫⁻ w, (∏ i, fp i ‖wienerVectorEval (past i) V‖) *
                        (f (Fin.last (n + 1)) ‖wienerVectorEval s V + w‖ * H (wienerVectorEval s V + w))
                          ∂radialGaussianVectorMeasure dt ∂wienerTripleMeasure) =
                        ∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) * K (wienerVectorEval s V) ∂wienerTripleMeasure by
                        apply lintegral_congr
                        intro V
                        exact lintegral_const_mul _
                          (((hf _).comp (measurable_const.add measurable_id).norm).mul
                            (hH.comp (measurable_const.add measurable_id))), hpk,
                      lintegral_radial_profile_heat hdt hu (hf _) hH]
                    apply lintegral_congr
                    intro w
                    have hrot : radialHeatConvolution dt u w = radialHeatConvolution dt u (radialAxisVector ‖w‖) := by
                        unfold radialHeatConvolution
                        rw [lintegral_radialGaussian_rotate_mean dt w hdt hu,
                          lintegral_radialGaussian_rotate_mean dt (radialAxisVector ‖w‖) hdt hu, (Eq.mpr (id (congrArg (fun _a => ‖w‖ = _a) (norm_radialAxisVector ‖w‖))) (Eq.mpr (id (congrArg (fun _a => ‖w‖ = _a) (abs_of_nonneg (norm_nonneg w)))) (Eq.refl ‖w‖)))]
                    grind) n times f hpos hmono hf
              exact (hprofile _ (by fun_prop)).trans ((show (∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ * ENNReal.ofReal (Real.exp (a * WithLp.ofLp z 0))) = ∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ * ENNReal.ofReal (radialAngularFactor a ‖z‖) by
                  by_cases ha : a = 0
                  · subst a
                    simp only [zero_mul, Real.exp_zero, radialAngularFactor_zero]
                  · have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 3) => u ‖z‖ *
                        ENNReal.ofReal (Real.exp (a * WithLp.ofLp z 0))) :=
                      (hu.comp continuous_norm.measurable).mul (by fun_prop)
                    have hm' : Measurable (fun z : EuclideanSpace ℝ (Fin 3) => u ‖z‖ *
                        ENNReal.ofReal (radialAngularFactor a ‖z‖)) :=
                      (hu.comp continuous_norm.measurable).mul
                        (((measurable_radialAngularFactor a).comp continuous_norm.measurable).ennreal_ofReal)
                    rw [← (PiLp.volume_preserving_toLp _).lintegral_comp hm,
                      ← (PiLp.volume_preserving_toLp _).lintegral_comp hm', lintegral_three_radial_exp hu ha]
                    have hr := lintegral_three_radial_zero (hu.mul (measurable_radialAngularFactor a).ennreal_ofReal)
                    simp only [Pi.mul_apply] at hr
                    rw [hr]
                    congr 1
                    apply setLIntegral_congr_fun measurableSet_Ioi
                    intro r hr
                    dsimp only
                    rw [mul_assoc, ← ENNReal.ofReal_mul (by
                        by_cases har : a * r = 0
                        · simp only [radialAngularFactor, har, ite_true]; positivity
                        · have ha  := left_ne_zero_of_mul har
                          rw [radialAngularFactor_of_ne_zero a ha (right_ne_zero_of_mul har), div_mul_eq_div_div]
                          exact div_nonneg (by
                              have h : 0 ≤ ∫ x in Ioo (-r) r, Real.exp (a * x) :=
                                integral_nonneg fun x => (Real.exp_pos _).le
                              rw [integral_exp_longitudinal ha hr.le] at h
                              grind) hr.le)]
                    congr 2
                    rw [radialAngularFactor_of_ne_zero a ha hr.ne']
                    field_simp).trans (hprofile _
                                                                       ((measurable_radialAngularFactor a).comp continuous_norm.measurable).ennreal_ofReal ).symm)]
        _ = _ := by
          rw [← lintegral_const_mul c hm']
          apply lintegral_congr
          intro V
          dsimp only [radialTerminalLikelihood, c]
          ac_rfl]
  have htest : Measurable (fun x : _ → ℝ => _ *
      radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n))) :=
    hprod.mul ((measurable_const.mul (measurable_radialAngularFactor a).ennreal_ofReal).comp (measurable_pi_apply _))
  change (∫⁻ V, (fun x : Fin _ → ℝ => (∏ i, f i (x i)) *
    radialTerminalLikelihood a _ (x (Fin.last n)))
      (wienerRadialSamples times V) ∂wienerTripleMeasure) = _
  rw [lintegral_wienerRadialSamples_zeroDrift n hpos hmono htest, radialSkeletonDensityMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (measurable_conditionedPositiveFDDVectorDensity (ν := a) _) hprod]
  apply lintegral_congr
  intro x
  dsimp
  rw [conditionedPositiveFDDVectorDensity_radial_tilt n a ha (fun i => (times i : ℝ)) x (fun i => hpos i) fun i j hij => hmono hij]
  ac_rfl

/-- The whole positive Rogers--Pitman path law has every exact finite-dimensional density. -/
theorem rogersPitmanWienerMeasure_fdd :
    (rogersPitmanWienerMeasure a).map (fun p i => p (times i)) =
      radialSkeletonDensityMeasure a  fun i =>  times i   := by
  rw [rogersPitmanWienerMeasure, rogersPitmanEntranceMeasure,
    Measure.map_map (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _) (measurable_rogersPitmanPath a)]
  apply rogersPitman_radial_fdd_positive <;> assumption

omit hpos hmono

/-- Unconditional realization of the full negative conditioned law at every nonnegative drift. -/
theorem negativeRogersPitmanWienerMeasure_isConditioned :
    IsNegativeConditionedBrownianLaw a (negativeRogersPitmanWienerMeasure a) := by
  refine ⟨ha, inferInstance, by
      apply (ae_map_iff (measurable_negativeRogersPitmanPath a).aemeasurable
        ((measurableSet_singleton _).preimage (ContinuousMap.measurable_eval 0))).mpr
      exact wienerTriple_zero_ae.mono fun V => (by
          intro hV
          simp [negativeRogersPitmanPath, rogersPitmanPath_zero a V hV]), ?_⟩
  intro n hn times hpos hmono
  cases n with
  | zero => omega
  | succ n => rw [negativeRogersPitmanWienerMeasure, negativeRogersPitmanEntranceMeasure,
                Measure.map_map (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _) (measurable_negativeRogersPitmanPath a)]
              let e := conditionedCoordinateNegEquiv (Fin (n + 1))
              have hm : Measurable (fun V  => fun i => ‖rogersPitmanVectorAt a V (times i)‖) :=
                measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp (measurable_rogersPitmanPath a)
              have h := congrArg (fun μ  => μ.map e)
                (rogersPitman_radial_fdd_positive n a ha hpos hmono)
              rw [Measure.map_map e.measurable hm, radialSkeletonDensityMeasure_map_neg] at h
              assumption

omit ha

/-- Every conditioned entrance law agrees with the concrete unconditional Wiener realization.
This identifies the whole continuous-path law, including all measurable future events. -/
theorem negativeConditionedBrownianLaw_eq_wiener {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw a Q) : Q = negativeRogersPitmanWienerMeasure a := isNegativeConditionedBrownianLaw_eq a hQ
                                                                                         (negativeRogersPitmanWienerMeasure_isConditioned a hQ.1)

end DOZZ.Proofs
