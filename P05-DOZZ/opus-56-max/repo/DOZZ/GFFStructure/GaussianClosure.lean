module

public import DOZZ.GFF.Energy
public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GFF.Potential
public import DOZZ.GFF.AnnularEnergyConvergence
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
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
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DOZZ.GFF.EnergyPositivity
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Measure.Haar.Unique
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
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import DOZZ.GFFStructure.AnnularCircleEnergy
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public section

section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expectation is the L² pairing with the constant one. -/
theorem integral_eq_inner_one (U : Lp ℝ 2 P) :
     ∫ ω, U ω ∂P  = ⟪U, Lp.const 2 P 1⟫_ℝ := by
  rw [L2.inner_def]
  simp

/-- Means converge under L² convergence. -/
theorem tendsto_integral_of_tendsto_L2 {U : ℕ → Lp ℝ 2 P} {V : Lp ℝ 2 P}
    (h : Tendsto U atTop (𝓝 V)) :
    Tendsto (fun n => ∫ ω, U n ω ∂P) atTop (𝓝 (∫ ω, V ω ∂P)) := by
  simp_rw [integral_eq_inner_one]
  exact h.inner tendsto_const_nhds

omit [IsProbabilityMeasure P] in
/-- Mixed second moments are L² pairings. -/
theorem integral_mul_eq_inner (U V : Lp ℝ 2 P) :
     ∫ ω, U ω * V ω ∂P  = ⟪U, V⟫_ℝ := by
  rw [L2.inner_def]
  congr 1
  funext ω
  change _ = V ω * U ω
  ring

/-- Covariance in L² is a continuous expression in pairings and expectations. -/
theorem covariance_L2_eq (U V : Lp ℝ 2 P) :
    covariance U V P = ⟪U, V⟫_ℝ - (∫ ω, U ω ∂P) *  ∫ ω, V ω ∂P  := by
  rw [covariance_eq_sub (Lp.memLp U) (Lp.memLp V)]
  simp [integral_mul_eq_inner]

/-- Covariances converge when both variables converge in L². -/
theorem tendsto_covariance_of_tendsto_L2
    {U V : ℕ → Lp ℝ 2 P} {U₀ V₀ : Lp ℝ 2 P}
    (hU : Tendsto U atTop (𝓝 U₀)) (hV : Tendsto V atTop (𝓝 V₀)) :
    Tendsto (fun n => covariance (U n) (V n) P) atTop (𝓝 (covariance U₀ V₀ P)) := by
  simp_rw [covariance_L2_eq]
  exact (hU.inner hV).sub
    ((tendsto_integral_of_tendsto_L2 hU).mul (tendsto_integral_of_tendsto_L2 hV))

/-- A scalar L² limit of Gaussian variables is Gaussian, allowing degenerate limits. -/
theorem hasGaussianLaw_of_tendsto_L2 {U : ℕ → Lp ℝ 2 P} {V : Lp ℝ 2 P}
    (hG : ∀ n, HasGaussianLaw (U n) P) (h : Tendsto U atTop (𝓝 V)) :
    HasGaussianLaw V P := by
  apply (hasGaussianLaw_iff_charFun_map_eq (Lp.aestronglyMeasurable V).aemeasurable).2
  intro t
  have hchar := ((tendstoInMeasure_of_tendsto_Lp h).tendstoInDistribution
                   fun n => (Lp.aestronglyMeasurable _).aemeasurable).tendsto_charFun t
  simp_rw [(hG _).map_eq_gaussianReal, charFun_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg ..)] at hchar
  rw [tendsto_nhds_unique hchar (Complex.continuous_exp.tendsto _ |>.comp
                              ((tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_integral_of_tendsto_L2 h))).mul tendsto_const_nhds |>.sub
                                (((Complex.continuous_ofReal.tendsto _ |>.comp (show Tendsto _ atTop (𝓝 (variance V P)) by
      simp_rw [← covariance_self (Lp.aestronglyMeasurable _).aemeasurable]
      exact tendsto_covariance_of_tendsto_L2 h h)).mul tendsto_const_nhds).div tendsto_const_nhds (by simp))))]
  change Complex.exp _ =
    Complex.exp (( ∫ ω, V ω * t ∂P  : ℝ) * Complex.I -
      (variance (fun ω => V ω * t) P : ℂ) / 2)
  rw [integral_mul_const, variance_mul_const]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure P] in
/-- Gaussianity of all real linear combinations identifies a finite-dimensional law. -/
theorem hasGaussianLaw_pi_of_linearCombinations {ι : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (hmeas : ∀ i, AEMeasurable (Z i) P)
    (hlin : ∀ a : ι → ℝ, HasGaussianLaw (fun ω => ∑ i, a i * Z i ω) P) :
    HasGaussianLaw (fun ω i => Z i ω) P := by
  classical
  have hm  := AEMeasurable.of_eval hmeas
  refine ⟨hm, isGaussian_of_isGaussian_map fun L => ?_⟩
  have hform ω : L (fun i => Z i ω) =
      ∑ i, L (Pi.single i 1) * Z i ω := by
    rw [pi_eq_sum_univ' fun i => Z .., map_sum]
    simp [mul_comm]
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
  exact (show HasGaussianLaw .. by simp_all [Function.comp_def]).isGaussian_map

omit [IsProbabilityMeasure P] in
/-- Scalar linear combinations of a finite restriction of a Gaussian process are Gaussian. -/
theorem gaussianProcess_linearCombination {T : Type*}
    {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) (I : Finset T) (a : I → ℝ) :
    HasGaussianLaw (fun ω => ∑ i : I, a i * Z i ω) P := by
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : I, a i • ContinuousLinearMap.proj i
  have hL x : L x = ∑ i, a i * x i := by
    simp [L]
  convert  (hZ.hasGaussianLaw I).map L  using 1
  funext ω
  simp_all

omit [IsProbabilityMeasure P] in
/-- L² representatives of finite scalar combinations agree with the pointwise sums. -/
theorem coeFn_L2_linearCombination {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (Z : ι → Lp ℝ 2 P) :
     ⇑(∑ i, a i • Z i)  =ᵐ[P] fun ω => ∑ i, a i * Z i ω := by
  classical
  filter_upwards [ Lp.coeFn_finsetSum Finset.univ fun i => a i • Z i ,  ae_all_iff.2 fun i => Lp.coeFn_smul (a i) (Z i) ] with ω hω hω'
  simp_all

omit [IsProbabilityMeasure P] in
/-- Conversion of a raw L² error limit to convergence in the quotient L² space. -/
theorem tendsto_toLp_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => (hZ n).toLp (Z n)) atTop (𝓝 (hW.toLp W)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z hZ W hW).2 h

/-- Joint Gaussian closure for raw random variables, preserving their given representatives. -/
theorem isGaussianProcess_of_eLpNorm_sub {T : Type*}
    (Z : ℕ → T → Ω → ℝ) (W : T → Ω → ℝ)
    (hZ : ∀ n, IsGaussianProcess (Z n) P) (hW : ∀ t, MemLp (W t) 2 P)
    (h : ∀ t, Tendsto (fun n => eLpNorm (fun ω => Z n t ω - W t ω) 2 P)
      atTop (𝓝 0)) : IsGaussianProcess W P := by
  let U n t  := (hZ n |>.hasGaussianLaw_eval t).memLp_two.toLp (Z n t)
  let V t  := (hW t).toLp (W t)
  have hg n  :=
    (hZ n).congr fun t => (hZ n |>.hasGaussianLaw_eval t).memLp_two.coeFn_toLp.symm
  have hl t  :=
    tendsto_toLp_of_eLpNorm_sub (fun n => (hZ n |>.hasGaussianLaw_eval t).memLp_two)
      (hW t) (h t)
  exact (show IsGaussianProcess _ P by
      classical
      constructor
      intro I
      apply hasGaussianLaw_pi_of_linearCombinations
        _ fun i => (Lp.aestronglyMeasurable _).aemeasurable
      intro a
      have hg n  := (gaussianProcess_linearCombination (hg n) I a).congr
              (coeFn_L2_linearCombination ..).symm
      exact (hasGaussianLaw_of_tendsto_L2 hg (tendsto_finsetSum _ fun i _ => (hl i).const_smul _)).congr (coeFn_L2_linearCombination ..)).congr fun t => (hW t).coeFn_toLp

/-- Means converge in the exact raw-L² form used by `IsCircleAverage`. -/
theorem tendsto_integral_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, W ω ∂P)) := by
  simpa only [integral_congr_ae (MemLp.coeFn_toLp _)] using  tendsto_integral_of_tendsto_L2 (tendsto_toLp_of_eLpNorm_sub hZ hW h)

omit [IsProbabilityMeasure P] in
/-- Covariance is unchanged by null-set changes to either representative. -/
theorem covariance_congr_ae {U V U' V' : Ω → ℝ}
    (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') :
    covariance U V P = covariance U' V' P := by
  unfold covariance
  rw [integral_congr_ae hU, integral_congr_ae hV]
  apply integral_congr_ae
  filter_upwards [hU, hV] with ω hω hω'
  grind

/-- Mixed covariances converge for two raw-L² limits. -/
theorem tendsto_covariance_of_eLpNorm_sub {U V : ℕ → Ω → ℝ} {U₀ V₀ : Ω → ℝ}
    (hU : ∀ n, MemLp (U n) 2 P) (hV : ∀ n, MemLp (V n) 2 P)
    (hU₀ : MemLp U₀ 2 P) (hV₀ : MemLp V₀ 2 P)
    (hUl : Tendsto (fun n => eLpNorm (fun ω => U n ω - U₀ ω) 2 P) atTop (𝓝 0))
    (hVl : Tendsto (fun n => eLpNorm (fun ω => V n ω - V₀ ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => covariance (U n) (V n) P) atTop (𝓝 (covariance U₀ V₀ P)) := by
  simpa only [covariance_congr_ae (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)] using  tendsto_covariance_of_tendsto_L2
                                                                           (tendsto_toLp_of_eLpNorm_sub hU hU₀ hUl) (tendsto_toLp_of_eLpNorm_sub hV hV₀ hVl)

omit [IsProbabilityMeasure P] in
/-- Each test evaluation of an equator GFF has its prescribed centered Gaussian law. -/
theorem equatorGFF_test_hasLaw (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    ∃ v : ℝ≥0, v = gffCov f f ∧ HasLaw (fun ω => X ω f) (gaussianReal 0 v) P := by
  obtain ⟨hm, v, hv, hl⟩ := hX.2 f
  exact ⟨v, hv, hm.aemeasurable, hl⟩

omit [IsProbabilityMeasure P] in
/-- The scalar law in `DOZZ.IsEquatorGFF` provides Gaussianity, without choosing a new random
realization. -/
theorem equatorGFF_test_hasGaussianLaw (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (f : TestFn) : HasGaussianLaw (fun ω => X ω f) P := by
  obtain ⟨v, _, hl⟩ := equatorGFF_test_hasLaw X hX f
  exact hl.hasGaussianLaw

omit [IsProbabilityMeasure P] in
/-- Test evaluations are in L². -/
theorem equatorGFF_test_memLp (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    MemLp (fun ω => X ω f) 2 P := (equatorGFF_test_hasGaussianLaw X hX f).memLp_two

omit [IsProbabilityMeasure P] in
/-- All test evaluations are centered. -/
theorem equatorGFF_test_integral (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
     ∫ ω, X ω f ∂P  = 0 := by
  obtain ⟨v, _, hl⟩ := equatorGFF_test_hasLaw X hX f
  rw [hl.integral_eq, integral_id_gaussianReal]

omit [IsProbabilityMeasure P] in
/-- Their variances are the diagonal of the covariance `DOZZ.gffCov`. -/
theorem equatorGFF_test_variance (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    variance (fun ω => X ω f) P = gffCov f f := by
  obtain ⟨v, hv, hl⟩ := equatorGFF_test_hasLaw X hX f
  simp [hl.variance_eq, hv]

omit [IsProbabilityMeasure P] in
/-- Every finite real linear combination of tests is Gaussian. -/
theorem equatorGFF_tests_isGaussianProcess (X : Ω → Distr) (hX : IsEquatorGFF P X) :
    IsGaussianProcess (fun f : TestFn => fun ω => X ω f) P := by
  classical
  constructor
  intro I
  apply hasGaussianLaw_pi_of_linearCombinations (fun f : I => fun ω => X ω f.val)
    fun f => (hX.2 f.val).1.aemeasurable
  intro a
  simpa using equatorGFF_test_hasGaussianLaw X hX (∑ i : I, a i • i.val)

omit [IsProbabilityMeasure P] in
/-- Test approximants indexed by an arbitrary family remain jointly Gaussian. -/
theorem equatorGFF_test_family_isGaussianProcess {T : Type*}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : T → TestFn) :
    IsGaussianProcess (fun t => fun ω => X ω (f t)) P :=
  (equatorGFF_tests_isGaussianProcess X hX).comp_right f

/-- A centered sequence has a centered L² limit. -/
theorem integral_eq_zero_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (hmean : ∀ n, (∫ ω, Z n ω ∂P) = 0)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    (∫ ω, W ω ∂P) = 0 := by
  have hl := tendsto_integral_of_eLpNorm_sub hZ hW h
  simp_all

omit [IsProbabilityMeasure P] in
/-- Circle witnesses are measurable at each fixed center and logarithmic radius. -/
theorem circleAverage_measurable_eval (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) :
    Measurable  fun ω => Xc ω x r  :=
  (hc.1 r).comp (measurable_id.prodMk measurable_const)

omit [IsProbabilityMeasure P] in
/-- The Gaussian closure step for any family of energy-approximated circles. The approximating tests
are explicit inputs to this helper, not additional premises of
`DOZZ.circleAverage_isGaussianProcess`. -/
theorem circleAverage_gaussian_of_energy_approx {T : Type*}
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (p : T → ℂ × ℝ) (f : ℕ → T → TestFn)
    (hf : ∀ t, Tendsto (fun n => circleEnergyGap (p t).1 (p t).2 (f n t))
      atTop (𝓝 0)) : IsGaussianProcess (fun t => fun ω => Xc ω (p t).1 (p t).2) P := by
  let _ := hX.1
  apply isGaussianProcess_of_eLpNorm_sub (fun n t ω => X ω (f n t))
    _
  · intro n
    apply equatorGFF_test_family_isGaussianProcess <;> assumption
  · intro t
    exact hc.2.1 _ _
  · intro t
    exact hc.2.2 _ _ _ (hf t)

omit [IsProbabilityMeasure P] in
/-- Circle centering follows from one energy-approximating sequence. -/
theorem circleAverage_integral_of_energy_approx
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (x : ℂ) (r : ℝ) (f : ℕ → TestFn)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    (∫ ω, Xc ω x r ∂P) = 0 := by
  let _ := hX.1
  exact integral_eq_zero_of_eLpNorm_sub (fun n => equatorGFF_test_memLp X hX _)
    (hc.2.1 x r) (fun n => equatorGFF_test_integral X hX _) (hc.2.2 x r f hf)

omit [IsProbabilityMeasure P] in
/-- At the equator, the zero test is already an exact energy approximant. -/
theorem circleAverage_equator_ae_eq_zero
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) : (fun ω => Xc ω 0 0) =ᵐ[P] 0 := by
  have hgap : circleEnergyGap 0 0 (0 : TestFn) = 0 := by
    rw [DOZZ.circleEnergyGap_zero]
    change  ∫ x , ∫ y , (0 : ℝ) * gffKernel x y * 0  = 0
    simp
  filter_upwards [ (eLpNorm_eq_zero_iff (by positivity)).1 (tendsto_nhds_unique tendsto_const_nhds (hc.2.2 0 0 (fun _ => (0 : TestFn)) (by
                                                                                                          simp_all))) ] with ω hω
  simp_all

omit [IsProbabilityMeasure P] in
/-- A common energy approximant identifies two circle witnesses up to a null set. -/
theorem circleAverage_ae_eq_of_energy_approx
    (X : Ω → Distr) (Xc Yc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (hy : IsCircleAverage P X Yc)
    (x : ℂ) (r : ℝ) (f : ℕ → TestFn)
    (hm : ∀ n, MemLp (fun ω => X ω (f n)) 2 P)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    (fun ω => Xc ω x r) =ᵐ[P] (fun ω => Yc ω x r) := (MemLp.toLp_eq_toLp_iff (hc.2.1 x r) (hy.2.1 x r)).1
                                                 (tendsto_nhds_unique (tendsto_toLp_of_eLpNorm_sub hm (hc.2.1 x r) (hc.2.2 x r f hf)) (tendsto_toLp_of_eLpNorm_sub hm (hy.2.1 x r) (hy.2.2 x r f hf)))

/-- Polarization of the covariance `DOZZ.gffCov`, using the Hilbert realization
`DOZZ.equatorKernelLimitMap`. -/
theorem gffCov_add_self (f g : TestFn) :
    gffCov (f + g) (f + g) = gffCov f f + 2 * gffCov f g + gffCov g g := by
  simp_rw [← DOZZ.inner_equatorKernelLimitMap_eq_gffCov]
  grind [inner_add_right, real_inner_comm]

omit [IsProbabilityMeasure P] in
/-- The scalar law in `DOZZ.IsEquatorGFF` and samplewise linearity determine the full test
covariance. -/
theorem equatorGFF_test_covariance (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (f g : TestFn) : covariance (fun ω => X ω f) (fun ω => X ω g) P = gffCov f g := by
  let _ := hX.1
  have hvar := equatorGFF_test_variance X hX (f + g)
  rw [funext fun ω => map_add _ f g, variance_fun_add (equatorGFF_test_memLp X hX f) (equatorGFF_test_memLp X hX g),
    equatorGFF_test_variance X hX f, equatorGFF_test_variance X hX g, gffCov_add_self] at hvar
  grind

omit [IsProbabilityMeasure P] in
/-- The covariance of any two energy-approximated circles is the limit of test covariances.
This is the probabilistic covariance transfer; the deterministic limit remains a separate lemma. -/
theorem circleAverage_covariance_limit_of_energy_approx
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (x y : ℂ) (r s : ℝ) (f g : ℕ → TestFn)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0))
    (hg : Tendsto (fun n => circleEnergyGap y s (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => gffCov (f n) (g n)) atTop
      (𝓝 (covariance (fun ω => Xc ω x r) (fun ω => Xc ω y s) P)) := by
  let _ := hX.1
  simpa only [equatorGFF_test_covariance X hX] using (tendsto_covariance_of_eLpNorm_sub
                                             (fun n => equatorGFF_test_memLp X hX _) (fun n => equatorGFF_test_memLp X hX _)
                                             (hc.2.1 x r) (hc.2.1 y s) (hc.2.2 x r f hf) (hc.2.2 y s g hg))

omit [IsProbabilityMeasure P] in

omit [IsProbabilityMeasure P] in
/-- Brownian finite-dimensional laws are determined by Gaussianity, centering and the minimum
covariance. This helper deliberately exposes each probabilistic prerequisite. -/
theorem preBrownian_of_gaussian_min_covariance (U : ℝ≥0 → Ω → ℝ)
    (hG : IsGaussianProcess U P) (hmean : ∀ t,  ∫ ω, U t ω ∂P  = 0)
    (hcov : ∀ s t, covariance (U s) (U t) P = min (s : ℝ) t) :
    IsPreBrownianReal U P := by
  apply hG.isPreBrownianReal_of_covariance hmean
  simp_all

omit [IsProbabilityMeasure P] in
/-- Restricting an almost surely continuous space-radius witness to a continuous time curve
provides the path-continuity premise of Brownian motion. -/
theorem brownian_of_preBrownian_circle_path
    (Xc : Ω → ℂ → ℝ → ℝ) (p : ℝ≥0 → ℂ × ℝ) (hp : Continuous p)
    (hB : IsPreBrownianReal (fun t ω => Xc ω (p t).1 (p t).2) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun q : ℂ × ℝ => Xc ω q.1 q.2)) :
    IsBrownianReal (fun t ω => Xc ω (p t).1 (p t).2) P := by
  refine ⟨hB, ?_⟩
  filter_upwards [hcont] with ω hω
  fun_prop

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity and centering of every witness, see [KRV, (hatGformula)] and
[KRV, (circleav)]. -/
theorem circleAverage_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun p : ℂ × ℝ => fun ω => Xc ω p.1 p.2) P ∧
      ∀ x r,  ∫ ω, Xc ω x r ∂P  = 0 := by
  have hex (p : ℂ × ℝ) := exists_testFn_circleEnergyGap_tendsto_zero p.1 p.2
  choose f hf using hex
  refine ⟨circleAverage_gaussian_of_energy_approx X Xc hX hc id
      _ fun p => (hf p).2.2, ?_⟩
  · intro x r
    exact circleAverage_integral_of_energy_approx X Xc hX hc x r _
      (hf (x, r)).2.2

omit [IsProbabilityMeasure P] in
/-- Actual energy approximants identify every pair of circle-average witnesses at each
fixed parameter. This is coordinatewise equality and does not require joint continuity. -/
theorem circleAverage_ae_eq (X : Ω → Distr) (Xc Yc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hy : IsCircleAverage P X Yc) (x : ℂ) (r : ℝ) :
    (fun ω => Xc ω x r) =ᵐ[P] fun ω => Yc ω x r := by
  obtain ⟨f, _, _, hf⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  exact circleAverage_ae_eq_of_energy_approx X Xc Yc hc hy x r f
    (fun n => equatorGFF_test_memLp X hX _) hf

omit [IsProbabilityMeasure P] in

omit [IsProbabilityMeasure P] in
/-- Circles and arbitrary original test evaluations form a single jointly Gaussian family.
This is the jointly Gaussian family used to prove the independence of the radial field. -/
theorem circleAverage_tests_isGaussianProcess
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun t : (ℂ × ℝ) ⊕ TestFn =>
      Sum.elim (fun p => fun ω => Xc ω p.1 p.2) (fun f => fun ω => X ω f) t) P := by
  let _ := hX.1
  have hex (p : ℂ × ℝ) := exists_testFn_circleEnergyGap_tendsto_zero p.1 p.2
  choose f hf using hex
  let F : ℕ → (ℂ × ℝ) ⊕ TestFn → TestFn :=
    fun n => Sum.elim (fun p => f p n) id
  apply isGaussianProcess_of_eLpNorm_sub (fun n t ω => X ω (F n t))
    (Sum.elim (fun p => fun ω => Xc ω p.1 p.2) fun f => fun ω => X ω f)
  · intro n
    apply equatorGFF_test_family_isGaussianProcess <;> assumption
  · intro t
    cases t with
    | inl p => exact hc.2.1 p.1 p.2
    | inr g => exact equatorGFF_test_memLp X hX g
  · intro t
    cases t with
    | inl p => exact hc.2.2 p.1 p.2 _ (hf p).2.2
    | inr g =>
      simpa only [F, Sum.elim_inr, id_eq, sub_self, ← Pi.zero_def, eLpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop _)

omit [IsProbabilityMeasure P] in
/-- Every witness has the exact deterministic circle self-energy as its variance. The mixed-circle
approximation identifies the cross term; the gap then identifies the planar self-energy, so no
variance premise is added to `DOZZ.circleAverage_isGaussianProcess`. -/
theorem circleAverage_covariance_self (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω x r) P = circleSelfEnergy x r := by
  obtain ⟨f, hg, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto x r
  have hcross' : Tendsto _ atTop (𝓝 (circleSelfEnergy ..)) :=
    hcross ..
  exact tendsto_nhds_unique
    (circleAverage_covariance_limit_of_energy_approx X Xc hX hc x x r r f f hg hg) (by
      convert (hg.add (hcross'.const_mul 2)).sub_const (circleSelfEnergy x r) using 1
      · funext n
        unfold circleEnergyGap
        ring
      grind)

end DOZZ.Proofs

end
