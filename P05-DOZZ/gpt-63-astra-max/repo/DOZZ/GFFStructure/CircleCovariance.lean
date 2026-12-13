/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.AnnularWeakLimit
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

public section

section

/-!
# Gaussian closure in the given probability space

Scalar Gaussian laws are closed under L² convergence. Means, second moments and covariances
are continuous in L²; characteristic functions identify the limit, including zero variance.
-/

open MeasureTheory _root_.ProbabilityTheory Filter
open scoped _root_.ENNReal _root_.NNReal Topology _root_.InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expectation is the L² pairing with the constant one. -/
theorem integral_eq_inner_one (U : Lp ℝ 2 P) :
    (∫ ω, U ω ∂P) = ⟪U, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) P (1 : ℝ)] with ω hω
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
    (∫ ω, U ω * V ω ∂P) = ⟪U, V⟫_ℝ := by
  rw [L2.inner_def]
  congr 1
  funext ω
  change _ = V ω * U ω
  ac_rfl

/-- Covariance in L² is a continuous expression in pairings and expectations. -/
theorem covariance_L2_eq (U V : Lp ℝ 2 P) :
    covariance U V P = ⟪U, V⟫_ℝ - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) := by
  simp [covariance_eq_sub (Lp.memLp U) (Lp.memLp V), integral_mul_eq_inner]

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
  /- Variances converge under L² convergence. -/
  have tendsto_variance_of_tendsto_L2 : Tendsto (fun n => variance (U n) P) atTop (𝓝 (variance V P)) := by
    simp_rw [← covariance_self (Lp.aestronglyMeasurable _).aemeasurable]
    exact tendsto_covariance_of_tendsto_L2 h h
  apply (hasGaussianLaw_iff_charFun_map_eq (Lp.aestronglyMeasurable V).aemeasurable).2
  intro t
  have hmeanC := Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_integral_of_tendsto_L2 h)
  have hvarC := Complex.continuous_ofReal.tendsto _ |>.comp (tendsto_variance_of_tendsto_L2)
  have hchar := ((tendstoInMeasure_of_tendsto_Lp h).tendstoInDistribution
    (fun n => (Lp.aestronglyMeasurable (U n)).aemeasurable)).tendsto_charFun t
  simp_rw [(hG _).map_eq_gaussianReal, charFun_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg _ _)] at hchar
  rw [tendsto_nhds_unique hchar (Complex.continuous_exp.tendsto _ |>.comp
    ((tendsto_const_nhds.mul hmeanC).mul tendsto_const_nhds |>.sub
      ((hvarC.mul tendsto_const_nhds).div tendsto_const_nhds (by norm_num))))]
  change _ =
    Complex.exp ((∫ ω, V ω * t ∂P : ℝ) * Complex.I -
      variance (V · * t) P / 2)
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
  have hm := AEMeasurable.of_eval hmeas
  refine ⟨hm, isGaussian_of_isGaussian_map fun L => ?_⟩
  have hform (ω : Ω) : L (fun i => Z i ω) =
      ∑ i, L (Pi.single i 1) * Z i ω := by
    simp [pi_eq_sum_univ' (Z · ω), map_sum, map_smul, smul_eq_mul, mul_comm]
  have hg : HasGaussianLaw (L ∘ fun ω i => Z i ω) P := by
    simpa [Function.comp_def, hform] using hlin (fun i => L _)
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
  exact hg.isGaussian_map

omit [IsProbabilityMeasure P] in
/-- Scalar linear combinations of a finite restriction of a Gaussian process are Gaussian. -/
theorem gaussianProcess_linearCombination {T : Type*}
    {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) (I : Finset T) (a : I → ℝ) :
    HasGaussianLaw (fun ω => ∑ i : I, a i * Z i ω) P := by
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : I, a i • ContinuousLinearMap.proj i
  have hL (x : I → ℝ) : L x = ∑ i, a i * x i := by
    simp [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  convert (hZ.hasGaussianLaw I).map L using 1
  funext ω
  exact (hL (I.restrict (Z · ω))).symm

omit [IsProbabilityMeasure P] in
/-- L² representatives of finite scalar combinations agree with the pointwise sums. -/
theorem coeFn_L2_linearCombination {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (Z : ι → Lp ℝ 2 P) :
    (⇑(∑ i, a i • Z i)) =ᵐ[P] fun ω => ∑ i, a i * Z i ω := by
  classical
  filter_upwards [(Lp.coeFn_finsetSum Finset.univ (fun i => a i • Z i)), (ae_all_iff.2 fun i => Lp.coeFn_smul (a i) (Z i))] with ω hω hω'
  simp_all

/-- Joint Gaussianity is preserved by coordinatewise L² limits, with no countability condition
on the process index. Every finite restriction is handled on its own finite null-set union. -/
theorem isGaussianProcess_of_tendsto_L2 {T : Type*}
    (Z : ℕ → T → Lp ℝ 2 P) (W : T → Lp ℝ 2 P)
    (hZ : ∀ n, IsGaussianProcess (fun t => ⇑(Z n t)) P)
    (hlim : ∀ t, Tendsto (Z · t) atTop (𝓝 (W t))) :
    IsGaussianProcess (fun t => ⇑(W t)) P := by
  classical
  constructor
  intro I
  apply hasGaussianLaw_pi_of_linearCombinations
    (fun i : I => ⇑(W i)) (fun i => (Lp.aestronglyMeasurable (W i)).aemeasurable)
  intro a
  have hg : ∀ n, HasGaussianLaw (⇑(∑ i : I, a i • Z n i)) P := by
    intro n
    exact (gaussianProcess_linearCombination (hZ n) I a).congr
      (coeFn_L2_linearCombination a _).symm
  exact (hasGaussianLaw_of_tendsto_L2 hg (tendsto_finsetSum _ fun i _ => (hlim i).const_smul _)).congr (coeFn_L2_linearCombination a _)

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
  let U (n : ℕ) (t : T) := (hZ n |>.hasGaussianLaw_eval t).memLp_two.toLp (Z n t)
  let V (t : T) := (hW t).toLp (W t)
  have hg n :=
    (hZ n).congr fun t => (hZ n |>.hasGaussianLaw_eval t).memLp_two.coeFn_toLp.symm
  have hl t :=
    tendsto_toLp_of_eLpNorm_sub (fun n => (hZ n |>.hasGaussianLaw_eval t).memLp_two)
      (hW t) (h t)
  exact (isGaussianProcess_of_tendsto_L2 U V hg hl).congr fun t => (hW t).coeFn_toLp

/-- Means converge in the exact raw-L² form used by `IsCircleAverage`. -/
theorem tendsto_integral_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, W ω ∂P)) := by
  simpa [integral_congr_ae (MemLp.coeFn_toLp _)] using tendsto_integral_of_tendsto_L2 (tendsto_toLp_of_eLpNorm_sub hZ hW h)

omit [IsProbabilityMeasure P] in
/-- Covariance is unchanged by null-set changes to either representative. -/
theorem covariance_congr_ae {U V U' V' : Ω → ℝ}
    (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') :
    covariance U V P = covariance U' V' P := by
  unfold covariance
  rw [integral_congr_ae hU, integral_congr_ae hV]
  apply integral_congr_ae
  filter_upwards [hU, hV] with ω hω hω'
  rw [hω, hω']

/-- Mixed covariances converge for two raw-L² limits. -/
theorem tendsto_covariance_of_eLpNorm_sub {U V : ℕ → Ω → ℝ} {U₀ V₀ : Ω → ℝ}
    (hU : ∀ n, MemLp (U n) 2 P) (hV : ∀ n, MemLp (V n) 2 P)
    (hU₀ : MemLp U₀ 2 P) (hV₀ : MemLp V₀ 2 P)
    (hUl : Tendsto (fun n => eLpNorm (fun ω => U n ω - U₀ ω) 2 P) atTop (𝓝 0))
    (hVl : Tendsto (fun n => eLpNorm (fun ω => V n ω - V₀ ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => covariance (U n) (V n) P) atTop (𝓝 (covariance U₀ V₀ P)) := by
  simpa [covariance_congr_ae (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)] using tendsto_covariance_of_tendsto_L2
    (tendsto_toLp_of_eLpNorm_sub hU hU₀ hUl) (tendsto_toLp_of_eLpNorm_sub hV hV₀ hVl)

omit [IsProbabilityMeasure P] in
/-- Each test evaluation of an equator GFF has its prescribed centered Gaussian law. -/
theorem equatorGFF_test_hasLaw (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    ∃ v : ℝ≥0, v = gffCov f f ∧ HasLaw (X · f) (gaussianReal 0 v) P := by
  obtain ⟨hm, v, hv, hl⟩ := hX.2 f
  exact ⟨v, hv, hm.aemeasurable, hl⟩

omit [IsProbabilityMeasure P] in
/-- The scalar law in `DOZZ.IsEquatorGFF` provides Gaussianity, without choosing a new random
realization. -/
theorem equatorGFF_test_hasGaussianLaw (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (f : TestFn) : HasGaussianLaw (X · f) P := by
  obtain ⟨v, _, hl⟩ := equatorGFF_test_hasLaw X hX f
  exact hl.hasGaussianLaw

omit [IsProbabilityMeasure P] in
/-- Test evaluations are in L². -/
theorem equatorGFF_test_memLp (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    MemLp (X · f) 2 P := (equatorGFF_test_hasGaussianLaw X hX f).memLp_two

omit [IsProbabilityMeasure P] in
/-- All test evaluations are centered. -/
theorem equatorGFF_test_integral (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    (∫ ω, X ω f ∂P) = 0 := by
  obtain ⟨v, _, hl⟩ := equatorGFF_test_hasLaw X hX f
  rw [hl.integral_eq, integral_id_gaussianReal]

omit [IsProbabilityMeasure P] in
/-- Their variances are the diagonal of the covariance `DOZZ.gffCov`. -/
theorem equatorGFF_test_variance (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    variance (X · f) P = gffCov f f := by
  obtain ⟨v, hv, hl⟩ := equatorGFF_test_hasLaw X hX f
  rw [hl.variance_eq, variance_id_gaussianReal, hv]

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
/-- Samplewise linearity turns a finite linear combination into a single test evaluation. -/
theorem equatorGFF_test_linearCombination {ι : Type*} [Fintype ι]
    (X : Ω → Distr) (f : ι → TestFn) (a : ι → ℝ) (ω : Ω) :
    X ω (∑ i, a i • f i) = ∑ i, a i * X ω (f i) := by
  simp

omit [IsProbabilityMeasure P] in
/-- Every finite real linear combination of tests is Gaussian. -/
theorem equatorGFF_tests_isGaussianProcess (X : Ω → Distr) (hX : IsEquatorGFF P X) :
    IsGaussianProcess (fun f => (X · f)) P := by
  classical
  constructor
  intro I
  apply hasGaussianLaw_pi_of_linearCombinations (fun f : I => (X · f.val))
    (fun f => (hX.2 f.val).1.aemeasurable)
  intro a
  simpa only [equatorGFF_test_linearCombination] using
    equatorGFF_test_hasGaussianLaw X hX (∑ i : I, a i • i.val)

omit [IsProbabilityMeasure P] in
/-- Test approximants indexed by an arbitrary family remain jointly Gaussian. -/
theorem equatorGFF_test_family_isGaussianProcess {T : Type*}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : T → TestFn) :
    IsGaussianProcess (fun t => (X · (f t))) P :=
  (equatorGFF_tests_isGaussianProcess X hX).comp_right f

/-- A centered sequence has a centered L² limit. -/
theorem integral_eq_zero_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (hmean : ∀ n, (∫ ω, Z n ω ∂P) = 0)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    (∫ ω, W ω ∂P) = 0 := by
  have hl := tendsto_integral_of_eLpNorm_sub hZ hW h
  simp_rw [hmean] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

omit [IsProbabilityMeasure P] in
/-- Circle witnesses are measurable at each fixed center and logarithmic radius. -/
theorem circleAverage_measurable_eval (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) :
    Measurable (fun ω => Xc ω x r) :=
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
      atTop (𝓝 0)) : IsGaussianProcess (fun t => (Xc · (p t).1 (p t).2)) P := by
  let _ := hX.1
  apply isGaussianProcess_of_eLpNorm_sub (fun n t ω => X ω (f n t))
    _
  · intro n
    exact equatorGFF_test_family_isGaussianProcess X hX _
  · intro t
    exact hc.2.1 (p t).1 (p t).2
  · intro t
    exact hc.2.2 (p t).1 (p t).2 (f · t) (hf t)

omit [IsProbabilityMeasure P] in
/-- Circle centering follows from one energy-approximating sequence. -/
theorem circleAverage_integral_of_energy_approx
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (x : ℂ) (r : ℝ) (f : ℕ → TestFn)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    (∫ ω, Xc ω x r ∂P) = 0 := by
  let _ := hX.1
  exact integral_eq_zero_of_eLpNorm_sub (fun n => equatorGFF_test_memLp X hX (f n))
    (hc.2.1 x r) (fun n => equatorGFF_test_integral X hX (f n)) (hc.2.2 x r f hf)

omit [IsProbabilityMeasure P] in
/-- At the equator, the zero test is already an exact energy approximant. -/
theorem circleAverage_equator_ae_eq_zero
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) : (Xc · 0 0) =ᵐ[P] 0 := by
  have hgap : circleEnergyGap 0 0 0 = 0 := by
    rw [DOZZ.circleEnergyGap_zero]
    simp [DOZZ.gffCov, zero_mul, integral_zero]
  have hl := hc.2.2 0 0 (fun _ => 0) (by
    simp [hgap])
  have hz := (eLpNorm_eq_zero_iff (by norm_num)).1 (tendsto_nhds_unique tendsto_const_nhds hl)
  filter_upwards [hz] with ω hω
  simpa using hω

omit [IsProbabilityMeasure P] in
/-- A common energy approximant identifies two circle witnesses up to a null set. -/
theorem circleAverage_ae_eq_of_energy_approx
    (X : Ω → Distr) (Xc Yc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (hy : IsCircleAverage P X Yc)
    (x : ℂ) (r : ℝ) (f : ℕ → TestFn)
    (hm : ∀ n, MemLp (X · (f n)) 2 P)
    (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    (Xc · x r) =ᵐ[P] (Yc · x r) := by
  exact (MemLp.toLp_eq_toLp_iff (hc.2.1 x r) (hy.2.1 x r)).1
    (tendsto_nhds_unique (tendsto_toLp_of_eLpNorm_sub hm (hc.2.1 x r) (hc.2.2 x r f hf)) (tendsto_toLp_of_eLpNorm_sub hm (hy.2.1 x r) (hy.2.2 x r f hf)))

/-- Polarization of the covariance `DOZZ.gffCov`, using the Hilbert realization
`DOZZ.equatorKernelLimitMap`. -/
theorem gffCov_add_self (f g : TestFn) :
    gffCov (f + g) (f + g) = gffCov f f + 2 * gffCov f g + gffCov g g := by
  simp_rw [← DOZZ.inner_equatorKernelLimitMap_eq_gffCov]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (DOZZ.equatorKernelLimitMap g) (DOZZ.equatorKernelLimitMap f)]
  ring

omit [IsProbabilityMeasure P] in
/-- The scalar law in `DOZZ.IsEquatorGFF` and samplewise linearity determine the full test
covariance. -/
theorem equatorGFF_test_covariance (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (f g : TestFn) : covariance (X · f) (X · g) P = gffCov f g := by
  let _ := hX.1
  have hvar := equatorGFF_test_variance X hX (f + g)
  rw [funext fun ω => map_add (X ω) f g, variance_fun_add (equatorGFF_test_memLp X hX f) (equatorGFF_test_memLp X hX g),
    equatorGFF_test_variance X hX f, equatorGFF_test_variance X hX g, gffCov_add_self] at hvar
  linarith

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
      (𝓝 (covariance (Xc · x r) (Xc · y s) P)) := by
  let _ := hX.1
  simpa [equatorGFF_test_covariance X hX] using tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX _) (fun n => equatorGFF_test_memLp X hX _)
    (hc.2.1 x r) (hc.2.1 y s) (hc.2.2 x r f hf) (hc.2.2 y s g hg)

omit [IsProbabilityMeasure P] in

omit [IsProbabilityMeasure P] in
/-- Brownian finite-dimensional laws are determined by Gaussianity, centering and the minimum
covariance. This helper deliberately exposes each probabilistic prerequisite. -/
theorem preBrownian_of_gaussian_min_covariance (U : ℝ≥0 → Ω → ℝ)
    (hG : IsGaussianProcess U P) (hmean : ∀ t, (∫ ω, U t ω ∂P) = 0)
    (hcov : ∀ s t, covariance (U s) (U t) P = min (s : ℝ) t) :
    IsPreBrownianReal U P := by
  apply hG.isPreBrownianReal_of_covariance hmean
  intro s t hst
  rw [hcov s t, min_eq_left (NNReal.coe_le_coe.mpr hst)]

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
/-- Exterior-pinned evaluations are measurable without requiring a jointly continuous witness. -/
theorem exteriorPinnedEvaluation_measurable
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 0 < R) (f : TestFn) :
    Measurable (fun ω => exteriorPinnedEvaluation X Xc R hR ω f) := (hX.2 f).1.sub
    ((circleAverage_measurable_eval X Xc hc 0 (-Real.log R)).mul_const _)

omit [IsProbabilityMeasure P] in
/-- The L² conjunct of `DOZZ.exteriorPinnedEvaluation_covariance` follows directly from the field
and witness predicates. Its explicit covariance is a separate analytic step. -/
theorem exteriorPinnedEvaluation_memLp
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 0 < R) (f : TestFn) :
    MemLp (exteriorPinnedEvaluation X Xc R hR · f) 2 P := (equatorGFF_test_memLp X hX f).sub ((hc.2.1 0 (-Real.log R)).mul_const _)

omit [IsProbabilityMeasure P] in
/-- The restoration scalar is measurable. -/
theorem equatorRestorationScalar_measurable
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 0 < R) : Measurable (equatorRestorationScalar Xc R hR) :=
  (circleAverage_measurable_eval X Xc hc 0 0).sub
    (circleAverage_measurable_eval X Xc hc 0 (-Real.log R))

omit [IsProbabilityMeasure P] in

omit [IsProbabilityMeasure P] in
/-- The equator-restoration scalar is the negative exterior circle value, up to a null set. -/
theorem equatorRestorationScalar_ae_eq_neg_circle
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 0 < R) :
    equatorRestorationScalar Xc R hR =ᵐ[P] fun ω => -Xc ω 0 (-Real.log R) := by
  filter_upwards [circleAverage_equator_ae_eq_zero X Xc hc] with ω hω
  unfold DOZZ.equatorRestorationScalar
  rw [hω, Pi.zero_apply, zero_sub]

omit [IsProbabilityMeasure P] in

omit [IsProbabilityMeasure P] in
/-- Algebraic expansion of the pinning covariance in the given realization. The mixed
circle/test covariances remain visible until their analytic identification is proved. -/
theorem exteriorPinnedEvaluation_covariance_expansion
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 0 < R) (f g : TestFn) :
    covariance (exteriorPinnedEvaluation X Xc R hR · f)
      (exteriorPinnedEvaluation X Xc R hR · g) P =
      gffCov f g - (∫ z : ℂ, g z) * covariance (X · f)
        (Xc · 0 (-Real.log R)) P -
      (∫ z : ℂ, f z) * covariance (Xc · 0 (-Real.log R)) (X · g) P +
      (∫ z : ℂ, f z) * (∫ z : ℂ, g z) * variance (Xc · 0 (-Real.log R)) P := by
  let _ := hX.1
  change covariance (fun ω => X ω f - Xc ω 0 (-Real.log R) * (∫ z : ℂ, f z))
    (fun ω => X ω g - Xc ω 0 (-Real.log R) * (∫ z : ℂ, g z)) P = _
  rw [covariance_fun_sub_fun_sub (equatorGFF_test_memLp X hX f)
    ((hc.2.1 0 (-Real.log R)).mul_const _) (equatorGFF_test_memLp X hX g)
    ((hc.2.1 0 (-Real.log R)).mul_const _), covariance_mul_const_left,
    covariance_mul_const_right, covariance_mul_const_right, covariance_mul_const_left,
    covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable, equatorGFF_test_covariance X hX]
  ring

omit [IsProbabilityMeasure P] in
/-- Joint Gaussianity and centering of every witness, see [KRV, (hatGformula)] and
[KRV, (circleav)]. -/
theorem _root_.DOZZ.circleAverage_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun p : ℂ × ℝ => fun ω => Xc ω p.1 p.2) P ∧
      ∀ x r, (∫ ω, Xc ω x r ∂P) = 0 := by
  have hex (p : ℂ × ℝ) := exists_testFn_circleEnergyGap_tendsto_zero p.1 p.2
  choose f hf using hex
  refine ⟨?_, ?_⟩
  · exact circleAverage_gaussian_of_energy_approx X Xc hX hc id
      _ (fun p => (hf p).2.2)
  · intro x r
    exact circleAverage_integral_of_energy_approx X Xc hX hc x r _
      (hf (x, r)).2.2

omit [IsProbabilityMeasure P] in
/-- Actual energy approximants identify every pair of circle-average witnesses at each
fixed parameter. This is coordinatewise equality and does not require joint continuity. -/
theorem circleAverage_ae_eq (X : Ω → Distr) (Xc Yc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hy : IsCircleAverage P X Yc) (x : ℂ) (r : ℝ) :
    (Xc · x r) =ᵐ[P] (Yc · x r) := by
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
    fun n => Sum.elim (f · n) id
  apply isGaussianProcess_of_eLpNorm_sub (fun n t ω => X ω (F n t))
    (fun t => Sum.elim (fun p => fun ω => Xc ω p.1 p.2) (fun f => fun ω => X ω f) t)
  · intro n
    exact equatorGFF_test_family_isGaussianProcess X hX _
  · intro t
    cases t with
    | inl p => exact hc.2.1 p.1 p.2
    | inr g => exact equatorGFF_test_memLp X hX g
  · intro t
    cases t with
    | inl p => exact hc.2.2 p.1 p.2 (f p) (hf p).2.2
    | inr g =>
      simpa only [F, Sum.elim_inr, id_eq, sub_self, ← Pi.zero_def, eLpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ => (0 : ℝ≥0∞)) atTop (𝓝 0))

omit [IsProbabilityMeasure P] in
/-- Every witness has the exact deterministic circle self-energy as its variance. The mixed-circle
approximation identifies the cross term; the gap then identifies the planar self-energy, so no
variance premise is added to `DOZZ.circleAverage_isGaussianProcess`. -/
theorem circleAverage_covariance_self (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) :
    covariance (Xc · x r) (Xc · x r) P = circleSelfEnergy x r := by
  obtain ⟨f, hg, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto x r
  have hcross' : Tendsto (fun n => circleCross x r (f n)) atTop (𝓝 (circleSelfEnergy x r)) :=
    hcross x r
  have hlim : Tendsto (fun n => gffCov (f n) (f n)) atTop (𝓝 (circleSelfEnergy x r)) := by
    convert (hg.add (hcross'.const_mul 2)).sub_const (circleSelfEnergy x r) using 1
    · funext n
      unfold circleEnergyGap
      ring
    · ring
  exact tendsto_nhds_unique
    (circleAverage_covariance_limit_of_energy_approx X Xc hX hc x x r r f f hg hg) hlim

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal Interval _root_.NNReal Topology

/-!
# Identification of circle covariances

Absolute logarithmic section bounds justify the mixed planar/arclength Fubini exchange.
The smooth energy and weak limits then identify the covariances of the given witness.
-/

/-- Absolute logarithmic sections have a uniform bound for poles in a fixed planar ball. -/
theorem integral_abs_log_circle_le (x z : ℂ) (r R : ℝ) (hz : ‖z‖ ≤ R) :
    (∫ w, |Real.log ‖z - w‖| ∂circleMeasure x r) ≤
      2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r := by
  let _ := circleMeasure_isProbability x r
  let L := Real.log (max 1 (R + ‖x‖ + Real.exp (-r)))
  have hL : 0 ≤ L := Real.log_nonneg (le_max_left _ _)
  have hi := integrable_log_norm_sub_circleMeasure x z r
  simp [norm_sub_rev] at hi
  have hup : ∀ᵐ w ∂circleMeasure x r, |Real.log ‖z - w‖| ≤ 2 * L - Real.log ‖z - w‖ := by
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with w hw
    have hwbound : ‖w‖ ≤ ‖x‖ + Real.exp (-r) := by
      refine le_of_eq_of_le (b := ‖(w - x) + x‖) ?_ ?_
      · ring
      refine le_of_le_of_eq (norm_add_le _ _) ?_
      rw [hw]; ring
    have hd : ‖z - w‖ ≤ max 1 (R + ‖x‖ + Real.exp (-r)) := (norm_sub_le _ _).trans ((add_le_add hz hwbound).trans
        (by grind))
    have hlog : Real.log ‖z - w‖ ≤ L := by
      by_cases hzero : ‖z - w‖ = 0
      · simpa [hzero, Real.log_zero] using hL
      · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)) hd
    rcases le_total 0 (Real.log ‖z - w‖) with h | h
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos h]
      linarith
  have hbound := integral_mono_ae hi.norm ((integrable_const (2 * L)).sub hi) hup
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hbound
  rw [integral_sub (integrable_const (2 * L)) hi, integral_const, probReal_univ, one_smul,
    integral_log_norm_rev_sub_circleMeasure] at hbound
  have hlow := Real.log_le_log (Real.exp_pos (-r)) (le_max_left (Real.exp (-r)) ‖x - z‖)
  rw [Real.log_exp] at hlow
  linarith

/-- The pinned section has a uniform absolute-integral bound on any bounded set of poles. -/
theorem integral_abs_gffKernel_circle_le (x z : ℂ) (r R : ℝ) (hz : ‖z‖ ≤ R) :
    (∫ w, |gffKernel z w| ∂circleMeasure x r) ≤
      2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r +
        Real.log (max 1 R) + (∫ w, Real.log (normPlus w) ∂circleMeasure x r) := by
  let _ := circleMeasure_isProbability x r
  have hlog : Integrable (Real.log ‖z - ·‖) (circleMeasure x r) := by
    simpa [norm_sub_rev] using integrable_log_norm_sub_circleMeasure x z r
  have hpin := integrable_log_normPlus_circleMeasure x r
  have hzc : Integrable (fun _ => Real.log (normPlus z)) (circleMeasure x r) := integrable_const _
  have hznon : 0 ≤ Real.log (normPlus z) := Real.log_nonneg (le_max_left _ _)
  have hpoint w : |gffKernel z w| ≤ |Real.log ‖z - w‖| + Real.log (normPlus z) +
      Real.log (normPlus w) := by
    have hwnon : 0 ≤ Real.log (normPlus w) := Real.log_nonneg (le_max_left _ _)
    unfold gffKernel
    calc
      _ ≤ |-Real.log ‖z - w‖ + Real.log (normPlus z)| + |Real.log (normPlus w)| := abs_add_le _ _
      _ ≤ (|-Real.log ‖z - w‖| + |Real.log (normPlus z)|) + |Real.log (normPlus w)| :=
        add_le_add (abs_add_le _ _) le_rfl
    rw [abs_neg, abs_of_nonneg hznon, abs_of_nonneg hwnon]
  have hbound := integral_mono_ae (integrable_gffKernel_circleMeasure x z r).norm
    ((hlog.norm.add hzc).add hpin) (Filter.Eventually.of_forall hpoint)
  have hfirst := integral_add hlog.norm hzc
  have hsecond := integral_add (hlog.norm.add hzc) hpin
  simp only [Pi.add_apply, Real.norm_eq_abs] at hfirst hsecond hbound
  rw [hsecond, hfirst, integral_const, probReal_univ, one_smul] at hbound
  have hzlog : Real.log (normPlus z) ≤ Real.log (max 1 R) := by
    apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    exact max_le_max le_rfl hz
  have hraw := integral_abs_log_circle_le x z r R hz
  linarith

/-- A smooth compact test times the circle kernel is absolutely product-integrable. -/
theorem integrable_test_circleKernel (x : ℂ) (r : ℝ) (f : TestFn) :
    Integrable (fun p => f p.1 * gffKernel p.1 p.2)
      (volume.prod (circleMeasure x r)) := by
  let _ := circleMeasure_isProbability x r
  obtain ⟨R, _, hR⟩ := f.hasCompactSupport.isBounded.exists_pos_norm_le
  let C := 2 * Real.log (max 1 (R + ‖x‖ + Real.exp (-r))) + r +
    Real.log (max 1 R) + (∫ w, Real.log (normPlus w) ∂circleMeasure x r)
  have hm : Measurable (fun p : ℂ × ℂ => f p.1 * gffKernel p.1 p.2) := by
    fun_prop [gffKernel, normPlus]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun z =>
    (integrable_gffKernel_circleMeasure x z r).const_mul (f z)), ?_⟩
  apply ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const |C|).mono' hm.norm.aestronglyMeasurable.integral_prod_right'
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  by_cases hz : f z = 0
  · simp [hz]
  · simp [norm_mul, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((integral_abs_gffKernel_circle_le x z r R (hR z (subset_tsupport f hz))).trans (le_abs_self C)) (abs_nonneg _)

/-- The pinned kernel is symmetric, including on its diagonal. -/
theorem gffKernel_comm (z w : ℂ) : gffKernel z w = gffKernel w z := by
  unfold gffKernel
  rw [norm_sub_rev]
  ring

/-- Absolute integrability identifies the two mixed circle/test energy orders. -/
theorem circleCross_eq_integral_testKernel (x : ℂ) (r : ℝ) (f : TestFn) :
    circleCross x r f = ∫ w, ∫ z, gffKernel w z * f z ∂volume ∂circleMeasure x r := by
  let _ := circleMeasure_isProbability x r
  unfold circleCross
  trans ∫ z, ∫ w, f z * gffKernel z w ∂circleMeasure x r
  · simp_rw [integral_const_mul]
  refine Eq.trans (integral_integral_swap (integrable_test_circleKernel x r f)) ?_
  apply integral_congr_ae
  filter_upwards with w
  apply integral_congr_ae
  filter_upwards with z
  rw [gffKernel_comm, mul_comm]

/-- The test covariance is integration of the continuous test potential against the first test. -/
theorem gffCov_eq_integral_testKernel (f g : TestFn) :
    gffCov f g = ∫ z, f z * (∫ w, gffKernel z w * g w) := by
  unfold gffCov
  simp_rw [← integral_const_mul]
  ring

/-- Every mixed circle/test covariance is the mixed energy `DOZZ.circleCross`, on the given
probability space and for the original distribution-valued realization. -/
theorem circleAverage_test_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) (g : TestFn) :
    covariance (Xc · x r) (X · g) P = circleCross x r g := by
  let _ := hX.1
  obtain ⟨f, hg, hw⟩ := exists_testFn_circleEnergyGap_and_integral_tendsto x r
  have hweak := hw _ (continuous_testKernelPotential g)
  simp_rw [← gffCov_eq_integral_testKernel] at hweak
  have hcov := tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX (f n)) (fun _ => equatorGFF_test_memLp X hX g)
    (hc.2.1 x r) (equatorGFF_test_memLp X hX g) (hc.2.2 x r f hg) (by simp)
  simp_rw [equatorGFF_test_covariance X hX] at hcov
  rw [circleCross_eq_integral_testKernel]
  exact tendsto_nhds_unique hcov hweak

/-- All circle/circle covariances are the double-circle kernel energy, before evaluation of
its intersecting-circle Fourier series. -/
theorem circleAverage_covariance_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x y : ℂ) (r s : ℝ) :
    covariance (Xc · x r) (Xc · y s) P =
      ∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r := by
  let _ := hX.1
  obtain ⟨f, hg, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto x r
  have hl := tendsto_covariance_of_eLpNorm_sub
    (fun n => equatorGFF_test_memLp X hX (f n)) (fun _ => hc.2.1 y s)
    (hc.2.1 x r) (hc.2.1 y s) (hc.2.2 x r f hg) (by simp)
  have hval n : covariance (X · (f n)) (Xc · y s) P = circleCross y s (f n) := by
    rw [covariance_comm]
    exact circleAverage_test_covariance P X Xc hX hc y s _
  simp_rw [hval] at hl
  exact tendsto_nhds_unique hl (hcross y s)

/-- Inner origin circles are orthogonal to tests supported outside the unit disk. -/
theorem circleCross_origin_exterior_eq_zero {r : ℝ} (hr : 0 ≤ r) (f : TestFn)
    (hs : tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}) : circleCross 0 r f = 0 := by
  unfold circleCross
  simp_rw [integral_gffKernel_circleMeasure]
  rw [integral_log_normPlus_circleMeasure_origin_eq_max, max_eq_left (neg_nonpos.mpr hr)]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : f z = 0
  · simp [hz]
  · have hn : 1 ≤ ‖z‖ := hs (subset_tsupport f hz)
    have he := (exp_neg_le_one hr).trans hn
    simp only [zero_sub, norm_neg, Pi.zero_apply, max_eq_right he, normPlus, max_eq_right hn, neg_add_cancel,
      add_zero, mul_zero]

/-- Two independent radial finite-dimensional Brownian laws for every witness, and the inner path
independent of the exterior field on `{‖w‖ ≥ 1}` ([KRV, Remark 2.2]); used in [KRV, §10.2]. -/
theorem circleAverage_origin_preBrownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsPreBrownianReal (fun t : ℝ≥0 => fun ω => Xc ω 0 t) P ∧
    IsPreBrownianReal (fun t : ℝ≥0 => fun ω => Xc ω 0 (-t)) P ∧
    IndepFun (fun ω => fun t : ℝ≥0 => Xc ω 0 t)
      (fun ω => fun t : ℝ≥0 => Xc ω 0 (-t)) P ∧
    IndepFun (fun ω => fun t : ℝ≥0 => Xc ω 0 t)
      (fun ω => fun f : {f : TestFn // tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}} => X ω f.val) P := by
  let _ := hX.1
  have hG := (circleAverage_isGaussianProcess P X Xc hX hc).1
  have hmean := (circleAverage_isGaussianProcess P X Xc hX hc).2
  refine ⟨preBrownian_of_gaussian_min_covariance _ (hG.comp_right (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ)))) (fun t => hmean 0 t) ?_,
    preBrownian_of_gaussian_min_covariance _ (hG.comp_right (fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ)))) (fun t => hmean 0 (-(t : ℝ))) ?_, ?_, ?_⟩
  · intro t u
    rw [circleAverage_covariance_integral P X Xc hX hc,
      integral_integral_gffKernel_origin_nonneg t.coe_nonneg u.coe_nonneg]
  · intro t u
    rw [circleAverage_covariance_integral P X Xc hX hc]
    rw [integral_integral_gffKernel_origin, neg_neg, neg_neg,
      max_eq_right t.coe_nonneg, max_eq_right u.coe_nonneg]
    grind
  · have hboth : IsGaussianProcess
        (Sum.elim (fun t : ℝ≥0 => fun ω => Xc ω 0 t)
          (fun t : ℝ≥0 => fun ω => Xc ω 0 (-(t : ℝ)))) P := by
      convert hG.comp_right (Sum.elim
        (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ)))
        (fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ)))) using 1
      funext q
      cases q <;> rfl
    apply hboth.indepFun_of_covariance_eq_zero
      (fun t => (hc.2.1 0 t).aemeasurable)
      (fun t => (hc.2.1 0 (-t)).aemeasurable)
    intro t u
    rw [circleAverage_covariance_integral P X Xc hX hc]
    rw [integral_integral_gffKernel_origin, neg_neg, max_eq_left (neg_nonpos.mpr t.coe_nonneg),
      max_eq_right u.coe_nonneg, min_eq_right (le_trans (neg_nonpos.mpr u.coe_nonneg) t.coe_nonneg)]
    ring
  · let E := {f : TestFn // tsupport f ⊆ {w : ℂ | 1 ≤ ‖w‖}}
    have hboth : IsGaussianProcess
        (Sum.elim (fun t : ℝ≥0 => fun ω => Xc ω 0 t)
          (fun f : E => fun ω => X ω f.val)) P := by
      convert (circleAverage_tests_isGaussianProcess X Xc hX hc).comp_right
        (Sum.elim (fun t : ℝ≥0 => Sum.inl ((0 : ℂ), (t : ℝ)))
          (fun f : E => Sum.inr f.val)) using 1
      funext q
      cases q <;> rfl
    apply hboth.indepFun_of_covariance_eq_zero
      (fun t => (hc.2.1 0 t).aemeasurable)
      (fun f => (equatorGFF_test_memLp X hX f.val).aemeasurable)
    intro t f
    rw [circleAverage_test_covariance P X Xc hX hc,
      circleCross_origin_exterior_eq_zero t.coe_nonneg f.val f.property]

/-- On a continuous witness the two radial processes are Brownian paths ([KRV, Remark 2.2]). Use
`exists_continuous_circleAverage` for arbitrary witnesses. -/
theorem circleAverage_origin_brownian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IsBrownianReal (fun t => (Xc · 0 t)) P ∧
    IsBrownianReal (fun t => fun ω => Xc ω 0 (-t)) P := by
  have hpre := circleAverage_origin_preBrownian P X Xc hX hc
  exact ⟨brownian_of_preBrownian_circle_path Xc
      (fun t : ℝ≥0 => ((0 : ℂ), (t : ℝ))) (by fun_prop) hpre.1 hcont,
    brownian_of_preBrownian_circle_path Xc
      (fun t : ℝ≥0 => ((0 : ℂ), -(t : ℝ))) (by fun_prop) hpre.2.1 hcont⟩

/-- Subtracting a continuous separable pinning potential commutes with the test pairing. -/
theorem gffCov_sub_potential_integral (f g : TestFn) (p : ℂ → ℝ) (hp : Continuous p) (C : ℝ) :
    gffCov f g - (∫ z, f z * p z) * (∫ z, g z) -
      (∫ z, f z) * (∫ z, g z * p z) + (∫ z, f z) * (∫ z, g z) * C =
      ∫ z, f z * (∫ w, (gffKernel z w - p z - p w + C) * g w) := by
  have hgi : Integrable g (volume : Measure ℂ) := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hfi : Integrable f (volume : Measure ℂ) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hgp : Integrable (fun w => p w * g w) :=
    (hp.mul g.continuous).integrable_of_hasCompactSupport g.hasCompactSupport.mul_left
  have hfp : Integrable (fun z => f z * p z) :=
    (f.continuous.mul hp).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hinner z : (∫ w, (gffKernel z w - p z - p w + C) * g w) =
      (∫ w, gffKernel z w * g w) - p z * (∫ w, g w) -
        (∫ w, p w * g w) + C * (∫ w, g w) := by
    have hkg := integrable_testKernel_section g z
    have heq w : (gffKernel z w - p z - p w + C) * g w =
        ((gffKernel z w * g w - p z * g w) - p w * g w) + C * g w := by ring
    simp_rw [heq]
    have hfirst := integral_sub hkg (hgi.const_mul (p z))
    have hsecond := integral_sub (hkg.sub (hgi.const_mul (p z))) hgp
    have hthird := integral_add ((hkg.sub (hgi.const_mul (p z))).sub hgp) (hgi.const_mul C)
    simp only [Pi.sub_apply] at hfirst hsecond hthird
    rw [hthird, hsecond, hfirst, integral_const_mul, integral_const_mul]
  have hA : Integrable (fun z => f z * (∫ w, gffKernel z w * g w)) :=
    (f.continuous.mul (continuous_testKernelPotential g)).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  simp_rw [hinner, mul_add, mul_sub, ← mul_assoc]
  have hfirst := integral_sub hA (hfp.mul_const (∫ w, g w))
  have hsecond := integral_sub (hA.sub (hfp.mul_const (∫ w, g w)))
    (hfi.mul_const (∫ w, p w * g w))
  have hthird := integral_add ((hA.sub (hfp.mul_const (∫ w, g w))).sub
    (hfi.mul_const (∫ w, p w * g w))) ((hfi.mul_const C).mul_const (∫ w, g w))
  simp only [Pi.sub_apply] at hfirst hsecond hthird
  rw [hthird, hsecond, hfirst, integral_mul_const, integral_mul_const, integral_mul_const,
    integral_mul_const, ← gffCov_eq_integral_testKernel]
  conv_rhs => lhs; rhs; rhs; equals ∫ w, g w * p w =>
    congr 1
    funext w
    ring
  ring

/-- The circle potential of an exterior origin pin has a simple global formula. -/
theorem integral_gffKernel_exterior_origin (R : ℝ) (hR : 1 < R) (z : ℂ) :
    (∫ w, gffKernel z w ∂circleMeasure 0 (-Real.log R)) =
      -Real.log (max R ‖z‖) + Real.log (normPlus z) + Real.log R := by
  simp [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_origin,
    neg_neg, Real.exp_log (zero_lt_one.trans hR), max_eq_right hR.le]

/-- The self-energy of the exterior origin pin is `log R`. -/
theorem circleSelfEnergy_exterior_origin (R : ℝ) (hR : 1 < R) :
    circleSelfEnergy 0 (-Real.log R) = Real.log R := by
  rw [circleSelfEnergy_eq, integral_log_normPlus_circleMeasure_origin,
    neg_neg, Real.exp_log (zero_lt_one.trans hR), max_eq_right hR.le]
  ring

/-- Exterior-pin covariance for global tests (see [KRV, (hatGformula)] and [KRV, (circleav)]). -/
theorem exteriorPinnedEvaluation_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (R : ℝ) (hR : 1 < R) (f g : TestFn) :
    MemLp (exteriorPinnedEvaluation X Xc R (by linarith) · f) 2 P ∧
    covariance (exteriorPinnedEvaluation X Xc R (by linarith) · f)
      (exteriorPinnedEvaluation X Xc R (by linarith) · g) P =
      (∫ x : ℂ, f x * (∫ y : ℂ, exteriorPinnedKernel R (by linarith) x y * g y)) := by
  let _ := hX.1
  refine ⟨exteriorPinnedEvaluation_memLp X Xc hX hc R _ f, ?_⟩
  rw [exteriorPinnedEvaluation_covariance_expansion X Xc hX hc R]
  conv_lhs => lhs; lhs; rhs; rhs; equals circleCross 0 (-Real.log R) f =>
    rw [covariance_comm]
    exact circleAverage_test_covariance P X Xc hX hc 0 _ f
  rw [circleAverage_test_covariance P X Xc hX hc 0 _ g,
    ← covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable,
    circleAverage_covariance_self X Xc hX hc, circleSelfEnergy_exterior_origin R hR]
  let p : ℂ → ℝ := fun z => ∫ w, gffKernel z w ∂circleMeasure 0 (-Real.log R)
  trans ∫ z, f z * (∫ w, (gffKernel z w - p z - p w + Real.log R) * g w)
  · rw [← gffCov_sub_potential_integral f g p (continuous_circleKernelPotential 0 (-Real.log R)) (Real.log R)]
    unfold circleCross
    ring
  apply integral_congr_ae
  filter_upwards with z
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  simp only [p, integral_gffKernel_exterior_origin R hR]
  unfold gffKernel exteriorPinnedKernel
  grind

/-- Integrating the continuous one-circle potential separates the two pinning terms. -/
theorem integral_integral_gffKernel_eq_logmax (x y : ℂ) (r s : ℝ) :
    (∫ z, ∫ w, gffKernel z w ∂circleMeasure y s ∂circleMeasure x r) =
      -(∫ z, Real.log (max (Real.exp (-s)) ‖y - z‖) ∂circleMeasure x r) +
        (∫ z, Real.log (normPlus z) ∂circleMeasure x r) +
        (∫ w, Real.log (normPlus w) ∂circleMeasure y s) := by
  let _ := circleMeasure_isProbability x r
  simp_rw [integral_gffKernel_circleMeasure]
  have hlog : Continuous (fun z => Real.log (max (Real.exp (-s)) ‖y - z‖)) :=
    (continuous_const.max (continuous_const.sub continuous_id).norm).log
      (fun _ => ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _)))
  have hi := integrable_circleMeasure_of_circleIntegrable x r hlog.measurable hlog.continuousOn.circleIntegrable'
  have hp := integrable_log_normPlus_circleMeasure x r
  have hfirst := integral_add hi.neg hp
  have hsecond := integral_add (hi.neg.add hp)
    (integrable_const (∫ w, Real.log (normPlus w) ∂circleMeasure y s))
  simp only [Pi.add_apply, Pi.neg_apply] at hfirst hsecond
  rw [hsecond, hfirst, integral_neg, integral_const, probReal_univ, one_smul]

/-- Rotating the parameter by the center displacement's argument removes its phase. -/
theorem norm_circleMap_sub_phase (x y : ℂ) (a t : ℝ) :
    ‖circleMap x a (t + Complex.arg (x-y)) - y‖ =
      ‖‖x-y‖+a*Complex.exp (t*Complex.I)‖ := by
  conv_lhs => arg 1; equals Complex.exp (Complex.arg (x-y)*Complex.I) *
    (‖x-y‖+a*Complex.exp (t*Complex.I)) =>
    rw [circleMap]
    push_cast
    rw [add_mul, Complex.exp_add]
    trans (x-y) + a*Complex.exp (t*Complex.I)*
      Complex.exp (Complex.arg (x-y)*Complex.I)
    · ring
    rw [congrArg (fun q => q + a*Complex.exp (t*Complex.I)*
      Complex.exp (Complex.arg (x-y)*Complex.I)) (Complex.norm_mul_exp_arg_mul_I (x-y)).symm]
    ring
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Reflection in the real axis preserves the canonical circle-distance norm. -/
theorem norm_circleLogSection_reflection (d a t : ℝ) :
    ‖d+a*Complex.exp (((2*Real.pi-t : ℝ) : ℂ)*Complex.I)‖ =
      ‖d+a*Complex.exp ((t : ℂ)*Complex.I)‖ := by
  have h1 := norm_circleLogSection_sq d a (2*Real.pi-t)
  have h2 := norm_circleLogSection_sq d a t
  rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero] at h1
  nlinarith [norm_nonneg (d+a*Complex.exp ((2*Real.pi-t : ℝ)*Complex.I)),
    norm_nonneg (d+a*Complex.exp (t*Complex.I))]

/-- The full canonical clipped circle integral is twice its upper-semicircle integral. -/
theorem integral_clipped_circleLog_full (d a : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ t in 0..2*Real.pi, Real.log
      (max b ‖d+a*Complex.exp (t*Complex.I)‖)) =
      2*(∫ t in 0..Real.pi, Real.log
        (max b ‖d+a*Complex.exp (t*Complex.I)‖)) := by
  let f : ℝ → ℝ := fun t => Real.log
    (max b ‖d+a*Complex.exp (t*Complex.I)‖)
  have hf : Continuous f := by
    apply Continuous.log (by fun_prop)
    intro t
    exact (hb.trans_le (le_max_left _ _)).ne'
  have hreflect t : f (2*Real.pi-t) = f t := by
    simp only [f, norm_circleLogSection_reflection]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 Real.pi)
    (hf.intervalIntegrable Real.pi _)]
  conv_lhs => rhs; equals ∫ t in 0..Real.pi, f t =>
    have h := intervalIntegral.integral_comp_sub_left f (a := 0) (b := Real.pi) (2*Real.pi)
    simp only [show 2*Real.pi-Real.pi = Real.pi by ring, sub_zero, hreflect] at h
    exact h.symm
  ring

/-- The distance to a pole on a circle is at most center distance plus radius. -/
theorem ae_norm_sub_le_center_add_circleMeasure (x y : ℂ) (r : ℝ) :
    ∀ᵐ w ∂circleMeasure x r, ‖w-y‖ ≤ ‖x-y‖ + Real.exp (-r) := by
  filter_upwards [ae_norm_sub_center_circleMeasure x r] with w hw
  refine le_of_le_of_eq (b := ‖w-x‖+‖x-y‖) ?_ ?_
  · refine le_of_eq_of_le ?_ (norm_add_le _ _)
    ring
  rw [hw]; ring

/-- Every clipped one-circle logarithmic potential agrees with the literal formula
`DOZZ.circleLogPotential`. -/
theorem integral_logmax_circleMeasure_eq_closed (x y : ℂ) (r : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ w, Real.log (max b ‖w-y‖) ∂circleMeasure x r) =
      circleLogPotential ‖x-y‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ := by
  let _ := circleMeasure_isProbability x r
  by_cases hxy : x = y
  · subst y
    rw [sub_self, nnnorm_zero, circleLogPotential_zero]
    have heq : (fun w => Real.log (max b ‖w-x‖)) =ᵐ[circleMeasure x r]
        fun _ => Real.log (max b (Real.exp (-r))) := by
      filter_upwards [ae_norm_sub_center_circleMeasure x r] with w hw
      rw [hw]
    rw [integral_congr_ae heq, integral_const, probReal_univ, one_smul, max_comm]
  have hd := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
  by_cases hcontain : ‖x-y‖+Real.exp (-r) ≤ b
  · rw [circleLogPotential_of_add_le (d := ‖x-y‖₊)
      ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ hcontain]
    rw [integral_congr_ae (by
      filter_upwards [ae_norm_sub_le_center_add_circleMeasure x y r] with w hw
      rw [max_eq_left (hw.trans hcontain)]), integral_const, probReal_univ, one_smul]
  by_cases hnon : b ≤ |‖x-y‖-Real.exp (-r)|
  · rw [circleLogPotential_of_le_abs_sub (d := ‖x-y‖₊)
          ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨b, hb⟩ hd hnon hcontain, integral_congr_ae (by
          /- The reverse triangle inequality supplies the nonintersecting-circle lower bound. -/
          have ae_abs_center_sub_radius_le_circleMeasure :
              ∀ᵐ w ∂circleMeasure x r, |‖x-y‖-Real.exp (-r)| ≤ ‖w-y‖ := by
            filter_upwards [ae_norm_sub_center_circleMeasure x r] with w hw
            have h := abs_norm_sub_norm_le (x-y) (x-w)
            rw [norm_sub_rev x w, hw] at h
            have heq : (x-y)-(x-w) = w-y := by ring
            rwa [heq] at h
          filter_upwards [ae_abs_center_sub_radius_le_circleMeasure] with w hw
          rw [max_eq_right (hnon.trans hw)]),
      integral_log_norm_sub_circleMeasure, max_comm]
    rfl
  · conv_lhs => equals (1/Real.pi)*(∫ t in 0..Real.pi, Real.log
      (max b ‖‖x-y‖+Real.exp (-r)*Complex.exp (t*Complex.I)‖)) =>
      have hf : Continuous (fun w => Real.log (max b ‖w-y‖)) :=
        (continuous_const.max (continuous_id.sub continuous_const).norm).log
          (fun _ => (hb.trans_le (le_max_left _ _)).ne')
      rw [integral_circleMeasure_eq_circleAverage x r _ hf.measurable,
        Real.circleAverage_eq_integral_add (Complex.arg (x-y))]
      simp_rw [norm_circleMap_sub_phase]
      rw [integral_clipped_circleLog_full _ _ hb, smul_eq_mul]
      ring
    rw [clipped_circleLog_integral_intersection (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd))
      (Real.exp_pos _) hb (lt_of_not_ge hcontain) (lt_of_not_ge hnon)]
    simp only [circleLogPotential, coe_nnnorm, hd, hcontain, hnon, ↓reduceIte,
      circleLogSeriesTerm]

/-- The regular equator pin is the same clipped circle potential with unit clipping radius. -/
theorem integral_log_normPlus_circleMeasure_eq_closed (x : ℂ) (r : ℝ) :
    (∫ w, Real.log (normPlus w) ∂circleMeasure x r) =
      circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  simpa only [sub_zero, normPlus] using
    integral_logmax_circleMeasure_eq_closed x 0 r zero_lt_one

/-- The exact all-center circle-average covariance, including intersecting and tangent circles. -/
theorem circleAverage_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (x y : ℂ) (r s : ℝ) :
    covariance (Xc · x r) (Xc · y s) P =
      -circleLogPotential ‖x - y‖₊
          ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨Real.exp (-s), Real.exp_pos _⟩ +
        circleLogPotential ‖x‖₊ ⟨Real.exp (-r), Real.exp_pos _⟩ ⟨1, by norm_num⟩ +
        circleLogPotential ‖y‖₊ ⟨Real.exp (-s), Real.exp_pos _⟩ ⟨1, by norm_num⟩ := by
  rw [circleAverage_covariance_integral P X Xc hX hc x y r s,
    integral_integral_gffKernel_eq_logmax]
  simp_rw [norm_sub_rev y]
  rw [integral_logmax_circleMeasure_eq_closed,
    integral_log_normPlus_circleMeasure_eq_closed,
    integral_log_normPlus_circleMeasure_eq_closed y s]

end DOZZ.Proofs
