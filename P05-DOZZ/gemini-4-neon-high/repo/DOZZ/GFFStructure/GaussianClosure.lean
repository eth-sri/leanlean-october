/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GFFStructure.Defs
public import DOZZ.GFFStructure.AnnularWeakLimit
public import DOZZ.GFF.Potential
public import DOZZ.GFF.EquatorField
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSpace.Complete

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace RealInnerProductSpace

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_eq_inner_one (U : Lp ℝ 2 P) :
    (∫ ω, U ω ∂P) = ⟪U, Lp.const 2 P (1 : ℝ)⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((Lp.coeFn_const (p := (2 : ℝ≥0∞)) P (1 : ℝ)).mono fun ω hω => by
    change U ω = Lp.const 2 P (1 : ℝ) ω * U ω; rw [hω, Function.const_apply, one_mul])

omit [IsProbabilityMeasure P] in
theorem integral_mul_eq_inner (U V : Lp ℝ 2 P) :
    (∫ ω, U ω * V ω ∂P) = ⟪U, V⟫_ℝ := by
  rw [L2.inner_def]; congr 1; funext ω; exact mul_comm _ _

theorem covariance_L2_eq (U V : Lp ℝ 2 P) :
    covariance U V P = ⟪U, V⟫_ℝ - (∫ ω, U ω ∂P) * (∫ ω, V ω ∂P) := by
  rw [covariance_eq_sub (Lp.memLp U) (Lp.memLp V)]; exact congrArg (· - _) (integral_mul_eq_inner U V)

theorem tendsto_covariance_of_tendsto_L2
    {U V : ℕ → Lp ℝ 2 P} {U₀ V₀ : Lp ℝ 2 P}
    (hU : Tendsto U atTop (𝓝 U₀)) (hV : Tendsto V atTop (𝓝 V₀)) :
    Tendsto (fun n => covariance (U n) (V n) P) atTop (𝓝 (covariance U₀ V₀ P)) := by
  simp_rw [covariance_L2_eq, integral_eq_inner_one]
  exact (hU.inner hV).sub ((hU.inner tendsto_const_nhds).mul (hV.inner tendsto_const_nhds))

theorem hasGaussianLaw_of_tendsto_L2 {U : ℕ → Lp ℝ 2 P} {V : Lp ℝ 2 P}
    (hG : ∀ n, HasGaussianLaw (U n) P) (h : Tendsto U atTop (𝓝 V)) :
    HasGaussianLaw V P := by
  have hdist : TendstoInDistribution (fun n => ⇑(U n)) atTop (⇑V) (fun _ => P) P :=
    (tendstoInMeasure_of_tendsto_Lp h).tendstoInDistribution fun n => (Lp.aestronglyMeasurable (U n)).aemeasurable
  refine (hasGaussianLaw_iff_charFun_map_eq (Lp.aestronglyMeasurable V).aemeasurable).2 fun t => ?_
  have hmean : Tendsto (fun n => ∫ ω, U n ω ∂P) atTop (𝓝 (∫ ω, V ω ∂P)) := by
    simp_rw [integral_eq_inner_one]; exact h.inner tendsto_const_nhds
  have hvar : Tendsto (fun n => variance (U n) P) atTop (𝓝 (variance V P)) := by
    simp_rw [← covariance_self (Lp.aestronglyMeasurable _).aemeasurable]; exact tendsto_covariance_of_tendsto_L2 h h
  have hexp : Tendsto (fun n => Complex.exp ((t : ℂ) * (∫ ω, U n ω ∂P) * Complex.I -
        (variance (U n) P : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
      (𝓝 (Complex.exp ((t : ℂ) * (∫ ω, V ω ∂P) * Complex.I - (variance V P : ℂ) * (t : ℂ) ^ 2 / 2))) :=
    (Complex.continuous_exp.tendsto _).comp (((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hmean)).mul tendsto_const_nhds).sub
      ((((Complex.continuous_ofReal.tendsto _).comp hvar).mul tendsto_const_nhds).div tendsto_const_nhds (by norm_num : (2 : ℂ) ≠ 0)))
  have hchar := hdist.tendsto_charFun t
  simp_rw [(hG _).map_eq_gaussianReal, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)] at hchar
  rw [tendsto_nhds_unique hchar hexp]
  change Complex.exp ((t : ℂ) * (∫ ω, V ω ∂P) * Complex.I - (variance V P : ℂ) * (t : ℂ) ^ 2 / 2) =
    Complex.exp (((∫ ω, V ω * t ∂P) : ℝ) * Complex.I - (variance (fun ω => V ω * t) P : ℂ) / 2)
  rw [integral_mul_const, variance_mul_const]; congr 1; push_cast; ring

omit [IsProbabilityMeasure P] in
theorem hasGaussianLaw_pi_of_linearCombinations {ι : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (hmeas : ∀ i, AEMeasurable (Z i) P)
    (hlin : ∀ a : ι → ℝ, HasGaussianLaw (fun ω => ∑ i, a i * Z i ω) P) :
    HasGaussianLaw (fun ω i => Z i ω) P := by
  classical
  have hm : AEMeasurable (fun ω i => Z i ω) P := AEMeasurable.of_eval hmeas
  refine ⟨hm, isGaussian_of_isGaussian_map fun L => ?_⟩
  have hg : HasGaussianLaw (L ∘ fun ω i => Z i ω) P := by
    simpa only [Function.comp_def, show ∀ ω, L (fun i => Z i ω) = ∑ i, L (Pi.single i 1) * Z i ω from fun ω => by
      rw [pi_eq_sum_univ' (fun i => Z i ω), map_sum]; simp only [map_smul, smul_eq_mul, mul_comm]] using
      hlin (fun i => L (Pi.single i 1))
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]; exact hg.isGaussian_map

omit [IsProbabilityMeasure P] in
theorem gaussianProcess_linearCombination {T : Type*}
    {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) (I : Finset T) (a : I → ℝ) :
    HasGaussianLaw (fun ω => ∑ i : I, a i * Z i ω) P := by
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i : I, a i • ContinuousLinearMap.proj i
  convert (hZ.hasGaussianLaw I).map L using 1
  funext ω; simp [L, smul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem coeFn_L2_linearCombination {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (Z : ι → Lp ℝ 2 P) :
    (⇑(∑ i, a i • Z i)) =ᵐ[P] fun ω => ∑ i, a i * Z i ω := by
  classical
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => a i • Z i),
    ae_all_iff.2 fun i => Lp.coeFn_smul (a i) (Z i)] with ω hω hω'
  rw [hω, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => hω' i

omit [IsProbabilityMeasure P] in
theorem tendsto_toLp_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => (hZ n).toLp (Z n)) atTop (𝓝 (hW.toLp W)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Z hZ W hW).2 h

theorem isGaussianProcess_of_eLpNorm_sub {T : Type*}
    (Z : ℕ → T → Ω → ℝ) (W : T → Ω → ℝ)
    (hZ : ∀ n, IsGaussianProcess (Z n) P) (hW : ∀ t, MemLp (W t) 2 P)
    (h : ∀ t, Tendsto (fun n => eLpNorm (fun ω => Z n t ω - W t ω) 2 P) atTop (𝓝 0)) :
    IsGaussianProcess W P := by
  classical
  let U (n : ℕ) (t : T) : Lp ℝ 2 P := (hZ n |>.hasGaussianLaw_eval t).memLp_two.toLp (Z n t)
  let V (t : T) : Lp ℝ 2 P := (hW t).toLp (W t)
  have hG : IsGaussianProcess (fun t => ⇑(V t)) P := IsGaussianProcess.mk fun I => by
    change HasGaussianLaw (fun ω (i : I) => V i ω) P
    refine hasGaussianLaw_pi_of_linearCombinations (fun i : I => ⇑(V i))
      (fun i => (Lp.aestronglyMeasurable (V i)).aemeasurable) fun a => ?_
    have hUn : ∀ n, HasGaussianLaw (⇑(∑ i : I, a i • U n i)) P := fun n =>
      (gaussianProcess_linearCombination ((hZ n).congr fun t =>
        (hZ n |>.hasGaussianLaw_eval t).memLp_two.coeFn_toLp.symm) I a).congr
        (coeFn_L2_linearCombination a (fun i : I => U n i)).symm
    have hlim : Tendsto (fun n => ∑ i : I, a i • U n i) atTop (𝓝 (∑ i : I, a i • V i)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_toLp_of_eLpNorm_sub
        (fun n => (hZ n |>.hasGaussianLaw_eval i).memLp_two) (hW i) (h i)).const_smul (a i)
    exact (hasGaussianLaw_of_tendsto_L2 hUn hlim).congr (coeFn_L2_linearCombination a (fun i : I => V i))
  exact hG.congr fun t => (hW t).coeFn_toLp

theorem tendsto_integral_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, W ω ∂P)) := by
  have hl : Tendsto (fun n => ∫ ω, (hZ n).toLp (Z n) ω ∂P) atTop (𝓝 (∫ ω, hW.toLp W ω ∂P)) := by
    simp_rw [integral_eq_inner_one]; exact (tendsto_toLp_of_eLpNorm_sub hZ hW h).inner tendsto_const_nhds
  simpa only [integral_congr_ae (MemLp.coeFn_toLp _)] using hl

omit [IsProbabilityMeasure P] in
theorem covariance_congr_ae {U V U' V' : Ω → ℝ} (hU : U =ᵐ[P] U') (hV : V =ᵐ[P] V') :
    covariance U V P = covariance U' V' P := by
  unfold covariance; rw [integral_congr_ae hU, integral_congr_ae hV]
  exact integral_congr_ae (hU.and hV |>.mono fun _ ⟨h1, h2⟩ => by dsimp only; rw [h1, h2])

theorem tendsto_covariance_of_eLpNorm_sub {U V : ℕ → Ω → ℝ} {U₀ V₀ : Ω → ℝ}
    (hU : ∀ n, MemLp (U n) 2 P) (hV : ∀ n, MemLp (V n) 2 P)
    (hU₀ : MemLp U₀ 2 P) (hV₀ : MemLp V₀ 2 P)
    (hUl : Tendsto (fun n => eLpNorm (fun ω => U n ω - U₀ ω) 2 P) atTop (𝓝 0))
    (hVl : Tendsto (fun n => eLpNorm (fun ω => V n ω - V₀ ω) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n => covariance (U n) (V n) P) atTop (𝓝 (covariance U₀ V₀ P)) := by
  simpa only [covariance_congr_ae (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _)] using
    tendsto_covariance_of_tendsto_L2 (tendsto_toLp_of_eLpNorm_sub hU hU₀ hUl) (tendsto_toLp_of_eLpNorm_sub hV hV₀ hVl)

omit [IsProbabilityMeasure P] in
theorem equatorGFF_test_memLp (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    MemLp (fun ω => X ω f) 2 P := by
  obtain ⟨hm, v, _, hl⟩ := hX.2 f; exact (HasLaw.hasGaussianLaw ⟨hm.aemeasurable, hl⟩).memLp_two

omit [IsProbabilityMeasure P] in
theorem equatorGFF_test_integral (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    (∫ ω, X ω f ∂P) = 0 := by
  obtain ⟨hm, v, _, hl⟩ := hX.2 f; rw [(HasLaw.integral_eq ⟨hm.aemeasurable, hl⟩), integral_id_gaussianReal]

omit [IsProbabilityMeasure P] in
theorem equatorGFF_test_variance (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : TestFn) :
    variance (fun ω => X ω f) P = gffCov f f := by
  obtain ⟨hm, v, hv, hl⟩ := hX.2 f; rw [(HasLaw.variance_eq ⟨hm.aemeasurable, hl⟩), variance_id_gaussianReal, hv]

omit [IsProbabilityMeasure P] in
theorem equatorGFF_test_family_isGaussianProcess {T : Type*}
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (f : T → TestFn) :
    IsGaussianProcess (fun t => fun ω => X ω (f t)) P := by
  classical
  have hAll : IsGaussianProcess (fun g : TestFn => fun ω => X ω g) P := IsGaussianProcess.mk fun I => by
    change HasGaussianLaw (fun ω (g : I) => X ω g.val) P
    refine hasGaussianLaw_pi_of_linearCombinations (fun g : I => fun ω => X ω g.val)
      (fun g => (hX.2 g.val).1.aemeasurable) fun a => ?_
    obtain ⟨hm, v, _, hl⟩ := hX.2 (∑ i : I, a i • i.val)
    simpa only [map_sum, map_smul, smul_eq_mul] using HasLaw.hasGaussianLaw ⟨hm.aemeasurable, hl⟩
  exact hAll.comp_right f

theorem integral_eq_zero_of_eLpNorm_sub {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 P) (hW : MemLp W 2 P) (hmean : ∀ n, (∫ ω, Z n ω ∂P) = 0)
    (h : Tendsto (fun n => eLpNorm (fun ω => Z n ω - W ω) 2 P) atTop (𝓝 0)) :
    (∫ ω, W ω ∂P) = 0 := by
  have hl := tendsto_integral_of_eLpNorm_sub hZ hW h
  simp_rw [hmean] at hl; exact tendsto_nhds_unique hl tendsto_const_nhds

omit [IsProbabilityMeasure P] in
theorem circleAverage_measurable_eval (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) : Measurable (fun ω => Xc ω x r) :=
  (hc.1 r).comp (measurable_id.prodMk measurable_const)

omit [IsProbabilityMeasure P] in
theorem circleAverage_equator_ae_eq_zero (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) : (fun ω => Xc ω 0 0) =ᵐ[P] 0 := by
  have hgap : circleEnergyGap 0 0 (0 : TestFn) = 0 := by
    rw [DOZZ.circleEnergyGap_zero]; change (∫ x : ℂ, ∫ y : ℂ, (0 : ℝ) * gffKernel x y * 0) = 0; simp
  have hl := hc.2.2 0 0 (fun _ => (0 : TestFn)) (by simpa only [hgap] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  exact ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 (tendsto_nhds_unique tendsto_const_nhds hl)).mono fun ω hω => by
    simpa only [map_zero, zero_sub, Pi.zero_apply, neg_eq_zero] using hω

theorem gffCov_add_self (f g : TestFn) :
    gffCov (f + g) (f + g) = gffCov f f + 2 * gffCov f g + gffCov g g := by
  simp_rw [← DOZZ.inner_equatorKernelLimitMap_eq_gffCov]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (DOZZ.equatorKernelLimitMap g)]; ring

omit [IsProbabilityMeasure P] in
theorem equatorGFF_test_covariance (X : Ω → Distr) (hX : IsEquatorGFF P X) (f g : TestFn) :
    covariance (fun ω => X ω f) (fun ω => X ω g) P = gffCov f g := by
  let _ := hX.1
  have hvar := equatorGFF_test_variance X hX (f + g)
  rw [show (fun ω => X ω (f + g)) = fun ω => X ω f + X ω g from funext fun ω => map_add (X ω) f g,
    variance_fun_add (equatorGFF_test_memLp X hX f) (equatorGFF_test_memLp X hX g),
    equatorGFF_test_variance X hX f, equatorGFF_test_variance X hX g, gffCov_add_self] at hvar
  linarith only [hvar]

omit [IsProbabilityMeasure P] in
theorem preBrownian_of_gaussian_min_covariance (U : ℝ≥0 → Ω → ℝ)
    (hG : IsGaussianProcess U P) (hmean : ∀ t, (∫ ω, U t ω ∂P) = 0)
    (hcov : ∀ s t, covariance (U s) (U t) P = min (s : ℝ) t) : IsPreBrownianReal U P :=
  hG.isPreBrownianReal_of_covariance hmean fun s t hst => by rw [hcov s t, min_eq_left (NNReal.coe_le_coe.mpr hst)]

omit [IsProbabilityMeasure P] in
theorem brownian_of_preBrownian_circle_path (Xc : Ω → ℂ → ℝ → ℝ) (p : ℝ≥0 → ℂ × ℝ) (hp : Continuous p)
    (hB : IsPreBrownianReal (fun t ω => Xc ω (p t).1 (p t).2) P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun q : ℂ × ℝ => Xc ω q.1 q.2)) :
    IsBrownianReal (fun t ω => Xc ω (p t).1 (p t).2) P :=
  ⟨hB, hcont.mono fun _ hω => hω.comp hp⟩

omit [IsProbabilityMeasure P] in
theorem exteriorPinnedEvaluation_measurable (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    Measurable (fun ω => exteriorPinnedEvaluation X Xc R hR ω f) :=
  (hX.2 f).1.sub ((circleAverage_measurable_eval X Xc hc 0 (-Real.log R)).mul_const _)

omit [IsProbabilityMeasure P] in
theorem exteriorPinnedEvaluation_memLp (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f : TestFn) :
    MemLp (fun ω => exteriorPinnedEvaluation X Xc R hR ω f) 2 P :=
  (equatorGFF_test_memLp X hX f).sub ((hc.2.1 0 (-Real.log R)).mul_const _)

omit [IsProbabilityMeasure P] in
theorem equatorRestorationScalar_measurable (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) : Measurable (equatorRestorationScalar Xc R hR) :=
  (circleAverage_measurable_eval X Xc hc 0 0).sub (circleAverage_measurable_eval X Xc hc 0 (-Real.log R))

omit [IsProbabilityMeasure P] in
theorem equatorRestorationScalar_ae_eq_neg_circle (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) :
    equatorRestorationScalar Xc R hR =ᵐ[P] fun ω => -Xc ω 0 (-Real.log R) :=
  (circleAverage_equator_ae_eq_zero X Xc hc).mono fun ω hω => by
    change Xc ω 0 0 = 0 at hω; change Xc ω 0 0 - Xc ω 0 (-Real.log R) = -Xc ω 0 (-Real.log R); rw [hω, zero_sub]

omit [IsProbabilityMeasure P] in
theorem exteriorPinnedEvaluation_covariance_expansion (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (R : ℝ) (hR : 0 < R) (f g : TestFn) :
    covariance (fun ω => exteriorPinnedEvaluation X Xc R hR ω f)
      (fun ω => exteriorPinnedEvaluation X Xc R hR ω g) P =
      gffCov f g - (∫ z : ℂ, g z) * covariance (fun ω => X ω f) (fun ω => Xc ω 0 (-Real.log R)) P -
      (∫ z : ℂ, f z) * covariance (fun ω => Xc ω 0 (-Real.log R)) (fun ω => X ω g) P +
      (∫ z : ℂ, f z) * (∫ z : ℂ, g z) * variance (fun ω => Xc ω 0 (-Real.log R)) P := by
  let _ := hX.1
  change covariance (fun ω => X ω f - Xc ω 0 (-Real.log R) * (∫ z : ℂ, f z))
    (fun ω => X ω g - Xc ω 0 (-Real.log R) * (∫ z : ℂ, g z)) P = _
  rw [covariance_fun_sub_fun_sub (equatorGFF_test_memLp X hX f) ((hc.2.1 0 (-Real.log R)).mul_const _)
    (equatorGFF_test_memLp X hX g) ((hc.2.1 0 (-Real.log R)).mul_const _), covariance_mul_const_left,
    covariance_mul_const_right, covariance_mul_const_right, covariance_mul_const_left,
    covariance_self (hc.2.1 0 (-Real.log R)).aemeasurable, equatorGFF_test_covariance X hX]; ring

omit [IsProbabilityMeasure P] in
theorem circleAverage_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun p : ℂ × ℝ => fun ω => Xc ω p.1 p.2) P ∧ ∀ x r, (∫ ω, Xc ω x r ∂P) = 0 := by
  let _ := hX.1
  choose f hf using fun p : ℂ × ℝ => exists_testFn_circleEnergyGap_tendsto_zero p.1 p.2
  exact ⟨isGaussianProcess_of_eLpNorm_sub (fun n p ω => X ω (f p n)) (fun p ω => Xc ω p.1 p.2)
      (fun n => equatorGFF_test_family_isGaussianProcess X hX (fun p => f p n))
      (fun p => hc.2.1 p.1 p.2) (fun p => hc.2.2 p.1 p.2 (f p) (hf p).2.2),
    fun x r => integral_eq_zero_of_eLpNorm_sub (fun n => equatorGFF_test_memLp X hX (f (x, r) n))
      (hc.2.1 x r) (fun n => equatorGFF_test_integral X hX (f (x, r) n)) (hc.2.2 x r (f (x, r)) (hf (x, r)).2.2)⟩

omit [IsProbabilityMeasure P] in
theorem circleAverage_ae_eq (X : Ω → Distr) (Xc Yc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hy : IsCircleAverage P X Yc) (x : ℂ) (r : ℝ) :
    (fun ω => Xc ω x r) =ᵐ[P] fun ω => Yc ω x r := by
  obtain ⟨f, _, _, hf⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  have hm := fun n => equatorGFF_test_memLp X hX (f n)
  exact (MemLp.toLp_eq_toLp_iff (hc.2.1 x r) (hy.2.1 x r)).1
    (tendsto_nhds_unique (tendsto_toLp_of_eLpNorm_sub hm (hc.2.1 x r) (hc.2.2 x r f hf))
      (tendsto_toLp_of_eLpNorm_sub hm (hy.2.1 x r) (hy.2.2 x r f hf)))

omit [IsProbabilityMeasure P] in
theorem circleAverage_tests_isGaussianProcess (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) :
    IsGaussianProcess (fun t : (ℂ × ℝ) ⊕ TestFn =>
      Sum.elim (fun p => fun ω => Xc ω p.1 p.2) (fun f => fun ω => X ω f) t) P := by
  let _ := hX.1
  choose f hf using fun p : ℂ × ℝ => exists_testFn_circleEnergyGap_tendsto_zero p.1 p.2
  refine isGaussianProcess_of_eLpNorm_sub (fun n t ω => X ω (Sum.elim (fun p => f p n) id t)) _
    (fun n => equatorGFF_test_family_isGaussianProcess X hX _)
    (fun t => by cases t with | inl p => exact hc.2.1 p.1 p.2 | inr g => exact equatorGFF_test_memLp X hX g)
    (fun t => by cases t with
      | inl p => exact hc.2.2 p.1 p.2 (f p) (hf p).2.2
      | inr g => simpa only [Sum.elim_inr, id_eq, sub_self, ← Pi.zero_def, eLpNorm_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))

omit [IsProbabilityMeasure P] in
theorem circleAverage_covariance_self (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ) :
    covariance (fun ω => Xc ω x r) (fun ω => Xc ω x r) P = circleSelfEnergy x r := by
  let _ := hX.1
  obtain ⟨f, hg, hcross⟩ := exists_testFn_circleEnergyGap_and_cross_tendsto x r
  have hlim : Tendsto (fun n => gffCov (f n) (f n)) atTop (𝓝 (circleSelfEnergy x r)) := by
    convert (hg.add ((hcross x r).const_mul 2)).sub_const (circleSelfEnergy x r) using 1
    · funext n; unfold circleEnergyGap; ring
    · congr 1; unfold circleSelfEnergy; ring
  exact tendsto_nhds_unique (by
    simpa only [equatorGFF_test_covariance X hX] using tendsto_covariance_of_eLpNorm_sub
      (fun n => equatorGFF_test_memLp X hX (f n)) (fun n => equatorGFF_test_memLp X hX (f n))
      (hc.2.1 x r) (hc.2.1 x r) (hc.2.2 x r f hg) (hc.2.2 x r f hg)) hlim

end DOZZ.Proofs
