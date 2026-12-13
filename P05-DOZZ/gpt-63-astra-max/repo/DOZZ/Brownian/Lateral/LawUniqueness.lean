/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.CircleRegularization
public import DOZZ.GMC.Annulus.ReferenceIntensity
public import DOZZ.GMC.EquatorGFFChaosTransportLaw
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public noncomputable section

section

/-!
# Transporting the local lateral cutoff law

The continuous cutoff carrier permits constructing its chaos as a measurable functional
of the independent lateral path. Gaussian finite families and admissibility pass through
the cutoff-path law without changing any local covariance or normalization.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal Distributions

namespace DOZZ.Proofs

/-- Multiplying each coordinate by a deterministic scalar preserves finite centered
joint Gaussianity, including zeroed coordinates outside a local chart. -/
theorem centeredJointlyGaussian_coordinate_mul
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z) (b : ι → ℝ) :
    IsCenteredJointlyGaussian P (fun ω i => b i * Z ω i) := by
  refine ⟨hZ.1, fun i => (hZ.2.1 i).const_mul _, ?_⟩
  intro a
  have heq : (fun ω => ∑ i, a i * (b i * Z ω i)) =
      fun ω => ∑ i, (a i * b i) * Z ω i := by
    funext ω
    simp only [mul_assoc]
  exact heq ▸ hZ.2.2 (fun i => a i * b i)

/-- A finite centered Gaussian family can be read on the image probability space when
its coordinates agree almost everywhere with measurable image coordinates. -/
theorem centeredJointlyGaussian_map_of_ae_eq
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
    (P : Measure Ω) (π : Ω → E) (hπ : Measurable π)
    (Z : Ω → ι → ℝ) (hZ : IsCenteredJointlyGaussian P Z)
    (W : E → ι → ℝ) (hW : ∀ i, Measurable (fun ξ => W ξ i))
    (heq : ∀ i, (Z · i) =ᵐ[P] fun ω => W (π ω) i) :
    IsCenteredJointlyGaussian (P.map π) W := by
  let _ := hZ.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance, fun i => (hW i).aemeasurable, ?_⟩
  intro a
  have hm :=
    Finset.measurable_sum Finset.univ (fun i _ => (hW i).const_mul (a i))
  have hsum : (fun ω => ∑ i, a i * Z ω i) =ᵐ[P] fun ω => ∑ i, a i * W (π ω) i := by
    filter_upwards [ae_all_iff.2 heq] with ω hω
    simp only [hω]
  obtain ⟨hmem, v, hlaw⟩ := hZ.2.2 a
  refine ⟨(memLp_map_measure_iff hm.aestronglyMeasurable hπ.aemeasurable).2
    (MemLp.ae_eq hsum hmem), v, ?_⟩
  rw [Measure.map_map hm hπ]
  erw [← Measure.map_congr hsum]
  exact hlaw

/-- Restricting the cutoff ceiling preserves every admissibility clause. -/
theorem isAdmissibleLogRegularization_smaller_cutoff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀) :
    IsAdmissibleLogRegularization P U dens ε₁ Y := by
  refine {
    measurableAtScale := hY.measurableAtScale
    openChart := hY.openChart
    densityContinuous := hY.densityContinuous
    densityPositive := hY.densityPositive
    cutoffPositive := hε₁
    gaussian := ?_
    covarianceBound := ?_
    coarseVarianceBound := ?_
    coarseMixedBound := ?_
    offDiagonalLimit := ?_
    fixedCoarseLimit := ?_ }
  · intro n q hq
    exact hY.gaussian n q (fun i => ⟨(hq i).1, (hq i).2.trans hε⟩)
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.covarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseVarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseMixedBound K hK hKU
    grind
  · obtain ⟨H, hH, hb⟩ := hY.offDiagonalLimit
    refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU s hs η hη
    exact ⟨δ, hδ, fun ε ε' hεp hεb hε'p hε'b => hδb ε ε' hεp
      (hεb.trans (min_le_min_left δ hε)) hε'p (hε'b.trans (min_le_min_left δ hε))⟩
  · obtain ⟨C, hb⟩ := hY.fixedCoarseLimit
    refine ⟨C, fun K hK hKU k hk η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU k (hk.trans hε) η hη
    exact ⟨δ, hδ, fun ε hεp hεb => hδb ε hεp (hεb.trans (min_le_min_left δ hε))⟩

/-- Admissibility passes to an image law when the image field agrees with the original
field on the local chart and is extended by zero off that chart. -/
theorem isAdmissibleLogRegularization_map_of_chart_ae_eq
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (π : Ω → E) (hπ : Measurable π)
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (F : E → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (hF : ∀ ε, Measurable (fun q : E × ℂ => F q.1 ε q.2))
    (hzero : ∀ ξ ε x, x ∉ U → F ξ ε x = 0)
    (heq : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ U,
      (Y · ε x) =ᵐ[P] fun ω => F (π ω) ε x) :
    IsAdmissibleLogRegularization (P.map π) U dens ε₀ F := by
  /- Local mixed second moments are unchanged by reading the field through its image law. -/
  have gaussianCovariance_map_of_ae_eq (Y Z : Ω → ℝ) (F G : E → ℝ) (hF : Measurable F)
      (hG : Measurable G) (hY : Y =ᵐ[P] F ∘ π) (hZ : Z =ᵐ[P] G ∘ π) :
      gaussianCovariance (P.map π) F G = gaussianCovariance P Y Z := by
    unfold gaussianCovariance
    have hm : Measurable (fun ξ => F ξ * G ξ) := hF.mul hG
    rw [integral_map hπ.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hY, hZ] with ω hy hz
    rw [hy, hz]
    rfl
  have hm (ε : ℝ) (x : ℂ) : Measurable (fun ξ => F ξ ε x) :=
    (hF ε).comp (measurable_id.prodMk measurable_const)
  have hcov (ε δ : ℝ) (hεp : 0 < ε) (hεb : ε ≤ ε₀) (hδp : 0 < δ) (hδb : δ ≤ ε₀)
      (x y : ℂ) (hx : x ∈ U) (hy : y ∈ U) :=
    gaussianCovariance_map_of_ae_eq _ _ _ _ (hm ε x) (hm δ y)
      (heq ε hεp hεb x hx) (heq δ hδp hδb y hy)
  refine {
    measurableAtScale := hF
    openChart := hY.openChart
    densityContinuous := hY.densityContinuous
    densityPositive := hY.densityPositive
    cutoffPositive := hY.cutoffPositive
    gaussian := ?_
    covarianceBound := ?_
    coarseVarianceBound := ?_
    coarseMixedBound := ?_
    offDiagonalLimit := ?_
    fixedCoarseLimit := ?_ }
  · intro n q hq
    classical
    let b : Fin n → ℝ := fun i => if (q i).2 ∈ U then 1 else 0
    apply centeredJointlyGaussian_map_of_ae_eq P π hπ _ (centeredJointlyGaussian_coordinate_mul P _ (hY.gaussian n q hq) b)
      _ (fun i => hm _ _)
    intro i
    by_cases hi : (q i).2 ∈ U
    · simpa [b, hi, ite_true, one_mul] using heq _ (hq i).1 (hq i).2 _ hi
    · exact ae_of_all P fun ω => by
        grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.covarianceBound K hK hKU
    grind
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseVarianceBound K hK hKU
    refine ⟨C, hC, ?_⟩
    intro k hk x hx
    rw [gaussianVariance, hcov _ _ (Real.exp_pos _) hk (Real.exp_pos _) hk x x (hKU hx) (hKU hx)]
    exact hb k hk x hx
  · intro K hK hKU
    obtain ⟨C, hC, hb⟩ := hY.coarseMixedBound K hK hKU
    grind
  · obtain ⟨H, hH, hb⟩ := hY.offDiagonalLimit
    refine ⟨H, hH, fun K hK hKU s hs η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU s hs η hη
    refine ⟨δ, hδ, ?_⟩
    intro ε ε' hεp hεb hε'p hε'b x hx y hy hxy
    rw [hcov ε ε' hεp (hεb.trans (min_le_right _ _)) hε'p
      (hε'b.trans (min_le_right _ _)) x y (hKU hx) (hKU hy)]
    exact hδb ε ε' hεp hεb hε'p hε'b x hx y hy hxy
  · obtain ⟨C, hb⟩ := hY.fixedCoarseLimit
    refine ⟨C, fun K hK hKU k hk η hη => ?_⟩
    obtain ⟨δ, hδ, hδb⟩ := hb K hK hKU k hk η hη
    refine ⟨δ, hδ, ?_⟩
    intro ε hεp hεb x hx y hy
    exact hcov ε _ hεp (hεb.trans (min_le_right _ _)) (Real.exp_pos _) hk x y (hKU hx) (hKU hy) ▸ hδb ε hεp hεb x hx y hy

/-- A fixed default center is needed only to extend local evaluation to the whole plane;
the universal regularizer is zero outside the chart. -/
def originLateralChartDefault (ρ : ℝ) (hρ : 0 < ρ) : originLateralChart ρ :=
  ⟨((3 * ρ : ℝ) : ℂ), by
    change 2 * ρ < ‖((3 * ρ : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hρ.le)]
    linarith only [hρ]⟩

/-- A measurable center selector agrees with the actual center throughout the chart. -/
def originLateralChartCenter (ρ : ℝ) (hρ : 0 < ρ) (x : ℂ) : originLateralChart ρ := by
  classical
  exact if hx : x ∈ originLateralChart ρ then ⟨x, hx⟩ else originLateralChartDefault ρ hρ

/-- The universal local regularizer evaluates a continuous lateral cutoff path at its
center and logarithmic cutoff time, with zero extension off the chart. -/
def originLateralUniversalRegularization (ρ : ℝ) (hρ : 0 < ρ) :
    C(OriginLateralCutoffDomain ρ, ℝ) → ℝ → ℂ → ℝ := by
  classical
  exact fun f ε x => if x ∈ originLateralChart ρ then
    f (originLateralChartCenter ρ hρ x,
      (Real.log (1 / ε) - originLateralCutoffBaseTime ρ).toNNReal) else 0

/-- Universal evaluation is jointly measurable at every radius. -/
theorem originLateralUniversalRegularization_measurableAtScale (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    Measurable (fun q : C(OriginLateralCutoffDomain ρ, ℝ) × ℂ =>
      originLateralUniversalRegularization ρ hρ q.1 ε q.2) := by
  classical
  /- The center selector is measurable as a map to the chart subtype. -/
  have measurable_originLateralChartCenter : Measurable (originLateralChartCenter ρ hρ) := by
    classical
    have heq : (fun x => (originLateralChartCenter ρ hρ x).val) =
        fun x => if x ∈ originLateralChart ρ then x else (originLateralChartDefault ρ hρ).val := by
      funext x
      by_cases hx : x ∈ originLateralChart ρ <;> simp only [originLateralChartCenter, hx,
        dite_true, dite_false, ite_true, ite_false]
    exact (heq ▸ measurable_id.ite (isOpen_originLateralChart ρ).measurableSet measurable_const).subtype_mk
  exact (continuous_eval.measurable.comp
    (measurable_fst.prodMk ((measurable_originLateralChartCenter).comp
      measurable_snd |>.prodMk measurable_const))).ite ((isOpen_originLateralChart ρ).measurableSet.preimage measurable_snd)
    measurable_const

/-- Off-chart evaluation is exactly zero. -/
theorem originLateralUniversalRegularization_zero (ρ : ℝ) (hρ : 0 < ρ)
    (f : C(OriginLateralCutoffDomain ρ, ℝ)) (ε : ℝ) (x : ℂ)
    (hx : x ∉ originLateralChart ρ) : originLateralUniversalRegularization ρ hρ f ε x = 0 := by
  classical
  simp [originLateralUniversalRegularization, hx]

/-- On the common continuity event the universal path evaluation reproduces every
local circle cutoff below its base ceiling. -/
theorem originLateralUniversalRegularization_comp_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Xc : Ω → ℂ → ℝ → ℝ)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ)
    (π : Ω → C(OriginLateralCutoffDomain ρ, ℝ))
    (hπ : π =ᵐ[P] originLateralCutoffPath Xc ρ) :
    ∀ᵐ ω ∂P, ∀ ε, 0 < ε → ε ≤ Real.exp (-originLateralCutoffBaseTime ρ) →
      ∀ x ∈ originLateralChart ρ,
        originLateralUniversalRegularization ρ hρ (π ω) ε x =
          originLateralCircleRegularization Xc ρ ω ε x := by
  classical
  filter_upwards [hπ, originLateralCutoffPath_eval_ae P Xc hcont ρ hρ] with ω hπω hω ε hε hεb x hx
  simp only [hπω, originLateralUniversalRegularization, hx, ite_true]
  simp only [hω, originLateralChartCenter, hx, dite_true]
  rw [Real.coe_toNNReal _ (by
      have h := Real.log_le_log hε hεb
      rw [Real.log_exp] at h
      rw [one_div, Real.log_inv]
      linarith), add_sub_cancel]
  rfl

/-- The law of the packed local cutoff field carries the same admissible logarithmic
regularizer. Its chaos can therefore be constructed as a measurable cutoff-path functional. -/
theorem originLateralUniversalRegularization_admissible
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (ρ : ℝ) (hρ : 0 < ρ)
    (π : Ω → C(OriginLateralCutoffDomain ρ, ℝ)) (hπm : Measurable π)
    (hπ : π =ᵐ[P] originLateralCutoffPath Xc ρ) :
    IsAdmissibleLogRegularization (P.map π) (originLateralChart ρ) originLateralPlaneDensity
      (Real.exp (-originLateralCutoffBaseTime ρ)) (originLateralUniversalRegularization ρ hρ) := by
  have hceil := originLateralCutoffBaseTime_radius_le ρ hρ 0
  simp only [NNReal.coe_zero, add_zero] at hceil
  apply isAdmissibleLogRegularization_map_of_chart_ae_eq P π hπm
    _ originLateralPlaneDensity _ _ _ (isAdmissibleLogRegularization_smaller_cutoff P (originLateralChart ρ)
      originLateralPlaneDensity (min ρ 1) (Real.exp (-originLateralCutoffBaseTime ρ))
      (originLateralCircleRegularization Xc ρ)
      (originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ) (Real.exp_pos _) hceil)
    (originLateralUniversalRegularization_measurableAtScale ρ hρ)
    (originLateralUniversalRegularization_zero ρ hρ)
  intro ε hε hεb x hx
  exact (originLateralUniversalRegularization_comp_ae P Xc hcont ρ hρ π hπ).mono
    (fun ω hω => (hω ε hε hεb x hx).symm)

/-- Convergence in probability on an image space pulls back to the original space. The
outer-measure bound works even before measurable versions of the scalar limit are chosen. -/
theorem tendstoInMeasure_map_comp
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (π : Ω → E) (hπ : Measurable π)
    (l : Filter ι) (f : ι → E → ℝ) (g : E → ℝ)
    (hfg : TendstoInMeasure (P.map π) f l g) :
    TendstoInMeasure P (fun i ω => f i (π ω)) l (fun ω => g (π ω)) := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfg ε hε)
  · intro i
    exact zero_le
  · intro i
    exact Measure.le_map_apply hπ.aemeasurable {ξ | ε ≤ edist (f i ξ) (g ξ)}

/-- A local admissible chaos on an image probability space pulls back to an admissible
chaos for the original field when all sufficiently fine chart cutoffs agree on one event. -/
theorem isAdmissibleGMCVersion_map_pullback
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (π : Ω → E) (hπ : Measurable π)
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (Y : Ω → ℝ → ℂ → ℝ) (F : E → ℝ → ℂ → ℝ)
    (hF : ∀ ε, Measurable (fun q : E × ℂ => F q.1 ε q.2))
    (heq : ∀ᵐ ω ∂P, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ U, F (π ω) ε x = Y ω ε x)
    (γ : ℝ) (N : E → Measure ℂ) (hN : IsAdmissibleGMCVersion (P.map π) U dens F γ N) :
    IsAdmissibleGMCVersion P U dens Y γ (fun ω => N (π ω)) := by
  refine ⟨hN.1.comp hπ, fun ω => hN.2.1 (π ω),
    fun ω K hK hKU => hN.2.2.1 (π ω) K hK hKU, ?_⟩
  intro f hfc hfU
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl (tendstoInMeasure_map_comp P π hπ atTop
    (fun r ξ => regularizedLogChaosTestMass (P.map π) U dens F γ r ξ f)
    (fun ξ => ∫ x, f x ∂N ξ) (hN.2.2.2 f hfc hfU))
  filter_upwards [eventually_ge_atTop (-Real.log ε₀)] with r hr
  have hcut : Real.exp (-r) ≤ ε₀ := by
    exact le_of_le_of_eq (Real.exp_le_exp.mpr (by linarith)) (Real.exp_log hε₀)
  have hv (x : ℂ) (hx : x ∈ U) :
      (∫ ξ, F ξ (Real.exp (-r)) x ^ 2 ∂P.map π) =
        ∫ ω, Y ω (Real.exp (-r)) x ^ 2 ∂P := by
    have hm : Measurable (fun ξ => F ξ (Real.exp (-r)) x ^ 2) :=
      ((hF _).comp (measurable_id.prodMk measurable_const)).pow_const _
    rw [integral_map hπ.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [heq] with ω hω
    rw [hω _ (Real.exp_pos _) hcut x hx]
  filter_upwards [heq] with ω hω
  apply integral_congr_ae
  filter_upwards [((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hU.measurableSet))] with x hx
  rw [hv x hx, hω _ (Real.exp_pos _) hcut x hx]

/-- Convergence in probability for every fixed parameter integrates to convergence on a
product probability space. This is the random continuous-test step in Wick reinsertion. -/
theorem tendstoInMeasure_prod_of_sections
    {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : ℝ → A → E → ℝ) (g : A → E → ℝ)
    (hf : ∀ r, Measurable (Function.uncurry (f r))) (hg : Measurable (Function.uncurry g))
    (hconv : ∀ a, TendstoInMeasure ν (fun r => f r a) atTop (g a)) :
    TendstoInMeasure (μ.prod ν) (fun r p => f r p.1 p.2) atTop (fun p => g p.1 p.2) := by
  intro ε hε
  let B : ℝ → Set (A × E) := fun r => {p | ε ≤ edist (f r p.1 p.2) (g p.1 p.2)}
  have hB (r : ℝ) : MeasurableSet (B r) :=
    measurableSet_le measurable_const ((hf r).edist hg)
  let H : ℝ → A → ℝ≥0∞ := fun r a => ν (Prod.mk a ⁻¹' B r)
  have hHm (r : ℝ) : Measurable (H r) := measurable_measure_prodMk_left (hB r)
  conv => arg 1; equals fun r => ∫⁻ a, H r a ∂μ =>
    funext r
    exact Measure.prod_apply (hB r)
  simpa using tendsto_lintegral_filter_of_dominated_convergence (fun _ : A => (1 : ℝ≥0∞))
    (Eventually.of_forall hHm) (Eventually.of_forall (fun r => ae_of_all μ (fun a =>
      (measure_mono (Set.subset_univ _)).trans_eq (measure_univ : ν univ = 1)))) (by simp) (ae_of_all μ (fun a => hconv a ε hε))

/-- Independent random parameters can be inserted into the preceding product-space
limit. The whole independent lateral carrier is retained in this statement. -/
theorem tendstoInMeasure_independent_parameters
    {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (a : Ω → A) (π : Ω → E)
    (ha : Measurable a) (hπ : Measurable π) (hi : IndepFun a π P)
    (f : ℝ → A → E → ℝ) (g : A → E → ℝ)
    (hf : ∀ r, Measurable (Function.uncurry (f r))) (hg : Measurable (Function.uncurry g))
    (hconv : ∀ v, TendstoInMeasure (P.map π) (fun r ξ => f r v ξ) atTop (g v)) :
    TendstoInMeasure P (fun r ω => f r (a ω) (π ω)) atTop (fun ω => g (a ω) (π ω)) := by
  have ht := tendstoInMeasure_prod_of_sections (P.map a) (P.map π) f g hf hg hconv
  rw [← hi.map_prod_eq_prod_map_map ha.aemeasurable hπ.aemeasurable] at ht
  exact tendstoInMeasure_map_comp P (fun ω => (a ω, π ω)) (ha.prodMk hπ) atTop
    (fun r p => f r p.1 p.2) (fun p => g p.1 p.2) ht

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# Radial weights in the local lateral chaos limit

Compact continuous tests remain compact after multiplication by the continuous radial
Wick weight. Independence of the whole lateral cutoff carrier permits inserting the
random radial path into the local chaos convergence, on the original probability space.
-/

/-- The continuous, globally clamped radial reinsertion weight. On the local chart its
logarithmic radius is the actual logarithmic radius. -/
def originRadialReinsertionWeight
    (ρ γ : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ :=
  Real.exp (γ * A (clampedLogRadius ρ x) -
    γ * Q γ * |clampedLogRadius ρ x|)

/-- Radial reinsertion is jointly continuous in the path and the spatial point. -/
theorem continuous_originRadialReinsertionWeight (ρ γ : ℝ) (hρ : 0 < ρ) :
    Continuous (fun p : TwoSidedPath × ℂ => originRadialReinsertionWeight ρ γ p.1 p.2) := by
  have hr : Continuous (fun p : TwoSidedPath × ℂ => clampedLogRadius ρ p.2) :=
    (continuous_clampedLogRadius ρ hρ).comp continuous_snd
  exact ((continuous_const.mul (continuous_eval.comp (continuous_fst.prodMk hr))).sub
    (continuous_const.mul hr.abs)).rexp

/-- Multiplication by the radial weight preserves the compact support of a test. -/
theorem hasCompactSupport_originRadialWeightedTest
    (ρ γ : ℝ) (A : TwoSidedPath) (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) :
    HasCompactSupport (fun x => f x * originRadialReinsertionWeight ρ γ A x) :=
  hfc.mul_right

/-- A compact test multiplied by a radial path is a bounded continuous test. -/
def originRadialWeightedTest
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport (f : ℂ → ℝ)) : BoundedContinuousFunction ℂ ℝ := by
  let F : ℂ → ℝ := fun x => f x * originRadialReinsertionWeight ρ γ A x
  have hc : Continuous F := f.continuous.mul
    ((continuous_originRadialReinsertionWeight ρ γ hρ).comp
      (continuous_const.prodMk continuous_id))
  have hb := hc.bounded_above_of_compact_support
    (hasCompactSupport_originRadialWeightedTest ρ γ A f hfc)
  exact BoundedContinuousFunction.ofNormedAddCommGroup F hc hb.choose hb.choose_spec

/-- The underlying weighted test is the literal product, independently of its chosen bound. -/
theorem originRadialWeightedTest_apply
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) (x : ℂ) :
    originRadialWeightedTest ρ γ hρ A f hfc x =
      f x * originRadialReinsertionWeight ρ γ A x := rfl

/-- Weighted tests have no new support points. -/
theorem tsupport_originRadialWeightedTest_subset
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (f : BoundedContinuousFunction ℂ ℝ)
    (hfc : HasCompactSupport f) :
    tsupport (originRadialWeightedTest ρ γ hρ A f hfc) ⊆ tsupport f :=
  tsupport_mul_subset_left

/-- Joint integration of real tests against a measurable finite measure parameter. -/
theorem measurable_integral_finiteMeasure_parameter
    {V β : Type*} [MeasurableSpace V] [MeasurableSpace β]
    (F : V → β → ℝ) (hF : Measurable (Function.uncurry F))
    (hI : ∀ v (μ : FiniteMeasure β), Integrable (F v) (μ : Measure β)) :
    Measurable (fun p : V × FiniteMeasure β => ∫ x, F p.1 x ∂(p.2 : Measure β)) := by
  have hp := measurable_lintegral_finiteMeasure_parameter (ENNReal.measurable_ofReal.comp hF)
  have hn := measurable_lintegral_finiteMeasure_parameter (ENNReal.measurable_ofReal.comp hF.neg)
  conv => rhs; equals fun p => (∫⁻ x, ENNReal.ofReal (F p.1 x) ∂(p.2 : Measure β)).toReal -
    (∫⁻ x, ENNReal.ofReal (-F p.1 x) ∂(p.2 : Measure β)).toReal =>
    funext p
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI _ _)
  fun_prop

/-- A jointly measurable bounded test with fixed compact support integrates jointly
measurably against a random measure finite on that support. -/
theorem measurable_compact_parameter_integral
    {V E : Type*} [MeasurableSpace V] [MeasurableSpace E]
    (F : V → BoundedContinuousFunction ℂ ℝ)
    (hF : Measurable (fun p : V × ℂ => F p.1 p.2))
    (K : Set ℂ) (hK : IsCompact K) (hFK : ∀ v, tsupport (F v) ⊆ K)
    (N : E → Measure ℂ) (hN : Measurable N) (hNfin : ∀ ξ, N ξ K < ⊤) :
    Measurable (fun p : V × E => ∫ x, F p.1 x ∂N p.2) := by
  let T : E → FiniteMeasure ℂ := fun ξ =>
    ⟨(N ξ).restrict K, ⟨by simpa using hNfin ξ⟩⟩
  have hT : Measurable T := by
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have h := (Measure.measurable_coe (hs.inter hK.measurableSet)).comp hN
    change Measurable (fun ξ => N ξ _) at h
    simpa only [Measure.restrict_apply hs] using h
  have hm := (measurable_integral_finiteMeasure_parameter
    (fun v x => F v x) hF (fun v μ => (F v).integrable (μ := (μ : Measure ℂ)))).comp (measurable_fst.prodMk (hT.comp measurable_snd))
  have heq (v : V) (ξ : E) : (∫ x, F v x ∂T ξ) = ∫ x, F v x ∂N ξ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hFK v h))
  change Measurable (fun p : V × E => ∫ x, F p.1 x ∂T p.2) at hm
  measurability

/-- Transport of one cutoff integral holds simultaneously for arbitrary random tests:
the common chart equality concerns the field, not a preselected deterministic test. -/
theorem regularizedLogChaosTestMass_randomTest_map_comp
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (π : Ω → E) (hπ : Measurable π)
    (U : Set ℂ) (hU : IsOpen U) (dens : ℂ → ℝ)
    (Y : Ω → ℝ → ℂ → ℝ) (F : E → ℝ → ℂ → ℝ)
    (hF : ∀ ε, Measurable (fun q : E × ℂ => F q.1 ε q.2))
    (γ r : ℝ) (f : Ω → BoundedContinuousFunction ℂ ℝ)
    (heq : ∀ᵐ ω ∂P, ∀ x ∈ U, F (π ω) (Real.exp (-r)) x = Y ω (Real.exp (-r)) x) :
    (fun ω => regularizedLogChaosTestMass (P.map π) U dens F γ r (π ω) (f ω)) =ᵐ[P]
      fun ω => regularizedLogChaosTestMass P U dens Y γ r ω (f ω) := by
  have hRef : ∀ᵐ x ∂logRegularizationReference U dens, x ∈ U :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem hU.measurableSet)
  have hv (x : ℂ) (hx : x ∈ U) :
      (∫ ξ, F ξ (Real.exp (-r)) x ^ 2 ∂P.map π) =
        ∫ ω, Y ω (Real.exp (-r)) x ^ 2 ∂P := by
    have hm : Measurable (fun ξ => F ξ (Real.exp (-r)) x ^ 2) :=
      ((hF _).comp (measurable_id.prodMk measurable_const)).pow_const _
    rw [integral_map hπ.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [heq] with ω hω
    rw [hω x hx]
  filter_upwards [heq] with ω hω
  apply integral_congr_ae
  filter_upwards [hRef] with x hx
  rw [hv x hx, hω x hx]

/-- The finite radial factor used when reinserting the circle cutoff into the lateral
cutoff. Its deterministic reference correction is the literal `-2 |log |x||`. -/
def originRadialCutoffReinsertionWeight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
    {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ :=
  Real.exp (γ * (∫ z, A (clampedLogRadius ρ z) ∂circleMeasure x r) -
    γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r) -
    2 * |clampedLogRadius ρ x|)

/-- The finite reference correction is the quotient of the circle reference density by
the flat-cylinder density. The identity keeps the finite radial variance unchanged. -/
theorem originRadialCutoffReinsertionWeight_density_identity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
    {Xc : Ω → ℂ → ℝ → ℝ} (hc : IsCircleAverage P X Xc)
    (ρ γ r : ℝ) (A : TwoSidedPath) (x : ℂ) (hx : x ≠ 0) (hρx : ρ ≤ ‖x‖) :
    normPlus x ^ (-4 : ℝ) *
        Real.exp (γ * (∫ z, A (clampedLogRadius ρ z) ∂circleMeasure x r) -
          γ ^ 2 / 2 * gaussianVariance P (originCircleRadialL2 hc ρ x r)) =
      originLateralPlaneDensity x * originRadialCutoffReinsertionWeight hc ρ γ r A x := by
  rw [originRadialCutoffReinsertionWeight, clampedLogRadius_eq ρ x hρx, abs_neg,
    ← show normPlus x ^ (-4 : ℝ) * Real.exp (2 * |Real.log ‖x‖|) =
        originLateralPlaneDensity x by
        rw [originLateralPlaneDensity, Real.rpow_def_of_pos (normPlus_pos x),
          Real.rpow_def_of_pos (norm_pos_iff.mpr hx), ← Real.exp_add,
          log_normPlus_eq_max_log hx]
        congr 1
        grind, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The reinsertion factor is strictly positive at every point. -/
theorem originRadialReinsertionWeight_pos (ρ γ : ℝ) (A : TwoSidedPath) (x : ℂ) :
    0 < originRadialReinsertionWeight ρ γ A x := Real.exp_pos _

/-- The clamped reinsertion weight equals the literal polar weight on its local chart. -/
theorem originRadialReinsertionWeight_chart_eq
    (ρ γ : ℝ) (hρ : 0 < ρ) (A : TwoSidedPath) (x : ℂ) (hx : x ∈ originLateralChart ρ) :
    originRadialReinsertionWeight ρ γ A x =
      Real.exp (γ * A (-Real.log ‖x‖) - γ * Q γ * |Real.log ‖x‖|) := by
  rw [originRadialReinsertionWeight, clampedLogRadius_eq ρ x (by
    have h : 2 * ρ < ‖x‖ := hx
    linarith only [h, hρ]), abs_neg]

/-! Covariance symmetries of the actual orthogonal lateral circle family. -/

/-- The scalar radial kernel is integrable on every valid circle. -/
theorem originRadialCovariance_circle_integrable (σ : ℝ) (hσ : 0 < σ)
    (y : ℂ) (s t : ℝ) (hy : σ ≤ ‖y‖ - Real.exp (-s)) :
    Integrable (originRadialCovariance t) (circleMeasure y s) := by
  let f : ℂ → ℝ := fun v => min t (clampedLogRadius σ v) + max 0 (-t) +
    max 0 (-clampedLogRadius σ v)
  apply (integrable_continuous_circleMeasure y s f (((continuous_const.min (continuous_clampedLogRadius σ hσ)).add
    continuous_const).add (continuous_const.max (continuous_clampedLogRadius σ hσ).neg))).congr
  filter_upwards [circle_norm_lower_ae y s σ hy] with v hv
  simp [f, originRadialCovariance, clampedLogRadius_eq σ v hv, neg_neg]

/-- Averaging the radial kernel is integrable on the other valid circle. -/
theorem originRadialCovariance_double_circle_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x y : ℂ) (r s : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) (hy : σ ≤ ‖y‖ - Real.exp (-s)) :
    Integrable (fun w => ∫ v, originRadialCovariance (-Real.log ‖w‖) v
      ∂circleMeasure y s) (circleMeasure x r) := by
  let : IsProbabilityMeasure P := hX.1
  let V := originCircleRadialL2 hc σ y s
  apply ((innerSL ℝ V).integrable_comp
    (integrable_clampedRadialCircleL2 P X Xc hX hc ρ hρ x r)).congr
  filter_upwards [circle_norm_lower_ae x r ρ hx] with w hw
  change inner ℝ V _ = _
  rw [real_inner_comm]
  have he := covariance_L2_eq (circleAverageL2 hc (0, clampedLogRadius ρ w)) V
  rw [circleAverageL2_integral_eq_zero P X Xc hX hc, zero_mul, sub_zero] at he
  rw [← he, covariance_comm,
    originCircleRadialL2_covariance P X Xc hX hc σ hσ]
  apply integral_congr_ae
  filter_upwards [circle_norm_lower_ae y s σ hy] with v hv
  simp [covariance_comm,
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
    clampedLogRadius_eq ρ w hw, clampedLogRadius_eq σ v hv]
  rw [origin_circle_radial_covariance X Xc hX hc]

/-- Exact circle covariance after the radial pin terms have been removed. -/
theorem originCircleLateralL2_covariance_kernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x y : ℂ) (r s : ℝ)
    (hx : ρ ≤ ‖x‖ - Real.exp (-r)) (hy : σ ≤ ‖y‖ - Real.exp (-s)) :
    covariance (originCircleLateralL2 hc ρ x r) (originCircleLateralL2 hc σ y s) P =
      ∫ w, ∫ v, gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v
        ∂circleMeasure y s ∂circleMeasure x r := by
  /- The radial circle covariance is the double integral of its scalar kernel. -/
  rw [originCircleLateralL2_covariance_expansion P X Xc hX hc ρ σ hρ hσ x y r s hx hy,
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
    circleAverage_covariance_integral P X Xc hX hc]
  conv_lhs => rhs; equals ∫ w, ∫ v, originRadialCovariance (-Real.log ‖w‖) v
    ∂circleMeasure y s ∂circleMeasure x r =>
    rw [originCircleRadialL2_covariance P X Xc hX hc ρ hρ]
    apply integral_congr_ae
    filter_upwards [circle_norm_lower_ae x r ρ hx] with w hw
    rw [covariance_comm, originCircleRadialL2_covariance P X Xc hX hc σ hσ]
    apply integral_congr_ae
    filter_upwards [circle_norm_lower_ae y s σ hy] with v hv
    simp [covariance_comm,
      covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _),
      clampedLogRadius_eq ρ w hw, clampedLogRadius_eq σ v hv]
    rw [origin_circle_radial_covariance X Xc hX hc]
  rw [← integral_sub (by
    simp_rw [integral_gffKernel_circleMeasure]
    exact integrable_continuous_circleMeasure x r _
      (((continuous_const.max (continuous_const.sub continuous_id).norm).log
        (fun _ => ne_of_gt ((Real.exp_pos _).trans_le (le_max_left _ _)))).neg.add
          CirclePotential.continuous_log_normPlus |>.add continuous_const))
    (originRadialCovariance_double_circle_integrable P X Xc hX hc ρ σ hρ hσ x y r s hx hy)]
  apply integral_congr_ae
  exact ae_of_all _ fun w => (integral_sub (integrable_gffKernel_circleMeasure y w s)
    (originRadialCovariance_circle_integrable σ hσ y s _ hy)).symm

/-- The distance of a circle from zero scales together with its inactive clamp. -/
theorem originCircleCutoff_dilation_lower (c : ℝ) (hc : 0 < c)
    (ρ : ℝ) (x : ℂ) (r : ℝ) (hx : ρ ≤ ‖x‖ - Real.exp (-r)) :
    c * ρ ≤ ‖c * x‖ - Real.exp (-(r - Real.log c)) := by
  rw [norm_mul]
  conv_rhs => lhs; lhs; simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  conv_rhs => rhs; equals c * Real.exp (-r) =>
    conv_lhs => arg 1; equals Real.log c + -r => ring
    rw [Real.exp_add, Real.exp_log hc]
  rw [← mul_sub]
  gcongr

/-- Dilation of a valid orthogonal circle includes the same dilation of its clamp. -/
def originCircleCutoff_dilation (c : ℝ) (hc : 0 < c)
    (p : OriginCircleCutoff) : OriginCircleCutoff :=
  ⟨(c * p.val.1, (c * p.val.2.1, p.val.2.2 - Real.log c)),
    mul_pos hc p.property.1,
    originCircleCutoff_dilation_lower c hc _ _ _ p.property.2⟩

/-- Actual lateral circle covariances are invariant under every positive common dilation. -/
theorem originCircleLateralL2_covariance_dilation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℝ) (hpos : 0 < c) (p q : OriginCircleCutoff) :
    covariance
      (originCircleLateralL2 hc (c * p.val.1) (c * p.val.2.1) (p.val.2.2 - Real.log c))
      (originCircleLateralL2 hc (c * q.val.1) (c * q.val.2.1) (q.val.2.2 - Real.log c)) P =
    covariance (originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)
      (originCircleLateralL2 hc q.val.1 q.val.2.1 q.val.2.2) P := by
  let : IsProbabilityMeasure (circleMeasure q.val.2.1 q.val.2.2) := circleMeasure_isProbability _ _
  let F : ℂ → ℂ → ℝ := fun w v => gffKernel w v -
    originRadialCovariance (-Real.log ‖w‖) v
  have hF : Measurable (fun z : ℂ × ℂ => F z.1 z.2) := by
    dsimp [F, gffKernel, originRadialCovariance, normPlus]
    fun_prop
  have hscale : Measurable ((c : ℂ) * ·) := by fun_prop
  have hinner (w : ℂ) :
      (∫ v, F w v ∂circleMeasure (c * q.val.2.1) (q.val.2.2 - Real.log c)) =
        ∫ v, F w (c * v) ∂circleMeasure q.val.2.1 q.val.2.2 := by
    rw [circleMeasure_scale hpos]
    exact integral_map hscale.aemeasurable
      (hF.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
  have ho : Measurable (fun w => ∫ v, F w (c * v)
      ∂circleMeasure q.val.2.1 q.val.2.2) := by
    exact (hF.comp
      (measurable_fst.prodMk (hscale.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  rw [originCircleLateralL2_covariance_kernel P X Xc hX hc
      (c * p.val.1) (c * q.val.1) (mul_pos hpos p.property.1) (mul_pos hpos q.property.1)
      _ _ _ _ (originCircleCutoff_dilation_lower c hpos _ _ _ p.property.2)
      (originCircleCutoff_dilation_lower c hpos _ _ _ q.property.2),
    originCircleLateralL2_covariance_kernel P X Xc hX hc
      p.val.1 q.val.1 p.property.1 q.property.1 _ _ _ _ p.property.2 q.property.2]
  change (∫ w, ∫ v, F w v ∂circleMeasure (c * q.val.2.1) (q.val.2.2 - Real.log c)
    ∂circleMeasure (c * p.val.2.1) (p.val.2.2 - Real.log c)) = _
  simp_rw [hinner]
  rw [circleMeasure_scale hpos, integral_map hscale.aemeasurable ho.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [circle_norm_lower_ae _ _ _ p.property.2] with w hw
  apply integral_congr_ae
  let : NullSingletonClass (circleMeasure q.val.2.1 q.val.2.2) := circleMeasure_noAtoms _ _
  filter_upwards [circle_norm_lower_ae _ _ _ q.property.2,
    (circleMeasure q.val.2.1 q.val.2.2).ae_ne w] with v hv hsep
  exact origin_lateralKernel_dilation _ w v (by exact_mod_cast hpos.ne') (norm_pos_iff.mp (p.property.1.trans_le hw))
    (norm_pos_iff.mp (q.property.1.trans_le hv)) hsep.symm

/-- Every finite vector of actual orthogonal circle cutoffs has the dilation-invariant law. -/
theorem originCircleLateralL2_dilation_fdd_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (c : ℝ) (hpos : 0 < c) (n : ℕ) (p : Fin n → OriginCircleCutoff) :
    P.map (fun ω i => originCircleLateralL2 hc (c * (p i).val.1)
      (c * (p i).val.2.1) ((p i).val.2.2 - Real.log c) ω) =
    P.map (fun ω i => originCircleLateralL2 hc (p i).val.1 (p i).val.2.1 (p i).val.2.2 ω) := by
  classical
  apply map_eq_of_centeredJointlyGaussian_of_covariance_eq
  · exact originCircleLateralL2_centeredJointlyGaussian P X Xc hX hc n
      (fun i => originCircleCutoff_dilation c hpos (p i))
  · exact originCircleLateralL2_centeredJointlyGaussian P X Xc hX hc n p
  · have originCircleLateralL2_dilation_gaussianCovariance (p q : OriginCircleCutoff) :
        gaussianCovariance P
            (originCircleLateralL2 hc (c * p.val.1) (c * p.val.2.1) (p.val.2.2 - Real.log c))
            (originCircleLateralL2 hc (c * q.val.1) (c * q.val.2.1) (q.val.2.2 - Real.log c)) =
          gaussianCovariance P (originCircleLateralL2 hc p.val.1 p.val.2.1 p.val.2.2)
            (originCircleLateralL2 hc q.val.1 q.val.2.1 q.val.2.2) := by
      simpa only [gaussianCovariance, covariance, originCircleLateralL2_integral_eq_zero P X Xc hX hc,
        mul_pos hpos p.property.1, mul_pos hpos q.property.1, p.property.1, q.property.1,
        sub_zero] using originCircleLateralL2_covariance_dilation P X Xc hX hc c hpos p q
    intro i j
    exact originCircleLateralL2_dilation_gaussianCovariance _ _

/-- Dilation invariance for the actual measurable regularizer on a valid spatial chart. -/
theorem originLateralCircleRegularization_dilation_fdd_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ c ε : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (n : ℕ) (xs : Fin n → ℂ) (hxs : ∀ i, xs i ∈ originLateralChart ρ) :
    P.map (fun ω i => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * xs i)) =
      P.map (fun ω i => originLateralCircleRegularization Xc ρ ω ε (xs i)) := by
  let p : Fin n → OriginCircleCutoff := fun i =>
    ⟨(ρ, xs i, Real.log (1 / ε)), hρ,
      originLateralChart_cutoff_lower ρ ε _ (hxs i) hε hερ⟩
  trans P.map (fun ω i => originCircleLateralL2 hc (c * ρ) (c * xs i)
    (Real.log (1 / ε) - Real.log c) ω)
  · apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr fun i => clampedCircleLateralSample_ae_eq
      P X Xc hX hc hm (c * ρ) (mul_pos hcpos hρ) (c * xs i)
        (Real.log (1 / (c * ε)))] with ω hω
    exact funext fun i => by
      conv_rhs => arg 1; arg 1; arg 4; equals Real.log (1 / (c * ε)) =>
        symm
        rw [one_div, one_div, Real.log_inv, Real.log_inv,
          Real.log_mul hcpos.ne' hε.ne']
        ring
      exact (hω i).symm
  rw [originCircleLateralL2_dilation_fdd_law P X Xc hX hc c hcpos n p]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr fun i => clampedCircleLateralSample_ae_eq
    P X Xc hX hc hm ρ hρ (xs i) (Real.log (1 / ε))] with ω hω
  exact funext hω

/-- The finite Wick normalization is preserved by the same chart dilation. -/
theorem originLateralCircleRegularization_dilation_variance
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ c ε : ℝ) (hρ : 0 < ρ) (hcpos : 0 < c) (hε : 0 < ε) (hερ : ε ≤ ρ)
    (x : ℂ) (hx : x ∈ originLateralChart ρ) :
    gaussianVariance P (fun ω => originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) =
      gaussianVariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x) := by
  have hs := congrArg (fun μ : Measure (Fin 1 → ℝ) => ∫ v, (v 0) ^ 2 ∂μ) (originLateralCircleRegularization_dilation_fdd_law P X Xc hX hc hm
    ρ c ε hρ hcpos hε hερ 1 (fun _ => x) (fun _ => hx))
  have hml : Measurable (fun ω (i : Fin 1) =>
      originLateralCircleRegularization Xc (c * ρ) ω (c * ε) (c * x)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (originLateralCircleRegularization_measurableAtScale Xc hm _
      (mul_pos hcpos hρ) _).comp (measurable_id.prodMk measurable_const)
  have hmr : Measurable (fun ω (i : Fin 1) => originLateralCircleRegularization Xc ρ ω ε x) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ ε).comp
      (measurable_id.prodMk measurable_const)
  rw [integral_map hml.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable,
    integral_map hmr.aemeasurable ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable] at hs
  simpa [gaussianVariance, gaussianCovariance, pow_two] using hs

/-- Radial projection commutes with inversion as reflection of the cylinder. -/
theorem logRadiusProjection_inversion (F : Measure ℂ) :
    (F.map (fun z => z⁻¹)).map (fun z => -Real.log ‖z‖) =
      (F.map (fun z => -Real.log ‖z‖)).map (fun s => -s) := by
  have hm : Measurable (fun z : ℂ => -Real.log ‖z‖) := by fun_prop
  rw [Measure.map_map hm measurable_inv,
    Measure.map_map measurable_neg hm]
  congr 1
  funext z
  simp

/-- Radial projection commutes with nonzero dilation as translation of the cylinder;
the zero atom is excluded explicitly because logarithmic radius is defined as zero there. -/
theorem logRadiusProjection_dilation (F : Measure ℂ) (hF : F {0} = 0)
    (c : ℝ) (hc : 0 < c) :
    (F.map ((c : ℂ) * ·)).map (fun z => -Real.log ‖z‖) =
      (F.map (fun z => -Real.log ‖z‖)).map (· - Real.log c) := by
  have hm : Measurable (fun z : ℂ => -Real.log ‖z‖) := by fun_prop
  rw [Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) hm]
  apply Measure.map_congr
  have hzero : ∀ᵐ z ∂F, z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using hF
  filter_upwards [hzero] with z hz
  simp only [Function.comp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Real.log_mul hc.ne' (norm_ne_zero_iff.mpr hz)]
  ring

/-- The planar reference density transforms with the inverse square Jacobian. -/
theorem originLateralPlaneDensity_dilation (c : ℝ) (hc : 0 < c) (x : ℂ) :
    originLateralPlaneDensity (c * x) = c ^ (-2 : ℝ) * originLateralPlaneDensity x := by
  unfold originLateralPlaneDensity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    Real.mul_rpow hc.le (norm_nonneg x)]

/-- Positive dilation carries precisely the chart with the dilated clamp. -/
theorem originLateralChart_dilation_mem (ρ c : ℝ) (hc : 0 < c) (x : ℂ) :
    c * x ∈ originLateralChart (c * ρ) ↔ x ∈ originLateralChart ρ := by
  change 2 * (c * ρ) < ‖c * x‖ ↔ 2 * ρ < ‖x‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  conv_lhs => arg 1; equals c * (2 * ρ) => ring
  rw [mul_lt_mul_iff_right₀ hc]

/-!
# Positive lateral moments from the proved sharp reference induction

Stationarity moves a given lateral interval into a small logarithmic reference chart.
The source annulus is contained in a small reference ball, whose entire positive
subcritical moment range is now proved. Radial independence then transfers that bound
to the given lateral measure. No moment assumption is added to its source predicate.
-/

/-- Moving the left logarithmic endpoint to log eight puts the entire source annulus in the
reference disk of radius one eighth, whatever the interval length. -/
theorem lateral_shifted_annulus_subset_reference_ball (a b : ℝ) :
    lateralLogAnnulus (a + (Real.log 8 - a)) (b + (Real.log 8 - a)) ⊆
      Metric.ball 0 (1 / 8) := by
  have he : Real.exp (-(a + (Real.log 8 - a))) = 1 / 8 := by
    conv_lhs => arg 1; arg 1; equals Real.log 8 => ring
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8)]
    exact (one_div 8).symm
  simpa only [he] using lateralLogAnnulus_subset_ball
    (a + (Real.log 8 - a)) _

/-- Every nonnegative subcritical moment of the moved source annulus is finite. This is an
actual consequence of the proved reference induction, not a source-moment premise. -/
theorem sourceLateral_shifted_annulus_nonnegative_moment_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ)
    (hS : IsSourceLateralProjection P X γ M Z) (hγ : 0 < γ)
    (a b q : ℝ) (hq : 0 ≤ q) (hcrit : q < 4 / γ ^ 2) :
    (∫⁻ ω, M ω (lateralLogAnnulus
      (a + (Real.log 8 - a)) (b + (Real.log 8 - a))) ^ q ∂P) < ⊤ := by
  apply lt_of_le_of_lt _ (gmc_reference_nonnegative_moment_finite P X hS.1 γ q hγ hq hcrit
    M hS.2.1 (by norm_num) le_rfl)
  exact lintegral_mono (fun ω => ENNReal.rpow_le_rpow
    (measure_mono (lateral_shifted_annulus_subset_reference_ball a b)) hq)

/-- The full pointwise positive subcritical range holds for every given lateral chaos.
Translation and radial independence remove all source-ball and annular moment premises. -/
theorem lateralGMC_interval_nonnegative_moment_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (a b q : ℝ) (hq : 0 ≤ q) (hcrit : q < 4 / γ ^ 2) :
    (∫⁻ ω, Z ω (Ioc a b) ^ q ∂P) < ⊤ := by
  rw [← lateralGMC_interval_moment_translation_eq P γ Z hZ a b q (Real.log 8 - a)]
  obtain ⟨X, M, hS⟩ := hZ.2.2.2.2.2.2.2.2
  exact sourceLateral_interval_moment_finite_of_annular P X γ M Z hS hZ.2.2.2.1
    (a + (Real.log 8 - a)) (b + (Real.log 8 - a)) q
    (sourceLateral_shifted_annulus_nonnegative_moment_finite P X γ M Z hS hZ.1 a b q hq hcrit)

/-!
# Uniqueness of the lateral projection law

A common measurable reconstruction of the radial path uses rational circle averages.
For two given models, successive subsequence extraction makes the same annular test
approximations converge almost surely in both. Their limsup is consequently a common
function of the field evaluations. The joint field/GMC law then transports the literal
polar projection. No inverse chaos moment or change of regularization is used.
-/

/-- An annular test approximation converges in measure to any authored circle witness. -/
theorem circle_test_approximation_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (x : ℂ) (r : ℝ)
    (f : ℕ → TestFn) (hf : Tendsto (fun n => circleEnergyGap x r (f n)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => X ω (f n)) atTop (Xc · x r) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  exact hc.2.2 x r f hf

/-- One circle coordinate is the same measurable function of field evaluations in both models.
The reconstruction function may depend on the pair of models, but is shared between them. -/
theorem exists_common_circle_field_proxy
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc)
    (P' : Measure Ω') (X' : Ω' → Distr) (Xc' : Ω' → ℂ → ℝ → ℝ)
    (hc' : IsCircleAverage P' X' Xc') (x : ℂ) (r : ℝ) :
    ∃ G : (TestFn → ℝ) → ℝ, Measurable G ∧
      (fun ω => G (X ω)) =ᵐ[P] (Xc · x r) ∧
      (fun ω => G (X' ω)) =ᵐ[P'] (Xc' · x r) := by
  /- Successive extraction preserves almost sure convergence in both probability spaces. -/
  have exists_common_subsequence_tendsto_ae (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (f' : ℕ → Ω' → ℝ)
      (g' : Ω' → ℝ) (h : TendstoInMeasure P f atTop g) (h' : TendstoInMeasure P' f' atTop g') :
      ∃ k : ℕ → ℕ, StrictMono k ∧
        (∀ᵐ ω ∂P, Tendsto (fun n => f (k n) ω) atTop (𝓝 (g ω))) ∧
        (∀ᵐ ω ∂P', Tendsto (fun n => f' (k n) ω) atTop (𝓝 (g' ω))) := by
    obtain ⟨i, hi, hia⟩ := h.exists_seq_tendsto_ae
    obtain ⟨j, hj, hja⟩ := (h'.comp hi.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨i ∘ j, hi.comp hj, ?_, hja⟩
    filter_upwards [hia] with ω hω
    exact hω.comp hj.tendsto_atTop
  obtain ⟨f, _, _, hf⟩ := exists_testFn_circleEnergyGap_tendsto_zero x r
  obtain ⟨k, -, hk, hk'⟩ := exists_common_subsequence_tendsto_ae
    _ _
    _ _
    (circle_test_approximation_tendstoInMeasure P X Xc hc x r f hf)
    (circle_test_approximation_tendstoInMeasure P' X' Xc' hc' x r f hf)
  refine ⟨(fun e => limsup (fun n => e (f (k n))) atTop), Measurable.limsup (fun n => measurable_pi_apply _), ?_, ?_⟩
  · filter_upwards [hk] with ω hω
    exact hω.limsup_eq
  · filter_upwards [hk'] with ω hω
    exact hω.limsup_eq

/-- Rational evaluations determine a full continuous radial path. -/
def radialRationalCode (A : TwoSidedPath) : ℚ → ℝ := fun q => A (q : ℝ)

/-- Encoding a path by its rational evaluations is measurable. -/
theorem measurable_radialRationalCode : Measurable radialRationalCode :=
  Measurable.of_eval fun q => ContinuousMap.measurable_eval (q : ℝ)

/-- Equality on the dense rational set is equality of continuous paths. -/
theorem radialRationalCode_injective : Function.Injective radialRationalCode := by
  intro A A' h
  apply ContinuousMap.ext
  exact congrFun (Rat.denseRange_cast.equalizer A.continuous A'.continuous h)

/-- The path code has a measurable inverse on its image. -/
theorem radialRationalCode_measurableEmbedding : MeasurableEmbedding radialRationalCode :=
  measurable_radialRationalCode.measurableEmbedding radialRationalCode_injective

/-- Reconstruct a continuous path from its rational code, with a measurable default off the image. -/
def radialPathFromRationalCode : (ℚ → ℝ) → TwoSidedPath :=
  radialRationalCode_measurableEmbedding.invFun

/-- Reconstruction is measurable, including on codes which do not extend continuously. -/
theorem measurable_radialPathFromRationalCode : Measurable radialPathFromRationalCode :=
  radialRationalCode_measurableEmbedding.measurable_invFun

/-- Every actual continuous path is reconstructed exactly. -/
theorem radialPathFromRationalCode_code (A : TwoSidedPath) :
    radialPathFromRationalCode (radialRationalCode A) = A :=
  radialRationalCode_measurableEmbedding.leftInverse_invFun A

/-- A radial witness tied to a circle average is determined by the field up to null sets.
This is joint measurability on the original probability space, rather than an assertion
about only individual radial coordinates. -/
theorem radial_circle_witness_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (A : Ω → TwoSidedPath)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hA : ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) : AEMeasurable A P := by
  apply aemeasurable_twoSidedPath_of_eval
  intro s
  exact (hc.2.1 0 s).aemeasurable.congr ((hA s).mono fun ω hω => hω.symm)

/-- The field-and-radial-path input to transport is almost everywhere measurable. -/
theorem radial_GMC_pair_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (A : Ω → TwoSidedPath)
    (Xc : Ω → ℂ → ℝ → ℝ) (hc : IsCircleAverage P X Xc)
    (hA : ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s) :
    AEMeasurable (fun ω => (A ω, M ω)) P := (radial_circle_witness_aemeasurable P X A Xc hc hA).prodMk
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)

/-- The entire continuous radial path and chaos have a common joint law. The
path carrier is retained, so every measurable path functional is covered. -/
theorem equatorGFF_radial_GMC_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (P' : Measure Ω') (X' : Ω' → Distr) (hX' : IsEquatorGFF P' X')
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    (M' : Ω' → Measure ℂ) (hM' : IsGMCOf P' X' γ M')
    (A : Ω → TwoSidedPath) (Xc : Ω → ℂ → ℝ → ℝ)
    (hc : IsCircleAverage P X Xc) (hA : ∀ s : ℝ, ∀ᵐ ω ∂P, A ω s = Xc ω 0 s)
    (A' : Ω' → TwoSidedPath) (Xc' : Ω' → ℂ → ℝ → ℝ)
    (hc' : IsCircleAverage P' X' Xc') (hA' : ∀ s : ℝ, ∀ᵐ ω ∂P', A' ω s = Xc' ω 0 s) :
    P.map (fun ω => (A ω, M ω)) = P'.map (fun ω => (A' ω, M' ω)) := by
  /- Equality of the joint field/GMC law transports any nonnegative test of the radial path
and chaos. Both witnesses use the same measurable field reconstruction. -/
  have equatorGFF_radial_GMC_lintegral_law (W : TwoSidedPath → Measure ℂ → ℝ≥0∞)
      (hW : Measurable (fun p : TwoSidedPath × Measure ℂ => W p.1 p.2)) :
      (∫⁻ ω, W (A ω) (M ω) ∂P) = ∫⁻ ω, W (A' ω) (M' ω) ∂P' := by
    have exists_common_radial_field_proxy :
        ∃ G : (TestFn → ℝ) → TwoSidedPath, Measurable G ∧
          (fun ω => G (X ω)) =ᵐ[P] A ∧
          (fun ω => G (X' ω)) =ᵐ[P'] A' := by
      classical
      choose g hg he he' using (fun q : ℚ =>
        exists_common_circle_field_proxy P X Xc hc P' X' Xc' hc' 0 (q : ℝ))
      refine ⟨(fun e =>
        radialPathFromRationalCode (fun q => g q e)), measurable_radialPathFromRationalCode.comp
        (Measurable.of_eval hg), ?_, ?_⟩
      · filter_upwards [(by
        have heall := ae_all_iff.mpr he
        have hAall := ae_all_iff.mpr (fun q : ℚ => hA (q : ℝ))
        filter_upwards [heall, hAall] with ω hω ha
        funext q
        exact (hω q).trans (ha q).symm)] with ω hω
        exact (congrArg radialPathFromRationalCode hω).trans (radialPathFromRationalCode_code _)
      · filter_upwards [(by
        filter_upwards [(ae_all_iff.mpr he'), (ae_all_iff.mpr (fun q : ℚ => hA' q))] with ω hω ha
        funext q
        exact (hω q).trans (ha q).symm)] with ω hω
        exact (congrArg radialPathFromRationalCode hω).trans (radialPathFromRationalCode_code _)
    obtain ⟨G, hG, he, he'⟩ := exists_common_radial_field_proxy
    let H : (TestFn → ℝ) → Measure ℂ → ℝ≥0∞ := fun e => W (G e)
    trans ∫⁻ ω, H (X ω) (M ω) ∂P
    · apply lintegral_congr_ae
      filter_upwards [he] with ω hω
      unfold H
      rw [hω]
    rw [equatorGFF_GMC_law_transport P X hX P' X' hX' γ hγ hγ2 M hM M' hM' H (hW.comp ((hG.comp measurable_fst).prodMk measurable_snd))]
    apply lintegral_congr_ae
    filter_upwards [he'] with ω hω
    unfold H
    rw [hω]
  have hm := radial_GMC_pair_aemeasurable P X hX γ hγ hγ2 M hM A Xc hc hA
  have hm' := radial_GMC_pair_aemeasurable P' X' hX' γ hγ hγ2 M' hM' A' Xc' hc' hA'
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply_of_aemeasurable hm hS, Measure.map_apply_of_aemeasurable hm' hS]
  have h := equatorGFF_radial_GMC_lintegral_law
    (fun A μ => S.indicator (fun _ => 1) (A, μ))
    (measurable_const.indicator hS)
  conv at h => lhs; rhs; equals ((fun ω => (A ω, M ω)) ⁻¹' S).indicator (fun _ => 1) =>
    funext ω
    by_cases hω : (A ω, M ω) ∈ S <;> simp [hω]
  conv at h => rhs; rhs; equals ((fun ω => (A' ω, M' ω)) ⁻¹' S).indicator (fun _ => 1) =>
    funext ω
    by_cases hω : (A' ω, M' ω) ∈ S <;> simp [hω]
  change (∫⁻ ω, ((fun ω => (A ω, M ω)) ⁻¹' S).indicator 1 ω ∂P) =
    (∫⁻ ω, ((fun ω => (A' ω, M' ω)) ⁻¹' S).indicator 1 ω ∂P') at h
  rw [lintegral_indicator_one₀ (hm.nullMeasurable hS),
    lintegral_indicator_one₀ (hm'.nullMeasurable hS)] at h
  exact h

/-- Extend a finite plane measure to a total measurable operation on all plane measures.
Infinite measures are replaced by zero only outside the finite carrier. -/
def finitePlaneMeasureValue (μ : Measure ℂ) : Measure ℂ := by
  classical
  exact if μ univ < ⊤ then μ else 0

/-- Totalization always produces a finite measure. -/
theorem finitePlaneMeasureValue_finite (μ : Measure ℂ) :
    IsFiniteMeasure (finitePlaneMeasureValue μ) := by
  classical
  by_cases h : μ univ < ⊤
  · exact ⟨by simpa [finitePlaneMeasureValue, ite_eq_left h] using h⟩
  · simp only [finitePlaneMeasureValue, ite_eq_right h]
    infer_instance

/-- Pack the totalized value in the measurable finite-measure carrier. -/
def finitePlaneMeasureOrZero (μ : Measure ℂ) : FiniteMeasure ℂ :=
  ⟨finitePlaneMeasureValue μ, finitePlaneMeasureValue_finite μ⟩

/-- The totalized finite measure is measurable in the original measure. -/
theorem measurable_finitePlaneMeasureOrZero : Measurable finitePlaneMeasureOrZero := by
  classical
  apply Measurable.subtype_mk
  exact Measurable.ite (measurableSet_lt (Measure.measurable_coe MeasurableSet.univ) measurable_const) measurable_id measurable_const

/-- The actual radial projection has a measurable extension to all path/measure inputs. -/
def totalizedLateralProjection (γ : ℝ) (A : TwoSidedPath)
    (μ : Measure ℂ) : Measure ℝ :=
  lateralProjectedGMC γ A (finitePlaneMeasureOrZero μ : Measure ℂ)

/-- Joint measurability of the totalized lateral projection. -/
theorem measurable_totalizedLateralProjection (γ : ℝ) :
    Measurable (fun p : TwoSidedPath × Measure ℂ => totalizedLateralProjection γ p.1 p.2) := by
  change Measurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
    lateralProjectedGMC p.1.1 p.1.2 (p.2 : Measure ℂ)) ∘
    (fun p : TwoSidedPath × Measure ℂ => ((γ, p.1), finitePlaneMeasureOrZero p.2)))
  exact Measurable.comp measurable_lateralProjectedGMC_finite ((measurable_const.prodMk measurable_fst).prodMk
    (measurable_finitePlaneMeasureOrZero.comp measurable_snd))

/-- On a finite chaos, the extension is the literal projection `DOZZ.lateralProjectedGMC`. -/
theorem totalizedLateralProjection_eq (γ : ℝ) (A : TwoSidedPath)
    (μ : Measure ℂ) (hμ : IsFiniteMeasure μ) :
    totalizedLateralProjection γ A μ = lateralProjectedGMC γ A μ := by
  unfold totalizedLateralProjection
  simp [finitePlaneMeasureOrZero, finitePlaneMeasureValue, FiniteMeasure.toMeasure_mk]

/-- Any two source lateral projections have the same measure-valued law. The radial witness is fixed
by its circle averages; the GMC input uses its characterization `DOZZ.IsGMCOf`. -/
theorem sourceLateralProjection_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (X : Ω → Distr) (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ)
    (X' : Ω' → Distr) (M' : Ω' → Measure ℂ) (Z' : Ω' → Measure ℝ)
    (hZ : IsSourceLateralProjection P X γ M Z)
    (hZ' : IsSourceLateralProjection P' X' γ M' Z') :
    P.map Z = P'.map Z' := by
  rcases hZ with ⟨hX, hM, A, ⟨Xc, hc, hAc⟩, -, -, -, -, -, -, -, he⟩
  rcases hZ' with ⟨hX', hM', A', ⟨Xc', hc', hAc'⟩, -, -, -, -, -, -, -, he'⟩
  rw [Measure.map_congr he, Measure.map_congr he']
  /- Joint radial/GMC law transport identifies the whole projected random measure law.
Finiteness of the underlying GMC suffices even though the projected measure need not be finite. -/
  let T : TwoSidedPath × Measure ℂ → Measure ℝ := fun p => totalizedLateralProjection γ p.1 p.2
  have hT := measurable_totalizedLateralProjection γ
  conv_lhs => arg 1; equals T ∘ (fun ω => (A ω, M ω)) =>
    funext ω
    exact (totalizedLateralProjection_eq γ _ _ (hM.1 ω)).symm
  conv_rhs => lhs; equals T ∘ (fun ω => (A' ω, M' ω)) =>
    funext ω
    exact (totalizedLateralProjection_eq γ _ _ (hM'.1 ω)).symm
  rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (radial_GMC_pair_aemeasurable P X hX γ hγ hγ2 M hM A Xc hc hAc),
    ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (radial_GMC_pair_aemeasurable P' X' hX' γ hγ hγ2 M' hM' A' Xc' hc' hAc'), equatorGFF_radial_GMC_map_eq P X hX P' X' hX' γ hγ hγ2
    M hM M' hM' A Xc hc hAc A' Xc' hc' hAc']

/-- The circle-average lateral projection has the same law across characterized field/GMC
models. See [KRV, §3.1]. -/
theorem isLateralGMCOf_map_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') (γ : ℝ) (Z : Ω → Measure ℝ) (Z' : Ω' → Measure ℝ)
    (hZ : IsLateralGMCOf P γ Z) (hZ' : IsLateralGMCOf P' γ Z') :
    P.map Z = P'.map Z' := by
  obtain ⟨X, M, hS⟩ := hZ.2.2.2.2.2.2.2.2
  obtain ⟨X', M', hS'⟩ := hZ'.2.2.2.2.2.2.2.2
  exact sourceLateralProjection_map_eq P P' γ hZ.1 hZ.2.1 X M Z X' M' Z' hS hS'

end DOZZ.Proofs
