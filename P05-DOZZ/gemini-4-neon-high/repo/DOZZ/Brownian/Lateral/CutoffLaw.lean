/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.CircleRegularization

/-! # Transporting the local lateral cutoff law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

namespace DOZZ.Proofs

/-- Restricting the cutoff ceiling preserves every admissibility clause. -/
theorem isAdmissibleLogRegularization_smaller_cutoff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ ε₁ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₀) :
    IsAdmissibleLogRegularization P U dens ε₁ Y := {
  measurableAtScale := hY.measurableAtScale
  openChart := hY.openChart
  densityContinuous := hY.densityContinuous
  densityPositive := hY.densityPositive
  cutoffPositive := hε₁
  gaussian := fun n q hq => hY.gaussian n q fun i => ⟨(hq i).1, (hq i).2.trans hε⟩
  covarianceBound := fun K hK hKU => let ⟨C, hC, hb⟩ := hY.covarianceBound K hK hKU
    ⟨C, hC, fun ε δ hεp hεb hδp hδb => hb ε δ hεp (hεb.trans hε) hδp (hδb.trans hε)⟩
  coarseVarianceBound := fun K hK hKU => let ⟨C, hC, hb⟩ := hY.coarseVarianceBound K hK hKU
    ⟨C, hC, fun k hk => hb k (hk.trans hε)⟩
  coarseMixedBound := fun K hK hKU => let ⟨C, hC, hb⟩ := hY.coarseMixedBound K hK hKU
    ⟨C, hC, fun k hk => hb k (hk.trans hε)⟩
  offDiagonalLimit := let ⟨H, hH, hb⟩ := hY.offDiagonalLimit
    ⟨H, hH, fun K hK hKU s hs η hη => let ⟨δ, hδ, hδb⟩ := hb K hK hKU s hs η hη
      ⟨δ, hδ, fun ε ε' hεp hεb hε'p hε'b =>
        hδb ε ε' hεp (hεb.trans (min_le_min_left δ hε)) hε'p (hε'b.trans (min_le_min_left δ hε))⟩⟩
  fixedCoarseLimit := let ⟨C, hb⟩ := hY.fixedCoarseLimit
    ⟨C, fun K hK hKU k hk η hη => let ⟨δ, hδ, hδb⟩ := hb K hK hKU k (hk.trans hε) η hη
      ⟨δ, hδ, fun ε hεp hεb => hδb ε hεp (hεb.trans (min_le_min_left δ hε))⟩⟩ }

/-- The universal local regularizer evaluates a continuous lateral cutoff path at its
center and logarithmic cutoff time, with zero extension off the chart. -/
noncomputable def originLateralUniversalRegularization (ρ : ℝ) (_hρ : 0 < ρ) :
    C(OriginLateralCutoffDomain ρ, ℝ) → ℝ → ℂ → ℝ := by
  classical
  exact fun f ε x => if hx : x ∈ originLateralChart ρ then
    f (⟨x, hx⟩, (Real.log (1 / ε) - originLateralCutoffBaseTime ρ).toNNReal) else 0

/-- Universal evaluation is jointly measurable at every radius. -/
theorem originLateralUniversalRegularization_measurableAtScale (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) :
    Measurable (fun q : C(OriginLateralCutoffDomain ρ, ℝ) × ℂ =>
      originLateralUniversalRegularization ρ hρ q.1 ε q.2) := by
  classical
  let dflt : originLateralChart ρ := ⟨((3 * ρ : ℝ) : ℂ), by
    change 2 * ρ < ‖((3 * ρ : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hρ.le)]; linarith⟩
  let ctr (x : ℂ) : originLateralChart ρ := if hx : x ∈ originLateralChart ρ then ⟨x, hx⟩ else dflt
  have hctr : Measurable ctr :=
    (show Measurable (fun x : ℂ => (ctr x).val) from by
      rw [show (fun x => (ctr x).val) = fun x => if x ∈ originLateralChart ρ then x else dflt.val from
        funext fun x => by by_cases hx : x ∈ originLateralChart ρ <;> simp [ctr, hx]]
      exact measurable_id.ite (isOpen_originLateralChart ρ).measurableSet measurable_const).subtype_mk
  have hm : Measurable (fun q : C(OriginLateralCutoffDomain ρ, ℝ) × ℂ =>
      q.1 (ctr q.2, (Real.log (1 / ε) - originLateralCutoffBaseTime ρ).toNNReal)) :=
    continuous_eval.measurable.comp (measurable_fst.prodMk ((hctr.comp measurable_snd).prodMk measurable_const))
  convert hm.ite ((isOpen_originLateralChart ρ).measurableSet.preimage measurable_snd) measurable_const using 1
  funext ⟨f, x⟩; by_cases hx : x ∈ originLateralChart ρ <;> simp [originLateralUniversalRegularization, ctr, hx]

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
  have ht : 0 ≤ Real.log (1 / ε) - originLateralCutoffBaseTime ρ := by
    have h := Real.log_le_log hε hεb; rw [Real.log_exp] at h; rw [one_div, Real.log_inv]; linarith
  rw [hπω]; simp only [originLateralUniversalRegularization, hx, dite_true]
  rw [hω, Real.coe_toNNReal _ ht, add_sub_cancel]; rfl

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
  classical
  have hceil : Real.exp (-originLateralCutoffBaseTime ρ) ≤ min ρ 1 := by
    simpa using originLateralCutoffBaseTime_radius_le ρ hρ 0
  set U := originLateralChart ρ
  set ε₀ := Real.exp (-originLateralCutoffBaseTime ρ)
  set F := originLateralUniversalRegularization ρ hρ
  set Y := originLateralCircleRegularization Xc ρ
  have hY := isAdmissibleLogRegularization_smaller_cutoff P U originLateralPlaneDensity (min ρ 1) ε₀ Y
    (originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ) (Real.exp_pos _) hceil
  have hFm := originLateralUniversalRegularization_measurableAtScale ρ hρ
  have hFx (ε : ℝ) (x : ℂ) : Measurable (fun ξ => F ξ ε x) := (hFm ε).comp (measurable_id.prodMk measurable_const)
  have heq (ε : ℝ) (hε : 0 < ε) (hεb : ε ≤ ε₀) (x : ℂ) (hx : x ∈ U) :
      (fun ω => Y ω ε x) =ᵐ[P] fun ω => F (π ω) ε x :=
    (originLateralUniversalRegularization_comp_ae P Xc hcont ρ hρ π hπ).mono fun ω hω => (hω ε hε hεb x hx).symm
  have hcov (ε δ : ℝ) (hεp : 0 < ε) (hεb : ε ≤ ε₀) (hδp : 0 < δ) (hδb : δ ≤ ε₀) (x y : ℂ) (hx : x ∈ U) (hy : y ∈ U) :
      gaussianCovariance (P.map π) (fun ξ => F ξ ε x) (fun ξ => F ξ δ y) =
        gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y) := by
    unfold gaussianCovariance
    rw [integral_map hπm.aemeasurable ((hFx ε x).mul (hFx δ y)).aestronglyMeasurable]
    filter_upwards [heq ε hεp hεb x hx, heq δ hδp hδb y hy] with ω h1 h2; rw [h1, h2]
  exact {
    measurableAtScale := hFm, openChart := hY.openChart, densityContinuous := hY.densityContinuous
    densityPositive := hY.densityPositive, cutoffPositive := hY.cutoffPositive
    gaussian := fun n q hq => by
      have hG := hY.gaussian n q hq
      let _ := hG.1
      let b : Fin n → ℝ := fun i => if (q i).2 ∈ U then 1 else 0
      refine ⟨(Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).2 inferInstance, fun i => (hFx _ _).aemeasurable, fun a => ?_⟩
      have hms : Measurable (fun ξ => ∑ i, a i * F ξ (q i).1 (q i).2) :=
        Finset.measurable_sum Finset.univ fun i _ => (hFx _ _).const_mul (a i)
      have hsum : (fun ω => ∑ i, (a i * b i) * Y ω (q i).1 (q i).2) =ᵐ[P] fun ω => ∑ i, a i * F (π ω) (q i).1 (q i).2 := by
        have hi (i : Fin n) : (fun ω => b i * Y ω (q i).1 (q i).2) =ᵐ[P] fun ω => F (π ω) (q i).1 (q i).2 := by
          by_cases hqU : (q i).2 ∈ U
          · simpa [b, hqU] using heq (q i).1 (hq i).1 (hq i).2 (q i).2 hqU
          · exact ae_of_all P fun ω => by simp [b, F, originLateralUniversalRegularization, hqU]
        filter_upwards [ae_all_iff.2 hi] with ω hω
        refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hω i]
      obtain ⟨hmem, v, hlaw⟩ := hG.2.2 (fun i => a i * b i)
      refine ⟨(memLp_map_measure_iff hms.aestronglyMeasurable hπm.aemeasurable).2 (MemLp.ae_eq hsum hmem), v, ?_⟩
      rw [Measure.map_map hms hπm]; change P.map (fun ω => ∑ i, a i * F (π ω) (q i).1 (q i).2) = _
      rwa [← Measure.map_congr hsum]
    covarianceBound := fun K hK hKU => let ⟨C, hC, hb⟩ := hY.covarianceBound K hK hKU
      ⟨C, hC, fun ε δ hεp hεb hδp hδb x hx y hy => by
        rw [hcov ε δ hεp hεb hδp hδb x y (hKU hx) (hKU hy)]; exact hb ε δ hεp hεb hδp hδb x hx y hy⟩
    coarseVarianceBound := fun K hK hKU => let ⟨C, hC, hb⟩ := hY.coarseVarianceBound K hK hKU
      ⟨C, hC, fun k hk x hx => by
        rw [gaussianVariance, hcov _ _ (Real.exp_pos _) hk (Real.exp_pos _) hk x x (hKU hx) (hKU hx)]; exact hb k hk x hx⟩
    coarseMixedBound := fun K hK hKU => let ⟨C, hC, hb⟩ := hY.coarseMixedBound K hK hKU
      ⟨C, hC, fun k hk ε hεp hεb x hx => by
        rw [hcov _ ε (Real.exp_pos _) hk hεp (hεb.trans hk) x x (hKU hx) (hKU hx)]; exact hb k hk ε hεp hεb x hx⟩
    offDiagonalLimit := let ⟨H, hH, hb⟩ := hY.offDiagonalLimit
      ⟨H, hH, fun K hK hKU s hs η hη => let ⟨δ, hδ, hδb⟩ := hb K hK hKU s hs η hη
        ⟨δ, hδ, fun ε ε' hεp hεb hε'p hε'b x hx y hy hxy => by
          rw [hcov ε ε' hεp (hεb.trans (min_le_right _ _)) hε'p (hε'b.trans (min_le_right _ _)) x y (hKU hx) (hKU hy)]
          exact hδb ε ε' hεp hεb hε'p hε'b x hx y hy hxy⟩⟩
    fixedCoarseLimit := let ⟨C, hb⟩ := hY.fixedCoarseLimit
      ⟨C, fun K hK hKU k hk η hη => let ⟨δ, hδ, hδb⟩ := hb K hK hKU k hk η hη
        ⟨δ, hδ, fun ε hεp hεb x hx y hy => by
          rw [hcov ε _ hεp (hεb.trans (min_le_right _ _)) (Real.exp_pos _) hk x y (hKU hx) (hKU hy)]
          exact hδb ε hεp hεb x hx y hy⟩⟩ }

private theorem tendstoInMeasure_map_comp
    {Ω E ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (π : Ω → E) (hπ : Measurable π)
    (l : Filter ι) (f : ι → E → ℝ) (g : E → ℝ)
    (hfg : TendstoInMeasure (P.map π) f l g) :
    TendstoInMeasure P (fun i ω => f i (π ω)) l (fun ω => g (π ω)) := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfg ε hε) (fun _ => zero_le)
    fun i => Measure.le_map_apply hπ.aemeasurable {ξ | ε ≤ edist (f i ξ) (g ξ)}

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
  refine ⟨hN.1.comp hπ, fun ω => hN.2.1 (π ω), fun ω K hK hKU => hN.2.2.1 (π ω) K hK hKU, fun f hfc hfU => ?_⟩
  have hconv := tendstoInMeasure_map_comp P π hπ atTop
    (fun r ξ => regularizedLogChaosTestMass (P.map π) U dens F γ r ξ f) (fun ξ => ∫ x, f x ∂N ξ) (hN.2.2.2 f hfc hfU)
  have hRef : ∀ᵐ x ∂logRegularizationReference U dens, x ∈ U :=
    (withDensity_absolutelyContinuous (volume.restrict U) _).ae_le (ae_restrict_mem hU.measurableSet)
  refine TendstoInMeasure.congr' ?_ EventuallyEq.rfl hconv
  filter_upwards [eventually_ge_atTop (-Real.log ε₀)] with r hr
  have hcut : Real.exp (-r) ≤ ε₀ := (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hε₀)
  have hv (x : ℂ) (hx : x ∈ U) : (∫ ξ, F ξ (Real.exp (-r)) x ^ 2 ∂P.map π) = ∫ ω, Y ω (Real.exp (-r)) x ^ 2 ∂P := by
    rw [integral_map hπ.aemeasurable (((hF _).comp (measurable_id.prodMk measurable_const)).pow_const _).aestronglyMeasurable]
    exact integral_congr_ae (heq.mono fun ω hω => by rw [hω _ (Real.exp_pos _) hcut x hx])
  filter_upwards [heq] with ω hω
  exact integral_congr_ae (hRef.mono fun x hx => by dsimp only; rw [hv x hx, hω _ (Real.exp_pos _) hcut x hx])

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
  have ht : TendstoInMeasure ((P.map a).prod (P.map π)) (fun r p => f r p.1 p.2) atTop (fun p => g p.1 p.2) := fun ε hε => by
    let B : ℝ → Set (A × E) := fun r => {p | ε ≤ edist (f r p.1 p.2) (g p.1 p.2)}
    have hB (r : ℝ) : MeasurableSet (B r) := measurableSet_le measurable_const ((hf r).edist hg)
    have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := P.map a) (fun _ : A => (1 : ℝ≥0∞))
      (Eventually.of_forall fun r => measurable_measure_prodMk_left (hB r))
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
      (by simp) (ae_of_all _ fun v => hconv v ε hε)
    rw [show (fun r => ((P.map a).prod (P.map π)) (B r)) = fun r => ∫⁻ v, (P.map π) (Prod.mk v ⁻¹' B r) ∂P.map a from
      funext fun r => Measure.prod_apply (hB r)]
    simpa only [lintegral_zero] using hlim
  rw [← hi.map_prod_eq_prod_map_map ha.aemeasurable hπ.aemeasurable] at ht
  exact tendstoInMeasure_map_comp P (fun ω => (a ω, π ω)) (ha.prodMk hπ) atTop
    (fun r p => f r p.1 p.2) (fun p => g p.1 p.2) ht

end DOZZ.Proofs
