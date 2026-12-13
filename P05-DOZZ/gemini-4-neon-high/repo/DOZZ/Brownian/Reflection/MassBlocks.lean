/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.ReflectionJointInputLaw
public import DOZZ.Statements.Brownian.IsOrderedTwoSidedConditionedCoupling
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import DOZZ.Brownian.Lateral.RadialProjection
public import DOZZ.Statements.Brownian.IsLateralGMCOf
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.MomentPositivity
public import DOZZ.GMC.Construction.GMCIntensityAdapter

/-! # Reflection-mass carriers, coupling transfer and block envelopes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

/-- A conditioned two-sided process lives on a probability space. -/
theorem isProbabilityMeasure_of_twoSidedConditioned {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → BrownianPath × BrownianPath} {ν : ℝ}
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) : IsProbabilityMeasure P :=
  (Measure.isProbabilityMeasure_map_iff hB.1.1).1 hB.1.2.2.1

/-- The path pair of a conditioned two-sided process is almost everywhere measurable. -/
theorem aemeasurable_of_twoSidedConditioned {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → BrownianPath × BrownianPath} {ν : ℝ}
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) : AEMeasurable B P :=
  (hB.1.1.prodMk hB.2.1.1).congr (Eventually.of_forall fun _ => rfl)

/-- Every real power of the reflection mass has the same expectation on a transplanted carrier of
the conditioned path law. -/
theorem twoSidedReflectionMass_rpow_lintegral_eq_prod_carrier
    {Ω Ωc : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωc]
    (P : Measure Ω) (Pc : Measure Ωc) (γ ν p : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (Bc : Ωc → BrownianPath × BrownianPath)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hZ : IsLateralGMCOf P γ Z)
    (hInd : IndepFun B Z P) (hBc : IsTwoSidedConditionedBrownianProcess Pc Bc ν) :
    (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) p ∂P) =
      ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (fun ω : Ωc × Ω => Bc ω.1)
        (fun ω => Z ω.2) ω) p ∂(Pc.prod P) := by
  have := isProbabilityMeasure_of_twoSidedConditioned hB
  have := isProbabilityMeasure_of_twoSidedConditioned hBc
  have hZm : AEMeasurable Z P := hZ.2.2.2.1
  have hBm := aemeasurable_of_twoSidedConditioned hB
  have hBcm := aemeasurable_of_twoSidedConditioned hBc
  have hBcfst := hBcm.comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
  have hZsnd := hZm.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving
  let pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (B ω, Z ω)
  let pair' : Ωc × Ω → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (Bc ω.1, Z ω.2)
  have hpair : AEMeasurable pair P := hBm.prodMk hZm
  have hpair' : AEMeasurable pair' (Pc.prod P) := hBcfst.prodMk hZsnd
  have hLaw : P.map pair = (Pc.prod P).map pair' := by
    have hfst : (Pc.prod P).map (fun ω : Ωc × Ω => Bc ω.1) = Pc.map Bc := by
      have h := AEMeasurable.map_map_of_aemeasurable
        (by rw [measurePreserving_fst.map_eq]; exact hBcm) measurable_fst.aemeasurable
        (μ := Pc.prod P) (g := Bc) (f := Prod.fst)
      rw [measurePreserving_fst.map_eq] at h; exact h.symm
    have hsnd : (Pc.prod P).map (fun ω : Ωc × Ω => Z ω.2) = P.map Z := by
      have h := AEMeasurable.map_map_of_aemeasurable
        (by rw [measurePreserving_snd.map_eq]; exact hZ.2.2.2.1) measurable_snd.aemeasurable
        (μ := Pc.prod P) (g := Z) (f := Prod.snd)
      rw [measurePreserving_snd.map_eq] at h; exact h.symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hBm hZm).1 hInd,
      (indepFun_iff_map_prod_eq_prod_map_map hBcfst hZsnd).1 (indepFun_prod₀ hBcm hZm),
      hfst, hsnd, twoSidedConditionedPathPair_law_eq P Pc B Bc ν hB hBc]
  have hMass := aemeasurable_reflectionMassInput_map_of_locallyFinite P γ pair hpair
    (hZ.2.2.2.2.1.mono fun ω hω n => by simpa [LocallyFiniteOnTranslationWindows, translationWindow] using hω (-(n : ℝ)) n)
  have hF : AEMeasurable (fun z => ENNReal.rpow (twoSidedReflectionMassInput γ z) p) (P.map pair) :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hMass
  rw [← lintegral_map' hF hpair, ← lintegral_map' (hLaw ▸ hF) hpair', hLaw]

/-- The joined two-sided value is a measurable function of the signed time. -/
theorem measurable_twoSidedConditionedValue {Ω : Type*}
    (B : Ω → BrownianPath × BrownianPath) (ω : Ω) :
    Measurable (twoSidedConditionedValue B ω) := by
  have he : twoSidedConditionedValue B ω = fun s =>
      if 0 ≤ s then (B ω).1 (Real.toNNReal s) else (B ω).2 (Real.toNNReal (-s)) := funext fun s => by
    unfold twoSidedConditionedValue
    split_ifs with hs
    · simp only [Real.toNNReal_of_nonneg hs]; rfl
    · simp only [Real.toNNReal_of_nonneg (show 0 ≤ -s by linarith)]; rfl
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((B ω).1.continuous.comp continuous_real_toNNReal).measurable
    ((B ω).2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)).measurable

/-- A power of order `t ≤ u` is controlled by `1 + x ^ u`. -/
theorem ennreal_rpow_le_one_add_rpow (x : ℝ≥0∞) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    x ^ t ≤ 1 + x ^ u := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx ht).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le htu).trans le_add_self

/-- On an ordered coupling transplanted next to a lateral measure, small-power reflection moments
tend to one at the zero-drift endpoint. -/
theorem coupling_zeroDrift_rpow_tendsto_one
    {Ωc Ω : Type*} [MeasurableSpace Ωc] [MeasurableSpace Ω]
    (Pc : Measure Ωc) [IsProbabilityMeasure Pc]
    (Bc : ℝ → Ωc → BrownianPath × BrownianPath)
    (hcoup : IsOrderedTwoSidedConditionedCoupling Pc Bc)
    (P : Measure Ω) (γ : ℝ) (hγ : 0 < γ) (Z : Ω → Measure ℝ) (hZ : IsLateralGMCOf P γ Z)
    (hZpos : ∀ᵐ ω ∂P, Z ω ≠ 0) (u : ℝ) (hu : 0 < u)
    (hmom : (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ (fun ω : Ωc × Ω => Bc 0 ω.1)
      (fun ω => Z ω.2) ω) u ∂(Pc.prod P)) < ⊤)
    (e : ℝ → ℝ) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (he0 : ∀ ν, 0 < ν → 0 ≤ e ν) :
    Tendsto (fun ν => ∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
      (fun ω : Ωc × Ω => Bc ν ω.1) (fun ω => Z ω.2) ω) (e ν) ∂(Pc.prod P))
      (𝓝[>] 0) (𝓝 1) := by
  have hP : IsProbabilityMeasure P := hZ.2.2.1
  let J : ℝ → Ωc × Ω → ℝ≥0∞ := fun ν ω =>
    twoSidedReflectionMass γ (fun ω : Ωc × Ω => Bc ν ω.1) (fun ω => Z ω.2) ω
  have hfst := (measurePreserving_fst (μ := Pc) (ν := P)).quasiMeasurePreserving
  have hsnd := (measurePreserving_snd (μ := Pc) (ν := P)).quasiMeasurePreserving
  have hord : ∀ᵐ ω ∂(Pc.prod P), ∀ ν ν' : ℝ, 0 ≤ ν → ν ≤ ν' → J ν' ω ≤ J ν ω := by
    filter_upwards [hfst.ae (hcoup.2.mono fun _ hx => hx.1)] with ω hω ν ν' hν hνν'
    refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left ?_ hγ.le
    unfold twoSidedConditionedValue
    split_ifs
    · exact (hω ν ν' hν hνν' _).1
    · exact (hω ν ν' hν hνν' _).2.2.1
  have hlocal : ∀ᵐ ω ∂(Pc.prod P), LocallyFiniteOnTranslationWindows (Z ω.2) :=
    hsnd.ae (p := fun x => LocallyFiniteOnTranslationWindows (Z x))
      (hZ.2.2.2.2.1.mono fun ω hω n => by simpa [LocallyFiniteOnTranslationWindows, translationWindow] using hω (-(n : ℝ)) n)
  have hJm : ∀ ν : ℝ, 0 ≤ ν → AEMeasurable (J ν) (Pc.prod P) := fun ν hν => by
    have hpair : AEMeasurable (fun ω : Ωc × Ω => (Bc ν ω.1, Z ω.2)) (Pc.prod P) :=
      ((aemeasurable_of_twoSidedConditioned (hcoup.1 ν hν)).comp_quasiMeasurePreserving hfst).prodMk
        (hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd)
    exact (aemeasurable_reflectionMassInput_map_of_locallyFinite (Pc.prod P) γ _ hpair hlocal).comp_aemeasurable hpair
  have hfin : ∀ᵐ ω ∂(Pc.prod P), J 0 ω < ⊤ := by
    filter_upwards [ae_lt_top' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hJm 0 le_rfl))
      hmom.ne] with ω hω
    exact lt_top_iff_ne_top.mpr fun htop => by rw [htop, ENNReal.top_rpow_of_pos hu] at hω; exact lt_irrefl _ hω
  have hpos : ∀ᵐ ω ∂(Pc.prod P), 0 < J 1 ω := by
    filter_upwards [hsnd.ae hZpos] with ω hω
    unfold J twoSidedReflectionMass
    rw [lintegral_pos_iff_support (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_twoSidedConditionedValue _ ω))))]
    rw [show Function.support _ = univ by ext s; simp [Real.exp_pos]]
    exact Measure.measure_univ_pos.mpr hω
  have hsmall : ∀ᶠ ν in 𝓝[>] (0 : ℝ), 0 < ν ∧ ν < 1 ∧ e ν ≤ u :=
    ((Ioo_mem_nhdsGT zero_lt_one).and (he.eventually (eventually_le_nhds hu))).mono
      fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  have hrpow_one : ∀ a : ℝ≥0∞, 0 < a → a < ⊤ → Tendsto (fun ν => a ^ e ν) (𝓝[>] 0) (𝓝 1) :=
    fun a ha ha' => by
      have hr : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha'.ne
      have heq : (fun ν => a ^ e ν) = fun ν => ENNReal.ofReal (a.toReal ^ e ν) := funext fun ν => by
        rw [← ENNReal.ofReal_rpow_of_pos hr, ENNReal.ofReal_toReal ha'.ne]
      rw [heq]
      have h := (ENNReal.continuous_ofReal.tendsto 1).comp
        (by simpa [Real.rpow_zero] using (Real.continuousAt_const_rpow hr.ne').tendsto.comp he)
      rwa [ENNReal.ofReal_one] at h
  have hlim := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := Pc.prod P) (l := 𝓝[>] (0 : ℝ)) (F := fun ν ω => J ν ω ^ e ν)
    (f := fun _ => (1 : ℝ≥0∞)) (fun ω => 1 + J 0 ω ^ u)
    (hsmall.mono fun ν hν => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hJm ν hν.1.le))
    (hsmall.mono fun ν hν => hord.mono fun ω hω =>
      (ENNReal.rpow_le_rpow (hω 0 ν le_rfl hν.1.le) (he0 ν hν.1)).trans
        (ennreal_rpow_le_one_add_rpow _ (he0 ν hν.1) hν.2.2))
    (by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hmom.ne⟩)
    (by
      filter_upwards [hord, hfin, hpos] with ω hω h0 h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (hrpow_one (J 1 ω) h1 (lt_of_le_of_lt (hω 0 1 le_rfl zero_le_one) h0))
        (hrpow_one (J 0 ω) (lt_of_lt_of_le h1 (hω 0 1 le_rfl zero_le_one)) h0)
        (hsmall.mono fun ν hν => ENNReal.rpow_le_rpow (hω ν 1 hν.1.le hν.2.1.le) (he0 ν hν.1))
        (hsmall.mono fun ν hν => ENNReal.rpow_le_rpow (hω 0 ν le_rfl hν.1.le) (he0 ν hν.1)))
  rwa [lintegral_const, measure_univ, mul_one] at hlim

/-- The equator chaos has no atom at the origin, almost surely. -/
theorem equatorGFF_GMC_origin_null_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) : ∀ᵐ ω ∂P, M ω {0} = 0 := by
  have hm : AEMeasurable (fun ω => M ω {0}) P :=
    (Measure.measurable_coe (measurableSet_singleton 0)).comp_aemeasurable
      (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM)
  apply (lintegral_eq_zero_iff' hm).1
  rw [equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM {0} (measurableSet_singleton 0)]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)

private lemma positiveLateralBlock_aemeasurable_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (n : ℝ≥0) (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤) :
    AEMeasurable (fun ω => positiveLateralBlock γ n (B ω) (Z ω)) P := by
  let I : Set ℝ := Ioc (n : ℝ) ((n : ℝ) + 1)
  have hf : Measurable (fun z : BrownianPath × ℝ =>
      ENNReal.ofReal (Real.exp (γ * z.1 (Real.toNNReal z.2)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))).measurable))
  refine ((measurable_lintegral_finiteMeasure_parameter hf).comp_aemeasurable
    (hB.prodMk ((measurable_finiteRestrictionOnSet I measurableSet_Ioc).comp_aemeasurable hZ))).congr ?_
  filter_upwards [hfin] with ω hω
  change (∫⁻ s, _ ∂(finiteRestrictionOnSet I (Z ω) : Measure ℝ)) = _
  simp [finiteRestrictionOnSet, hω n ((n : ℝ) + 1)]; rfl

/-- The same for the whole half-line mass. -/
theorem positiveLateralMass_aemeasurable_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤) :
    AEMeasurable (fun ω => positiveLateralMass γ (B ω) (Z ω)) P :=
  (AEMeasurable.tsum fun n : ℕ => positiveLateralBlock_aemeasurable_of_finite P γ n B Z hB hZ hfin).congr
    (ae_of_all _ fun ω => (positiveLateralMass_eq_tsum_blocks γ (B ω) (Z ω)).symm)

/-- Hölder separates the block envelope into a one-time exponential moment and a unit-increment
exponential moment, with conjugate exponents `r` and `r / (r - 1)`. -/
theorem positiveBlockEnvelope_lintegral_le (Q : Measure BrownianPath) (θ r : ℝ) (hθ : 0 ≤ θ)
    (hr : 1 < r) (n : ℝ≥0) :
    (∫⁻ p, positiveBlockEnvelope θ n p ∂Q) ≤
      (∫⁻ p, ENNReal.ofReal (Real.exp (r * θ * p n)) ∂Q) ^ (1 / r) *
        (∫⁻ p, ENNReal.ofReal (Real.exp (r / (r - 1) * θ *
          brownianUnitNorm (brownianShiftPath n p))) ∂Q) ^ ((r - 1) / r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hF : AEMeasurable (fun p : BrownianPath => ENNReal.ofReal (Real.exp (r * θ * p n))) Q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (ContinuousMap.measurable_eval n)))).aemeasurable
  have hG : AEMeasurable (fun p : BrownianPath => ENNReal.ofReal (Real.exp (r / (r - 1) * θ *
      brownianUnitNorm (brownianShiftPath n p)))) Q :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
      (continuous_brownianUnitNorm.comp
        (continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id))).measurable))).aemeasurable
  rw [lintegral_congr fun p => by
    show positiveBlockEnvelope θ n p = (ENNReal.ofReal (Real.exp (r * θ * p n))) ^ (1 / r) *
      (ENNReal.ofReal (Real.exp (r / (r - 1) * θ * brownianUnitNorm (brownianShiftPath n p)))) ^ ((r - 1) / r)
    rw [ennreal_exp_rpow, ennreal_exp_rpow, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, positiveBlockEnvelope, abs_of_nonneg hθ]
    congr 2; field_simp]
  exact ENNReal.lintegral_mul_norm_pow_le hF hG (one_div_nonneg.mpr hr0.le)
    (div_nonneg hr1.le hr0.le) (by field_simp; ring)

/-- The block sum controlling a half-line moment of order `q`, by subadditivity for `q ≤ 1` and
by infinite Minkowski for `q > 1`. -/
noncomputable def halfLineBlockBound (q : ℝ) (L : ℝ≥0∞) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if q ≤ 1 then L * ∑' n, g n else (∑' n, (g n * L) ^ (1 / q)) ^ q

/-- Half-line moments from block envelopes, for every positive order. -/
theorem positiveLateralMass_rpow_lintegral_le_blockBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ) (hγ : 0 ≤ γ) (hq0 : 0 < q)
    (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤) (hi : IndepFun B Z P)
    (L : ℝ≥0∞) (hL : ∀ n : ℕ, (∫⁻ ω, (Z ω (Ioc (n : ℝ) ((n : ℝ) + 1))) ^ q ∂P) ≤ L)
    (g : ℕ → ℝ≥0∞) (hg : ∀ n : ℕ, (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω) ∂P) ≤ g n) :
    (∫⁻ ω, (positiveLateralMass γ (B ω) (Z ω)) ^ q ∂P) ≤ halfLineBlockBound q L g := by
  have hblock : ∀ n : ℕ, (∫⁻ ω, (positiveLateralBlock γ n (B ω) (Z ω)) ^ q ∂P) ≤ g n * L := fun n =>
    (positiveLateralBlock_moment_le_independent_envelope P γ q hγ hq0.le n B Z hB hZ hi).trans
      (mul_le_mul' (hg n) (by simpa only [NNReal.coe_natCast] using hL n))
  unfold halfLineBlockBound
  split_ifs with hq1
  · have htsum : ∀ a : ℕ → ℝ≥0∞, (∑' n, a n) ^ q ≤ ∑' n, a n ^ q := fun a => by
      have hfin_le : ∀ s : Finset ℕ, (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [ENNReal.zero_rpow_of_pos hq0]
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (add_le_add le_rfl ih)
      have hroot : (∑' i, a i) ≤ (∑' i, a i ^ q) ^ (1 / q) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        calc ∑ i ∈ s, a i = ((∑ i ∈ s, a i) ^ q) ^ (1 / q) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
          _ ≤ (∑' i, a i ^ q) ^ (1 / q) :=
              ENNReal.rpow_le_rpow ((hfin_le s).trans (ENNReal.sum_le_tsum s)) (one_div_nonneg.mpr hq0.le)
      calc (∑' i, a i) ^ q ≤ ((∑' i, a i ^ q) ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hroot hq0.le
        _ = ∑' i, a i ^ q := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    calc (∫⁻ ω, (positiveLateralMass γ (B ω) (Z ω)) ^ q ∂P)
        ≤ ∫⁻ ω, ∑' n : ℕ, (positiveLateralBlock γ n (B ω) (Z ω)) ^ q ∂P :=
          lintegral_mono fun ω => by rw [positiveLateralMass_eq_tsum_blocks]; exact htsum _
      _ = ∑' n : ℕ, ∫⁻ ω, (positiveLateralBlock γ n (B ω) (Z ω)) ^ q ∂P :=
          lintegral_tsum fun n => ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
            (positiveLateralBlock_aemeasurable_of_finite P γ n B Z hB hZ hfin)
      _ ≤ ∑' n : ℕ, g n * L := ENNReal.tsum_le_tsum hblock
      _ = L * ∑' n, g n := by rw [ENNReal.tsum_mul_right, mul_comm]
  · simp_rw [positiveLateralMass_eq_tsum_blocks]
    exact (lintegral_tsum_rpow_le_root_moments_power P
      (fun n ω => positiveLateralBlock γ n (B ω) (Z ω))
      (fun n => positiveLateralBlock_aemeasurable_of_finite P γ n B Z hB hZ hfin) q
      (le_of_not_ge hq1)).trans <|
      ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n =>
        ENNReal.rpow_le_rpow (hblock n) (one_div_nonneg.mpr hq0.le)) hq0.le

/-- The block bound is finite when the lateral bound is finite and the envelopes are summable
(order at most one), or their `q`th roots are summable (order above one). -/
theorem halfLineBlockBound_lt_top {q : ℝ} (hq0 : 0 < q) {L : ℝ≥0∞} (hL : L < ⊤)
    {g : ℕ → ℝ≥0∞} (hg : q ≤ 1 → ∑' n, g n < ⊤) (hgroot : 1 < q → ∑' n, g n ^ (1 / q) < ⊤) :
    halfLineBlockBound q L g < ⊤ := by
  unfold halfLineBlockBound
  split_ifs with hq1
  · exact ENNReal.mul_lt_top hL (hg hq1)
  · refine ENNReal.rpow_lt_top_of_nonneg hq0.le ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le), ENNReal.tsum_mul_right]
    exact (ENNReal.mul_lt_top (hgroot (lt_of_not_ge hq1))
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hL.ne)).ne

/-- Two-sided reflection moments from half-line envelopes of the two paths. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_blockBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ) (hγ : 0 ≤ γ) (hq0 : 0 < q)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZm : AEMeasurable Z P)
    (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) (hZ0 : ∀ᵐ ω ∂P, Z ω {0} = 0)
    (hInd : IndepFun B Z P)
    (L : ℝ≥0∞) (hL : ∀ a : ℝ, (∫⁻ ω, (Z ω (Icc a (a + 1))) ^ q ∂P) ≤ L)
    (g : ℕ → ℝ≥0∞)
    (hg₁ : ∀ n : ℕ, (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω).1 ∂P) ≤ g n)
    (hg₂ : ∀ n : ℕ, (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω).2 ∂P) ≤ g n) :
    (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) ≤
      3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g) := by
  let Z' : Ω → Measure ℝ := fun ω => (Z ω).map (fun s : ℝ => -s)
  have hnegM : Measurable (fun μ : Measure ℝ => μ.map (fun s : ℝ => -s)) :=
    Measure.measurable_map _ measurable_neg
  have hnegIoc : ∀ (μ : Measure ℝ) (a b : ℝ), (μ.map (fun s : ℝ => -s)) (Ioc a b) = μ (Ico (-b) (-a)) :=
    fun μ a b => by
      rw [Measure.map_apply measurable_neg measurableSet_Ioc]
      congr 1; ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  have hB₁ := measurable_fst.comp_aemeasurable hB
  have hB₂ := measurable_snd.comp_aemeasurable hB
  have hZ'm := hnegM.comp_aemeasurable hZm
  have hfin₁ : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤ :=
    hZfin.mono fun ω hω a b => lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (hω a b)
  have hfin₂ : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z' ω (Ioc a b) < ⊤ :=
    hZfin.mono fun ω hω a b => by
      rw [show Z' ω (Ioc a b) = Z ω (Ico (-b) (-a)) from hnegIoc (Z ω) a b]
      exact lt_of_le_of_lt (measure_mono Ico_subset_Icc_self) (hω _ _)
  have hH₁ := positiveLateralMass_rpow_lintegral_le_blockBound P γ q hγ hq0 (fun ω => (B ω).1) Z
    hB₁ hZm hfin₁ (hInd.comp measurable_fst measurable_id) L
    (fun n => (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono Ioc_subset_Icc_self) hq0.le).trans (hL n))
    g hg₁
  have hH₂ := positiveLateralMass_rpow_lintegral_le_blockBound P γ q hγ hq0 (fun ω => (B ω).2) Z'
    hB₂ hZ'm hfin₂ (hInd.comp measurable_snd hnegM) L
    (fun n => (lintegral_mono fun ω => by
      dsimp [Z']; rw [hnegIoc]
      exact ENNReal.rpow_le_rpow (measure_mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hq0.le).trans
        (hL (-((n : ℝ) + 1)))) g hg₂
  have hH₁m := positiveLateralMass_aemeasurable_of_finite P γ _ Z hB₁ hZm hfin₁
  have hsplit : ∀ ω, Z ω {0} = 0 → twoSidedReflectionMass γ B Z ω =
      positiveLateralMass γ (B ω).1 (Z ω) + positiveLateralMass γ (B ω).2 (Z' ω) := fun ω hω => by
    let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
    have huniv : (univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
      ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
      rcases lt_trichotomy x 0 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Iio (0 : ℝ)) ({0} ∪ Ioi 0) :=
      disjoint_left.mpr fun x hx hx' => by rcases hx' with rfl | h <;> linarith [mem_Iio.mp hx]
    have hd2 : Disjoint ({0} : Set ℝ) (Ioi 0) :=
      disjoint_left.mpr fun x hx hx' => by rw [mem_singleton_iff.mp hx] at hx'; linarith [mem_Ioi.mp hx']
    have hneg : ∫⁻ s in Iio 0, f s ∂(Z ω) = positiveLateralMass γ (B ω).2 (Z' ω) := by
      unfold positiveLateralMass Z'
      rw [setLIntegral_map measurableSet_Ioi
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
          ((B ω).2.continuous.measurable.comp measurable_real_toNNReal)))) measurable_neg,
        show (fun s : ℝ => -s) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp]
      refine setLIntegral_congr_fun measurableSet_Iio fun x hx => ?_
      have h : ¬ 0 ≤ x := not_le.mpr hx
      simp only [f, twoSidedConditionedValue, h, dite_false, Real.toNNReal_of_nonneg (show 0 ≤ -x by linarith)]
      rfl
    have hpos : ∫⁻ s in Ioi 0, f s ∂(Z ω) = positiveLateralMass γ (B ω).1 (Z ω) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have h : 0 ≤ x := (mem_Ioi.mp hx).le
      simp only [f, twoSidedConditionedValue, h, dite_true, Real.toNNReal_of_nonneg h]; rfl
    calc twoSidedReflectionMass γ B Z ω = ∫⁻ s in univ, f s ∂(Z ω) := by rw [Measure.restrict_univ]; rfl
      _ = ∫⁻ s in Iio 0, f s ∂(Z ω) + (∫⁻ s in {0}, f s ∂(Z ω) + ∫⁻ s in Ioi 0, f s ∂(Z ω)) := by
          rw [huniv, lintegral_union ((measurableSet_singleton 0).union measurableSet_Ioi) hd1,
            lintegral_union measurableSet_Ioi hd2]
      _ = _ := by rw [hneg, hpos, lintegral_singleton, hω, mul_zero, zero_add, add_comm]
  have hadd2 : ∀ a b : ℝ≥0∞, (a + b) ^ q ≤ 3 ^ q * (a ^ q + b ^ q) := fun a b => by
    set m := max a b
    have hsum : a + b ≤ 3 * m := by
      calc a + b ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ ≤ m + m + m := le_self_add
        _ = 3 * m := by ring
    have hm : m ^ q ≤ a ^ q + b ^ q := by
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact le_add_self
      · rw [max_eq_left h]; exact le_self_add
    exact (ENNReal.rpow_le_rpow hsum hq0.le).trans <| by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]; exact mul_le_mul_right hm _
  calc (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P)
      ≤ ∫⁻ ω, 3 ^ q * ((positiveLateralMass γ (B ω).1 (Z ω)) ^ q +
          (positiveLateralMass γ (B ω).2 (Z' ω)) ^ q) ∂P :=
        lintegral_mono_ae (hZ0.mono fun ω hω => by
          change (twoSidedReflectionMass γ B Z ω) ^ q ≤ _
          rw [hsplit ω hω]; exact hadd2 _ _)
    _ = 3 ^ q * ((∫⁻ ω, (positiveLateralMass γ (B ω).1 (Z ω)) ^ q ∂P) +
          ∫⁻ ω, (positiveLateralMass γ (B ω).2 (Z' ω)) ^ q ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)),
          lintegral_add_left' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hH₁m)]
    _ ≤ _ := mul_le_mul_right (add_le_add hH₁ hH₂) _

end DOZZ.Proofs

end
