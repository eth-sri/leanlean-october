/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.GridIdentification
public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.Construction.RootedCircleMassLimit

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped _root_.ENNReal _root_.NNReal Topology

/-!
# Reflection-mass carriers, coupling transfer and block envelopes

A reflection moment depends only on the joint law of the conditioned path pair and the lateral
measure, so any carrier of the conditioned path law placed next to the lateral measure on a
product space reproduces it; on the ordered coupling the mass is monotone in the drift, and
dominated convergence by `1 + J_0^u` gives the small-power endpoint limit. The lateral measure is
a.s. nonzero as soon as the chaos charges one set avoiding the origin.

The two-sided reflection mass is an origin atom plus two half-line masses, the negative half read
on the reflected lateral measure. Each unit block is bounded by a radial envelope times the
lateral block mass; independence factors block moments, and subadditivity (orders at most one) or
infinite Minkowski (orders above one) sums them. Hölder separates the envelope into a one-time
exponential moment and a unit-increment moment. No independence between the two halves is used.
-/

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

/-- Transplanting a carrier of the same path law next to the given lateral measure preserves the
joint input law. -/
theorem reflectionInput_law_eq_prod_carrier
    {Ω Ωc : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωc]
    (P : Measure Ω) (Pc : Measure Ωc) (ν : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (Bc : Ωc → BrownianPath × BrownianPath)
    (hB : IsTwoSidedConditionedBrownianProcess P B ν) (hZ : AEMeasurable Z P)
    (hInd : IndepFun B Z P) (hBc : IsTwoSidedConditionedBrownianProcess Pc Bc ν) :
    P.map (fun ω => (B ω, Z ω)) = (Pc.prod P).map (fun ω => (Bc ω.1, Z ω.2)) := by
  have := isProbabilityMeasure_of_twoSidedConditioned hB
  have := isProbabilityMeasure_of_twoSidedConditioned hBc
  have hBm := aemeasurable_of_twoSidedConditioned hB
  have hBcm := aemeasurable_of_twoSidedConditioned hBc
  have hBlaw := twoSidedConditionedPathPair_law_eq P Pc B Bc ν hB hBc
  have hBcfst : AEMeasurable (fun ω : Ωc × Ω => Bc ω.1) (Pc.prod P) :=
    hBcm.comp_quasiMeasurePreserving (measurePreserving_fst.quasiMeasurePreserving)
  have hZsnd : AEMeasurable (fun ω : Ωc × Ω => Z ω.2) (Pc.prod P) :=
    hZ.comp_quasiMeasurePreserving (measurePreserving_snd.quasiMeasurePreserving)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hBm hZ).1 hInd,
    (indepFun_iff_map_prod_eq_prod_map_map hBcfst hZsnd).1 (indepFun_prod₀ hBcm hZ)]
  conv_rhs => lhs; equals Pc.map Bc =>
    have h := AEMeasurable.map_map_of_aemeasurable
      (by measurability) measurable_fst.aemeasurable
      (μ := Pc.prod P) (g := Bc) (f := Prod.fst)
    rw [measurePreserving_fst.map_eq] at h
    exact h.symm
  conv_rhs => rhs; equals P.map Z =>
    have h := AEMeasurable.map_map_of_aemeasurable
      (by measurability) measurable_snd.aemeasurable
      (μ := Pc.prod P) (g := Z) (f := Prod.snd)
    rw [measurePreserving_snd.map_eq] at h
    exact h.symm
  rw [hBlaw]

/-- Equal joint input laws give equal expectations of every a.e.-measurable input functional. -/
theorem lintegral_reflectionInput_eq_of_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    (pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ)
    (pair' : Ω' → (BrownianPath × BrownianPath) × Measure ℝ)
    (hpair : AEMeasurable pair P) (hpair' : AEMeasurable pair' P')
    (hLaw : P.map pair = P'.map pair')
    (F : (BrownianPath × BrownianPath) × Measure ℝ → ℝ≥0∞)
    (hF : AEMeasurable F (P.map pair)) :
    (∫⁻ ω, F (pair ω) ∂P) = ∫⁻ ω, F (pair' ω) ∂P' := by
  rw [← lintegral_map' hF hpair, ← lintegral_map' (hLaw ▸ hF) hpair', hLaw]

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
  have hZm := hZ.2.2.2.1
  let pair : Ω → (BrownianPath × BrownianPath) × Measure ℝ := fun ω => (B ω, Z ω)
  have hpair := (aemeasurable_of_twoSidedConditioned hB).prodMk hZm
  exact lintegral_reflectionInput_eq_of_law P (Pc.prod P) pair (fun ω => (Bc ω.1, Z ω.2)) hpair (((aemeasurable_of_twoSidedConditioned hBc).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving).prodMk
    (hZm.comp_quasiMeasurePreserving measurePreserving_snd.quasiMeasurePreserving)) (reflectionInput_law_eq_prod_carrier P Pc ν B Z Bc hB hZm hInd hBc)
    (fun z => ENNReal.rpow (twoSidedReflectionMassInput γ z) p)
    (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (aemeasurable_reflectionMassInput_map_of_locallyFinite P γ pair hpair (by
      filter_upwards [hZ.2.2.2.2.1] with ω hω
      intro n
      simpa [LocallyFiniteOnTranslationWindows, translationWindow] using
        hω _ n)))

/-- The joined two-sided value is a measurable function of the signed time. -/
theorem measurable_twoSidedConditionedValue {Ω : Type*}
    (B : Ω → BrownianPath × BrownianPath) (ω : Ω) :
    Measurable (twoSidedConditionedValue B ω) := by
  have he : twoSidedConditionedValue B ω = fun s =>
      if 0 ≤ s then (B ω).1 (Real.toNNReal s) else (B ω).2 (Real.toNNReal (-s)) := by
    funext s
    unfold twoSidedConditionedValue
    by_cases hs : 0 ≤ s
    · simp only [hs, dite_true, ite_true, Real.toNNReal_of_nonneg]
      rfl
    · have hs' : 0 ≤ -s := by linarith
      simp only [hs, dite_false, ite_false, Real.toNNReal_of_nonneg hs']
      rfl
  exact he ▸ Measurable.ite (measurableSet_le measurable_const measurable_id) ((B ω).1.continuous.comp continuous_real_toNNReal).measurable
    ((B ω).2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)).measurable

/-- A nonzero lateral measure gives a strictly positive reflection mass. -/
theorem twoSidedReflectionMass_pos_of_ne_zero {Ω : Type*} (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) (hZ : Z ω ≠ 0) :
    0 < twoSidedReflectionMass γ B Z ω := by
  /- The exponential integrand of the reflection mass is measurable in the signed time. -/
  have measurable_twoSidedReflectionIntegrand :
      Measurable (fun s => ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))) := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_twoSidedConditionedValue B ω)))
  unfold twoSidedReflectionMass
  rw [lintegral_pos_iff_support (measurable_twoSidedReflectionIntegrand)]
  have hsupp : Function.support
      (fun s => ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))) = univ := by
    ext s
    simp [Real.exp_pos]
  exact hsupp ▸ Measure.measure_univ_pos.mpr hZ

/-- A power of order `t ≤ u` is controlled by `1 + x ^ u`. -/
theorem ennreal_rpow_le_one_add_rpow (x : ℝ≥0∞) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    x ^ t ≤ 1 + x ^ u := by
  rcases le_or_gt x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx ht).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le htu).trans le_add_self

/-- A positive finite base raised to a vanishing exponent tends to one. -/
theorem tendsto_ennreal_rpow_nhds_one {ι : Type*} {l : Filter ι} {a : ℝ≥0∞}
    (ha : 0 < a) (ha' : a < ⊤) {e : ι → ℝ} (he : Tendsto e l (𝓝 0)) :
    Tendsto (a ^ e ·) l (𝓝 1) := by
  have hreal := ENNReal.toReal_pos ha.ne' ha'.ne
  conv => arg 1; equals fun i => ENNReal.ofReal (a.toReal ^ e i) =>
    funext i
    rw [← ENNReal.ofReal_rpow_of_pos hreal, ENNReal.ofReal_toReal ha'.ne]
  have hc :=
    (Real.continuousAt_const_rpow hreal.ne').tendsto.comp he
  rw [Real.rpow_zero] at hc
  have h := (ENNReal.continuous_ofReal.tendsto 1).comp hc
  rw [ENNReal.ofReal_one] at h
  exact h

/-- Powers of order `e i → 0` of quantities squeezed between two positive finite bounds tend to
one. -/
theorem tendsto_ennreal_rpow_of_squeeze {ι : Type*} {l : Filter ι} {a b : ℝ≥0∞}
    (ha : 0 < a) (hb : b < ⊤) {f : ι → ℝ≥0∞} {e : ι → ℝ} (he : Tendsto e l (𝓝 0))
    (he0 : ∀ᶠ i in l, 0 ≤ e i) (hf : ∀ᶠ i in l, a ≤ f i ∧ f i ≤ b) :
    Tendsto (fun i => f i ^ e i) l (𝓝 1) := by
  rcases l.eq_or_neBot with hl | hl
  · exact hl ▸ tendsto_bot
  obtain ⟨i, hi⟩ := (hf.mono fun i hi => hi.1.trans hi.2).exists
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ennreal_rpow_nhds_one ha (lt_of_le_of_lt hi hb) he)
    (tendsto_ennreal_rpow_nhds_one (ha.trans_le hi) hb he)
  · filter_upwards [he0, hf] with i hi0 hfi
    exact ENNReal.rpow_le_rpow hfi.1 hi0
  · filter_upwards [he0, hf] with i hi0 hfi
    exact ENNReal.rpow_le_rpow hfi.2 hi0

/-- On an ordered coupling transplanted next to a lateral measure, small-power reflection moments
tend to one at the zero-drift endpoint. The inputs are one positive moment at zero drift and
almost-sure nonvanishing of the lateral measure; the domination is `1 + J_0 ^ u`. -/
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
    twoSidedReflectionMass γ (Bc ν ·.1) (Z ·.2) ω
  have hfst := (measurePreserving_fst (μ := Pc) (ν := P)).quasiMeasurePreserving
  have hsnd := (measurePreserving_snd (μ := Pc) (ν := P)).quasiMeasurePreserving
  -- the coupling order, read on the product carrier
  have hord : ∀ᵐ ω ∂(Pc.prod P), ∀ ν ν' : ℝ, 0 ≤ ν → ν ≤ ν' → J ν' ω ≤ J ν ω := by
    filter_upwards [hfst.ae (hcoup.2.mono fun x hx => hx.1)] with ω hω ν ν' hν hνν'
    /- Pathwise lower paths give a smaller reflection mass. -/
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hγ.le
    unfold twoSidedConditionedValue
    grind
  -- measurability of every reflection mass with nonnegative drift
  have hJm : ∀ ν : ℝ, 0 ≤ ν → AEMeasurable (J ν) (Pc.prod P) := by
    intro ν hν
    have hpair :=
      ((aemeasurable_of_twoSidedConditioned (hcoup.1 ν hν)).comp_quasiMeasurePreserving hfst).prodMk
        (hZ.2.2.2.1.comp_quasiMeasurePreserving hsnd)
    exact (aemeasurable_reflectionMassInput_map_of_locallyFinite _ γ
      _ hpair (hsnd.ae (p := fun x => LocallyFiniteOnTranslationWindows (Z x)) (by
        filter_upwards [hZ.2.2.2.2.1] with ω hω
        intro n
        simpa [LocallyFiniteOnTranslationWindows, translationWindow] using
          hω _ n))).comp_aemeasurable hpair
  -- finiteness at zero drift and positivity at drift one
  have hfin : ∀ᵐ ω ∂(Pc.prod P), J 0 ω < ⊤ := by
    have hpow : AEMeasurable (fun ω => J 0 ω ^ u) (Pc.prod P) :=
      (ENNReal.continuous_rpow_const.measurable).comp_aemeasurable (hJm 0 le_rfl)
    filter_upwards [ae_lt_top' hpow hmom.ne] with ω hω
    exact lt_top_iff_ne_top.mpr fun htop => by
      rw [htop, ENNReal.top_rpow_of_pos hu] at hω
      exact lt_irrefl _ hω
  have hpos : ∀ᵐ ω ∂(Pc.prod P), 0 < J 1 ω := by
    filter_upwards [hsnd.ae hZpos] with ω hω
    exact twoSidedReflectionMass_pos_of_ne_zero γ _
      _ ω hω
  -- dominated convergence
  have hIoo : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ν ∈ Ioo 0 1 :=
    Ioo_mem_nhdsGT (show 0 < 1 by norm_num)
  have hsmall : ∀ᶠ ν in 𝓝[>] 0, 0 < ν ∧ ν < 1 ∧ e ν ≤ u :=
    (hIoo.and (he.eventually (eventually_le_nhds hu))).mono fun ν hν =>
      ⟨hν.1.1, hν.1.2, hν.2⟩
  have hlim := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := Pc.prod P) (l := 𝓝[>] 0) (F := fun ν ω => J ν ω ^ e ν)
    (f := fun _ => 1) (1 + J 0 · ^ u)
    (hsmall.mono fun ν hν =>
      (ENNReal.continuous_rpow_const.measurable).comp_aemeasurable (hJm ν hν.1.le))
    (hsmall.mono fun ν hν => by
      filter_upwards [hord] with ω hω
      exact (ENNReal.rpow_le_rpow (hω 0 ν le_rfl hν.1.le) (he0 ν hν.1)).trans
        (ennreal_rpow_le_one_add_rpow _ (he0 ν hν.1) hν.2.2))
    (by
      simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      finiteness)
    (by
      filter_upwards [hord, hfin, hpos] with ω hω h0 h1
      apply tendsto_ennreal_rpow_of_squeeze h1 h0 he
        (eventually_nhdsWithin_of_forall he0)
      filter_upwards [hsmall] with ν hν
      exact ⟨hω ν 1 hν.1.le hν.2.1.le, hω 0 ν le_rfl hν.1.le⟩)
  rw [lintegral_const, measure_univ, mul_one] at hlim
  exact hlim

/-- The equator chaos has no atom at the origin, almost surely. -/
theorem equatorGFF_GMC_origin_null_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) : ∀ᵐ ω ∂P, M ω {0} = 0 := by
  apply (lintegral_eq_zero_iff' ((Measure.measurable_coe (measurableSet_singleton 0)).comp_aemeasurable
    (equatorGFF_GMC_aemeasurable P X hX γ hγ hγ2 M hM))).1
  exact equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM {0} (measurableSet_singleton 0) ▸ withDensity_absolutelyContinuous _ _ (measure_singleton 0)

/-- Reflection of a measure on the line is a measurable operation. -/
theorem measurable_measure_map_neg :
    Measurable (fun μ : Measure ℝ => μ.map (fun s => -s)) :=
  Measure.measurable_map _ measurable_neg

/-- Interval masses of the reflected measure. -/
theorem measure_map_neg_Ioc (μ : Measure ℝ) (a b : ℝ) :
    (μ.map (fun s => -s)) (Ioc a b) = μ (Ico (-b) (-a)) := by
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  congr 1
  grind

/-- On the open negative half-line the two-sided value is the second entrance path read at `-s`. -/
theorem twoSidedConditionedValue_of_neg {Ω : Type*} (B : Ω → BrownianPath × BrownianPath)
    (ω : Ω) {s : ℝ} (hs : s < 0) :
    twoSidedConditionedValue B ω s = (B ω).2 (Real.toNNReal (-s)) := by
  have h' : 0 ≤ -s := by linarith
  simp only [twoSidedConditionedValue, not_le.mpr hs, dite_false, Real.toNNReal_of_nonneg h']
  rfl

/-- At the origin the two-sided value is the first entrance path at time zero. -/
theorem twoSidedConditionedValue_zero {Ω : Type*} (B : Ω → BrownianPath × BrownianPath)
    (ω : Ω) :
    twoSidedConditionedValue B ω 0 = (B ω).1 0 := by
  simp only [twoSidedConditionedValue, le_refl, dite_true]
  rfl

/-- The exponential radial weight along the positive half-line is a measurable function. -/
theorem measurable_positiveLateralWeight (γ : ℝ) (p : BrownianPath) :
    Measurable (fun s => ENNReal.ofReal (Real.exp (γ * p (Real.toNNReal s)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
    (p.continuous.measurable.comp measurable_real_toNNReal)))

/-- The two-sided reflection mass is the origin atom plus two half-line masses; the negative half
is read on the reflected measure. -/
theorem twoSidedReflectionMass_eq_halves {Ω : Type*} (γ : ℝ)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ) (ω : Ω) :
    twoSidedReflectionMass γ B Z ω =
      ENNReal.ofReal (Real.exp (γ * (B ω).1 0)) * Z ω {0} +
        positiveLateralMass γ (B ω).1 (Z ω) +
          positiveLateralMass γ (B ω).2 ((Z ω).map (fun s => -s)) := by
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (γ * twoSidedConditionedValue B ω s))
  have hpos : ∫⁻ s in Ioi 0, f s ∂Z ω = positiveLateralMass γ (B ω).1 (Z ω) := by
    refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    simp only [f, show twoSidedConditionedValue B ω x = (B ω).1 (Real.toNNReal x) by
        simp only [twoSidedConditionedValue, (mem_Ioi.mp hx).le, dite_true, Real.toNNReal_of_nonneg]
        rfl]
  calc twoSidedReflectionMass γ B Z ω = ∫⁻ s in univ, f s ∂Z ω := by
        rw [Measure.restrict_univ]
        rfl
    _ = ∫⁻ s in Iio 0 ∪ ({0} ∪ Ioi 0), f s ∂Z ω := by simp
    _ = ∫⁻ s in Iio 0, f s ∂Z ω + (∫⁻ s in {0}, f s ∂Z ω + ∫⁻ s in Ioi 0, f s ∂Z ω) := by
        rw [lintegral_union ((measurableSet_singleton 0).union measurableSet_Ioi) (by
          refine disjoint_left.mpr (fun x hx hx' => ?_)
          have hx0 : x < 0 := hx
          rcases hx' with h | h
          · have h0 : x = 0 := h
            linarith
          · have h0 : 0 < x := h
            linarith),
          lintegral_union measurableSet_Ioi (by
            refine disjoint_left.mpr (fun x hx hx' => ?_)
            have h0 : x = 0 := hx
            have h1 : 0 < x := hx'
            linarith)]
  conv_lhs => arg 1; equals positiveLateralMass γ (B ω).2 ((Z ω).map (fun s => -s)) =>
    unfold positiveLateralMass
    rw [setLIntegral_map measurableSet_Ioi (measurable_positiveLateralWeight γ (B ω).2)
      measurable_neg]
    conv_rhs => lhs; rhs; equals Iio 0 =>
      ext x
      simp
    refine setLIntegral_congr_fun measurableSet_Iio ?_
    intro x hx
    simp only [f, twoSidedConditionedValue_of_neg B ω (mem_Iio.mp hx)]
  simp only [lintegral_singleton, f, twoSidedConditionedValue_zero]
  rw [hpos]
  ac_rfl

/-- A half-line block is almost everywhere measurable as soon as the path and measure are, and the
measure is almost surely finite on bounded intervals. -/
theorem positiveLateralBlock_aemeasurable_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (n : ℝ≥0) (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤) :
    AEMeasurable (fun ω => positiveLateralBlock γ n (B ω) (Z ω)) P := by
  let I : Set ℝ := Ioc n (n + 1)
  let f : BrownianPath × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (γ * z.1 (Real.toNNReal z.2)))
  have hf : Measurable f := by
    fun_prop
  have hk := measurable_lintegral_finiteMeasure_parameter hf
  have hrest := (measurable_finiteRestrictionOnSet I measurableSet_Ioc).comp_aemeasurable hZ
  apply (hk.comp_aemeasurable (hB.prodMk hrest)).congr
  filter_upwards [hfin] with ω hω
  have hI : Z ω I < ⊤ := hω n _
  simp [finiteRestrictionOnSet, hI]
  rfl

/-- The same for the whole half-line mass. -/
theorem positiveLateralMass_aemeasurable_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : ℝ) (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤) :
    AEMeasurable (fun ω => positiveLateralMass γ (B ω) (Z ω)) P := by
  exact (AEMeasurable.tsum (fun n : ℕ =>
    positiveLateralBlock_aemeasurable_of_finite P γ n B Z hB hZ hfin)).congr (ae_of_all _ (fun ω => (positiveLateralMass_eq_tsum_blocks γ (B ω) (Z ω)).symm))

/-- Finite subadditivity of `x ↦ x ^ q` for `0 < q ≤ 1`. -/
theorem ennreal_finset_sum_rpow_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq0.le hq1).trans (add_le_add le_rfl ih)

/-- Countable subadditivity of `x ↦ x ^ q` for `0 < q ≤ 1`. -/
theorem ennreal_tsum_rpow_le {ι : Type*} (a : ι → ℝ≥0∞) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑' i, a i) ^ q ≤ ∑' i, a i ^ q := by
  have hroot : (∑' i, a i) ≤ (∑' i, a i ^ q) ^ (1 / q) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine le_of_eq_of_le ?_ (ENNReal.rpow_le_rpow ((ennreal_finset_sum_rpow_le s a hq0 hq1).trans (ENNReal.sum_le_tsum s)) (one_div_nonneg.mpr hq0.le))
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  refine le_of_le_of_eq (ENNReal.rpow_le_rpow hroot hq0.le) ?_
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]

/-- A sum of three terms raised to a nonnegative power. -/
theorem ennreal_add3_rpow_le (a b c : ℝ≥0∞) {q : ℝ} (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  let m := max a (max b c)
  have hsum : a + b + c ≤ 3 * m := by
    refine le_of_le_of_eq (b := m + m + m) ?_ ?_
    · exact add_le_add (add_le_add (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) ((le_max_right _ _).trans (le_max_right _ _))
    ring
  refine le_trans (ENNReal.rpow_le_rpow hsum hq) ?_
  refine ENNReal.mul_rpow_of_nonneg _ _ hq ▸ mul_le_mul_right ?_ _
  rcases le_total b c with hbc | hbc
  · rcases le_total a c with hac | hac
    · have : m = c := by simp [m, hbc, hac]
      exact this ▸ le_add_self
    · have : m = a := by simp [m, hbc, hac]
      rw [this, add_assoc]
      exact le_self_add
  · rcases le_total a b with hab | hab
    · have : m = b := by simp [m, hbc, hab]
      exact this ▸ le_add_self.trans le_self_add
    · have : m = a := by simp [m, hbc, hab]
      rw [this, add_assoc]
      exact le_self_add

/-- Hölder separates the block envelope into a one-time exponential moment and a unit-increment
exponential moment, with conjugate exponents `r` and `r / (r - 1)`. -/
theorem positiveBlockEnvelope_lintegral_le (Q : Measure BrownianPath) (θ r : ℝ) (hθ : 0 ≤ θ)
    (hr : 1 < r) (n : ℝ≥0) :
    (∫⁻ p, positiveBlockEnvelope θ n p ∂Q) ≤
      (∫⁻ p, ENNReal.ofReal (Real.exp (r * θ * p n)) ∂Q) ^ (1 / r) *
        (∫⁻ p, ENNReal.ofReal (Real.exp (r / (r - 1) * θ *
          brownianUnitNorm (brownianShiftPath n p))) ∂Q) ^ ((r - 1) / r) := by
  have hr0 := lt_trans zero_lt_one hr
  have hr1 := sub_pos.mpr hr
  have hsplit : ∀ p : BrownianPath, positiveBlockEnvelope θ n p =
      ENNReal.ofReal (Real.exp (r * θ * p n)) ^ (1 / r) *
        ENNReal.ofReal (Real.exp (r / (r - 1) * θ *
          brownianUnitNorm (brownianShiftPath n p))) ^ ((r - 1) / r) := by
    intro p
    rw [ennreal_exp_rpow, ennreal_exp_rpow, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, positiveBlockEnvelope, abs_of_nonneg hθ]
    congr 2
    field_simp
  rw [lintegral_congr fun p => hsplit p]
  exact ENNReal.lintegral_mul_norm_pow_le (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (ContinuousMap.measurable_eval n)))).aemeasurable (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul
    (continuous_brownianUnitNorm.comp (continuous_brownianShiftPath.comp (continuous_const.prodMk continuous_id))).measurable))).aemeasurable (one_div_nonneg.mpr hr0.le)
      (div_nonneg hr1.le hr0.le) (by
        field_simp
        ring)

/-- The block sum controlling a half-line moment of order `q`, by subadditivity for `q ≤ 1` and
by infinite Minkowski for `q > 1`. -/
def halfLineBlockBound (q : ℝ) (L : ℝ≥0∞) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if q ≤ 1 then L * ∑' n, g n else (∑' n, (g n * L) ^ (1 / q)) ^ q

/-- Half-line moments from block envelopes, for every positive order. -/
theorem positiveLateralMass_rpow_lintegral_le_blockBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ) (hγ : 0 ≤ γ) (hq0 : 0 < q)
    (B : Ω → BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZ : AEMeasurable Z P)
    (hfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤) (hi : IndepFun B Z P)
    (L : ℝ≥0∞) (hL : ∀ n : ℕ, (∫⁻ ω, Z ω (Ioc n (n + 1)) ^ q ∂P) ≤ L)
    (g : ℕ → ℝ≥0∞) (hg : ∀ n : ℕ, (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω) ∂P) ≤ g n) :
    (∫⁻ ω, positiveLateralMass γ (B ω) (Z ω) ^ q ∂P) ≤ halfLineBlockBound q L g := by
  unfold halfLineBlockBound
  split_ifs with hq1
  · refine le_of_le_of_eq (b := ∑' n : ℕ, g n * L) ?_ ?_
    · trans ∫⁻ ω, ∑' n : ℕ, positiveLateralBlock γ n (B ω) (Z ω) ^ q ∂P
      · apply lintegral_mono
        intro ω
        beta_reduce
        rw [positiveLateralMass_eq_tsum_blocks]
        exact ennreal_tsum_rpow_le _ hq0 hq1
      refine le_of_eq_of_le (lintegral_tsum fun n => (ENNReal.continuous_rpow_const.measurable).comp_aemeasurable
        (positiveLateralBlock_aemeasurable_of_finite P γ n B Z hB hZ hfin)) ?_
      apply ENNReal.tsum_le_tsum
      intro n
      refine (positiveLateralBlock_moment_le_independent_envelope P γ q hγ hq0.le n
        B Z hB hZ hi).trans (mul_le_mul' (hg n) ?_)
      exact hL n
    rw [ENNReal.tsum_mul_right, mul_comm]
  · have hq0 := lt_of_lt_of_le zero_lt_one (le_of_lt (not_le.mp hq1))
    have hblock : ∀ n : ℕ, (∫⁻ ω, positiveLateralBlock γ n (B ω) (Z ω) ^ q ∂P) ≤ g n * L := by
      intro n
      refine (positiveLateralBlock_moment_le_independent_envelope P γ q hγ hq0.le n
        B Z hB hZ hi).trans (mul_le_mul' (hg n) ?_)
      simpa only [NNReal.coe_natCast] using hL n
    refine le_trans ?_ (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n => ENNReal.rpow_le_rpow (hblock n) (one_div_nonneg.mpr hq0.le)) hq0.le)
    refine le_of_eq_of_le ?_ (lintegral_tsum_rpow_le_root_moments_power P
      (fun n : ℕ => fun ω => positiveLateralBlock γ n (B ω) (Z ω))
      (fun n => positiveLateralBlock_aemeasurable_of_finite P γ n B Z hB hZ hfin) q (le_of_lt (not_le.mp hq1)))
    simp [positiveLateralMass_eq_tsum_blocks]

/-- The block bound is finite when the lateral bound is finite and the envelopes are summable
(order at most one), or their `q`th roots are summable (order above one). -/
theorem halfLineBlockBound_lt_top {q : ℝ} (hq0 : 0 < q) {L : ℝ≥0∞} (hL : L < ⊤)
    {g : ℕ → ℝ≥0∞} (hg : q ≤ 1 → ∑' n, g n < ⊤) (hgroot : 1 < q → ∑' n, g n ^ (1 / q) < ⊤) :
    halfLineBlockBound q L g < ⊤ := by
  unfold halfLineBlockBound
  split_ifs with hq1
  · exact ENNReal.mul_lt_top hL (hg hq1)
  · apply ENNReal.rpow_lt_top_of_nonneg hq0.le
    have hsplit : ∀ n, (g n * L) ^ (1 / q) = g n ^ (1 / q) * L ^ (1 / q) := fun n =>
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le)
    simp_rw [hsplit, ENNReal.tsum_mul_right]
    exact (ENNReal.mul_lt_top (hgroot (lt_of_not_ge hq1))
      (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hL.ne)).ne

/-- Two-sided reflection moments from half-line envelopes of the two paths. -/
theorem twoSidedReflectionMass_rpow_lintegral_le_blockBound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ q : ℝ) (hγ : 0 ≤ γ) (hq0 : 0 < q)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : AEMeasurable B P) (hZm : AEMeasurable Z P)
    (hZfin : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Icc a b) < ⊤) (hZ0 : ∀ᵐ ω ∂P, Z ω {0} = 0)
    (hInd : IndepFun B Z P)
    (L : ℝ≥0∞) (hL : ∀ a : ℝ, (∫⁻ ω, Z ω (Icc a (a + 1)) ^ q ∂P) ≤ L)
    (g : ℕ → ℝ≥0∞)
    (hg₁ : ∀ n : ℕ, (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω).1 ∂P) ≤ g n)
    (hg₂ : ∀ n : ℕ, (∫⁻ ω, positiveBlockEnvelope (q * γ) n (B ω).2 ∂P) ≤ g n) :
    (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ B Z ω) q ∂P) ≤
      3 ^ q * (halfLineBlockBound q L g + halfLineBlockBound q L g) := by
  let Z' : Ω → Measure ℝ := fun ω => (Z ω).map (fun s => -s)
  have hB₁ := measurable_fst.comp_aemeasurable hB
  have hfin₁ : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z ω (Ioc a b) < ⊤ := by
    filter_upwards [hZfin] with ω hω a b
    exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) (hω a b)
  have hfin₂ : ∀ᵐ ω ∂P, ∀ a b : ℝ, Z' ω (Ioc a b) < ⊤ := by
    filter_upwards [hZfin] with ω hω a b
    /- The reflected measure inherits finiteness on bounded intervals. -/
    rw [measure_map_neg_Ioc]
    exact lt_of_le_of_lt (measure_mono Ico_subset_Icc_self) (hω _ _)
  have hL₂ : ∀ n : ℕ, (∫⁻ ω, Z' ω (Ioc n (n + 1)) ^ q ∂P) ≤ L := by
    intro n
    refine le_trans (lintegral_mono fun ω => ?_) (hL (-((n : ℝ) + 1)))
    simp only [Z', measure_map_neg_Ioc]
    refine ENNReal.rpow_le_rpow (measure_mono ?_) hq0.le
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hH₂ := positiveLateralMass_rpow_lintegral_le_blockBound P γ q hγ hq0
    (fun ω => (B ω).2) Z' (measurable_snd.comp_aemeasurable hB) (measurable_measure_map_neg.comp_aemeasurable hZm) hfin₂ (hInd.comp measurable_snd measurable_measure_map_neg) L hL₂ g hg₂
  trans ∫⁻ ω, 3 ^ q * (positiveLateralMass γ (B ω).1 (Z ω) ^ q +
    positiveLateralMass γ (B ω).2 (Z' ω) ^ q) ∂P
  · apply lintegral_mono_ae
    filter_upwards [hZ0] with ω hω
    rw [twoSidedReflectionMass_eq_halves, hω, mul_zero, zero_add]
    calc (positiveLateralMass γ (B ω).1 (Z ω) + positiveLateralMass γ (B ω).2 (Z' ω)) ^ q
        = (0 + positiveLateralMass γ (B ω).1 (Z ω) +
            positiveLateralMass γ (B ω).2 (Z' ω)) ^ q := by simp
      _ ≤ 3 ^ q * (0 ^ q + positiveLateralMass γ (B ω).1 (Z ω) ^ q +
            positiveLateralMass γ (B ω).2 (Z' ω) ^ q) :=
          ennreal_add3_rpow_le _ _ _ hq0.le
      _ = _ := by rw [ENNReal.zero_rpow_of_pos hq0, zero_add]
  refine le_of_eq_of_le ?_ (mul_le_mul_right (add_le_add (positiveLateralMass_rpow_lintegral_le_blockBound P γ q hγ hq0
    (fun ω => (B ω).1) Z hB₁ hZm hfin₁ (hInd.comp measurable_fst measurable_id) L (by
      intro n
      refine le_trans (lintegral_mono fun ω => ?_) (hL n)
      exact ENNReal.rpow_le_rpow (measure_mono Ioc_subset_Icc_self) hq0.le) g hg₁) hH₂) _)
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le
    (by norm_num : (3 : ℝ≥0∞) ≠ ⊤))]
  congr 1
  exact lintegral_add_left' ((ENNReal.continuous_rpow_const.measurable).comp_aemeasurable
    (positiveLateralMass_aemeasurable_of_finite P γ _ Z hB₁ hZm hfin₁)) _

/-!
# Exponential moments of the conditioned entrance path

One-time exponential moments of the negative conditioned entrance law decay like `t^{-3/2}`
uniformly in the drift (Maxwell envelope of the entrance density) and exponentially at positive
drift. Unit-window increments have exponential moments of every order, uniformly over bounded
drifts, through the Rogers–Pitman realization on the Wiener triple. These are the radial inputs
of the block arguments for the reflection-mass moments and their zero-drift limit.
-/

/-- Every value of a negative conditioned path is nonpositive, almost surely and simultaneously
for all times. -/
theorem isNegativeConditionedBrownianLaw_ae_nonpos {ν : ℝ} {Q : Measure BrownianPath}
    (hQ : IsNegativeConditionedBrownianLaw ν Q) : ∀ᵐ p ∂Q, ∀ t : ℝ≥0, p t ≤ 0 := by
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ, negativeRogersPitmanWienerMeasure,
    negativeRogersPitmanEntranceMeasure]
  rw [ae_map_iff (measurable_negativeRogersPitmanPath ν).aemeasurable (IsClosed.measurableSet (by
    have h : {p : BrownianPath | ∀ t : ℝ≥0, p t ≤ 0} =
        ⋂ t : ℝ≥0, {p : BrownianPath | p t ≤ 0} := by
      ext p
      simp
    exact h ▸ isClosed_iInter fun t =>
      isClosed_le (continuous_eval_const t) continuous_const))]
  refine ae_of_all _ fun V t => ?_
  simpa [negativeRogersPitmanPath] using (by
      change 0 ≤ ‖rogersPitmanVectorAt ν V t‖
      positivity)

/-- The elementary bound `sinh x ≤ x e^x`. -/
theorem entranceExp_sinh_le_mul_exp (x : ℝ) : Real.sinh x ≤ x * Real.exp x := by
  have h1 := Real.one_sub_le_exp_neg (2 * x)
  have h3 : Real.exp x * (1 - Real.exp (-(2 * x))) ≤ Real.exp x * (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
  rw [Real.sinh_eq, show Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) by
    rw [← Real.exp_add]
    ring_nf]
  linarith

/-- The entrance density has a Gaussian envelope centred at the drifted position. -/
theorem conditionedPositiveEntranceDensity_le_gaussian (ν t y : ℝ) (hν : 0 ≤ ν) (ht : 0 < t)
    (hy : 0 ≤ y) :
    conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 *
        Real.exp (-(y - ν * t) ^ 2 / (2 * t)) := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp [conditionedPositiveEntranceDensity]
  · have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
    have hT : 0 < t ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    unfold conditionedPositiveEntranceDensity
    simp only [hν, ht, hy', and_self, ite_true]
    rcases hν.eq_or_lt with rfl | hν'
    · simp only [ite_true, zero_mul, sub_zero, Real.rpow_neg ht.le]
      apply le_of_eq
      field_simp
    · simp only [hν'.ne', ite_false]
      have hsinh : Real.sinh (ν * y) / ν ≤ y * Real.exp (ν * y) := by
        rw [div_le_iff₀ hν']
        refine le_of_le_of_eq (entranceExp_sinh_le_mul_exp _) ?_
        ring
      generalize Real.sqrt (2 / Real.pi) = K at *
      generalize t ^ (-(3 / 2 : ℝ)) = T at *
      refine le_of_le_of_eq (b := K * T * y * (y * Real.exp (ν * y)) *
        Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2)) ?_ ?_
      · refine le_of_eq_of_le (b := K * T * y * (Real.sinh (ν * y) / ν) *
          Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2)) ?_ ?_
        · ring
        gcongr
      trans K * T * y ^ 2 *
        (Real.exp (ν * y) * Real.exp (-y ^ 2 / (2 * t) - ν ^ 2 * t / 2))
      · ring
      conv_lhs => arg 2; equals Real.exp (-(y - ν * t) ^ 2 / (2 * t)) =>
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

/-- Maxwell envelope of the entrance density, uniform in the drift. -/
theorem conditionedPositiveEntranceDensity_le_maxwell (ν t y : ℝ) (ht : 0 < t) :
    conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 := by
  by_cases h : 0 ≤ ν ∧ 0 < y
  · refine le_trans (conditionedPositiveEntranceDensity_le_gaussian ν t y h.1 ht h.2.le) ?_
    exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (y - ν * t) ^ 2 / (2 * t) := by positivity
      rw [neg_div]
      linarith) (by positivity)) (mul_one _)
  · trans 0
    · unfold conditionedPositiveEntranceDensity
      simp only [ht, true_and] at *
      simp [h]
    positivity

/-- The Gamma integral `∫_0^∞ y² e^{-b y} dy = 2 / b³`, as a Bochner integral. -/
theorem entranceExp_integral_sq_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.exp (-(b * y)) = 2 / b ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hb
  have hΓ : Real.Gamma 3 = 2 := by
    have := Real.Gamma_nat_eq_factorial 2
    conv at this => lhs; rhs; norm_num
    rw [this]
    rfl
  rw [hΓ] at h
  conv at h => rhs; lhs; equals 1 / b ^ 3 => simp
  conv_rhs => equals 1 / b ^ 3 * 2 => ring
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  simp [show (3 : ℝ) - 1 = 2 by norm_num]

/-- The Gamma integral `∫_0^∞ y² e^{-b y} dy = 2 / b³` as a lower integral. -/
theorem entranceExp_lintegral_sq_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2 * Real.exp (-(b * y)))) =
      ENNReal.ofReal (2 / b ^ 3) := by
  rw [← entranceExp_integral_sq_mul_exp_neg hb,
    ← ofReal_integral_eq_lintegral_ofReal (by
      refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2)
        (by norm_num) one_pos hb).congr_fun (fun y _ => ?_) measurableSet_Ioi
      simp)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  positivity

/-- The exponential moment of a negative conditioned path is an integral against the entrance
density over the positive half-line. -/
theorem entranceExp_lintegral_eq_entrance {ν a : ℝ}
    {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) =
      ∫⁻ y in Ioi 0, ENNReal.ofReal
        (Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν t y) := by
  rw [negativeConditionedBrownianLaw_eq_wiener ν hQ,
    negativeRogersPitmanWienerMeasure_lintegral_eval ν hQ.1 t ht
      (fun x => ENNReal.ofReal (Real.exp (a * x))) (by fun_prop),
    ← lintegral_entranceDensity_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 2
  ring_nf

/-- One-time exponential moment of the negative conditioned path: decay `t^{-3/2}`, uniformly in
the drift. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le {ν a : ℝ} (ha : 0 < a)
    {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q)
    (t : ℝ≥0) (ht : 0 < t) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (2 / a ^ 3) * t ^ (-(3 / 2 : ℝ))) := by
  rw [entranceExp_lintegral_eq_entrance hQ t ht]
  calc _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * (y ^ 2 * Real.exp (-(a * y)))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun y _ => ?_
        apply ENNReal.ofReal_le_ofReal
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
          (conditionedPositiveEntranceDensity_le_maxwell ν t y ht) (Real.exp_nonneg _)) ?_
        ring
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ))) *
        ∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ 2 * Real.exp (-(a * y))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ))) *
        ENNReal.ofReal (2 / a ^ 3) := by rw [entranceExp_lintegral_sq_mul_exp_neg ha]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The same moment never exceeds one. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_one {ν a : ℝ} (ha : 0 ≤ a)
    {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (t : ℝ≥0) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) ≤ 1 := by
  have : IsProbabilityMeasure Q := hQ.2.1
  refine le_of_le_of_eq (b := ∫⁻ _, 1 ∂Q) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [isNegativeConditionedBrownianLaw_ae_nonpos hQ] with p hp
    simpa using mul_nonpos_of_nonneg_of_nonpos ha (hp t)
  simp

/-- Below half the drifted position the weighted entrance density is exponentially small. -/
theorem entranceExp_mul_density_le_of_le_half {ν a t y : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a)
    (ht : 1 ≤ t) (hy : 0 < y) (hyM : y ≤ ν * t / 2) :
    Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * (ν * t / 2) ^ 2 * Real.exp (-(ν ^ 2 * t / 8)) := by
  have ht0 : 0 < t := by linarith
  have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have hT0 : 0 ≤ t ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos ht0 _).le
  have hg := conditionedPositiveEntranceDensity_le_gaussian ν t y hν ht0 hy.le
  have h1 : Real.exp (-(a * y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg ha hy.le; linarith)
  have h2 : t ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have h3 : y ^ 2 ≤ (ν * t / 2) ^ 2 := pow_le_pow_left₀ hy.le hyM 2
  have h4 : Real.exp (-(y - ν * t) ^ 2 / (2 * t)) ≤ Real.exp (-(ν ^ 2 * t / 8)) := by
    apply Real.exp_le_exp.mpr
    have hsq : (ν * t / 2) ^ 2 ≤ (y - ν * t) ^ 2 := by
      have hnt : 0 ≤ ν * t := mul_nonneg hν ht0.le
      have h : ν * t / 2 ≤ ν * t - y := by linarith
      refine le_of_le_of_eq (pow_le_pow_left₀ (by linarith) h 2) ?_
      ring
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    linarith only [hsq]
  refine le_trans (mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
  rw [one_mul _]
  refine le_of_le_of_eq (b := Real.sqrt (2 / Real.pi) * 1 * (ν * t / 2) ^ 2 * Real.exp (-(ν ^ 2 * t / 8))) ?_ ?_
  · gcongr
  ring

/-- Above half the drifted position the weighted entrance density has a Gamma-integrable bound
with an exponential prefactor. -/
theorem entranceExp_mul_density_le_of_ge_half {ν a t y : ℝ} (ha : 0 ≤ a)
    (ht : 1 ≤ t) (hy : 0 < y) (hyM : ν * t / 2 ≤ y) :
    Real.exp (-(a * y)) * conditionedPositiveEntranceDensity ν t y ≤
      Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4)) *
        (y ^ 2 * Real.exp (-((a / 2) * y))) := by
  have ht0 : 0 < t := by linarith
  have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have h2 : t ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have h1 : Real.exp (-(a * y)) ≤ Real.exp (-(a * ν * t / 4)) * Real.exp (-((a / 2) * y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hyM ha
    linarith only [this]
  have hD : Real.sqrt (2 / Real.pi) * t ^ (-(3 / 2 : ℝ)) * y ^ 2 ≤
      Real.sqrt (2 / Real.pi) * y ^ 2 := by
    bound
  refine le_trans (mul_le_mul_of_nonneg_left ((conditionedPositiveEntranceDensity_le_maxwell ν t y ht0).trans hD) (Real.exp_nonneg _)) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_right h1 (by positivity)) ?_
  ring

/-- Splitting the entrance integral at half the drifted position bounds the exponential moment by a
polynomial-times-Gaussian term and an exponentially decaying Gamma term. -/
theorem entranceExp_exp_eval_le_split {ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    {Q : Measure BrownianPath} (hQ : IsNegativeConditionedBrownianLaw ν Q) (t : ℝ≥0)
    (ht : 1 ≤ t) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (a * p t)) ∂Q) ≤
      ENNReal.ofReal (Real.sqrt (2 / Real.pi) * (ν * t / 2) ^ 3 *
          Real.exp (-(ν ^ 2 * t / 8))) +
        ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4)) *
          (16 / a ^ 3)) := by
  have hMpos : 0 < ν * t / 2 := by positivity
  rw [entranceExp_lintegral_eq_entrance hQ t (by exact_mod_cast by linarith),
    ← Ioc_union_Ioi_eq_Ioi hMpos.le,
    lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  refine add_le_add ?_ ?_
  · refine le_of_le_of_eq (setLIntegral_mono' measurableSet_Ioc fun y hy =>
      ENNReal.ofReal_le_ofReal
        (entranceExp_mul_density_le_of_le_half hν.le ha.le ht hy.1 hy.2)) ?_
    simp
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · calc _ ≤ ∫⁻ y in Ioi (ν * (t : ℝ) / 2), ENNReal.ofReal
          (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4)) *
            (y ^ 2 * Real.exp (-((a / 2) * y)))) :=
        setLIntegral_mono' measurableSet_Ioi fun y hy =>
          ENNReal.ofReal_le_ofReal
            (entranceExp_mul_density_le_of_ge_half ha.le ht (hMpos.trans hy) (le_of_lt hy))
      _ ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal
          (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4)) *
            (y ^ 2 * Real.exp (-((a / 2) * y)))) :=
        lintegral_mono_set (Ioi_subset_Ioi hMpos.le)
      _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4))) *
          ∫⁻ y in Ioi 0, ENNReal.ofReal (y ^ 2 * Real.exp (-((a / 2) * y))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (Real.sqrt (2 / Real.pi) * Real.exp (-(a * ν * t / 4))) *
          ENNReal.ofReal (2 / (a / 2) ^ 3) := by
        rw [entranceExp_lintegral_sq_mul_exp_neg (by positivity)]
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

/-- Cubic growth is absorbed by half of an exponential decay rate. -/
theorem entranceExp_cube_mul_exp_neg_le {ε n : ℝ} (hε : 0 < ε) (hn : 0 ≤ n) :
    n ^ 3 * Real.exp (-(2 * ε * n)) ≤ 6 / ε ^ 3 * Real.exp (-(ε * n)) := by
  have h := Real.pow_div_factorial_le_exp (ε * n) (by positivity) 3
  have h6 : (ε * n) ^ 3 ≤ 6 * Real.exp (ε * n) := by
    conv at h => lhs; rhs; equals 6 => rfl
    rw [div_le_iff₀ (by norm_num)] at h
    linarith
  have hmul : Real.exp (ε * n) * Real.exp (-(ε * n)) = 1 := by
    simp [← Real.exp_add]
  have hE : 0 ≤ Real.exp (-(ε * n)) := Real.exp_nonneg _
  have h7 : ε ^ 3 * (n ^ 3 * Real.exp (-(ε * n))) ≤ 6 := by
    nlinarith
  have h8 : n ^ 3 * Real.exp (-(ε * n)) ≤ 6 / ε ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h8 hE)
  conv_lhs => arg 2; equals Real.exp (-(ε * n)) * Real.exp (-(ε * n)) =>
    rw [← Real.exp_add]
    ring_nf
  ring

/-- The two terms of the split bound are dominated by two exponentials, uniformly for drifts in
`[ν₁, ν₂]` and times `n ≥ 1`. -/
theorem entranceExp_split_terms_le {K ν₁ ν₂ ν a n ε ρ : ℝ} (hK : 0 ≤ K) (hν₁ : 0 < ν₁)
    (ha : 0 < a) (hε : ε = ν₁ ^ 2 / 16) (hρ : ρ = a * ν₁ / 4) (h1 : ν₁ ≤ ν) (h2 : ν ≤ ν₂)
    (hn : 1 ≤ n) :
    K * (ν * n / 2) ^ 3 * Real.exp (-(ν ^ 2 * n / 8)) +
        K * Real.exp (-(a * ν * n / 4)) * (16 / a ^ 3) ≤
      K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) * Real.exp (-(ε * n)) +
        K * (16 / a ^ 3) * Real.exp (-(ρ * n)) := by
  have hν0 := lt_of_lt_of_le hν₁ h1
  have hn0 : 0 ≤ n := by linarith
  refine add_le_add ?_ ?_
  · have e1 : ν * n / 2 ≤ |ν₂| * n / 2 := by
      have := mul_le_mul_of_nonneg_right (h2.trans (le_abs_self ν₂)) hn0
      linarith
    have e2 := pow_le_pow_left₀ (by positivity) e1 3
    have e3 : Real.exp (-(ν ^ 2 * n / 8)) ≤ Real.exp (-(2 * ε * n)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hν₁.le h1 2) hn0
      rw [hε]
      linarith
    trans K * (|ν₂| * n / 2) ^ 3 * Real.exp (-(2 * ε * n))
    · gcongr
    refine le_of_eq_of_le (b := K * (|ν₂| / 2) ^ 3 * (n ^ 3 * Real.exp (-(2 * ε * n)))) ?_ ?_
    · ring
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (entranceExp_cube_mul_exp_neg_le ?_ hn0) (by positivity)) ?_
    · rw [hε]; positivity
    ring
  · have e : Real.exp (-(a * ν * n / 4)) ≤ Real.exp (-(ρ * n)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha.le) hn0
      rw [hρ]
      linarith
    refine le_of_eq_of_le (b := K * (16 / a ^ 3) * Real.exp (-(a * ν * n / 4))) ?_ ?_
    · ring
    gcongr

/-- At positive drift the moment decays exponentially along integer times, uniformly on a compact
drift range bounded away from zero. -/
theorem isNegativeConditionedBrownianLaw_exp_eval_le_exp {ν₁ ν₂ a : ℝ} (hν₁ : 0 < ν₁)
    (ha : 0 < a) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ν : ℝ, ν₁ ≤ ν → ν ≤ ν₂ → ∀ Q : Measure BrownianPath,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℕ,
        (∫⁻ p, ENNReal.ofReal (Real.exp (a * p n)) ∂Q) ≤
          ENNReal.ofReal (C * Real.exp (-c * n)) := by
  have hK : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  obtain ⟨K, hKdef⟩ : ∃ K, K = Real.sqrt (2 / Real.pi) := ⟨_, rfl⟩
  rw [← hKdef] at hK
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ν₁ ^ 2 / 16 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = a * ν₁ / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hCA : 0 ≤ K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) := by positivity
  have hCB : 0 ≤ K * (16 / a ^ 3) := by positivity
  refine ⟨1 + K * (|ν₂| / 2) ^ 3 * (6 / ε ^ 3) + K * (16 / a ^ 3), min ε ρ, by positivity,
    lt_min hε0 hρ0, ?_⟩
  intro ν hν₁' hν₂' Q hQ n
  have hν0 : 0 < ν := lt_of_lt_of_le hν₁ hν₁'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (isNegativeConditionedBrownianLaw_exp_eval_le_one ha.le hQ _).trans ?_
    simp
    linarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsplit := entranceExp_exp_eval_le_split hν0 ha hQ (n : ℝ≥0) (by exact hn1)
    rw [NNReal.coe_natCast, ← hKdef] at hsplit
    refine hsplit.trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hmain := entranceExp_split_terms_le hK hν₁ ha hε hρ hν₁' hν₂' hn1
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have e2 : Real.exp (-(ρ * n)) ≤ Real.exp (-(min ε ρ * n)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ε ρ) hn0))
    have hE : 0 ≤ Real.exp (-(min ε ρ * n)) := Real.exp_nonneg _
    rw [neg_mul]
    refine le_trans hmain ?_
    refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ε ρ) hn0))) hCA) (mul_le_mul_of_nonneg_left e2 hCB)) ?_
    linarith

/-- The path value at any time of the unit window is bounded by the window norm. -/
theorem abs_apply_le_brownianUnitNorm (p : BrownianPath) {t : ℝ≥0} (ht : t ≤ 1) :
    |p t| ≤ brownianUnitNorm p := by
  have h := (p.restrict (Icc 0 1)).norm_coe_le_norm ⟨t, zero_le, ht⟩
  assumption

/-- A uniform bound on the absolute path values of the unit window bounds the window norm. -/
theorem brownianUnitNorm_le_of_forall_abs_le (p : BrownianPath) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : ℝ≥0, t ≤ 1 → |p t| ≤ M) : brownianUnitNorm p ≤ M := by
  refine (ContinuousMap.norm_le _ hM).mpr fun t => ?_
  exact h t t.2.2

/-- The Euclidean norm is bounded by the sum of the absolute coordinates. -/
theorem euclideanSpace_norm_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg
      (fun _ _ => abs_nonneg _)

/-- The drifted first coordinate increment after time `n` is the shifted coordinate path plus the
linear drift. -/
theorem rogersPitmanVectorAt_shift_sub_apply_zero (ν : ℝ) (V : BrownianTriple) (n u : ℝ≥0) :
    (rogersPitmanVectorAt ν V (n + u) - rogersPitmanVectorAt ν V n) 0 =
      brownianShiftPath n (V 0) u + ν * u := by
  simp [rogersPitmanVectorAt, brownianShiftPath]
  ring

/-- The undrifted coordinate increments after time `n` are the shifted coordinate paths. -/
theorem rogersPitmanVectorAt_shift_sub_apply_of_ne_zero (ν : ℝ) (V : BrownianTriple)
    (n u : ℝ≥0) {i : Fin 3} (hi : i ≠ 0) :
    (rogersPitmanVectorAt ν V (n + u) - rogersPitmanVectorAt ν V n) i =
      brownianShiftPath n (V i) u := by
  simp [rogersPitmanVectorAt, brownianShiftPath, hi]

/-- The shifted negative radial path has the radial oscillation as its absolute value. -/
theorem abs_brownianShiftPath_negativeRogersPitmanPath (ν : ℝ) (V : BrownianTriple) (n u : ℝ≥0) :
    |brownianShiftPath n (negativeRogersPitmanPath ν V) u| =
      |‖rogersPitmanVectorAt ν V (n + u)‖ - ‖rogersPitmanVectorAt ν V n‖| := by
  change |-‖rogersPitmanVectorAt ν V (n + u)‖ - -‖rogersPitmanVectorAt ν V n‖| = _
  grind

/-- Pathwise, the unit-window oscillation of the negative radial path after time `n` is bounded by
the drift plus the three coordinate oscillations over the same window. -/
theorem brownianUnitNorm_shift_negativeRogersPitmanPath_le (ν : ℝ) (hν : 0 ≤ ν)
    (V : BrownianTriple) (n : ℝ≥0) :
    brownianUnitNorm (brownianShiftPath n (negativeRogersPitmanPath ν V)) ≤
      ν + ∑ i : Fin 3, brownianUnitNorm (brownianShiftPath n (V i)) := by
  refine brownianUnitNorm_le_of_forall_abs_le _
    (add_nonneg hν (Finset.sum_nonneg fun i _ => norm_nonneg _)) fun u hu => ?_
  rw [abs_brownianShiftPath_negativeRogersPitmanPath]
  refine (abs_norm_sub_norm_le _ _).trans ((euclideanSpace_norm_le_sum_abs _).trans ?_)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, rogersPitmanVectorAt_shift_sub_apply_zero,
    rogersPitmanVectorAt_shift_sub_apply_of_ne_zero ν V n u (by decide),
    rogersPitmanVectorAt_shift_sub_apply_of_ne_zero ν V n u (by decide : (2 : Fin 3) ≠ 0)]
  have hd : ν * (u : ℝ) ≤ ν := mul_le_of_le_one_right hν (by exact_mod_cast hu)
  have h0 := abs_apply_le_brownianUnitNorm (brownianShiftPath n (V 0)) hu
  have h1 := abs_apply_le_brownianUnitNorm (brownianShiftPath n (V 1)) hu
  have h2 := abs_apply_le_brownianUnitNorm (brownianShiftPath n (V 2)) hu
  have ha := abs_add_le (brownianShiftPath n (V 0) u) (ν * (u : ℝ))
  rw [abs_of_nonneg (mul_nonneg hν u.coe_nonneg)] at ha
  linarith

/-- Three-term AM--GM in the weak form `a b c ≤ a ^ 3 + b ^ 3 + c ^ 3` for nonnegative reals. -/
theorem mul_mul_le_pow_three_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a))),
    mul_nonneg (mul_nonneg ha hb) hc]

/-- Three-term AM--GM turns the exponential of a drift plus three oscillations into the sum of the
three triple-order exponentials, without any independence between the oscillations. -/
theorem exp_mul_add_sum_fin_three_le (θ ν ν₀ : ℝ) (hθ : 0 ≤ θ) (hν : ν ≤ ν₀)
    (x : Fin 3 → ℝ) :
    Real.exp (θ * (ν + ∑ i, x i)) ≤ Real.exp (θ * ν₀) * ∑ i, Real.exp (3 * θ * x i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hexp : ∀ y : ℝ, Real.exp (3 * θ * y) = Real.exp (θ * y) ^ 3 := fun y => by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp, hexp, hexp]
  conv_lhs => equals Real.exp (θ * ν) * (Real.exp (θ * x 0) * Real.exp (θ * x 1) * Real.exp (θ * x 2)) =>
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hν hθ))
    (mul_mul_le_pow_three_add (Real.exp_pos _).le (Real.exp_pos _).le (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
    (Real.exp_pos _).le

/-- The shifted unit-window exponential is a measurable function of the path. -/
theorem measurable_ofReal_exp_mul_brownianUnitNorm_shift (θ : ℝ) (n : ℝ≥0) :
    Measurable (fun p =>
      ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n p)))) := by
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (continuous_brownianUnitNorm.measurable.comp (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)))))

/-- Each coordinate path of the Wiener triple has the Brownian unit-increment exponential moment
bound. -/
theorem lintegral_wienerTriple_coordinate_unitIncrement_le (θ : ℝ) (hθ : 0 ≤ θ) (n : ℝ≥0)
    (i : Fin 3) :
    (∫⁻ V, ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n (V i))))
      ∂wienerTripleMeasure) ≤ brownianWindowExponentialConstant θ := by
  /- The unit-increment exponential estimate is uniform over every deterministic block start. -/
  have brownianUnitIncrement_exponential_moment_le :
      (∫⁻ p, ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n p))) ∂wienerPathMeasure) ≤
        brownianWindowExponentialConstant θ := by
    have hm : Measurable (fun p : BrownianPath =>
        ENNReal.ofReal (Real.exp (θ * brownianUnitNorm p))) := by
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul continuous_brownianUnitNorm.measurable))
    have hs : Measurable (brownianShiftPath n) :=
      continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id)
    have he := lintegral_map hm hs (μ := wienerPathMeasure)
    change _ =
      _ at he
    rw [brownianPath_deterministic_shift_map wienerPathMeasure wienerPathMeasure_isBrownian n] at he
    exact he.symm ▸ brownianUnitNorm_exponential_moment_le wienerPathMeasure wienerPathMeasure_isBrownian θ hθ
  refine le_of_eq_of_le (lintegral_map (measurable_ofReal_exp_mul_brownianUnitNorm_shift θ n) (measurable_pi_apply i)).symm ?_
  exact (brownianTriple_coordinatePath_hasLaw wienerPathMeasure i).map_eq ▸ brownianUnitIncrement_exponential_moment_le

/-- After any deterministic time, the unit-window oscillation of a negative conditioned entrance
path has exponential moments of every order, uniformly over bounded drifts. -/
theorem isNegativeConditionedBrownianLaw_unitIncrement_exp_le (θ ν₀ : ℝ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ ν : ℝ, ν ≤ ν₀ → ∀ Q : Measure BrownianPath,
      IsNegativeConditionedBrownianLaw ν Q → ∀ n : ℝ≥0,
        (∫⁻ p, ENNReal.ofReal (Real.exp (θ * brownianUnitNorm (brownianShiftPath n p))) ∂Q) ≤ C := by
  refine ⟨ENNReal.ofReal (Real.exp (θ * ν₀)) *
    (3 * brownianWindowExponentialConstant (3 * θ)), ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (by norm_num) (brownianWindowExponentialConstant_lt_top _))
  · intro ν hν Q hQ n
    have hQeq : Q = wienerTripleMeasure.map (negativeRogersPitmanPath ν) :=
      negativeConditionedBrownianLaw_eq_wiener ν hQ
    rw [hQeq, lintegral_map (measurable_ofReal_exp_mul_brownianUnitNorm_shift θ n)
      (measurable_negativeRogersPitmanPath ν)]
    trans ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3,
      ∫⁻ V, ENNReal.ofReal
        (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i))))
        ∂wienerTripleMeasure
    · have ofReal_exp_unitIncrement_negativeRogersPitmanPath_le (V : BrownianTriple) (n : ℝ≥0) :
          ENNReal.ofReal (Real.exp (θ * brownianUnitNorm
              (brownianShiftPath n (negativeRogersPitmanPath ν V)))) ≤
            ENNReal.ofReal (Real.exp (θ * ν₀)) * ∑ i : Fin 3,
              ENNReal.ofReal (Real.exp (3 * θ * brownianUnitNorm (brownianShiftPath n (V i)))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left
            (brownianUnitNorm_shift_negativeRogersPitmanPath_le ν hQ.1 V n) hθ)).trans ?_)
        exact exp_mul_add_sum_fin_three_le θ ν ν₀ hθ hν _
      refine le_of_le_of_eq (lintegral_mono (ofReal_exp_unitIncrement_negativeRogersPitmanPath_le · n)) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_finsetSum _ fun i _ =>
        (measurable_ofReal_exp_mul_brownianUnitNorm_shift _ n).comp
          (measurable_pi_apply i)
    refine le_of_le_of_eq (b := ENNReal.ofReal (Real.exp (θ * ν₀)) *
      ∑ i : Fin 3, brownianWindowExponentialConstant (3 * θ)) ?_ ?_
    · gcongr with i
      exact lintegral_wienerTriple_coordinate_unitIncrement_le _
        (mul_nonneg (by norm_num) hθ) n i
    simp

end DOZZ.Proofs
