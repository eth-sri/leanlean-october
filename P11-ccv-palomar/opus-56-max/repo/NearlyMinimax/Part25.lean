module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part05
public import NearlyMinimax.Part07
public import NearlyMinimax.Part12
public import NearlyMinimax.Part13
public import NearlyMinimax.Part15
public import NearlyMinimax.Part17
public import NearlyMinimax.Part18
public import NearlyMinimax.Part19
public import NearlyMinimax.Part20
public import NearlyMinimax.Part22
public import NearlyMinimax.Part23
public import NearlyMinimax.Part24

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
section
variable {J : Type*} [Fintype J] [LinearOrder J]

theorem historyMarkedPrior_integral_joint_measurable
    [MeasurableSpace E] [MeasurableSpace Z]
    (dependent : J → J → Prop) (Δ π)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation) (ham : Measurable activation)
    (G : ℝ × HistoryMarked dependent E × Z → ℝ) (hG : Measurable G) :
    Measurable fun z : ℝ × Z =>
      ∫ ω, G (z.1,(ω,z.2)) ∂historyMarkedPrior dependent Δ z.1 π activation := by
  let f : (ℝ × Z) × HistoryMarked dependent E → ℝ := fun z =>
    (ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) z.1.1 activation z.2)).toReal *
      G (z.1.1,(z.2,z.1.2))
  have hm : Measurable f :=
    (((by
      apply measurable_uncurry_of_continuous_of_measurable
        (u := fun t ω => historyMarkedDensity dependent (historyReferenceRho Δ) t activation ω)
      · intro ω
        exact continuous_iff_continuousAt.mpr fun t =>
          (historyMarkedDensity_hasDerivAt dependent (historyReferenceRho Δ) t activation ω).continuousAt
      · exact fun t => historyMarkedDensity_measurable dependent (historyReferenceRho Δ) t activation ham : Measurable fun z : ℝ × HistoryMarked dependent E =>
      historyMarkedDensity dependent (historyReferenceRho Δ) z.1 activation z.2)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.ennreal_toReal.mul
      (by fun_prop)
  have hi : Measurable fun z =>
      ∫ ω, f _ ∂historyMarkedReference dependent Δ π :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun z => ∫ ω, G (z.1,(ω,z.2))
      ∂historyMarkedPrior dependent Δ z.1 π activation) =
      fun z => ∫ ω, f (z,ω) ∂historyMarkedReference dependent Δ π := by
    funext z
    rw [historyMarkedPrior_eq_withDensity dependent Δ z.1 π activation ham,
      integral_withDensity_eq_integral_toReal_smul
        (historyMarkedDensity_measurable dependent _ z.1 activation ham).ennreal_ofReal
        (by simp)]
    rfl
  measurability

theorem highMarginalRawLikelihood_time_measurable [MeasurableSpace E]
    (dependent : J → J → Prop) (Δ π)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation) (ham : Measurable activation) (n a v η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : ℝ × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highMarginalRawLikelihood (historyMarkedPrior dependent Δ z.1 π activation)
        n a (v-η^2*z.1) p F z.2 :=
  historyMarkedPrior_integral_joint_measurable dependent Δ π activation ham _
    (highRawSampleLikelihood_time_measurable n a v η p F hp hF)

theorem highMarginalIndexScore_time_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm Δ π) [SFinite π] [SFinite (historyMarkedReference dependent Δ π)]
    (activation) (ham : Measurable activation) (n a v η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable fun z : ℝ × (Fin n → Covariate d) × (Fin n → Fin 3) =>
      highMarginalIndexScore dependent hsymm (historyMarkedPrior dependent Δ z.1 π activation)
        π activation n a (v-η^2*z.1) η p F z.2 :=
  (historyMarkedPrior_integral_joint_measurable dependent Δ π activation ham _
    (highHistoryLikelihoodDerivative_time_measurable dependent hsymm π activation ham n a v η p F hp hF)).div
    (highMarginalRawLikelihood_time_measurable dependent Δ π activation ham n a v η p F hp hF)

attribute [local irreducible] highMarginalIndexScore highMarginalRawLikelihood
  historyMarkedPrior highRawDensityMass massPowerNormalizer

theorem highMassPowerNormalizer_time_measurable [MeasurableSpace E]
    (dependent : J → J → Prop) (Δ π)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation) (ham : Measurable activation) (n)
    (p : HistoryMarked dependent E → Covariate d → ℝ) (hp : Measurable (Function.uncurry p)) :
    Measurable fun t => massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
      (fun ω => highRawDensityMass (p ω)) n := by
  unfold massPowerNormalizer
  have hG : Measurable fun z : ℝ × HistoryMarked dependent E × Unit =>
      highRawDensityMass _^n :=
    ((highRawDensityMass_joint_measurable p hp).pow_const n).comp (measurable_fst.comp measurable_snd)
  exact (historyMarkedPrior_integral_joint_measurable dependent Δ π activation ham _ hG).comp (show Measurable fun t => (t, ()) from
    measurable_id.prodMk measurable_const)
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

def highHistoryIndexTimeKernel [MeasurableSpace E]
    (dependent : J → J → Prop) (Δ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation : E → ℝ) (ham : Measurable activation) (n a v η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :=
  (Kernel.const ℝ (highSampleReference d n)).withDensity
    fun t z => ENNReal.ofReal
      (highMarginalRawLikelihood (historyMarkedPrior dependent Δ t π activation) n a (v-η^2*t) p F z /
        massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
          (fun ω => highRawDensityMass (p ω)) n)

instance highHistoryIndexTimeKernel_isSFinite {E : Type*} [MeasurableSpace E] {d : ℕ}
    (dependent : J → J → Prop) (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation : E → ℝ) (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    IsSFiniteKernel (highHistoryIndexTimeKernel dependent Δ π activation ham n a v η p F hp hF) := by
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (by simp)

def highHistoryRealTimeKernel [MeasurableSpace E]
    (dependent : J → J → Prop) (Δ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation : E → ℝ) (ham n a v η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF) :=
  (highHistoryIndexTimeKernel dependent Δ π activation ham n a v η p F hp hF).map (encodeDesignResponse a)

instance highHistoryRealTimeKernel_isSFinite {E : Type*} [MeasurableSpace E] {d : ℕ}
    (dependent : J → J → Prop) (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation : E → ℝ) (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    IsSFiniteKernel (highHistoryRealTimeKernel dependent Δ π activation ham n a v η p F hp hF) := by
  unfold highHistoryRealTimeKernel
  infer_instance

theorem highHistoryScoreEnergyProxy_measurable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm Δ π) [SFinite π] [SFinite (historyMarkedReference dependent Δ π)]
    (activation ham n a v η)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp hF) :
    Measurable fun t => ∫ z,
      highMarginalRealScore dependent hsymm (historyMarkedPrior dependent Δ t π activation)
        π activation n a (v-η^2*t) η p F z^2
      ∂highHistoryRealTimeKernel dependent Δ π activation ham n a v η p F hp hF t :=
  ((((highMarginalIndexScore_time_measurable dependent hsymm Δ π activation ham n a v η p F hp hF).comp
      (measurable_fst.prodMk ((decodeDesignResponse_measurable a).comp measurable_snd)))).pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
    (κ := highHistoryRealTimeKernel dependent Δ π activation ham n a v η p F hp hF).measurable

/-- Joint Borel dependence and a genuine energy bound imply the square-root
energy is interval integrable. -/
theorem intervalIntegrable_sqrt_of_measurable_bound (f)
    (hf : Measurable f) (T M) (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Icc 0 T, f t ≤ M) :
    IntervalIntegrable (fun t => Real.sqrt (f t)) volume 0 T := by
  apply intervalIntegrable_const (c := Real.sqrt M).mono_fun'
    (Real.continuous_sqrt.measurable.comp hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (by grind)

/-- The actual observed posterior Fisher-energy path is integrable on the
source time interval as a consequence of its uniform complete-likelihood
energy budget. No path-integrability premise is supplied. -/
theorem highHistoryScore_sqrt_energy_intervalIntegrable [MeasurableSpace E]
    [StandardBorelSpace E]
    (dependent : J → J → Prop) (hsymm Δ π) [IsProbabilityMeasure π]
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation) (ham : Measurable activation)
    (Ba) (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    (n a v η aRaw bRaw T M) (ha : 0 < a) (haRaw : 0 < aRaw) (hT : 0 ≤ T)
    (p F hp hF)
    (hprob : ∀ t ∈ Icc 0 T, IsProbabilityMeasure (historyMarkedPrior dependent Δ t π activation))
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ t ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v-η^2*t) y)
    (hE : ∀ t ∈ Icc 0 T, Integrable
      (fun z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3) =>
        highHistoryLikelihoodDerivative dependent hsymm π activation n a (v-η^2*t) η p F z.1 z.2^2 /
          highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2)
      ((historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n)))
    (hbudget : ∀ t ∈ Icc 0 T,
      (massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × (Fin n → Covariate d) × (Fin n → Fin 3),
          highHistoryLikelihoodDerivative dependent hsymm π activation n a (v-η^2*t) η p F z.1 z.2^2 /
            highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2
          ∂(historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n) ≤ M) :
    IntervalIntegrable (fun t => Real.sqrt (∫ z,
      highMarginalRealScore dependent hsymm (historyMarkedPrior dependent Δ t π activation)
        π activation n a (v-η^2*t) η p F z^2
      ∂highRealSampleKernel n a (v-η^2*t) p F hp hF ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ t π activation)
          (fun ω => highRawDensityMass (p ω)) n)) volume 0 T := by
  have highHistoryRealTimeKernel_eq_data (t) [IsProbabilityMeasure (historyMarkedPrior dependent Δ t π activation)] (ha : a ≠ 0) (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v-η^2*t) y) : highHistoryRealTimeKernel dependent Δ π activation ham n a v η p F hp hF t =
    highRealSampleKernel n a (v-η^2*t) p F hp hF ∘ₘ
      massPowerTilt (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n := by
    have highHistoryIndexTimeKernel_apply : highHistoryIndexTimeKernel dependent Δ π activation ham n a v η p F hp hF t =
      (highSampleReference d n).withDensity fun z => ENNReal.ofReal
        (highMarginalRawLikelihood (historyMarkedPrior dependent Δ t π activation)
          n a (v-η^2*t) p F z /
          massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
            (fun ω => highRawDensityMass (p ω)) n) := Kernel.withDensity_apply _ ((highMarginalRawLikelihood_time_measurable dependent Δ π activation ham n a v η p F hp hF).div
  ((highMassPowerNormalizer_time_measurable dependent Δ π activation ham n p hp).comp measurable_fst)).ennreal_ofReal t
    rw [highHistoryRealTimeKernel, Kernel.map_apply _ (encodeDesignResponse_measurable a),
      highHistoryIndexTimeKernel_apply, ← highMassTilt_index_marginal_density
        _ n a _ p F hp hF aRaw bRaw haRaw ha hraw hq,
      Measure.map_comp _ _ (encodeDesignResponse_measurable a)]
    rfl
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ z, (highMarginalRealScore dependent hsymm (historyMarkedPrior dependent Δ t π activation)
        π activation n a (v-η^2*t) η p F z)^2
        ∂highHistoryRealTimeKernel dependent Δ π activation ham n a v η p F hp hF t) ≤ M := by
    letI := hprob t ht
    exact highHistoryRealTimeKernel_eq_data
      t ha.ne' (by grind) ▸ (highMarginalRealScore_memLp_energy dependent hsymm
      _ π activation ham Ba hBa habound
      n a _ η aRaw bRaw ha haRaw p F hp hF hraw (by grind) (by fun_prop)).2.trans
      (by grind)
  apply (intervalIntegrable_sqrt_of_measurable_bound _
    (by simp [highHistoryScoreEnergyProxy_measurable])
    T M hT hb).congr
  intro t ht
  letI := hprob t (by grind)
  dsimp
  rw [highHistoryRealTimeKernel_eq_data
    t ha.ne' (by grind)]
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]
attribute [local irreducible] highMarginalRealScore highRealSampleKernel historyMarkedPrior
  massPowerTilt massPowerNormalizer highRawDensityMass

theorem historyMarkedPrior_original_minimax_path_bound
    (dependent : J → J → Prop) (hrefl : ∀ j, dependent j j)
    (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
    (π : Measure E) [IsProbabilityMeasure π] (activation : E → ℝ)
    (ham : Measurable activation) (hact : ∫ e, activation e ∂π = 0)
    (Ba T : ℝ) (hBa : 0 ≤ Ba) (hT : 0 ≤ T) (hab : ∀ e, |activation e| ≤ Ba)
    (hsmall : T * Ba / historyReferenceRho Δ ≤ 1 / (2 + 8 * (Δ : ℝ)^2))
    {d : ℕ} (C : ModelConstants d) (n : ℕ) (a v η aRaw bRaw M ε : ℝ)
    (ha : 0 < a) (haRaw : 0 < aRaw)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ t ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v-η^2*t) y)
    (hmass : ∀ t ∈ Icc 0 T,
      (historyMarkedPrior dependent Δ t π activation).map (fun ω => highRawDensityMass (p ω)) =
      (historyMarkedPrior dependent Δ 0 π activation).map (fun ω => highRawDensityMass (p ω)))
    (θ : ℝ → HistoryMarked dependent E → RegressionParameter d)
    (hθ : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), ∀ ω, θ t ω =
      normalizedDensityTernaryParameter (p ω) (F ω) a (v-η^2*t) hF.of_uncurry_left
        ha.ne' (fun x y => (hq t ht ω x y).le))
    (hV : ∀ t ∈ Icc 0 T, v-η^2*t ∈ Icc C.varianceLower (effectiveVarianceUpper C))
    (bad : ℝ → Set (HistoryMarked dependent E))
    (hbad : ∀ t ∈ Icc 0 T, MeasurableSet (bad t))
    (hlegal : ∀ t ∈ Icc 0 T, ∀ ω ∉ bad t, Admissible C (θ t ω))
    (hbadmass : ∀ t ∈ Icc 0 T,
      (massPowerTilt (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n).real (bad t) ≤ ε)
    (hE : ∀ t ∈ Icc 0 T, Integrable
      (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
        (highHistoryLikelihoodDerivative dependent hsymm π activation n a (v-η^2*t) η p F z.1 z.2)^2 /
          highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2)
      ((historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n)))
    (hbudget : ∀ t ∈ Icc 0 T,
      (massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
          (highHistoryLikelihoodDerivative dependent hsymm π activation n a (v-η^2*t) η p F z.1 z.2)^2 /
            highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2
          ∂(historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n) ≤ M) :
    let P (t : ℝ) := (highRealSampleKernel n a (v-η^2*t) p F hp hF) ∘ₘ
      massPowerTilt (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n
    let R (t : ℝ) := highMarginalRealScore dependent hsymm
      (historyMarkedPrior dependent Δ t π activation) π activation n a (v-η^2*t) η p F
    ENNReal.ofReal (η^4*T^2 /
      (2 + ∫ t in (0 : ℝ)..T, Real.sqrt (∫ z, (R t z)^2 ∂P t))^2 -
      (effectiveVarianceUpper C-C.varianceLower)^2*ε) ≤ minimaxRisk C n := by
  let ν t := historyMarkedPrior dependent Δ t π activation
  let σ t := massPowerTilt (ν t) (fun ω => highRawDensityMass (p ω)) n
  let L t := highRealSampleKernel n a (v-η^2*t) p F hp hF
  let R t := highMarginalRealScore dependent hsymm (ν t) π activation n a (v-η^2*t) η p F
  let _ := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  have hν t (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (ν t) := by
    exact historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels t Ba ht.1 hBa
      π activation (Integrable.of_bound ham.aestronglyMeasurable Ba
    (Eventually.of_forall fun e => hab e)) hact hab ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hBa)
        (historyReferenceRho_pos Δ).le).trans hsmall)
  have hσ t (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (σ t) := by
    let _ := hν t ht
    exact massPowerTilt_isProbability _ _ (highRawDensityMass_joint_measurable p hp)
      n aRaw bRaw haRaw fun ω => highRawDensityMass_mem_Icc _ hp.of_uncurry_left
        aRaw bRaw haRaw (Eventually.of_forall (hraw ω))
  have hL t (ht : t ∈ Icc 0 T) : IsMarkovKernel (L t) :=
    highRealSampleKernel_markov n a _ p F hp hF aRaw bRaw haRaw hraw ha.ne'
      (by grind)
  have hsample t (ht : t ∈ Icc 0 T) (ω) : L t ω = sampleLaw (θ t ω) n := by
    exact hθ t ht ω ▸ highRealSampleKernel_eq_sampleLaw n a _ p F hp hF aRaw bRaw haRaw hraw
      ha.ne' (by grind) ω
  have hvariance t (ht : t ∈ Icc 0 T) (ω) : (θ t ω).variance = v-η^2*t := by
    rw [hθ t ht ω]
    rfl
  have hB : 0 ≤ effectiveVarianceUpper C :=
    C.varianceLower_pos.le.trans (effective_variance_interval_nondegenerate C).le
  have hAC (S : BoundedEstimator C n) : AbsolutelyContinuousOnInterval
      (fun t => ∫ z, S.val.val z ∂(L t ∘ₘ σ t)) 0 T :=
    historyMarkedPrior_dataMean_absolutelyContinuous dependent hrefl hsymm Δ hΔ hlabels
      T Ba hBa π activation ham hact hab hsmall n a v η aRaw bRaw ha haRaw p F hp hF hraw
      (by grind) hmass S.val.val S.val.property
      (effectiveVarianceUpper C) hB (fun z => by
        rw [abs_of_nonneg (C.varianceLower_pos.le.trans (by grind))]
        grind) hT
  have hd (S : BoundedEstimator C n) : ∀ᵐ t ∂volume, t ∈ Icc 0 T →
      HasDerivAt (fun u => ∫ z, S.val.val z ∂highRealSampleKernel n a (v - η^2*u) p F hp hF ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n)
        (∫ z, S.val.val z * highMarginalRealScore dependent hsymm
          (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
          ∂highRealSampleKernel n a (v - η^2*t) p F hp hF ∘ₘ
            massPowerTilt (historyMarkedPrior dependent Δ t π activation)
              (fun ω => highRawDensityMass (p ω)) n) t :=
    by
      have h0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by simp [ae_iff]
      have hT : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
      filter_upwards [h0, hT] with t ht0 htT
      intro ht
      exact historyMarkedPrior_dataMean_score_hasDerivAt dependent hrefl hsymm Δ hΔ hlabels
        T Ba hBa π activation ham hact hab hsmall n a v η aRaw bRaw ha haRaw p F hp hF
        hraw hq hmass S.val.val S.val.property (effectiveVarianceUpper C) hB ((fun z => by
            rw [abs_of_nonneg (C.varianceLower_pos.le.trans (by grind))]
            grind)) t (by grind) (by grind)
  have hh := paper_score_to_risk C σ L θ _ R T ε hT hσ hL hsample hvariance
    hV bad hbad hlegal hbadmass (Eventually.of_forall fun t ht => by
      let _ := hν t ht
      exact (highMarginalRealScore_memLp_energy dependent hsymm _ π activation ham
        Ba hBa hab n a _ η aRaw bRaw ha haRaw p F hp hF hraw (by grind) (by fun_prop)).1) (historyMarkedPrior_dataScore_centered_ae dependent hrefl hsymm Δ hΔ hlabels
    T Ba hBa π activation ham hact hab hsmall n a v η aRaw bRaw ha haRaw p F hp hF hraw hq hmass) hAC hd (highHistoryScore_sqrt_energy_intervalIntegrable dependent hsymm Δ π activation ham
    Ba hBa hab n a v η aRaw bRaw T M ha haRaw hT p F hp hF hν hraw hq hE hbudget)
  grind
end

section
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

def highNormalizedParameterPath (T) (hT : 0 ≤ T) (a v η ha)
    (p F : Ω → Covariate d → ℝ) (hF : Measurable (Function.uncurry F))
    (hq : ∀ t ∈ Icc 0 T, ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v-η^2*t) y)
    (t ω) :=
  if ht : t ∈ Icc 0 T then
    normalizedDensityTernaryParameter (p ω) _ a _ hF.of_uncurry_left ha (hq t ht ω)
  else
    normalizedDensityTernaryParameter (p ω) (F ω) a v hF.of_uncurry_left ha
      fun x y => by simpa using hq 0 ⟨le_rfl,hT⟩ ω x y

end

/-- The upper display uses the sum of the lower logarithmic power and `Gamma`. -/
def paperUpperScale (C : ModelConstants d) (n : ℕ) :=
  n ^ (-rateExponent C.smoothness d) *
    Real.exp (-stretchConstant C.smoothness d (paperTau C) * Real.sqrt (Real.log n)) *
    Real.log n ^ (lowerLogPower C.smoothness d + paperLogGap C)

theorem paperRiskScale_eq_rateScale (C : ModelConstants d)
    {n } (hn : 2 ≤ n) :
    paperRiskScale C n = rateScale (rateExponent C.smoothness d)
      (stretchConstant C.smoothness d (paperTau C))
      (lowerLogPower C.smoothness d) n := (rateScale_eq_rpow _ _ _ (by exact_mod_cast by omega)).symm

theorem paperUpperScale_eq_rateScale (C : ModelConstants d)
    {n } (hn : 2 ≤ n) :
    paperUpperScale C n = rateScale (rateExponent C.smoothness d)
      (stretchConstant C.smoothness d (paperTau C))
      (lowerLogPower C.smoothness d + paperLogGap C) n := (rateScale_eq_rpow _ _ _ (by exact_mod_cast by omega)).symm

theorem paperRiskScale_pos (C : ModelConstants d) {n } (hn : 2 ≤ n) :
    0 < paperRiskScale C n := paperRiskScale_eq_rateScale C hn ▸ rateScale_pos _ _ _ _

/-- `thm:main` / `thm:bracket`, with the stated logarithmic gap. -/
def MainBracketClaim (C : ModelConstants d) :=
  highSmoothnessRegime C →
    ∃ c A, 0 < c ∧ 0 < A ∧ ∃ n₀, 2 ≤ n₀ ∧
      ∀ (U) (n), n₀ ≤ n →
        ENNReal.ofReal (c * paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n ∧
        minimaxRMS (C.withDomain U) n ≤
          ENNReal.ofReal (A * paperRiskScale C n * Real.log n ^ paperLogGap C)

/-- The separate refined upper bound `thm:upper-sharp`. -/
def UpperSharpClaim (C : ModelConstants d) :=
  highSmoothnessRegime C →
    ∃ A, 0 < A ∧ ∃ n₀, 2 ≤ n₀ ∧
      ∀ (U) (n), n₀ ≤ n →
        minimaxRMS (C.withDomain U) n ≤ ENNReal.ofReal (A * paperUpperScale C n)

/-- The separate lower bound `thm:lower`. -/
def LowerSharpClaim (C : ModelConstants d) :=
  highSmoothnessRegime C →
    ∃ c, 0 < c ∧ ∃ n₀, 2 ≤ n₀ ∧
      ∀ (U) (n), n₀ ≤ n →
        ENNReal.ofReal (c * paperRiskScale C n) ≤ minimaxRMS (C.withDomain U) n

/-- `thm:main2`, the exact low-smoothness bracket for every `n≥1`. -/
def LowSmoothnessClaim (C : ModelConstants d) :=
  C.smoothness ≤ 1 → ∃ A, 0 < A ∧ ∀ n, 1 ≤ n →
    ENNReal.ofReal (A⁻¹ * lowSmoothnessScale C.smoothness d n) ≤ minimaxRMS C n ∧
    minimaxRMS C n ≤ ENNReal.ofReal (A * lowSmoothnessScale C.smoothness d n)

/-- `thm:parametric`, with its stated `s>1` hypothesis. -/
def ParametricClaim (C : ModelConstants d) :=
  1 < C.smoothness → d ≤ 4 * C.smoothness →
    ∃ A, 0 < A ∧ ∀ n : ℕ, 1 ≤ n →
      ENNReal.ofReal (A⁻¹ * n ^ (-(1 / 2 : ℝ))) ≤ minimaxRMS C n ∧
      minimaxRMS C n ≤ ENNReal.ofReal (A * n ^ (-(1 / 2 : ℝ)))

theorem paperUpperScale_eq (C : ModelConstants d) {n } (hn : 2 ≤ n) :
    paperUpperScale C n = paperRiskScale C n * Real.log n ^ paperLogGap C := by
  unfold paperUpperScale paperRiskScale
  rw [Real.rpow_add (Real.log_pos (by exact_mod_cast by omega))]
  ring

/-- Pure assembly: this theorem assumes BOTH statistical claims. -/
theorem mainBracketClaim_of_separate_bounds (C : ModelConstants d)
    (hupper : UpperSharpClaim C) (hlower : LowerSharpClaim C) : MainBracketClaim C := by
  intro hreg
  obtain ⟨A, hA, nU, hnU, hu⟩ := hupper hreg
  obtain ⟨c, hc, nL, hnL, hl⟩ := hlower hreg
  use c, A, hc, hA, max nL nU, by omega
  grind [paperUpperScale_eq]

/-- Finiteness needed before translating extended-valued risk to a real number. -/
theorem minimaxRMS_finite (C : ModelConstants d) (n) :
    minimaxRMS C n < ∞ := ENNReal.rpow_lt_top_of_nonneg (by simp)
    (ne_of_lt ((by
      apply lt_of_le_of_lt (minimaxRisk_le_worstCaseRisk C
        (constantEstimator d n C.varianceLower))
      apply lt_of_le_of_lt (iSup_le fun (θ : {θ : RegressionParameter d // Admissible C θ}) =>
        constantEstimator_risk_bound C θ.val θ.property)
      simp)))

/-- A claimed statistical bracket gives the explicit REAL rate-bracket hypothesis
used by the already-proved analytic corollaries. -/
theorem hasNatRateBracket_of_mainBracketClaim (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hmain : MainBracketClaim C) :
    HasNatRateBracket (fun n => (minimaxRMS C n).toReal)
      (rateExponent C.smoothness d) (stretchConstant C.smoothness d (paperTau C))
      (lowerLogPower C.smoothness d) (paperLogGap C) := by
  obtain ⟨c, A, hc, hA, n₀, hn₀, hbound⟩ := hmain hreg
  use c, A, hc, hA
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hb := hbound C.originalDomain n hn
  have withDomain_original : C.withDomain C.originalDomain = C := rfl
  rw [withDomain_original] at hb
  have hn2 := hn₀.trans hn
  have hlo := ENNReal.toReal_mono (ne_of_lt (minimaxRMS_finite C n)) hb.1
  have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.2
  rw [ENNReal.toReal_ofReal (mul_pos hc (paperRiskScale_pos C hn2)).le] at hlo
  have paperUpperScale_eq : paperUpperScale C n = paperRiskScale C n * Real.log n ^ paperLogGap C := by
    unfold paperUpperScale paperRiskScale
    rw [Real.rpow_add (Real.log_pos (by exact_mod_cast by omega))]
    ring
  rw [ENNReal.toReal_ofReal (by
    rw [mul_assoc, ← paperUpperScale_eq]
    exact (mul_pos hA ((paperUpperScale_eq_rateScale C hn2 ▸ rateScale_pos _ _ _ _))).le), mul_assoc, ← paperUpperScale_eq] at hhi
  grind [paperRiskScale_eq_rateScale, paperUpperScale_eq_rateScale]

/-- Conditional exponent limit; it does not establish the assumed main bracket. -/
theorem paper_exponent_limit_of_mainBracketClaim (C : ModelConstants d)
    (hreg : highSmoothnessRegime C) (hmain : MainBracketClaim C) :
    Tendsto (fun n => -Real.log (minimaxRMS C n).toReal / Real.log n)
      atTop (𝓝 (rateExponent C.smoothness d)) :=
  exponent_limit_nat_of_rateBracket (hasNatRateBracket_of_mainBracketClaim C hreg hmain)

section
attribute [local instance] Classical.propDecidable
section
open scoped ContDiff
/-- Uniform original-model legality for actual complete-row canonical histories.
The coefficient radius and ternary amplitude cutoff precede `∀ U`, exactly
as required by the high-smoothness theorem in the manuscript. -/
theorem highUnionSource_original_model_uniform (C)
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr η0, 1 ≤ Cfr ∧ 0 < η0 ∧
      ∀ U,
      ∀ k F, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)), 4 ≤ k →
      ∀ (I) (_ : Fintype I) (E) (_ : (i : I) → MeasurableSpace (E i))
        (_ : (i : I) → StandardBorelSpace (E i))
        (R : HighUnionRowData d k F I E) (M),
      HighUnionSourceGuards C M Cfr R →
      ∀ cf, 0 ≤ cf → highWindowHolderConstant C * cf ≤ C.holderBound →
        cf * k^(-C.smoothness) ≤ η0 →
      ∀ cm, 0 ≤ cm → cm ≤ 1/C.densityUpper →
      ∀ h,
        |highUnionSourceMass C R h-1| ≤ cm/M →
      ∀ V, |V-Q.v| ≤ Q.ρ →
      let p := highUnionSourceDensity C R h
      let f := highUnionSourceRegression C R (cf * k^(-C.smoothness)) h
      ∃ hq,
        Admissible (C.withDomain U) (normalizedDensityTernaryParameter p f Q.a V
          (highFrameField_contDiff d k _ _).continuous.measurable Q.a_pos.ne' hq) := by
  obtain ⟨Cfr, hCfr, hbound⟩ := highFrameField_original_model_bounds C
  obtain ⟨η0, hη0, hguard⟩ := highFrame_ternary_amplitude_guards Q
  use Cfr, η0, hCfr, hη0
  intro U k F hk0 horder hk I hI E hE hEB R M G cf hcf hcfH hη cm hcm hcmU h hmass V hV
  let η := cf * k^(-C.smoothness)
  let P := fun j => highFramePolynomial ((highUnionSourceState C R h).2 j)
  let f := highFrameField d k η P
  let p := highUnionSourceDensity C R h
  have hP (j) : frameCoefficientL1 (P j) ≤ Cfr⁻¹ :=
    (highFramePolynomial_coefficientL1_le _).trans (highUnionSourceState_coefficient_ball C R G h j)
  have hη0' : 0 ≤ η := by positivity
  have hvalue := hbound k hk0 hk cf hcf P hP
  have hf x : |f x| ≤ Q.ρ :=
    by grind
  have hlegal x := Q.legal _ V (hf x) hV
  have hq : ∀ x y, 0 ≤ ternaryMass Q.a (f x) V y :=
    fun x y => Q.c_pos.le.trans (by grind)
  use hq
  have hF := highFrameField_contDiff d k η P
  have hp : Measurable p :=
    (highUnionSourceDensity_joint_measurable C R G).comp (measurable_const.prodMk measurable_id)
  have hraw : ∀ᵐ x ∂cubeVolume d,
      C.densityLower+1/M ≤ p x ∧ p x ≤ C.densityUpper-1/M :=
    Filter.Eventually.of_forall fun x => highUnionSourceDensity_interval C R G h x
  have hM := (highCenterResolution_guards C M G.resolution).1
  have hM0 : 0 < M := by linarith
  refine ⟨highNormalizedDensity_measurable p hp, hF.continuous.measurable,
    highNormalizedDensity_bounds C M cm hM hcm hcmU p hraw hmass,
    highNormalizedDensity_normalized p ((by
      have hfin : IsFiniteMeasure (cubeVolume d) := by
        constructor
        rw [cubeVolume_univ]
        simp
      exact (integrable_const C.densityUpper).mono' hp.aestronglyMeasurable (by
        filter_upwards [hraw] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [C.densityLower_pos, one_div_pos.mpr hM0])]
        linarith [one_div_pos.mpr hM0]))) (by
    filter_upwards [hraw] with x hx
    change 0 ≤ p x
    linarith [C.densityLower_pos, one_div_pos.mpr hM0]) (lt_of_lt_of_le (by norm_num)
    (high_raw_mass_lower C M cm _ hM hcm hcmU hmass)), ?_,
    (hlegal 0).1.le, (hlegal 0).2.1.le, ?_⟩
  · use f, fun _ _ => rfl, (hF.of_le (by simp)).contDiffOn
    exact (hvalue.2.2.2 U.carrier).trans (ENNReal.ofReal_le_ofReal hcfH)
  · apply Filter.Eventually.of_forall
    intro x
    use ternary_error_integrable Q.a V f hF.continuous.measurable x _,
      ternary_error_integrable Q.a V f hF.continuous.measurable x _,
      ternary_error_integrable Q.a V f hF.continuous.measurable x _,
      ternary_error_mean Q.a V f hF.continuous.measurable x Q.a_pos.ne' (hq x),
      ternary_error_variance Q.a V f hF.continuous.measurable x Q.a_pos.ne' (hq x)
    exact (ternary_error_fourth Q.a V f hF.continuous.measurable x Q.a_pos.ne' (hq x)).trans_le
      (by simpa [ternary_fourth_central_moment _ _ _ Q.a_pos.ne', ModelConstants.withDomain] using (hlegal x).2.2.2)
end

/-- A larger frame constant imposes a smaller coefficient ball, and therefore
supplies every primitive guard for a smaller admissible frame constant. -/
theorem HighUnionSourceGuards.mono_frame [Fintype I]
     [∀ i, MeasurableSpace (E i)]
      {R : HighUnionRowData d k F I E}
    (G : HighUnionSourceGuards C M Cfr R) (hfr : 1 ≤ Cfr') (hle : Cfr' ≤ Cfr) :
    HighUnionSourceGuards C M Cfr' R := by
  refine { G with frame := hfr, vector_ball := ?_ }
  intro i e
  exact (G.vector_ball i e).trans (by gcongr)

/-- The actual full-union polynomial regression gives a fixed strictly
positive ternary mass floor on all raw states, without a mass-good premise.
Thus mass-exceptional states still carry a genuine probability experiment. -/
theorem highUnionSource_ternary_floor_uniform (C)
    (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr η0, 1 ≤ Cfr ∧ 0 < η0 ∧
      ∀ k F, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)), 4 ≤ k →
      ∀ (I) (_ : Fintype I) (E) (_ : (i : I) → MeasurableSpace (E i))
        (R : HighUnionRowData d k F I E) (M),
      HighUnionSourceGuards C M Cfr R →
      ∀ cf, 0 ≤ cf → cf * (k : ℝ)^(-C.smoothness) ≤ η0 →
      ∀ h,
      ∀ V, |V-Q.v| ≤ Q.ρ →
      ∀ x y, Q.c ≤ ternaryMass Q.a
        (highUnionSourceRegression C R (cf * k^(-C.smoothness)) h x) V y := by
  obtain ⟨Cfr,hCfr,hbound⟩ := highFrameField_original_model_bounds C
  obtain ⟨η0,hη0,hguard⟩ := highFrame_ternary_amplitude_guards Q
  use Cfr,η0,hCfr,hη0
  intro k F hk0 horder hk I hI E hE R M G cf hcf hη h V hV x y
  have hP (j) :=
    (highFramePolynomial_coefficientL1_le _).trans (highUnionSourceState_coefficient_ball C R G h j)
  have hηn : 0 ≤ cf * k^(-C.smoothness) := by positivity
  have hv := (hbound k hk0 hk cf hcf (fun j => highFramePolynomial ((highUnionSourceState C R h).2 j)) hP).1 x
  exact (Q.legal _ V (hv.trans (by grind)) hV).2.2.1 y

end

theorem LowSmoothnessTernaryConstants.effective_interval
     (Q : LowSmoothnessTernaryConstants C)
     (hV : |V-Q.v| ≤ Q.ρ) : V ∈ Icc C.varianceLower (effectiveVarianceUpper C) := by
  have h := Q.legal 0 V (by grind) hV
  have hp' := by simpa [ternaryMass] using Q.c_pos.trans_le (h.2.2.1 1)
  obtain ⟨θ,hθ,hθV⟩ := uniformZeroParameter_admissible C Q.a V Q.a_pos h.1.le h.2.1.le ((div_lt_one (sq_pos_of_pos Q.a_pos)).mp (by linarith)) (by
    have hf := h.2.2.2
    rw [ternary_fourth_central_moment Q.a 0 V Q.a_pos.ne'] at hf
    linarith)
  simpa [hθV,effectiveVarianceUpper] using admissible_variance_effective_interval C θ hθ

theorem intervalIntegral_sqrt_energy_le (f : ℝ → ℝ) (T M) (hT : 0 ≤ T)
    (hi : IntervalIntegrable (fun t => Real.sqrt (f t)) volume 0 T)
    (hbound : ∀ t ∈ Icc 0 T, f t ≤ M) :
    ∫ t in 0..T, Real.sqrt (f t) ≤ T * Real.sqrt M := by
  have h := intervalIntegral.integral_mono_on hT hi
    (by simp)
    fun t ht => Real.sqrt_le_sqrt (hbound t ht)
  simp_all

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] highUnionSourceDensity highUnionSourceRegression highUnionSourceState
  historyMarkedPrior massPowerNormalizer highRawDensityMass highMarginalRealScore highRealSampleKernel
abbrev HighCompleteSourceHistory (C : ModelConstants d) (k D M q)
    [NeZero k] [LinearOrder (HighWindowLabels d k)] (Cfr lam ell N mu) :=
  HistoryMarked (fun i j => j ∈ highNeighborLabels d k i)
    (HighUnionMark (SourceRowMark d D M q (C.densityLower+1/M)
      (C.densityUpper-1/M) Cfr lam ell N mu))
end

end

def highPathConstant (Δ rho eta0) :=
  min 1 (min (historyReferenceRho Δ / (2 + 8 * Δ ^ 2)) (rho / eta0 ^ 2))

theorem highPathConstant_pos (Δ) (hrho : 0 < rho)
    (heta0 : 0 < eta0) : 0 < highPathConstant Δ rho eta0 := lt_min (by norm_num) (lt_min
    (div_pos (historyReferenceRho_pos Δ) (by positivity)) (by positivity))

theorem highPath_variance_budget (Δ)
    (hrho : 0 < rho) (heta0 : 0 < eta0) (hB : 0 ≤ B) (hI : 0 ≤ I)
    (heta : 0 ≤ eta) (hetaU : eta ≤ eta0) :
    eta ^ 2 * localScorePathLength (highPathConstant Δ rho eta0) B I ≤ rho := by
  have hc := highPathConstant_pos Δ hrho heta0
  have hlen : localScorePathLength (highPathConstant Δ rho eta0) B I ≤ (highPathConstant Δ rho eta0) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have he2 : eta ^ 2 ≤ eta0 ^ 2 := by gcongr
  have hcb : highPathConstant Δ rho eta0 ≤ rho / eta0 ^ 2 :=
    (min_le_right _ _).trans (by simp)
  have hbudget := (le_div_iff₀ (by positivity)).mp hcb
  nlinarith

theorem score_cost_scaled_numeric (hc : 0 < c)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hscore0 : 0 ≤ score)
    (hscore : score ≤ localScorePathLength c B I * I)
    (hK : 1 ≤ K) (hE : 0 ≤ E) (hIE : I ^ 2 = K * E) :
    c ^ 2 / (3 * K * (2 + c) ^ 2) * eta ^ 4 / (1 + B ^ 2 + E) ≤
      eta ^ 4 * localScorePathLength c B I ^ 2 / (2 + score) ^ 2 := by
  have hden : 1 + B ^ 2 + I ^ 2 ≤ K * (1 + B ^ 2 + E) := by
    nlinarith
  apply le_trans _ (score_cost_numeric (η := eta) hc hB hI hscore0 hscore)
  convert div_le_div_of_nonneg_left
    (by positivity : 0 ≤ c ^ 2 / (3 * (2 + c) ^ 2) * eta ^ 4)
    (by positivity) hden using 1 <;> field_simp <;> ring

section
attribute [local instance] Classical.propDecidable
section
attribute [local irreducible] sourceRowData highRowTotalMass
def completeSourceSaddleRows (C : ModelConstants d)
    (q Cfr lam Cω x) :=
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  completeSourceRows C (lowerSaddleGrid d m theta Cω x)
    (lowerSaddleD d m x) (lowerSaddleM m x) q Cfr lam
    (lowerAliasCutoff C.smoothness d m theta Cω
      (densityIntervalExponent C.densityLower C.densityUpper+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x)
    (lowerSaddleN C.smoothness d m theta Cω
      (shrunkDensityExponent C.densityLower C.densityUpper) x)
    (lowerSaddleMu d m theta Cω x)

def completeSourceSaddleActivity (C : ModelConstants d)
    (q Cfr lam Cω x) :=
  highRowTotalMass (completeSourceSaddleRows C q Cfr lam Cω x).rowMass/highCenterMix C

def completeSourceSaddleActivityConstant (C : ModelConstants d)
    (q Cfr lam) :=
  sourceSaddleActivityConstant d q C.densityLower C.densityUpper Cfr lam/highCenterMix C

theorem completeSourceSaddleActivityConstant_pos (C : ModelConstants d)
    (q Cfr lam) : 0 < completeSourceSaddleActivityConstant C q Cfr lam := div_pos (sourceSaddleActivityConstant_positive d q _ _ _ _ C.densityLower_pos
    (C.densityLower_lt_one.trans C.one_lt_densityUpper)) (highCenterMix_mem C).1

/-- The row-budget constant includes the balancing reference factor exactly. -/
theorem completeSourceSaddleActivity_eventually_bound [NeZero d]
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4*C.smoothness < d)
    (q Cfr lam Cω) :
    ∀ᶠ x : ℝ in atTop,
      completeSourceSaddleActivity C q Cfr lam Cω x ≤
        completeSourceSaddleActivityConstant C q Cfr lam *
          lowerSaddleActivity C.smoothness d (highCompleteSourceSaddleCoefficient C)
            (highCompleteSourceSaddleTheta C) Cω
              (shrunkDensityExponent C.densityLower C.densityUpper) x := by
  filter_upwards [sourceSaddleTotalMass_eventually_bound d q C.smoothness
    C.densityLower C.densityUpper Cfr lam Cω hs hd C.densityLower_pos
    (C.densityLower_lt_one.trans C.one_lt_densityUpper)] with x hx
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let M := lowerSaddleM m x
  let k := lowerSaddleGrid d m theta Cω x
  have hmass : highRowTotalMass (completeSourceSaddleRows C q Cfr lam Cω x).rowMass =
      sourceSaddleTotalMass d k q C.smoothness C.densityLower C.densityUpper Cfr lam Cω x := by
    let F : ℝ×ℝ → ℝ := fun z =>
      highRowTotalMass (sourceRowData d k (lowerSaddleD d m x) M q z.1 z.2 Cfr lam (lowerAliasCutoff C.smoothness d m theta Cω
    (densityIntervalExponent C.densityLower C.densityUpper+1)
    (shrunkDensityExponent C.densityLower C.densityUpper) x) (lowerSaddleN C.smoothness d m theta Cω
    (shrunkDensityExponent C.densityLower C.densityUpper) x) (lowerSaddleMu d m theta Cω x)).rowMass
    have h : F (C.densityLower+1/M,C.densityUpper-1/M)=F (C.densityLower+(M:ℝ)⁻¹,C.densityUpper-(M:ℝ)⁻¹) := by grind
    exact h
  apply (div_le_div_of_nonneg_right (hmass.trans_le (hx k)) (highCenterMix_mem C).1.le).trans_eq
  grind [completeSourceSaddleActivityConstant, lowerSaddleActivity, highCompleteSourceSaddleCoefficient, highCompleteSourceSaddleTheta]

/-- The source's physical amplitude is exactly the rounded saddle amplitude. -/
theorem completeSourceSaddle_eta_eq (C : ModelConstants d) (Cω cf x) :
    cf*lowerSaddleGrid d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω x^(-C.smoothness) =
      lowerSaddleEta C.smoothness d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω cf x := by
  unfold lowerSaddleEta lowerSaddleH
  rw [Real.inv_rpow (by simp),
    Real.rpow_neg (by simp)]

/-- Fixed positive amplitudes and mass tolerances satisfying the original model budgets. -/
theorem completeSourceSaddle_numeric_constants (C : ModelConstants d) :
    ∃ cf cm, 0 < cf ∧ highWindowHolderConstant C*cf ≤ C.holderBound ∧
      0 < cm ∧ cm ≤ 1/C.densityUpper := by
  have highWindowHolderConstant_pos : 0 < highWindowHolderConstant C := by
    unfold highWindowHolderConstant
    positivity
  refine ⟨C.holderBound/highWindowHolderConstant C,1/C.densityUpper,div_pos C.holderBound_pos (highWindowHolderConstant_pos),?_,
    one_div_pos.mpr (lt_trans zero_lt_one C.one_lt_densityUpper),le_rfl⟩
  rw [mul_div_cancel₀ _ (highWindowHolderConstant_pos).ne']

/-- All elementary source, amplitude and mass guards hold at the actual
rounded grid, for constants fixed independently of the extension domain. -/
theorem eventually_completeSourceSaddle_parameters [NeZero d]
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4*C.smoothness < d)
     (_hcf : 0 < cf) (heta0 : 0 < eta0) (hcm : 0 < cm) (Cω) :
    ∀ᶠ x : ℝ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let k := lowerSaddleGrid d m theta Cω x
      let M := lowerSaddleM m x
      let D := lowerSaddleD d m x
      let N := lowerSaddleN C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) x
      let ell := lowerAliasCutoff C.smoothness d m theta Cω
        (densityIntervalExponent C.densityLower C.densityUpper+1)
        (shrunkDensityExponent C.densityLower C.densityUpper) x
      4 ≤ k ∧ 3 ≤ D ∧ highCenterResolutionThreshold C ≤ M ∧
      0 < ell ∧ ell < N ∧ cf*(k : ℝ)^(-C.smoothness) ≤ eta0 ∧
      8*highHistoryMassParameter d k C.densityLower C.densityUpper*x ≤ cm/M ∧
      1 ≤ lowerSaddleActivity C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) x := by
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let tau := densityIntervalExponent C.densityLower C.densityUpper
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  have htau : 0 < tau := densityIntervalExponent_pos C.densityLower_pos hab
  have hm : 0 < m := lowerSaddleCoefficient_pos hs hd htau
  have htheta : 0 < theta := lowerSaddleTheta_pos hs hd htau
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨Ctau,_,hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
  filter_upwards [(tendsto_natCast_atTop_iff.mp (lowerSaddleGrid_tendsto_atTop hd0 hm htheta Cω)).eventually (eventually_ge_atTop 4),
    (lowerSaddleM_tendsto_atTop hm).eventually
      (eventually_ge_atTop (max (highCenterResolutionThreshold C) 3)),
    (lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol Cω).eventually
      (eventually_ge_atTop 1),
    (lowerSaddleEta_tends_zero C.smoothness_pos hd0 hm htheta Cω cf).eventually
      (gt_mem_nhds heta0),
    eventually_highHistoryMass_saddle_guard (NeZero.pos d) hm htheta hcm Cω
      C.densityLower C.densityUpper hab,(lowerSaddleM_nat_tendsto_atTop hm).eventually hcontrol] with x hk hM hN heta heps htauMx
  have hM3 : (3 : ℝ) ≤ lowerSaddleM m x := by grind
  have hD : 3 ≤ lowerSaddleD d m x := by
    have hceil := Nat.le_ceil ((d+8)/4*(lowerSaddleM m x : ℝ))
    have hDr : (3 : ℝ) ≤ lowerSaddleD d m x := by
      unfold lowerSaddleD at ⊢
      nlinarith
    simp_all
  have hDpos : (0 : ℝ) < lowerSaddleD d m x := by positivity
  have hcut : Real.exp (-(tau+1)*lowerSaddleD d m x) < 1 := by
    apply Real.exp_lt_one_iff.mpr
    nlinarith
  have hell : 0 < lowerAliasCutoff C.smoothness d m theta Cω (tau+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    unfold lowerAliasCutoff
    positivity
  have hellN : lowerAliasCutoff C.smoothness d m theta Cω (tau+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) x <
      lowerSaddleN C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    simpa [lowerAliasCutoff] using mul_lt_mul_of_pos_left hcut (lowerSaddleN_positive _ _ _ _ _ _ _)
  have hB : 1 ≤ lowerSaddleActivity C.smoothness d m theta Cω
      (shrunkDensityExponent C.densityLower C.densityUpper) x := by
    have hexp : 1 ≤ Real.exp (shrunkDensityExponent C.densityLower C.densityUpper
        (lowerSaddleM m x)*lowerSaddleM m x) := by
      simpa using mul_nonneg (htau.le.trans htauMx.1) (Nat.cast_nonneg _)
    unfold lowerSaddleActivity
    nlinarith
  grind [completeSourceSaddle_eta_eq]
end

def ordinaryFineAliasSaddleCoefficient (s) (d : ℕ) (ad bd) :=
  lowerSaddleCoefficient s d (densityIntervalExponent ad bd)

def ordinaryFineAliasSaddleTheta (s) (d : ℕ) (ad bd) :=
  lowerSaddleTheta s d (densityIntervalExponent ad bd)

def ordinaryFineAliasSaddleTargetBound (s) (d : ℕ) (ad bd) :=
  lowerAliasFineTargetBound d (ordinaryFineAliasSaddleTheta s d ad bd) (densityIntervalExponent ad bd+1)

def ordinaryFineAliasSaddleTailPrefactor (s d q ad bd C a rho) :=
  ordinaryAliasFamilySpatialPrefactor d q (ordinaryFineAliasSaddleTargetBound s d ad bd)
    ad bd (densityIntervalExponent ad bd+1) C a rho

def ordinaryFineAliasSaddleTailExponent (s d ad bd) :=
  lowerAliasSpatialFixedL d (ordinaryFineAliasSaddleTheta s d ad bd) (densityIntervalExponent ad bd+1)

/-- Chosen once before the sample size, observation count, frame degree or
any nuisance tuple. -/
def ordinaryFineAliasFactorialConstant (s d q ad bd C a rho Csharp) :=
  aliasTailConstant (ordinaryFineAliasSaddleTailPrefactor s d q ad bd C a rho)
    Csharp (ordinaryAliasSpatialResponseBase d bd) (ordinaryFineAliasSaddleTailExponent s d ad bd)

def ordinaryFineAliasSaddleGeometryEnvelope (s d q ad bd Cw cf C a rho x n F) (U : Fin n → Covariate d) :=
  let m := ordinaryFineAliasSaddleCoefficient s d ad bd
  let theta := ordinaryFineAliasSaddleTheta s d ad bd
  let c0 := densityIntervalExponent ad bd+1
  let M := lowerSaddleM m x
  let D := lowerSaddleD d m x
  let N := lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x
  let mu := lowerSaddleMu d m theta Cw x
  let L := lowerAliasCutoff s d m theta Cw c0 (shrunkDensityExponent ad bd) x
  let R := ordinaryFineAliasSaddleTargetBound s d ad bd
  let eta := lowerSaddleEta s d m theta Cw cf x
  ordinaryFineAliasFamilyResponseSquareEnvelope (F := F) (ordinaryFineAliasTargetSet d D L N mu)
    M R q ad bd c0 C a rho eta L (fun r => higherBandTargetScale d r N mu) U

/-- The deterministic geometry envelope has the actual factorial-tail
moment, at the paper's rounded M/D/N/mu and eta=cf*h^s. No nuisance or
conditional pointwise norm premise is needed. -/
theorem eventually_ordinaryFineAliasSaddleGeometryEnvelope_factorial_tail
     {d : ℕ} (hs : 1 < s) (hd : 4*s < (d : ℝ))
    (haD : 0 < ad) (hab : ad < bd) (Cw cf q C a rho Csharp) (hCs : 0 ≤ Csharp) :
    ∀ᶠ x in atTop,
      let m := ordinaryFineAliasSaddleCoefficient s d ad bd
      let theta := ordinaryFineAliasSaddleTheta s d ad bd
      let M := lowerSaddleM m x
      let D := lowerSaddleD d m x
      let N := lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x
      let mu := lowerSaddleMu d m theta Cw x
      let eta := lowerSaddleEta s d m theta Cw cf x
      let C6 := ordinaryFineAliasFactorialConstant s d q ad bd C a rho Csharp
      ∀ F : ℕ → ℕ,
        ∑ j ∈ Finset.range (D-M), poissonCountWeight (Csharp*mu) (M+1+j) *
          ∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x
            _ (F (M+1+j)) U ∂fullSpatialPatchDesign d (M+1+j) ≤
        C6 * (eta^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * N^(4-(d : ℝ))) *
          poissonCountWeight (C6*mu) (M+1) := by
  let m := ordinaryFineAliasSaddleCoefficient s d ad bd
  let theta := ordinaryFineAliasSaddleTheta s d ad bd
  have htau : 0 < densityIntervalExponent ad bd := densityIntervalExponent_pos haD hab
  have hd0 : (0 : ℝ)<d := by linarith
  filter_upwards [(by
    filter_upwards [eventually_ordinaryFineAlias_saddle_guards hs hd haD hab Cw] with x G
    intro n F
    exact ordinaryFineAliasFamilyResponseSquareEnvelope_integrable_and_scale_le G.dimension _ G.targets
      ad bd _ C a rho _ _ _ _ (by linarith) (Nat.cast_nonneg _) (by positivity)
      (by linarith [densityIntervalExponent_pos haD hab]) G.degree (lowerSaddleN_positive _ _ _ _ _ _ _)
      G.cutoff G.logarithm _ (fun r hr => (Finset.mem_filter.mp hr).2.2.le) q : ∀ᶠ x in atTop, ∀ (n F),
    Integrable (ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x n F)
      (fullSpatialPatchDesign d n) ∧
    ∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x n F U
      ∂fullSpatialPatchDesign d n ≤
      ordinaryFineAliasSaddleTailPrefactor s d q ad bd C a rho *
        lowerSaddleEta s d (ordinaryFineAliasSaddleCoefficient s d ad bd)
          (ordinaryFineAliasSaddleTheta s d ad bd) Cw cf x^4 *
        Real.exp (2*shrunkDensityExponent ad bd
          (lowerSaddleM (ordinaryFineAliasSaddleCoefficient s d ad bd) x)*
          lowerSaddleM (ordinaryFineAliasSaddleCoefficient s d ad bd) x) *
        lowerSaddleN s d (ordinaryFineAliasSaddleCoefficient s d ad bd)
          (ordinaryFineAliasSaddleTheta s d ad bd) Cw (shrunkDensityExponent ad bd) x^(4-(d : ℝ)) *
        Real.exp (ordinaryFineAliasSaddleTailExponent s d ad bd*
          lowerSaddleM (ordinaryFineAliasSaddleCoefficient s d ad bd) x) *
        ordinaryAliasSpatialResponseBase d bd^n),
    (lowerSaddleMu_tends_zero hd0 (lowerSaddleCoefficient_pos hs hd htau) (lowerSaddleTheta_pos hs hd htau) Cw).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    eventually_gt_atTop 0] with x henergy hmu1 hx
  dsimp
  intro F
  let M := lowerSaddleM m x
  let mu := lowerSaddleMu d m theta Cw x
  let B := ordinaryAliasSpatialResponseBase d bd
  let P := lowerSaddleEta s d m theta Cw cf x^4 * Real.exp (2*shrunkDensityExponent ad bd M*M) * lowerSaddleN s d m theta Cw (shrunkDensityExponent ad bd) x^(4-(d : ℝ))
  have hmu0 : 0 ≤ mu := by unfold mu; rw [lowerSaddleMu_eq_exp hx]; positivity
  have hA : 0 ≤ ordinaryFineAliasSaddleTailPrefactor s d q ad bd C a rho := ordinaryAliasFamilySpatialPrefactor_nonneg _ _ _ _ _ _ _ _ _
  have hB : 0 ≤ B := by unfold B ordinaryAliasSpatialResponseBase ordinaryAliasSpatialCountBase; positivity
  have hL : 0 ≤ ordinaryFineAliasSaddleTailExponent s d ad bd := lowerAliasSpatialFixedL_nonneg (by
    have h : (4 : ℝ)<d := by linarith
    have h' : 4<d := by simp_all
    omega) _ (by linarith)
  apply finite_alias_energy_tail_le hA (by
    exact mul_nonneg (by positivity)
      (Real.rpow_nonneg (lowerSaddleN_positive _ _ _ _ _ _ _).le _)) hCs hB hL hmu0 hmu1.le M (lowerSaddleD d m x-M)
    fun n => ∫ U, ordinaryFineAliasSaddleGeometryEnvelope s d q ad bd Cw cf C a rho x
      n (F n) U ∂fullSpatialPatchDesign d n
  intro j hj
  have he := (henergy (M+1+j) (F (M+1+j))).2
  linarith

def completeSaddleGeometryEnvelope (C : ModelConstants d)
    (Q : LowSmoothnessTernaryConstants C) (Cfr cf Cω : ℝ) (n : ℕ) :
    (r : ℕ) → (Fin r → Covariate d) → ℝ :=
  let q := lowerSaddleResponseOrder C.smoothness d
  let m := highCompleteSourceSaddleCoefficient C
  let theta := highCompleteSourceSaddleTheta C
  let c0 := densityIntervalExponent C.densityLower C.densityUpper+1
  let M := lowerSaddleM m n
  let D := lowerSaddleD d m n
  let N := lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) n
  let mu := lowerSaddleMu d m theta Cω n
  let ell := lowerAliasCutoff C.smoothness d m theta Cω c0 (shrunkDensityExponent C.densityLower C.densityUpper) n
  let eta := lowerSaddleEta C.smoothness d m theta Cω cf n
  let Rbound := ordinaryFineAliasSaddleTargetBound C.smoothness d C.densityLower C.densityUpper
  let Chi := highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1
  let Bl := completeSourceSaddleActivity C q Cfr (spatialInterpolationLambda d) Cω n
  completeSourceGeometryEnvelope D M Rbound q C.densityLower C.densityUpper c0 ell N mu Cfr Q.a Q.ρ eta Chi Bl

theorem completeSaddleGeometryEnvelope_integrable [NeZero d] (C : ModelConstants d)
    (Q) (hd : 5 ≤ d) (Cfr cf Cω) (n r : ℕ)
    (hell : 1 ≤ lowerAliasCutoff C.smoothness d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω (densityIntervalExponent C.densityLower C.densityUpper+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) n)
    (hellN : lowerAliasCutoff C.smoothness d (highCompleteSourceSaddleCoefficient C)
      (highCompleteSourceSaddleTheta C) Cω (densityIntervalExponent C.densityLower C.densityUpper+1)
      (shrunkDensityExponent C.densityLower C.densityUpper) n ≤
      lowerSaddleN C.smoothness d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω (shrunkDensityExponent C.densityLower C.densityUpper) n) :
    Integrable (completeSaddleGeometryEnvelope C Q Cfr cf Cω n r) (fullSpatialPatchDesign d r) :=
  by
    apply completeSourceGeometryEnvelope_integrable hd
    all_goals linarith

end

theorem completeSourceSaddle_higher_family_eventually_legal
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4*C.smoothness < d) (Cω) :
    ∀ᶠ n : ℕ in atTop,
      let m := highCompleteSourceSaddleCoefficient C
      let theta := highCompleteSourceSaddleTheta C
      let M := lowerSaddleM m n
      let N := lowerSaddleN C.smoothness d m theta Cω
        (shrunkDensityExponent C.densityLower C.densityUpper) n
      let mu := lowerSaddleMu d m theta Cω n
      let ell := lowerAliasCutoff C.smoothness d m theta Cω
        (densityIntervalExponent C.densityLower C.densityUpper+1)
        (shrunkDensityExponent C.densityLower C.densityUpper) n
      1 ≤ ell ∧ (∀ r, 0 < higherBandTargetScale d r N mu) ∧
        ∀ r, ell < higherBandTargetScale d r N mu → r ≤ M := tendsto_natCast_atTop_atTop.eventually
    ((by
      have hab := (C.densityLower_lt_one.trans C.one_lt_densityUpper)
      let tau := densityIntervalExponent C.densityLower C.densityUpper
      let m := lowerSaddleCoefficient C.smoothness d tau
      let theta := lowerSaddleTheta C.smoothness d tau
      have hτ := densityIntervalExponent_pos C.densityLower_pos hab
      have hm := lowerSaddleCoefficient_pos hs hd hτ
      have htheta := lowerSaddleTheta_pos hs hd hτ
      obtain ⟨Cτ, _, hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
      filter_upwards [actual_lowerAlias_hierarchy (Cact := 1) (Cs := 1) hs hd C.densityLower_pos hab (by norm_num) (by norm_num) Cω, (lowerSaddleN_tendsto_atTop hs hd hm htheta hcontrol Cω).eventually (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop _]
        with x hx hNx hxp
      rcases hx with ⟨hell, _, _, _, _, _, _, _, _, _, hRM, hFine⟩
      have hmu : 0 < lowerSaddleMu d m theta Cω x := by
        rw [lowerSaddleMu_eq_exp hxp]
        positivity
      have hH : 0 < 1+Real.log (lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x) := by
        linarith [Real.log_nonneg hNx]
      refine ⟨hell.le, ?_, ?_⟩
      · intro r
        unfold higherBandTargetScale
        positivity
      · intro r hr
        exact (hFine r hr).trans hRM : let tau := densityIntervalExponent C.densityLower C.densityUpper
    let m := lowerSaddleCoefficient C.smoothness d tau
    let theta := lowerSaddleTheta C.smoothness d tau
    ∀ᶠ x in atTop,
      let M := lowerSaddleM m x
      let N := lowerSaddleN C.smoothness d m theta Cω (shrunkDensityExponent C.densityLower C.densityUpper) x
      let mu := lowerSaddleMu d m theta Cω x
      let ell := lowerAliasCutoff C.smoothness d m theta Cω (tau+1) (shrunkDensityExponent C.densityLower C.densityUpper) x
      1 ≤ ell ∧ (∀ r, 0 < higherBandTargetScale d r N mu) ∧
        ∀ r, ell < higherBandTargetScale d r N mu → r ≤ M))

theorem lowerSaddleD_le_fixed_multiple (hd : 0 ≤ d)
    (hM : 1 ≤ (lowerSaddleM m x : ℝ)) :
    lowerSaddleD d m x ≤ ((d+8)/4+1)*lowerSaddleM m x := by
  have h := Nat.ceil_lt_add_one
    (mul_nonneg (by positivity : 0 ≤ (d+8)/4) (Nat.cast_nonneg (lowerSaddleM m x)))
  grind [lowerSaddleD]

def defectTailConstant (Csharp C) :=
  Real.exp (Csharp * C) * poissonCountWeight (Csharp * C) 2

theorem poisson_scaled_defect_identity (hmu : 0 < mu)
    (Csharp C j) :
    poissonCountWeight (Csharp * mu) (2 + j) * C ^ (2 + j) / mu ^ j =
      mu ^ 2 * poissonCountWeight (Csharp * C) (2 + j) := by
  unfold poissonCountWeight
  rw [mul_pow, mul_pow, pow_add mu]
  field_simp

/-- The inverse occupancy factor in the genuine interpolation deficit is
cancelled before the finite factorial series is summed. -/
theorem finite_interpolation_defect_tail_le
    (hP : 0 ≤ P) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C) (hmu : 0 < mu)
    (J) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (2 + j) ≤ P * C ^ (2 + j) / mu ^ j) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      defectTailConstant Csharp C * P * mu ^ 2 := by
  have hb j (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      P * mu ^ 2 * poissonCountWeight (Csharp * C) (2 + j) := by
    apply (mul_le_mul_of_nonneg_left (hR j hj)
      (poissonCountWeight_nonneg (mul_nonneg hCs hmu.le) (2 + j))).trans_eq
    grind [poisson_scaled_defect_identity]
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  apply (hs.trans (mul_le_mul_of_nonneg_left
    (finite_poissonCountWeight_tail_le (mul_nonneg hCs hC) 2 J)
    (mul_nonneg hP (sq_nonneg mu)))).trans_eq
  unfold defectTailConstant
  ring

theorem finite_geometric_count_energy_tail_le
    (hP : 0 ≤ P) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C)
    (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) (J) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (2 + j) ≤ P * C ^ (2 + j)) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      defectTailConstant Csharp C * P * mu ^ 2 := by
  have hb j (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      P * mu ^ 2 * poissonCountWeight (Csharp * C) (2 + j) := by
    apply (mul_le_mul_of_nonneg_left (hR j hj)
      (poissonCountWeight_nonneg (mul_nonneg hCs hmu) (2 + j))).trans
    have hp : mu ^ (2 + j) ≤ mu ^ 2 := by
      rw [pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hmu hmu1) (sq_nonneg mu)).trans_eq (mul_one _)
    convert mul_le_mul_of_nonneg_left hp
      (mul_nonneg hP (poissonCountWeight_nonneg (mul_nonneg hCs hC) (2 + j))) using 1 <;> unfold poissonCountWeight <;> simp [mul_pow] <;> ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  apply (hs.trans (mul_le_mul_of_nonneg_left
    (finite_poissonCountWeight_tail_le (mul_nonneg hCs hC) 2 J)
    (mul_nonneg hP (sq_nonneg mu)))).trans_eq
  unfold defectTailConstant
  ring

/-- The actual fixed-order Taylor derivative factor k^a is absorbed into a
fixed geometric count factor before applying the same genuine series bound. -/
theorem finite_taylor_count_energy_tail_le
    (hP : 0 ≤ P) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C)
    (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) (a J) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (2 + j) ≤ P * C ^ (2 + j) * (2 + j : ℕ) ^ a) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (2 + j) * R (2 + j) ≤
      defectTailConstant Csharp (C * 2 ^ a) * P * mu ^ 2 := by
  apply finite_geometric_count_energy_tail_le hP hCs (by positivity) hmu hmu1 J R
  intro j hj
  apply (hR j hj).trans
  simpa only [mul_pow, ← mul_assoc] using mul_le_mul_of_nonneg_left (polynomial_count_factor_le (2 + j) a)
    (by positivity : 0 ≤ P * C ^ (2 + j))

def fieldTailConstant (Csharp C) :=
  Real.exp (Csharp * C) * poissonCountWeight (Csharp * C) 4

theorem finite_geometric_field_count_tail_le
    (hP : 0 ≤ P) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C)
    (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) (J) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (4 + j) ≤ P * C ^ (4 + j)) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (4 + j) * R (4 + j) ≤
      fieldTailConstant Csharp C * P * mu ^ 4 := by
  have hb j (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (4 + j) * R (4 + j) ≤
      P * mu ^ 4 * poissonCountWeight (Csharp * C) (4 + j) := by
    apply (mul_le_mul_of_nonneg_left (hR j hj)
      (poissonCountWeight_nonneg (mul_nonneg hCs hmu) (4 + j))).trans
    have hp : mu ^ (4 + j) ≤ mu ^ 4 := by
      rw [pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hmu hmu1) (by positivity)).trans_eq (mul_one _)
    convert mul_le_mul_of_nonneg_left hp
      (mul_nonneg hP (poissonCountWeight_nonneg (mul_nonneg hCs hC) (4 + j))) using 1 <;> unfold poissonCountWeight <;> simp [mul_pow] <;> ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  apply (hs.trans (mul_le_mul_of_nonneg_left
    (finite_poissonCountWeight_tail_le (mul_nonneg hCs hC) 4 J)
    (mul_nonneg hP (pow_nonneg hmu 4)))).trans_eq
  unfold fieldTailConstant
  ring

theorem finite_polynomial_field_count_tail_le
    (hP : 0 ≤ P) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C)
    (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1) (a J) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (4 + j) ≤ P * C ^ (4 + j) * (4 + j : ℕ) ^ a) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (4 + j) * R (4 + j) ≤
      fieldTailConstant Csharp (C * 2 ^ a) * P * mu ^ 4 := by
  apply finite_geometric_field_count_tail_le hP hCs (by positivity) hmu hmu1 J R
  intro j hj
  apply (hR j hj).trans
  simpa only [mul_pow, ← mul_assoc] using mul_le_mul_of_nonneg_left (polynomial_count_factor_le (4 + j) a)
    (by positivity : 0 ≤ P * C ^ (4 + j))

def lowerSaddleFineFieldScale (s d m theta C c0 tauM x) :=
  Real.exp (2 * tauM (lowerSaddleM m x) * lowerSaddleM m x) *
    lowerSaddleN s d m theta C tauM x ^ (4 - d) *
    Real.exp (c0 * (2 * d - 4) * lowerSaddleD d m x)

theorem lowerSaddleFineFieldScale_positive (s d m theta C c0 tauM x) :
    0 < lowerSaddleFineFieldScale s d m theta C c0 tauM x := by
  unfold lowerSaddleFineFieldScale
  positivity [lowerSaddleN_positive s d m theta C tauM x]

theorem fine_field_scale_absorption
    (hN : 0 < N) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (hell : ell = N * Real.exp (-c0 * D))
    (hscale : Real.exp (2 * tau * M) * N ^ (4 - d) *
      Real.exp (c0 * (2 * d - 4) * D) ≤ 1) :
    Real.exp (2 * tau * M) * mu ^ 4 * ell ^ (4 - 2 * d) ≤
      mu ^ 2 * N ^ (-d) := by
  have hNpow : N ^ (-d) * N ^ (4 - d) = N ^ (4 - 2 * d) := by
    rw [← Real.rpow_add hN]
    ring
  have he : Real.exp (-c0 * D) ^ (4 - 2 * d) = Real.exp (c0 * (2 * d - 4) * D) := by
    rw [← Real.exp_mul]
    ring
  rw [hell, Real.mul_rpow hN.le (by positivity), he]
  have hprod : mu ^ 2 * (Real.exp (2 * tau * M) * N ^ (4 - d) *
      Real.exp (c0 * (2 * d - 4) * D)) ≤ 1 := by
    nlinarith
  calc
    _ = mu ^ 2 * N ^ (-d) * (mu ^ 2 *
        (Real.exp (2 * tau * M) * N ^ (4 - d) * Real.exp (c0 * (2 * d - 4) * D))) := by
      grind
    _ ≤ _ := by gcongr
    _ = _ := mul_one _

theorem eventually_lowerSaddle_fine_field_energy_scale
     (hs : 1 < s) (hd : 4 * s < d) (hm : 0 < m) (htheta : 0 < theta)
    (hcontrol : LowerExponentControl tauM tau Ctau) (C c0) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (2 * tauM (lowerSaddleM m x) * lowerSaddleM m x) *
        lowerSaddleMu d m theta C x ^ 4 *
        lowerAliasCutoff s d m theta C c0 tauM x ^ (4 - 2 * d) ≤
          lowerSaddleMu d m theta C x ^ 2 * lowerSaddleN s d m theta C tauM x ^ (-d) := by
  have hd0 : 0 < d := by linarith
  filter_upwards [((by
    have hd0 : 0 < d := by linarith
    have hM := lowerSaddleM_tendsto_atTop hm
    have hM2 : Tendsto (fun x => (lowerSaddleM m x : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by simp)).comp hM
    have hh := ((((lowerSaddleTau_limit hm hcontrol).mul hM.inv_tendsto_atTop).const_mul 2).add ((lowerSaddleLogN_div_M_sq_limit hd0 hm htheta hcontrol s C).const_mul (4 - d))).add ((lowerSaddleD_div_M_sq_tends_zero hd0 hm).const_mul (c0 * (2 * d - 4)))
    simp only [mul_zero, zero_add, add_zero] at hh
    apply positive_profile_tends_zero_of_log_div_negative
      (c := (4 - d) * ((d - 4 * s) / (d * (d + 4)) / m ^ 2)) hM2
      (by have hp : 0 < (d - 4 * s) / (d * (d + 4)) / m ^ 2 := by positivity
          nlinarith)
      (by simp [lowerSaddleFineFieldScale_positive])
    refine hh.congr' ?_
    filter_upwards [hM.eventually (eventually_gt_atTop 0)] with x hMx
    unfold lowerSaddleFineFieldScale
    have hNp := lowerSaddleN_positive s d m theta C tauM x
    rw [Real.log_mul (by positivity) (by simp),
      Real.log_mul (by simp) (by positivity),
      Real.log_exp, Real.log_exp, Real.log_rpow hNp]
    simp
    grind : Tendsto (lowerSaddleFineFieldScale s d m theta C c0 tauM) atTop (𝓝 0))).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    (lowerSaddleMu_tends_zero hd0 hm htheta C).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop _] with x hscale hmu hx
  exact fine_field_scale_absorption (lowerSaddleN_positive s d m theta C tauM x)
    (mul_nonneg hx.le (Real.rpow_pos_of_pos (lowerSaddleH_positive d m theta C x) _).le) hmu.le rfl hscale.le

abbrev completeSaddleM (C : ModelConstants d) (x) :=
  lowerSaddleM (highCompleteSourceSaddleCoefficient C) x
abbrev completeSaddleD (C : ModelConstants d) (x) :=
  lowerSaddleD d (highCompleteSourceSaddleCoefficient C) x
abbrev completeSaddleN (C : ModelConstants d) (Cω x) :=
  lowerSaddleN C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω (shrunkDensityExponent C.densityLower C.densityUpper) x
abbrev completeSaddleMu (C : ModelConstants d) (Cω x) :=
  lowerSaddleMu d (highCompleteSourceSaddleCoefficient C) (highCompleteSourceSaddleTheta C) Cω x
abbrev completeSaddleEta (C : ModelConstants d) (Cω cf x) :=
  lowerSaddleEta C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω cf x
abbrev completeSaddleC0 (C : ModelConstants d) :=
  densityIntervalExponent C.densityLower C.densityUpper+1
abbrev completeSaddleEll (C : ModelConstants d) (Cω x) :=
  lowerAliasCutoff C.smoothness d (highCompleteSourceSaddleCoefficient C)
    (highCompleteSourceSaddleTheta C) Cω (completeSaddleC0 C)
    (shrunkDensityExponent C.densityLower C.densityUpper) x
abbrev completeSaddleTau (C : ModelConstants d) (x) :=
  shrunkDensityExponent C.densityLower C.densityUpper (completeSaddleM C x)
abbrev completeSaddleAD (C : ModelConstants d) (x) :=
  C.densityLower+1/completeSaddleM C x
abbrev completeSaddleBD (C : ModelConstants d) (x) :=
  C.densityUpper-1/completeSaddleM C x

structure CompleteSaddleEnergyGuards {d : ℕ} (C : ModelConstants d) (Cω cf x : ℝ) : Prop where
  resolution : highCenterResolutionThreshold C ≤ (completeSaddleM C x : ℝ)
  resolution_one : 1 ≤ (completeSaddleM C x : ℝ)
  N_one : 1 ≤ completeSaddleN C Cω x
  mu_positive : 0 < completeSaddleMu C Cω x
  mu_one : completeSaddleMu C Cω x ≤ 1
  mu_log : completeSaddleMu C Cω x*(1+Real.log (completeSaddleN C Cω x)) ≤ 1
  eta_positive : 0 < completeSaddleEta C Cω cf x
  response_taylor : (completeSaddleEta C Cω cf x)^(4*lowerSaddleResponseOrder C.smoothness d)*
    (completeSaddleN C Cω x)^d ≤ 1
  tau_nonneg : 0 ≤ completeSaddleTau C x
  tau_le : completeSaddleTau C x ≤ completeSaddleC0 C
  degree_multiple : (completeSaddleD C x : ℝ) ≤
    (((d : ℝ)+8)/4+1)*(completeSaddleM C x : ℝ)
  ell_one : 1 ≤ completeSaddleEll C Cω x
  ell_lt_N : completeSaddleEll C Cω x < completeSaddleN C Cω x
  field_scale : Real.exp (2*completeSaddleTau C x*(completeSaddleM C x : ℝ))*
    (completeSaddleMu C Cω x)^4*(completeSaddleEll C Cω x)^(4-2*(d : ℝ)) ≤
      (completeSaddleMu C Cω x)^2*(completeSaddleN C Cω x)^(-(d : ℝ))
  field_scale_square : Real.exp (2*completeSaddleTau C x*(completeSaddleM C x : ℝ))*
    (completeSaddleMu C Cω x)^4*((completeSaddleEll C Cω x)^(2-(d : ℝ)))^2 ≤
      (completeSaddleMu C Cω x)^2*(completeSaddleN C Cω x)^(-(d : ℝ))
  ad_ge : C.densityLower ≤ completeSaddleAD C x
  bd_nonneg : 0 ≤ completeSaddleBD C x
  bd_le : completeSaddleBD C x ≤ C.densityUpper
  ad_positive : 0 < completeSaddleAD C x
  density_interval : completeSaddleAD C x < completeSaddleBD C x

theorem eventually_completeSaddleEnergyGuards [NeZero d]
    (C : ModelConstants d) (hs : 1 < C.smoothness) (hd : 4*C.smoothness < d)
     (hcf : 0 < cf) (Cω) :
    ∀ᶠ n : ℕ in atTop, CompleteSaddleEnergyGuards C Cω cf n := by
  let tau := densityIntervalExponent C.densityLower C.densityUpper
  have hab := C.densityLower_lt_one.trans C.one_lt_densityUpper
  have htau : 0 < tau := densityIntervalExponent_pos C.densityLower_pos hab
  have hm : 0 < highCompleteSourceSaddleCoefficient C := lowerSaddleCoefficient_pos hs hd htau
  have htheta : 0 < highCompleteSourceSaddleTheta C := lowerSaddleTheta_pos hs hd htau
  obtain ⟨Ctau,_,hcontrol⟩ := exists_actual_lowerExponentControl C.densityLower_pos hab
  obtain ⟨K,_,hreg⟩ := (by
    obtain ⟨K,hK,h⟩ := actual_lowerSaddle_fixed_regime_window hs hd C.densityLower_pos
      (C.densityLower_lt_one.trans C.one_lt_densityUpper) hcf
    exact ⟨K,hK,fun Cω eta0 M0 heta0 => tendsto_natCast_atTop_atTop.eventually (by tauto)⟩ : ∃ K, 1 ≤ K ∧ ∀ (Cω eta0) (M0), 0 < eta0 →
    ∀ᶠ n : ℕ in atTop,
      LowerSaddleReg K eta0 C.smoothness d (highCompleteSourceSaddleCoefficient C)
        (highCompleteSourceSaddleTheta C) Cω cf M0
        (shrunkDensityExponent C.densityLower C.densityUpper) n)
  filter_upwards [hreg Cω 1 0 (by norm_num),tendsto_natCast_atTop_atTop.eventually (actual_lowerAlias_hierarchy (Cact := 1) (Cs := 1) hs hd
    C.densityLower_pos hab (by norm_num) (by norm_num) Cω),
    tendsto_natCast_atTop_atTop.eventually (eventually_lowerSaddle_fine_field_energy_scale hs hd hm htheta hcontrol Cω (tau+1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_completeSourceSaddle_parameters C hs hd hcf
    (by norm_num : (0 : ℝ)<1) (by norm_num : (0 : ℝ)<1) Cω),
    tendsto_natCast_atTop_atTop.eventually
      ((lowerSaddleM_tendsto_atTop hm).eventually (eventually_ge_atTop 1))]
    with n hregn hhiern hscalen hpn hMone
  rcases hregn with ⟨_,_,hN,hmu,hmu1,_,_,_,_,heta,_,hqt⟩
  rcases hhiern with ⟨hell,htaule,hmulog,_,_,_,_,_,_,_,_,_⟩
  have had := high_source_interval_numeric C (completeSaddleM C n) hpn.2.2.1
  have hsquare : (completeSaddleEll C Cω n^(2-(d : ℝ)))^2 =
      completeSaddleEll C Cω n^(4-2*(d : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    ring
  refine ⟨hpn.2.2.1,hMone,hN,hmu,hmu1.le,hmulog,heta,?_,by
    exact (densityIntervalExponent_pos (by grind) (by grind)).le,htaule,
    lowerSaddleD_le_fixed_multiple (Nat.cast_nonneg _) hMone,hell.le,hpn.2.2.2.2.1,
    hscalen,?_,?_,had.1.le.trans had.2.le,?_,had.1,had.2⟩
  · simpa [lowerSaddleResponseQuantity] using hqt
  · grind
  all_goals simp

theorem target_cutoff_inverse_budget {d : ℕ} (hd : d ≠ 0)
    {N mu H : ℝ} (hN : 0 < N) (hmu : 0 < mu) (hH : 0 < H) (j : ℕ) :
    (N * (mu * H) ^ ((j : ℝ) / d)) ^ (-(d : ℝ)) * H ^ j =
      N ^ (-(d : ℝ)) / mu ^ j := by
  have hprod := mul_pos hmu hH
  rw [Real.mul_rpow hN.le (by positivity), ← Real.rpow_mul hprod.le]
  have he : j / d * -d = -(j : ℝ) := by field_simp
  rw [he, Real.rpow_neg hprod.le, Real.rpow_natCast, mul_pow]
  field_simp

theorem target_cutoff_defect_budget_le {d : ℕ} (hd : d ≠ 0)
     (hN : 0 < N) (hmu : 0 < mu) (j : ℕ)
    (hT : 1 ≤ N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d))
    (hTN : N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d) ≤ N) :
    (N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d)) ^ (-(d : ℝ)) *
      (1 + Real.log (N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d))) ^ j ≤
        N ^ (-(d : ℝ)) / mu ^ j := by
  have hN1 := hT.trans hTN
  have hlog : 1 + Real.log (N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d)) ≤ 1 + Real.log N := by
    gcongr
  have hlog0 : 0 ≤ 1 + Real.log _ :=
    add_nonneg (by norm_num) (Real.log_nonneg hT)
  have hp : 0 ≤ (N * (mu * (1 + Real.log N)) ^ ((j : ℝ) / d)) ^ (-(d : ℝ)) :=
    by positivity
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog j) hp).trans_eq (target_cutoff_inverse_budget hd hN hmu (by linarith [Real.log_nonneg hN1]) j)

def cardinalAliasSpatialComponent (d n bd a η T) :=
  2*cardinalRawAliasCoefficient n bd a η^2 * n^2*2^d*cardinalDefectSquareBudget d n T

def cardinalTaylorSpatialComponent (d n q bd C a ρ η) :=
  2*cardinalRawTaylorCoefficient n q bd C a ρ η^2 * n^2*2^d*
    ((100*d)^2*16*spatialScaleIntegralConstant d)^(n-1)

def cardinalSpatialGeometricBase (B κ : ℝ) := 1+B^2*max 1 κ

theorem cardinalSpatialGeometricBase_nonneg (B κ) : 0 ≤ cardinalSpatialGeometricBase B κ := by
  unfold cardinalSpatialGeometricBase
  positivity

theorem cardinal_monomial_geometric_le (hb : 0 ≤ b) (hbB : b ≤ B) (hκ : 0 ≤ κ) (n) :
    (b^2)^n*κ^(n-1) ≤ cardinalSpatialGeometricBase B κ^n := by
  have hM : 1 ≤ max _ κ := le_max_left _ _
  have hκp := (pow_le_pow_left₀ hκ (by simp) _).trans
    (pow_le_pow_right₀ hM (Nat.sub_le n 1))
  have hbp := pow_le_pow_left₀ (sq_nonneg b) (pow_le_pow_left₀ hb hbB 2) n
  have h2 : (B^2*max 1 κ)^n ≤ cardinalSpatialGeometricBase B κ^n :=
    pow_le_pow_left₀ (by positivity)
      (by simp [cardinalSpatialGeometricBase]) n
  exact (mul_le_mul hbp hκp (by positivity) (by positivity)).trans (by simpa [mul_pow] using h2)

def cardinalInterpolationEnergyPrefactor (d) (a : ℝ) := 2*2^d/a^4
def cardinalTaylorEnergyPrefactor (d q C a ρ) :=
  2*2^d*highResponseRemainderConstant q C a ρ^2

end NearlyMinimax
