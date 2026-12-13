module

public import NearlyMinimax.HighMarginalScore
public import NearlyMinimax.LowerActivityHierarchy

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NearlyMinimax

section
/-! Genuine joint time measurability of source priors and likelihood scores. -/

set_option backward.isDefEq.respectTransparency false
variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (n : ℕ) (a v η : ℝ)
  {p F : Ω → Covariate d → ℝ} (hp : Measurable (Function.uncurry p))
  (hF : Measurable (Function.uncurry F))
include hp hF in
theorem highRawSampleLikelihood_time_measurable :
    Measurable (fun z : ℝ × (Ω × ((Fin n → Covariate d) × (Fin n → Fin 3))) =>
      highRawSampleLikelihood n a (v-η^2*z.1) (p z.2.1) (F z.2.1) z.2.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ) (z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3))) =>
      highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2)
  · intro z
    exact continuous_iff_continuousAt.mpr (fun t =>
      (highRawSampleLikelihood_hasDerivAt_path a v η t (p z.1) (F z.1) z.2).continuousAt)
  · exact fun t => highRawSampleLikelihood_joint_measurable n a (v-η^2*t) hp hF

theorem ternaryMass_continuous_variance {f : ℝ} {y : Fin 3} :
    Continuous (fun V => ternaryMass a f V y) := by
  fin_cases y <;> simp only [ternaryMass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals fun_prop

include hp hF

theorem highRawSampleVarianceDerivative_time_measurable :
    Measurable (fun z : ℝ × (Ω × ((Fin n → Covariate d) × (Fin n → Fin 3))) =>
      highRawSampleVarianceDerivative a (v-η^2*z.1) (p z.2.1) (F z.2.1) z.2.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ) (z : Ω × ((Fin n → Covariate d) × (Fin n → Fin 3))) =>
      highRawSampleVarianceDerivative a (v-η^2*t) (p z.1) (F z.1) z.2)
  · intro z
    unfold highRawSampleVarianceDerivative
    apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro i _
    apply Continuous.mul _ continuous_const
    apply continuous_finset_prod
    intro j _
    exact (ternaryMass_continuous_variance a).comp (by fun_prop)
  · exact fun t => highRawSampleVarianceDerivative_joint_measurable hp hF

end

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {d : ℕ}
  {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i}
  {π : Measure E} [SFinite π] {activation : E → ℝ} (ham : Measurable activation) {n : ℕ}
  {a v η : ℝ} {p F : HistoryMarked dependent E → Covariate d → ℝ}
  (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F))
include ham hp hF

theorem highHistoryLikelihoodDerivative_time_measurable :
    Measurable (fun z : ℝ × (HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3))) =>
      highHistoryLikelihoodDerivative hsymm π activation n a (v-η^2*z.1) η p F z.2.1 z.2.2) := (Finset.measurable_sum _ (fun j _ =>
    by
      have hj :=
        (ham.comp measurable_snd).mul
          ((highRawSampleLikelihood_time_measurable n a v η hp hF).comp
            ((measurable_fst.comp measurable_fst).prodMk
              (((historyMarkedAppend_measurable hsymm j).comp
                ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).prodMk
                (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
      exact hj.stronglyMeasurable.integral_prod_right'.measurable)).sub
      ((highRawSampleVarianceDerivative_time_measurable n a v η hp hF).const_mul (η^2))
end

section
/-! Actual time-varying source-prior averages and posterior scores are jointly Borel. -/

set_option backward.isDefEq.respectTransparency false
variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable {E Z : Type*} [MeasurableSpace E] {d : ℕ} [MeasurableSpace Z]
  {dependent : J → J → Prop} (Δ : ℕ) (π : Measure E)
  [SFinite (historyMarkedReference dependent Δ π)] {activation : E → ℝ}
  (ham : Measurable activation)
include ham

theorem historyMarkedPrior_integral_joint_measurable
    {G : ℝ × (HistoryMarked dependent E × Z) → ℝ} (hG : Measurable G) :
    Measurable (fun z : ℝ × Z =>
      ∫ ω, G (z.1,(ω,z.2)) ∂historyMarkedPrior dependent Δ z.1 π activation) := by
  let f : (ℝ × Z) × HistoryMarked dependent E → ℝ := fun z =>
    (ENNReal.ofReal (historyMarkedDensity dependent (historyReferenceRho Δ) z.1.1 activation z.2)).toReal *
      G (z.1.1,(z.2,z.1.2))
  let ρ := historyReferenceRho Δ
  have historyMarkedDensity_joint_measurable :
      Measurable (fun z : ℝ × HistoryMarked dependent E =>
        historyMarkedDensity dependent ρ z.1 activation z.2) := by
    apply measurable_uncurry_of_continuous_of_measurable
      (u := fun (t : ℝ) (ω : HistoryMarked dependent E) => historyMarkedDensity dependent ρ t activation ω)
    · intro ω
      exact continuous_iff_continuousAt.mpr (fun t =>
        (historyMarkedDensity_hasDerivAt ρ t activation ω).continuousAt)
    · exact fun t => historyMarkedDensity_measurable dependent t ham
  have hi : Measurable (fun z : ℝ × Z =>
      ∫ ω, f (z,ω) ∂historyMarkedReference dependent Δ π) :=

      (((historyMarkedDensity_joint_measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal.ennreal_toReal).mul
        (hG.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp
            measurable_fst))))).stronglyMeasurable.integral_prod_right'.measurable
  have he : (fun z : ℝ × Z => ∫ ω, G (z.1,(ω,z.2))
      ∂historyMarkedPrior dependent Δ z.1 π activation) =
      fun z => ∫ ω, f (z,ω) ∂historyMarkedReference dependent Δ π := by
    funext z
    rw [historyMarkedPrior_eq_withDensity ham,
      integral_withDensity_eq_integral_toReal_smul
        (historyMarkedDensity_measurable dependent z.1 ham).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rfl
  rw [he]
  fun_prop

theorem highMarginalRawLikelihood_time_measurable
    (n : ℕ) (a v η : ℝ)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : ℝ × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highMarginalRawLikelihood (historyMarkedPrior dependent Δ z.1 π activation)
        n a (v-η^2*z.1) p F z.2) :=
  historyMarkedPrior_integral_joint_measurable Δ π ham
    (highRawSampleLikelihood_time_measurable n a v η hp hF)

omit ham

theorem highMarginalIndexScore_time_measurable
    [StandardBorelSpace E] {d : ℕ}
    {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (π : Measure E) [SFinite π] [SFinite (historyMarkedReference dependent Δ π)]
    {activation : E → ℝ} (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : ℝ × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
      highMarginalIndexScore hsymm (historyMarkedPrior dependent Δ z.1 π activation)
        π activation n a (v-η^2*z.1) η p F z.2) :=
  (historyMarkedPrior_integral_joint_measurable Δ π ham
    (highHistoryLikelihoodDerivative_time_measurable ham hp hF)).div
    (highMarginalRawLikelihood_time_measurable Δ π ham n a v η hp hF)

end

set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] highMarginalIndexScore highMarginalRawLikelihood
  historyMarkedPrior highRawDensityMass massPowerNormalizer

theorem highMarginalRealScore_time_measurable {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] {d : ℕ}
    {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
    (Δ : ℕ) (π : Measure E) [SFinite π] [SFinite (historyMarkedReference dependent Δ π)]
    {activation : E → ℝ} (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun z : ℝ × (Fin n → Observation d) =>
      highMarginalRealScore hsymm (historyMarkedPrior dependent Δ z.1 π activation)
        π activation n a (v-η^2*z.1) η p F z.2) := by
  unfold highMarginalRealScore
  change Measurable ((fun z : ℝ × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
    highMarginalIndexScore hsymm (historyMarkedPrior dependent Δ z.1 π activation)
      π activation n a (v-η^2*z.1) η p F z.2) ∘
    (fun z : ℝ × (Fin n → Observation d) => (z.1, decodeDesignResponse a z.2)))
  exact (highMarginalIndexScore_time_measurable hsymm Δ π ham n a v η hp hF).comp
    (show Measurable (fun z : ℝ × (Fin n → Observation d) =>
      (z.1, decodeDesignResponse a z.2)) from
      measurable_fst.prodMk ((decodeDesignResponse_measurable a).comp measurable_snd))

theorem highMassPowerNormalizer_time_measurable {E : Type*} [MeasurableSpace E] {d : ℕ}
    {dependent : J → J → Prop} (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    {activation : E → ℝ} (ham : Measurable activation) (n : ℕ)
    {p : HistoryMarked dependent E → Covariate d → ℝ} (hp : Measurable (Function.uncurry p)) :
    Measurable (fun t => massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
      (fun ω => highRawDensityMass (p ω)) n) := by
  unfold massPowerNormalizer
  have hG : Measurable (fun z : ℝ × (HistoryMarked dependent E × Unit) =>
      highRawDensityMass (p z.2.1)^n) :=
    ((highRawDensityMass_joint_measurable hp).pow_const n).comp (measurable_fst.comp measurable_snd)
  exact (historyMarkedPrior_integral_joint_measurable Δ π ham hG).comp (show Measurable (fun t : ℝ => (t, ())) from
    measurable_id.prodMk measurable_const)
end

section
/-! A genuine Borel time kernel for the observed high experiment and
measurability of its posterior Fisher-energy path. -/

set_option backward.isDefEq.respectTransparency true
variable {J : Type*} [Fintype J] [LinearOrder J]

def highHistoryIndexTimeKernel {E : Type*} [MeasurableSpace E] {d : ℕ}
    {dependent : J → J → Prop} (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    {activation : E → ℝ} (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Kernel ℝ ((Fin n → Covariate d) × (Fin n → Fin 3)) :=
  (Kernel.const ℝ (highSampleReference d n)).withDensity
    (fun t z => ENNReal.ofReal
      (highMarginalRawLikelihood (historyMarkedPrior dependent Δ t π activation) n a (v-η^2*t) p F z /
        massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
          (fun ω => highRawDensityMass (p ω)) n))

instance highHistoryIndexTimeKernel_isSFinite {E : Type*} [MeasurableSpace E] {d : ℕ}
    (dependent : J → J → Prop) (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation : E → ℝ) (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    IsSFiniteKernel (highHistoryIndexTimeKernel Δ π ham n a v η hp hF) := by
  unfold highHistoryIndexTimeKernel
  exact Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)

def highHistoryRealTimeKernel {E : Type*} [MeasurableSpace E] {d : ℕ}
    {dependent : J → J → Prop} (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    {activation : E → ℝ} (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    Kernel ℝ (Fin n → Observation d) :=
  (highHistoryIndexTimeKernel Δ π ham n a v η hp hF).map (encodeDesignResponse a)

instance highHistoryRealTimeKernel_isSFinite {E : Type*} [MeasurableSpace E] {d : ℕ}
    (dependent : J → J → Prop) (Δ : ℕ) (π : Measure E)
    [SFinite (historyMarkedReference dependent Δ π)]
    (activation : E → ℝ) (ham : Measurable activation) (n : ℕ) (a v η : ℝ)
    (p F : HistoryMarked dependent E → Covariate d → ℝ)
    (hp : Measurable (Function.uncurry p)) (hF : Measurable (Function.uncurry F)) :
    IsSFiniteKernel (highHistoryRealTimeKernel Δ π ham n a v η hp hF) := by
  unfold highHistoryRealTimeKernel
  infer_instance

section
variable {E : Type*} [MeasurableSpace E] {d : ℕ} {dependent : J → J → Prop} {Δ : ℕ}
  {π : Measure E} [SFinite (historyMarkedReference dependent Δ π)] {activation : E → ℝ}
  {ham : Measurable activation} {n : ℕ} {a v η : ℝ}
  {p F : HistoryMarked dependent E → Covariate d → ℝ}
  {hp : Measurable (Function.uncurry p)} {hF : Measurable (Function.uncurry F)} {t : ℝ}

theorem highHistoryIndexTimeKernel_apply :
    highHistoryIndexTimeKernel Δ π ham n a v η hp hF t =
      (highSampleReference d n).withDensity (fun z => ENNReal.ofReal
        (highMarginalRawLikelihood (historyMarkedPrior dependent Δ t π activation)
          n a (v-η^2*t) p F z /
          massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
            (fun ω => highRawDensityMass (p ω)) n)) := by
  exact Kernel.withDensity_apply _
    ((highMarginalRawLikelihood_time_measurable Δ π ham n a v η hp hF).div
      ((highMassPowerNormalizer_time_measurable Δ π ham n hp).comp
        measurable_fst)).ennreal_ofReal t

theorem highHistoryRealTimeKernel_eq_data
    [IsProbabilityMeasure (historyMarkedPrior dependent Δ t π activation)]
    {aRaw bRaw : ℝ} (haRaw : 0 < aRaw) (ha : a ≠ 0)
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ ω x y, 0 ≤ ternaryMass a (F ω x) (v-η^2*t) y) :
    highHistoryRealTimeKernel Δ π ham n a v η hp hF t =
      (highRealSampleKernel n a (v-η^2*t) hp hF) ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ t π activation)
          (fun ω => highRawDensityMass (p ω)) n := by
  rw [highHistoryRealTimeKernel, Kernel.map_apply _ (encodeDesignResponse_measurable),
    highHistoryIndexTimeKernel_apply, ← highMassTilt_index_marginal_density
      (historyMarkedPrior dependent Δ t π activation) n p F hp hF aRaw bRaw haRaw ha hraw hq,
    Measure.map_comp _ _ (encodeDesignResponse_measurable)]
  rfl

end

variable {E : Type*} [MeasurableSpace E] [StandardBorelSpace E] {d : ℕ}
  {dependent : J → J → Prop} {hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i} {Δ : ℕ}

/-- Joint Borel dependence and a genuine energy bound imply the square-root
energy is interval integrable. -/
theorem intervalIntegrable_sqrt_of_measurable_bound {f : ℝ → ℝ}
    (hf : Measurable f) {T M : ℝ} (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Icc 0 T, f t ≤ M) :
    IntervalIntegrable (fun t => Real.sqrt (f t)) volume 0 T := by
  apply (intervalIntegrable_const (c := Real.sqrt M)).mono_fun'
    (Real.continuous_sqrt.measurable.comp hf).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le hT] at ht
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hbound t ⟨ht.1.le, ht.2⟩)

/-- The actual observed posterior Fisher-energy path is integrable on the
source time interval as a consequence of its uniform complete-likelihood
energy budget. No path-integrability premise is supplied. -/
theorem highHistoryScore_sqrt_energy_intervalIntegrable
    {π : Measure E} [IsProbabilityMeasure π]
    [SFinite (historyMarkedReference dependent Δ π)]
    {activation : E → ℝ} (ham : Measurable activation)
    {Ba : ℝ} (hBa : 0 ≤ Ba) (habound : ∀ e, |activation e| ≤ Ba)
    {n : ℕ} {a v η aRaw bRaw T M : ℝ} (ha : 0 < a) (haRaw : 0 < aRaw) (hT : 0 ≤ T)
    {p F : HistoryMarked dependent E → Covariate d → ℝ}
    {hp : Measurable (Function.uncurry p)} {hF : Measurable (Function.uncurry F)}
    (hprob : ∀ t ∈ Icc 0 T, IsProbabilityMeasure (historyMarkedPrior dependent Δ t π activation))
    (hraw : ∀ ω x, aRaw ≤ p ω x ∧ p ω x ≤ bRaw)
    (hq : ∀ t ∈ Icc 0 T, ∀ ω x y, 0 < ternaryMass a (F ω x) (v-η^2*t) y)
    (hE : ∀ t ∈ Icc 0 T, Integrable
      (fun z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)) =>
        (highHistoryLikelihoodDerivative hsymm π activation n a (v-η^2*t) η p F z.1 z.2)^2 /
          highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2)
      ((historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n)))
    (hbudget : ∀ t ∈ Icc 0 T,
      (massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
          (highHistoryLikelihoodDerivative hsymm π activation n a (v-η^2*t) η p F z.1 z.2)^2 /
            highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2
          ∂(historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n) ≤ M) :
    IntervalIntegrable (fun t => Real.sqrt (∫ z,
      (highMarginalRealScore hsymm (historyMarkedPrior dependent Δ t π activation)
        π activation n a (v-η^2*t) η p F z)^2
      ∂(highRealSampleKernel n a (v-η^2*t) hp hF) ∘ₘ
        massPowerTilt (historyMarkedPrior dependent Δ t π activation)
          (fun ω => highRawDensityMass (p ω)) n)) volume 0 T := by
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ z, (highMarginalRealScore hsymm (historyMarkedPrior dependent Δ t π activation)
        π activation n a (v-η^2*t) η p F z)^2
        ∂highHistoryRealTimeKernel Δ π ham n a v η hp hF t) ≤ M := by
    letI := hprob t ht
    rw [highHistoryRealTimeKernel_eq_data haRaw ha.ne' hraw (fun ω x y => (hq t ht ω x y).le)]
    exact (highMarginalRealScore_memLp_energy ham hBa habound ha haRaw hp hF hraw (hq t ht) (hE t ht)).2.trans
      (hbudget t ht)
  apply
    (intervalIntegrable_sqrt_of_measurable_bound
      (
        (((highMarginalRealScore_time_measurable hsymm Δ π ham n a v η hp
          hF).pow_const 2).stronglyMeasurable.integral_kernel_prod_right'
          (κ := highHistoryRealTimeKernel Δ π ham n a v η hp hF)).measurable) hT hb).congr
  intro t ht
  rw [uIoc_of_le hT] at ht
  letI := hprob t ⟨ht.1.le,ht.2⟩
  dsimp only
  rw [highHistoryRealTimeKernel_eq_data haRaw ha.ne' hraw (fun ω x y => (hq t ⟨ht.1.le,ht.2⟩ ω x y).le)]
end

section
/-! The source marked-history prior, its genuine normalized observation law,
and its observed posterior score imply the manuscript's path-risk comparison.
The analytical score assumptions are proved from the actual likelihood. -/

set_option backward.isDefEq.respectTransparency true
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
      normalizedDensityTernaryParameter (p ω) (F ω) hF.of_uncurry_left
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
        (highHistoryLikelihoodDerivative hsymm π activation n a (v-η^2*t) η p F z.1 z.2)^2 /
          highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2)
      ((historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n)))
    (hbudget : ∀ t ∈ Icc 0 T,
      (massPowerNormalizer (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n)⁻¹ *
        ∫ z : HistoryMarked dependent E × ((Fin n → Covariate d) × (Fin n → Fin 3)),
          (highHistoryLikelihoodDerivative hsymm π activation n a (v-η^2*t) η p F z.1 z.2)^2 /
            highRawSampleLikelihood n a (v-η^2*t) (p z.1) (F z.1) z.2
          ∂(historyMarkedPrior dependent Δ t π activation).prod (highSampleReference d n) ≤ M) :
    let P (t : ℝ) := (highRealSampleKernel n a (v-η^2*t) hp hF) ∘ₘ
      massPowerTilt (historyMarkedPrior dependent Δ t π activation)
        (fun ω => highRawDensityMass (p ω)) n
    let R (t : ℝ) := highMarginalRealScore hsymm
      (historyMarkedPrior dependent Δ t π activation) π activation n a (v-η^2*t) η p F
    ENNReal.ofReal (η^4*T^2 /
      (2 + ∫ t in (0 : ℝ)..T, Real.sqrt (∫ z, (R t z)^2 ∂P t))^2 -
      (effectiveVarianceUpper C-C.varianceLower)^2*ε) ≤ minimaxRisk C n := by
  let ν (t : ℝ) := historyMarkedPrior dependent Δ t π activation
  let σ (t : ℝ) := massPowerTilt (ν t) (fun ω => highRawDensityMass (p ω)) n
  let L (t : ℝ) := highRealSampleKernel n a (v-η^2*t) hp hF
  let R (t : ℝ) := highMarginalRealScore hsymm (ν t) π activation n a (v-η^2*t) η p F
  let _ := historyMarkedReference_probability hrefl hsymm hΔ hlabels π
  have hν (t : ℝ) (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (ν t) := by
    exact historyMarkedPrior_probability hrefl hsymm hΔ hlabels ht.1 hBa
        (Integrable.of_bound ham.aestronglyMeasurable Ba
          (Eventually.of_forall fun e => by simpa only [Real.norm_eq_abs] using hab e)) hact hab
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hBa)
          (historyReferenceRho_pos Δ).le).trans hsmall)
  have hσ (t : ℝ) (ht : t ∈ Icc 0 T) : IsProbabilityMeasure (σ t) := by
    let _ := hν t ht
    exact massPowerTilt_isProbability (ν t) (highRawDensityMass_joint_measurable hp)
      n haRaw (fun ω => highRawDensityMass_mem_Icc hp.of_uncurry_left haRaw (Eventually.of_forall (hraw ω)))
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) :=
    highRealSampleKernel_markov n a hp hF haRaw hraw ha.ne'
      (fun ω x y => (hq t ht ω x y).le)
  have hsample (t : ℝ) (ht : t ∈ Icc 0 T) (ω) : L t ω = sampleLaw (θ t ω) n := by
    rw [hθ t ht ω]
    exact highRealSampleKernel_eq_sampleLaw n a hp hF haRaw hraw
      ha.ne' (fun ω x y => (hq t ht ω x y).le)
  have hvariance (t : ℝ) (ht : t ∈ Icc 0 T) (ω) : (θ t ω).variance = v-η^2*t := by
    rw [hθ t ht ω]
    rfl
  have hB :=
    C.varianceLower_pos.le.trans (effective_variance_interval_nondegenerate C).le
  have hAC (S : BoundedEstimator C n) :=
    historyMarkedPrior_dataMean_absolutelyContinuous hrefl hsymm hΔ hlabels hBa ham hact hab hsmall a v η aRaw bRaw ha haRaw hp hF hraw
      (fun t ht ω x y => (hq t ht ω x y).le) hmass S.val.property hB (fun z => by
        rw [abs_of_nonneg (C.varianceLower_pos.le.trans (S.property z).1)]
        exact (S.property z).2) hT
  have hd (S : BoundedEstimator C n) :
      ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Icc 0 T →
      HasDerivAt (fun u => ∫ z, S.val.val z ∂(highRealSampleKernel n a (v - η^2*u) hp hF) ∘ₘ
        (massPowerTilt (historyMarkedPrior dependent Δ u π activation)
          (fun ω => highRawDensityMass (p ω)) n))
        (∫ z, S.val.val z * highMarginalRealScore hsymm
          (historyMarkedPrior dependent Δ t π activation) π activation n a (v - η^2*t) η p F z
          ∂(highRealSampleKernel n a (v - η^2*t) hp hF) ∘ₘ
            (massPowerTilt (historyMarkedPrior dependent Δ t π activation)
              (fun ω => highRawDensityMass (p ω)) n)) t := by
    have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (0 : ℝ) := by simp [ae_iff]
    have hT : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by simp [ae_iff]
    filter_upwards [h0, hT] with t ht0 htT
    intro ht
    exact historyMarkedPrior_dataMean_score_hasDerivAt hrefl hsymm hΔ hlabels hBa ham hact hab hsmall a v η aRaw bRaw ha haRaw hp hF
      hraw hq hmass S.val.property hB (fun z => by
          rw [abs_of_nonneg (C.varianceLower_pos.le.trans (S.property z).1)]
          exact (S.property z).2) (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 htT)
  have hh := paper_score_to_risk hT hσ hL hsample hvariance
    hV hbad hlegal hbadmass
      (Eventually.of_forall fun t ht => by
        let _ := hν t ht
        exact (highMarginalRealScore_memLp_energy ham hBa hab ha haRaw hp hF hraw (hq t ht) (hE t ht)).1)
      (historyMarkedPrior_dataScore_centered_ae hrefl hΔ hlabels hBa ham hact hab hsmall ha haRaw hraw hq hmass) hAC hd
      (highHistoryScore_sqrt_energy_intervalIntegrable ham hBa hab ha haRaw hT hν hraw hq hE hbudget)
  grind
end

/-! The fixed path constant and all positivity/variance budgets in the
local-cost lower-bound proposition. They precede every sample-size choice. -/

section
variable (Δ : ℕ)

def highPathConstant (rho eta0 : ℝ) : ℝ :=
  min 1 (min (historyReferenceRho Δ / (2 + 8 * (Δ : ℝ) ^ 2)) (rho / eta0 ^ 2))

theorem highPathConstant_pos {rho eta0 : ℝ} (hrho : 0 < rho)
    (heta0 : 0 < eta0) : 0 < highPathConstant Δ rho eta0 := by
  unfold highPathConstant
  exact lt_min (by norm_num) (lt_min
    (div_pos (historyReferenceRho_pos Δ) (by positivity)) (div_pos hrho (by positivity)))

end

variable {Δ : ℕ} {rho eta0 c B I eta : ℝ} (hrho : 0 < rho) (heta0 : 0 < eta0) (hc : 0 ≤ c)
  (hB : 0 ≤ B) (hI : 0 ≤ I)
include hc hB hI

theorem localScorePathLength_le_constant : localScorePathLength c B I ≤ c := by
  unfold localScorePathLength
  apply (div_le_iff₀ (by linarith only [hB, hI] : 0 < 1 + B + I)).mpr
  nlinarith

omit hc
include hrho heta0

theorem highPath_update_budget :
    localScorePathLength (highPathConstant Δ rho eta0) B I * B / historyReferenceRho Δ ≤
      1 / (2 + 8 * (Δ : ℝ) ^ 2) := by
  have hc := highPathConstant_pos Δ hrho heta0
  have hb : localScorePathLength (highPathConstant Δ rho eta0) B I * B ≤
      highPathConstant Δ rho eta0 := by
    simpa only [localScorePathLength, add_right_comm 1 I B] using localScorePathLength_energy_le hc.le hI hB
  have hcb : highPathConstant Δ rho eta0 ≤
      historyReferenceRho Δ / (2 + 8 * (Δ : ℝ) ^ 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  apply (div_le_iff₀ (historyReferenceRho_pos Δ)).mpr
  grind

theorem highPath_variance_budget
    (heta : 0 ≤ eta) (hetaU : eta ≤ eta0) :
    eta ^ 2 * localScorePathLength (highPathConstant Δ rho eta0) B I ≤ rho := by
  have hc := highPathConstant_pos Δ hrho heta0
  have hlen := localScorePathLength_le_constant hc.le hB hI
  have hlen0 := (localScorePathLength_pos hc hB hI).le
  have he2 := (sq_le_sq₀ heta heta0.le).mpr hetaU
  have hcb : highPathConstant Δ rho eta0 ≤ rho / eta0 ^ 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hbudget := (le_div_iff₀ (by positivity : 0 < eta0 ^ 2)).mp hcb
  nlinarith

omit hrho heta0 hB hI

theorem score_cost_scaled_numeric {score K E : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hscore0 : 0 ≤ score)
    (hscore : score ≤ localScorePathLength c B I * I)
    (hK : 1 ≤ K) (hE : 0 ≤ E) (hIE : I ^ 2 = K * E) :
    c ^ 2 / (3 * K * (2 + c) ^ 2) * eta ^ 4 / (1 + B ^ 2 + E) ≤
      eta ^ 4 * (localScorePathLength c B I) ^ 2 / (2 + score) ^ 2 := by
  have hden : 1 + B ^ 2 + I ^ 2 ≤ K * (1 + B ^ 2 + E) := by
    rw [hIE]
    nlinarith
  have hnumeric :
      c ^ 2 / (3 * (2 + c) ^ 2) * eta ^ 4 / (1 + B ^ 2 + I ^ 2) ≤
        eta ^ 4 * (localScorePathLength c B I) ^ 2 / (2 + score) ^ 2 := by
    have hsc := hscore.trans (localScorePathLength_energy_le hc.le hB hI)
    have hscpos : 0 < 2 + score := by positivity
    have hcpos : 0 < 2 + c := by positivity
    have hsq : (2 + score) ^ 2 ≤ (2 + c) ^ 2 := by
      gcongr
    have hprod : (2 + score) ^ 2 * (1 + B + I) ^ 2 ≤
        3 * (2 + c) ^ 2 * (1 + B ^ 2 + I ^ 2) := by
      apply le_trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
      apply LE.le.trans_eq (mul_le_mul_of_nonneg_left (three_term_square_le) (sq_nonneg _))
      ring
    have hfrac : (c ^ 2 * eta ^ 4) /
        (3 * (2 + c) ^ 2 * (1 + B ^ 2 + I ^ 2)) ≤
        (c ^ 2 * eta ^ 4) / ((2 + score) ^ 2 * (1 + B + I) ^ 2) := by
      gcongr
    refine Eq.trans_le ?_ <| LE.le.trans_eq hfrac ?_
    · field_simp <;> ring
    · rw [localScorePathLength]
      field_simp <;> ring
  apply le_trans _ hnumeric
  convert div_le_div_of_nonneg_left
      (by positivity : 0 ≤ c ^ 2 / (3 * (2 + c) ^ 2) * eta ^ 4)
      (by positivity : 0 < 1 + B ^ 2 + I ^ 2) hden using 1 <;> field_simp <;> ring

/-! The true square-root Fisher-energy integral is bounded by the path
length times the square root of its uniform energy budget. -/

end NearlyMinimax
