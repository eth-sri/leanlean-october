module

public import DOZZ.GMC.Assembly.CutoffIntegral
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.GMC.Moments.InversionKernelLaw
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointT
public import DOZZ.Statements.FourPoint.FourPointSExp

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions BoundedContinuousFunction

namespace DOZZ.Assembly

/-- The circle average as an admissible regularization in the cutoff radius `ε = e^{-r}`. -/
abbrev circleRegularization {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) :
    Ω → ℝ → ℂ → ℝ :=
  fun ω ε x => Xc ω x (Real.log (1 / ε))

/-- The reference density of the circle chaos. -/
abbrev circleDensity : ℂ → ℝ := fun x => normPlus x ^ (-4 : ℝ)

variable (V : Set ℂ) (ρ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr}
  (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (x : ℂ) (hXc : IsCircleAverage P X Xc) (γ r : ℝ)
  {f : ℂ → ℝ} (hf : Measurable f)

include hX hXc

theorem circleRegularization_admissible :
    IsAdmissibleLogRegularization P Set.univ circleDensity 1 (circleRegularization Xc) :=
  DOZZ.Proofs.isCircleAverage_admissible hX hXc isOpen_univ

/-- Integrals of Borel tests against the circle cutoff chaos are admissible cutoff integrals. -/
theorem integral_regularizedGMC_eq_admissibleCutoffIntegral {ω : Ω} :
    ∫ x, f x ∂regularizedGMC P Xc γ r ω =
      admissibleCutoffIntegral P Set.univ circleDensity (circleRegularization Xc) γ r f ω := by
  classical
  let V (x : ℂ) := ∫ ω', Xc ω' x r ^ 2 ∂P
  have hVmeas : Measurable V := by
    let _ := hX.1
    exact (((hXc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hweightMeas : Measurable  fun x : ℂ => normPlus x ^ (-4 : ℝ)  := by
    unfold normPlus
    fun_prop
  let d₀ (x : ℂ) := normPlus x ^ (-4 : ℝ)
  let d₁ (x : ℂ) := Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * V x) * normPlus x ^ (-4 : ℝ)
  have he₀ : Measurable  fun x => ENNReal.ofReal (d₀ x)  :=
    ENNReal.measurable_ofReal.comp hweightMeas
  have he₁ : Measurable  fun x => ENNReal.ofReal (d₁ x)  := ENNReal.measurable_ofReal.comp (by
      have hfield : Measurable  fun x : ℂ => Xc ω x r  :=
        (hXc.1 r).comp (measurable_const.prodMk measurable_id)
      fun_prop)
  have hd₀nonneg x : 0 ≤ d₀ x :=
    Real.rpow_nonneg (le_of_lt (by simp [normPlus])) _
  have hd₁nonneg x : 0 ≤ d₁ x :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt (by simp [normPlus])) _)
  rw [show  ∫ x, f x ∂regularizedGMC ..  =
      ∫ x, (ENNReal.ofReal _).toReal * f x ∂volume by
      rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul he₁
        (by simp)]
      rfl, show admissibleCutoffIntegral .. = ∫ x, (ENNReal.ofReal (d₀ x)).toReal * (f x * Real.exp
          (γ * Xc ω x r - γ ^ 2 / 2 * V x)) ∂volume by
      unfold admissibleCutoffIntegral
      rw [logRegularizationReference, Measure.restrict_univ,
        integral_withDensity_eq_integral_toReal_smul he₀ (by simp)]
      simp [circleRegularization, V]]
  apply integral_congr_ae
  filter_upwards [] with x
  grind [ENNReal.toReal_ofReal]

include hf

omit hX hXc in
/-- The admissible cutoff integral of a Borel test is measurable in the sample. -/
theorem admissibleCutoffIntegral_measurable [IsProbabilityMeasure P] {U : Set ℂ} {dens : ℂ → ℝ} {ε₀ : ℝ} {Y : Ω → ℝ → ℂ → ℝ} (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g : ℝ) :
    Measurable (admissibleCutoffIntegral P U dens Y g r f) := by
  have hv := Proofs.admissibleLogRegularization_variance_measurable P hY (Real.exp (-r))
  have hfield : Measurable  fun q : Ω × ℂ => Y q.1 (Real.exp (-r)) q.2  :=
    hY.measurableAtScale _
  exact (show Measurable _ by
      have h2 : Measurable  fun q : Ω × ℂ => ∫ ω', Y ω' _ q.2 ^ 2 ∂P  :=
        (show Measurable  fun x => ∫ ω', Y ω' (Real.exp (-r)) x ^ 2 ∂P  by
          rw [show (fun x => ∫ ω', Y .. ^ 2 ∂P) =
              fun x => gaussianVariance P  fun ω => Y ω (Real.exp (-r)) x  by
              funext x
              unfold gaussianVariance gaussianCovariance
              ring_nf]; assumption).comp measurable_snd
      fun_prop).stronglyMeasurable.integral_prod_right.measurable

/-- Test integrals against the circle cutoff chaos are measurable in the sample. -/
theorem regularizedGMC_integral_measurable :
    Measurable  fun ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω  := by
  have  := hX.1
  rw [show (fun ω => ∫ x, f x ∂regularizedGMC ..) =
      admissibleCutoffIntegral P Set.univ circleDensity _ γ r f by
      funext ω
      exact integral_regularizedGMC_eq_admissibleCutoffIntegral hX hXc ..]
  exact admissibleCutoffIntegral_measurable r hf (circleRegularization_admissible hX hXc) γ

omit hf

/-- A circle GMC version converges along the cutoffs of every circle-average witness. -/
theorem isGMCOf_tendstoInMeasure {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (f : ℂ →ᵇ ℝ) :
    TendstoInMeasure P (fun r ω => ∫ x, f x ∂regularizedGMC P Xc γ r ω) atTop
      (fun ω => ∫ x, f x ∂M ω) := by
  obtain ⟨Xc', hXc', hconv⟩ := hM.2
  refine (hconv f).congr_left fun r => ?_
  filter_upwards [Proofs.regularizedGMC_ae_eq_of_circleAverage P hX r γ hXc' hXc] with ω hω
  grind

omit hX hXc

/-- Continuous ramps increasing to the indicator of an open set with nonempty complement. -/
def openRamp (V : Set ℂ) (n : ℕ) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 ((n : ℝ) * Metric.infDist x Vᶜ))
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))) 1
    (fun x => by
      have h0 : 0 ≤ min 1 ((n : ℝ) * Metric.infDist x Vᶜ) :=
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_left _ _)

theorem openRamp_apply (n : ℕ) :
    openRamp V n x = min 1 (n * Metric.infDist x Vᶜ) := rfl

theorem openRamp_nonneg (V : Set ℂ) (n : ℕ) (x : ℂ) : 0 ≤ openRamp V n x := by
  grind [openRamp_apply, mul_nonneg, Metric.infDist_nonneg]

theorem openRamp_mono : Monotone  fun n => openRamp V n x  := by
  intro n m hnm
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_right (by gcongr) Metric.infDist_nonneg

theorem openRamp_tendsto (hV : IsOpen V) (hVc : Vᶜ.Nonempty) :
    Tendsto (fun n => ENNReal.ofReal (openRamp V n x)) atTop
      (𝓝 (V.indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x Vᶜ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [openRamp_apply]
    have hn' : (1 : ℝ) ≤ n * Metric.infDist x Vᶜ := by
      have h1 : 1 / Metric.infDist x Vᶜ < n := lt_of_lt_of_le hN (by gcongr)
      rw [div_lt_iff₀ ((hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp fun h => h hx)] at h1
      linarith
    simp_all
  · rw [Set.indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    rw [openRamp_apply, Metric.infDist_zero_of_mem  hx ]
    simp

/-- A measurable random measure is bounded in expectation by the reference measure on every open
set, given the bound for all nonnegative bounded continuous tests. -/
theorem lintegral_measure_isOpen_le_of_test_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Measure ℂ) (hN : Measurable N)
    (ν : Measure ℂ)
    (htest : ∀ f : ℂ →ᵇ ℝ, (∀ x, 0 ≤ f x) →
      ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (f x) ∂N ω ∂P ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν)
    (V : Set ℂ) (hV : IsOpen V) :
    ∫⁻ ω, N ω V ∂P ≤ ν V := by
  by_cases hVc : Vᶜ.Nonempty
  · have hrampMeas n : Measurable  fun x => ENNReal.ofReal _  :=
      ENNReal.measurable_ofReal.comp (openRamp V n).continuous.measurable
    have hmono ω : Monotone  fun n => ∫⁻ x, ENNReal.ofReal (openRamp V n x) ∂N ω  :=
      fun n m hnm => lintegral_mono fun x => ENNReal.ofReal_le_ofReal (openRamp_mono V x hnm)
    have hpoint ω : N ω V = ⨆ n, ∫⁻ x, ENNReal.ofReal (openRamp V n x) ∂N ω := by
      rw [← lintegral_iSup hrampMeas fun n m hnm x =>
       ENNReal.ofReal_le_ofReal (openRamp_mono V x hnm)]
      have hlim x  :=
        tendsto_nhds_unique (tendsto_atTop_iSup fun n m hnm =>
          ENNReal.ofReal_le_ofReal (openRamp_mono V x hnm)) (openRamp_tendsto V x hV hVc)
      simp [hlim, lintegral_indicator_const hV.measurableSet]
    have hmeasω n  :=
      (Measure.measurable_lintegral (hrampMeas n)).comp hN
    calc _ = ⨆ n, ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (openRamp V n x) ∂N ω ∂P := Eq.trans (by grind) (lintegral_iSup hmeasω fun n m hnm ω => hmono ω hnm)
      _ ≤ _ := by
          apply iSup_le
          intro n
          refine (htest _ (openRamp_nonneg V n)).trans ?_
          exact (lintegral_mono (show ∀ (x : ℂ), ENNReal.ofReal _ ≤ V.indicator (fun _ => (1 : ℝ≥0∞)) x by
              intro x
              by_cases hx : x ∈ V
              · simp [Set.indicator_of_mem hx, openRamp_apply]
              · rw [Set.indicator_of_notMem hx, openRamp_apply,
                  Metric.infDist_zero_of_mem  hx ]
                simp)).trans_eq (by simp [lintegral_indicator_const hV.measurableSet])
  · have hVuniv : V = Set.univ := by
      grind [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff]
    subst hVuniv
    simpa using  htest (BoundedContinuousFunction.const ℂ 1) fun _ => zero_le_one

/-- A measurable random measure bounded in expectation by a finite reference measure on open
sets is bounded by it on every Borel set. -/
theorem lintegral_measure_le_of_isOpen_bound {N : Ω → Measure ℂ} {ν : Measure ℂ} [IsFiniteMeasure ν] (hopen : ∀ V , IsOpen V → ∫⁻ ω, N ω V ∂P ≤ ν V) {A : Set ℂ} :
    ∫⁻ ω, N ω A ∂P ≤ ν A := by
  apply le_of_forall_gt
  intro c hc
  obtain ⟨V, hAV, hV, hVc⟩ := A.exists_isOpen_lt_of_lt c hc
  exact lt_of_le_of_lt ((lintegral_mono fun ω => measure_mono hAV).trans (hopen V hV)) hVc

/-- Clamping to `[-L, L]`. -/
def clampAbs (L t : ℝ) : ℝ := max (-L) (min L t)

/-- The radial cutoff equal to one on the ball of radius `ρ` and vanishing off radius `ρ + 1`. -/
def ballCutoff (ρ : ℝ) (x : ℂ) : ℝ := max 0 (min 1 (ρ + 1 - ‖x‖))

theorem ballCutoff_nonneg : 0 ≤ ballCutoff ρ x := le_max_left _ _

theorem ballCutoff_le_one : ballCutoff ρ x ≤ 1 :=
  max_le zero_le_one (by simp)

/-- The real distance of two integrals is at most the integral of the distance, for any two
measurable functions, integrable or not. -/
theorem ofReal_abs_integral_sub_le_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α) {f h : α → ℝ} (hf : Measurable f) (hh : Measurable h) :
    ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, h x ∂μ| ≤ ∫⁻ x, ENNReal.ofReal |f x - h x| ∂μ := by
  by_cases hfi : Integrable f μ
  · by_cases hhi : Integrable h μ
    · rw [← integral_sub hfi hhi, ← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      simp_rw [Real.enorm_eq_ofReal_abs]
    · have htop : ∫⁻ x, ‖f x - h x‖ₑ ∂μ = ⊤ := by
        by_contra hne
        exact (show ¬ Integrable _ μ by
            intro hsub
            apply hhi
            have h1  := hfi.sub hsub
            measurability) ⟨(hf.sub hh).aestronglyMeasurable, lt_top_iff_ne_top.mpr hne⟩
      simp_rw [Real.enorm_eq_ofReal_abs] at htop
      rw [htop]
      simp
  · by_cases hhi : Integrable h μ
    · have htop : ∫⁻ x, ‖f x - h x‖ₑ ∂μ = ⊤ := by
        by_contra hne
        exact (show ¬ Integrable _ μ by
            intro hsub
            apply hfi
            have h1  := hsub.add hhi
            measurability) ⟨(hf.sub hh).aestronglyMeasurable, lt_top_iff_ne_top.mpr hne⟩
      simp_rw [Real.enorm_eq_ofReal_abs] at htop
      rw [htop]
      simp
    simp [integral_undef hfi, integral_undef hhi]

end DOZZ.Assembly
