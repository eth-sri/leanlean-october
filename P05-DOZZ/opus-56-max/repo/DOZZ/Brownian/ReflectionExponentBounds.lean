module

public import DOZZ.Brownian.Barrier.KilledEndpoint
public import DOZZ.Brownian.Barrier.FirstPassage
public import DOZZ.Brownian.ConditionedFDDUniqueness
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.FourPoint.FourPointSExp
public import Mathlib.Probability.CDF
public import DOZZ.Statements.GFFStructure.DiskGreenKernel
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import DOZZ.Statements.FourPoint.FourPointT
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import DOZZ.Statements.Complex.RealUpperTail
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import DOZZ.Statements.Complex.ComplexPolydisc
import Mathlib.Topology.Order.Compact
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Order.Disjointed
public import DOZZ.GFFStructure.CircleVersion
public import DOZZ.GMC.Construction.GMCMeasurableVersion
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import DOZZ.GFFStructure.CircleCovariance
public import DOZZ.GFFStructure.GaussianClosure
public import DOZZ.Statements.Correlations.ComplexifyNCharges

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped NNReal ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} (μ : ℝ) (n : ℕ) {ν : ℝ} (t s : ℝ≥0) [MeasurableSpace Ω] {p : BrownianPath}
  (c : ℝ) {γ β : ℝ} (L : ℝ≥0) {P : Measure Ω} (A : TwoSidedPath) {x : ℝ} {X : Ω → Distr} (a : ℝ)
  {Z : Ω → Measure ℝ} (T : ℝ≥0) {Xc : Ω → ℂ → ℝ → ℝ} {f : ℝ → ℝ≥0∞} {y : ℝ} (z b : ℝ)
  {M : Ω → Measure ℂ} (q : ℝ)

/-- Every actual deterministic Brownian terminal likelihood has integral one. -/
theorem brownian_lintegral_gaussianLikelihood_one {P : Measure BrownianPath} (hB : IsPreBrownianReal (fun t p => p t) P) :
    (∫⁻ p, brownianGaussianLikelihood a T (p T) ∂P) = 1 := by
  change  ∫⁻ p, ENNReal.ofReal (Real.exp (_-_/2)) ∂P  = _
  rw [← ofReal_integral_eq_lintegral_ofReal (by
      simpa only [Function.comp_def] using (hB.hasLaw_eval T).integrable_comp
        (integrable_real_brownianGaussianLikelihood a T)) (ae_of_all _ fun p => (Real.exp_pos _).le),
    brownian_exponential_expectation_one T a hB,ENNReal.ofReal_one]

/-- Gaussian likelihood is jointly measurable in the elapsed time and the actual Brownian path. -/
theorem measurable_brownian_remainingLikelihood :
    Measurable  fun z : ℝ≥0 × BrownianPath => brownianGaussianLikelihood a (T-z.1) (z.2 (T-z.1))  := by
  unfold brownianGaussianLikelihood
  fun_prop

/-- Independent Gaussian durations factor the literal scalar terminal likelihood. -/
theorem brownianGaussianLikelihood_add (d : ℝ≥0) :
    brownianGaussianLikelihood a (s+d) (x+y) = brownianGaussianLikelihood a s x*brownianGaussianLikelihood a d y := by
  simp only [brownianGaussianLikelihood,NNReal.coe_add,show a*(x+y)-a^2*(s+d)/2 =  a*x-a^2*s/2 +(a*y-a^2*d/2) by ring_nf,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Capping a path at the same terminal horizon preserves the literal capped first-hit time. -/
theorem cappedBrownianFirstPassage_stop :
    cappedBrownianFirstPassage β T (stopBrownianPath p T) = cappedBrownianFirstPassage β T p := by
  simp only [cappedBrownianFirstPassage,show {u  | u ≤ T ∧ β ≤ stopBrownianPath p T u} = {u  | u ≤ T ∧ β ≤ p u} by
      ext u
      change  _ ∧ β ≤ p _  ↔  _ ∧ _ 
      grind]

/-- A zero-drift Brownian path reaches every positive fixed upper level almost surely. -/
theorem brownianPath_zeroDrift_hits_ae {P : Measure BrownianPath} (hB : IsBrownianReal (fun t p => p t) P) (hβ : 0 < β) :
    ∀ᵐ p ∂P, ∃ u , β ≤ p u := by
  let _ := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hle (n : ℕ) : P  {p | ¬∃ u , β ≤ p u}  ≤ ENNReal.ofReal (Real.sqrt (2/Real.pi)*β/(n+1)) := by
    let t  := (n+1)^2
    have he := (brownian_zeroDrift_barrier_bound (t := t) hβ (by positivity) hB).2
    rw [show Real.sqrt t = n+1 by
        grind [Real.sqrt_sq_eq_abs, abs_of_nonneg]] at he
    exact (measure_mono (by grind)).trans he
  exact ((ENNReal.toReal_eq_zero_iff _).mp
(le_antisymm (ge_of_tendsto' (by
      simpa only [mul_zero,mul_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
        (Real.sqrt (2/Real.pi)*β)) fun n =>
   ENNReal.toReal_le_of_le_ofReal (by positivity) (hle n)) ENNReal.toReal_nonneg)).resolve_right (by simp)

/-- For a path reaching the level, the uncapped and capped first-hit tests agree before the cap. -/
theorem firstPassageTime_capped_indicator (hh : ∃ u , β ≤ p u) {F : ℝ≥0 → ℝ≥0∞} :
    (Iio T).indicator F (firstPassageTime p β) = (Iio T).indicator F (cappedBrownianFirstPassage β T p) := by
  classical
  let σ := firstPassageTime p β
  let τ := cappedBrownianFirstPassage β T p
  have ht : τ < T ↔ σ < T := by
    constructor
    · intro h
      have hm := cappedBrownianFirstPassage_mem p β T
      have he := firstPassageTime_eq_capped_of_hit p β T ⟨τ, cappedBrownianFirstPassage_le .. ,by grind⟩
      grind
    · intro h
      have he := firstPassageTime_eq_capped_of_hit p β T ⟨σ,h.le,firstPassageTime_mem p β hh⟩
      grind
  change (Iio T).indicator F σ = (Iio T).indicator F τ
  by_cases hs : σ < T
  · have he := firstPassageTime_eq_capped_of_hit p β T ⟨σ,hs.le,firstPassageTime_mem p β hh⟩
    grind
  simp_all

theorem conditionedH_pos_of_nonneg (hν : 0 ≤ ν) (hx : 0 < x) : 0 < conditionedH ν x := by
  by_cases hzero : ν = 0
  · simp_all [conditionedH]
  · simp only [conditionedH, ite_eq_right hzero]
    apply sub_pos.mpr
    have hνpos  := lt_of_le_of_ne hν (Ne.symm hzero)
    apply (Real.exp_lt_one_iff).2
    nlinarith

theorem brownianHeatDensity_sub_factor {t : ℝ} (ht : 0 < t) :
    brownianHeatDensity t (y - x) - brownianHeatDensity t (y + x) =
      Real.exp (-(x ^ 2 + y ^ 2) / (2 * t)) *
        (2 * Real.sinh (x * y / t) / Real.sqrt (2 * Real.pi * t)) := by
  simp only [brownianHeatDensity, ht, ite_true]
  rw [show - (y - x) ^ 2  / (2 * t) =
      -(x ^ 2 + y ^ 2) / (2 * t) + x * y / t by ring, show - (y + x) ^ 2  / (2 * t) =
      -(x ^ 2 + y ^ 2) / (2 * t) + -(x * y / t) by ring, Real.exp_add, Real.exp_add, Real.sinh_eq]
  ring

/-- The generalized inverse of a real-valued cumulative distribution function. -/
def cdfGeneralizedQuantile (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {x | u ≤ F x}

/-- A probability law with no mass at or below zero has strictly positive common-level
generalized quantiles at every level in `(0,1)`. Right continuity of the CDF at zero supplies a
positive lower bound for its superlevel set. -/
theorem cdfGeneralizedQuantile_pos_of_cdf_zero_nonpos
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : 0 < u) (hu1 : u < 1)
    (hzero : ∀ x ≤ 0, ProbabilityTheory.cdf μ x = 0) :
    0 < cdfGeneralizedQuantile (ProbabilityTheory.cdf μ) u := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((show Tendsto (fun n : ℕ => ProbabilityTheory.cdf μ
      (1 / ((n : ℝ) + 1))) atTop _ by
      have h := ((ProbabilityTheory.cdf μ).right_continuous 0).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun n => by
                                                                                                                      change 0 ≤ 1 / ((n : ℝ) + 1)
                                                                                                                      positivity⟩)
      rw [hzero 0 le_rfl] at h
      assumption).eventually (isOpen_Iio.mem_nhds hu))
  let x₀  := 1 / ((N : ℝ) + 1)
  have hx₀ : 0 < x₀ := by
    positivity
  have hlower : x₀ ≤ sInf ({x | u ≤ ProbabilityTheory.cdf μ x}) := by
    apply le_csInf (by
        obtain ⟨x, hx⟩ := Filter.eventually_atTop.1 ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually (isOpen_Ioi.mem_nhds hu1))
        refine ⟨max x 0, ?_⟩
        grind)
    intro x hx
    by_contra hnot
    have hmono := ProbabilityTheory.monotone_cdf μ (lt_of_not_ge hnot).le
    grind
  apply lt_of_lt_of_le <;> assumption

/-- Pointwise CDF order reverses the order of generalized quantiles whenever the lower CDF reaches
the quantile level and the upper CDF's superlevel set is bounded below. -/
theorem cdfGeneralizedQuantile_antitone
    {F G : ℝ → ℝ} {u : ℝ}
    (hFG : ∀ x, F x ≤ G x)
    (hF : {x | u ≤ F x}.Nonempty)
    (hG : BddBelow {x | u ≤ G x}) :
    cdfGeneralizedQuantile G u ≤ cdfGeneralizedQuantile F u := by
  apply csInf_le_csInf hG hF
  grind

/-- If two probability densities on `(0,∞)` have an increasing likelihood ratio, the second
density assigns no more mass to any lower half-line. -/
theorem integral_Iic_le_of_monotoneDensityRatio {f g r : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) (hnf : ∀ x, 0 ≤ f x) (hzero_f : ∀ x, x ≤ 0 → f x = 0) (hzero_g : ∀ x, x ≤ 0 → g x = 0) (hunit_f : ∫ x, f x = 1) (hunit_g : ∫ x, g x = 1) (hfactor : ∀ x, 0 < x → g x = r x * f x) (hratio : MonotoneOn r (Set.Ioi 0)) :
    ∫ x in Set.Iic z, g x ∂volume ≤
      ∫ x in Set.Iic z, f x ∂volume := by
  by_cases hz : z ≤ 0
  · rw [setIntegral_congr_fun measurableSet_Iic fun x hx => hzero_g x (hx.trans hz),
      setIntegral_congr_fun measurableSet_Iic fun x hx => hzero_f x (hx.trans hz)]
  · have hzpos  := lt_of_not_ge hz
    by_cases hrz : r z ≤ 1
    · apply setIntegral_mono_on 
        hg.integrableOn hf.integrableOn measurableSet_Iic
      intro x hx
      by_cases hx0 : x ≤ 0
      · grind
      · have hxpos  := lt_of_not_ge hx0
        rw [hfactor x hxpos]
        have hratio_xz := hratio hxpos (Set.mem_Ioi.mpr hzpos) hx
        nlinarith [hnf x]
    · have htail :
          ∫ x in Set.Ioi z, f x ∂volume ≤
            ∫ x in Set.Ioi z, g x ∂volume := by
        apply setIntegral_mono_on 
          hf.integrableOn hg.integrableOn measurableSet_Ioi
        intro x hx
        have hxpos  := lt_trans hzpos hx
        have hrzx := hratio (Set.mem_Ioi.mpr hzpos) (Set.mem_Ioi.mpr hxpos) hx.le
        rw [hfactor x hxpos]
        nlinarith [hnf x]
      have hsplit_f :
           ∫ x in Set.Iic z, f x ∂(volume : Measure ℝ)  +
            ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := f) (s := Set.Iic z) measurableSet_Iic hf
        simp_all
      have hsplit_g :
           ∫ x in Set.Iic z, g x ∂(volume : Measure ℝ)  +
            ∫ x in Set.Ioi z, g x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := g) (s := Set.Iic z) measurableSet_Iic hg
        simp_all
      linarith

/-- A translated law may have extra mass to the left of zero. If its positive-half-line mass is
`m≤1` and its likelihood ratio against a normalized positive-half-line law is antitone, then its
full lower-tail distribution function is larger. This is the single-crossing step for the shifted
transition kernels. -/
theorem integral_Iic_ge_of_shiftedAntitoneDensityRatio {f g r : ℝ → ℝ} {m : ℝ} (hf : Integrable f volume) (hg : Integrable g volume) (hng : ∀ x, 0 ≤ g x) (hzero_f : ∀ x, x ≤ 0 → f x = 0) (hunit_f : ∫ x, f x = 1) (hunit_g : ∫ x, g x = 1) (hmpos : 0 < m) (hmle : m ≤ 1) (hpositiveMass :  ∫ x in Set.Ioi 0, g x ∂volume  = m) (hfactor : ∀ x, 0 < x → g x = r x * f x) (hrpos : ∀ x, 0 < x → 0 < r x) (hratio : AntitoneOn r (Set.Ioi 0)) :
    ∫ x in Set.Iic z, f x ∂volume ≤
      ∫ x in Set.Iic z, g x ∂volume := by
  let gpos  := Set.Ioi 0 |>.indicator  fun x => g x / m 
  have hgdiv : Integrable (fun x : ℝ => g x / m) (volume : Measure ℝ) := hg.div_const m
  have hgpos : Integrable gpos (volume : Measure ℝ) := hgdiv.indicator measurableSet_Ioi
  have hngpos : ∀ x, 0 ≤ gpos x := by
    intro x
    by_cases hx : 0 < x
    · simp [gpos, hx]
      bound
    simp [gpos, not_lt.mpr (le_of_not_gt hx)]
  have hzero_gpos : ∀ x, x ≤ 0 → gpos x = 0 := by
    intro x hx
    simp_all [gpos]
  have hunit_gpos : ∫ x, gpos x ∂(volume : Measure ℝ) = 1 := by
    rw [integral_indicator measurableSet_Ioi]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, hpositiveMass]
    field_simp
  let rpos : ℝ → ℝ := fun x => r x / m
  have hrpos' : ∀ x, 0 < x → 0 < rpos x := by
    bound
  have hfactor' : ∀ x, 0 < x → gpos x = rpos x * f x := by
    intro x hx
    simp [gpos, rpos, hx]
    grind
  have hratio' : AntitoneOn rpos (Set.Ioi 0) := by
    intro x hx y hy hxy
    bound
  have hCDFpos : ∫ x in Set.Iic z, f x ∂(volume : Measure ℝ) ≤ ∫ x in Set.Iic z, gpos x ∂(volume : Measure ℝ) := by
      let rinv : ℝ → ℝ := fun x => 1 / rpos x
      have hInvMono : MonotoneOn rinv (Set.Ioi 0) := by
        intro x hx y hy hxy
        bound
      have hfactor' : ∀ x, 0 < x → f x = rinv x * gpos x := by
        grind
      apply integral_Iic_le_of_monotoneDensityRatio <;> assumption
  by_cases hz : z ≤ 0
  · rw [setIntegral_congr_fun measurableSet_Iic fun x hx => hzero_f x (hx.trans hz)]
    simp
    apply setIntegral_nonneg <;> simp_all
  · have hzpos : 0 < z := lt_of_not_ge hz
    have htailScale :
         ∫ x in Set.Ioi z, g x ∂(volume : Measure ℝ)  =
          m * ∫ x in Set.Ioi z, gpos x ∂(volume : Measure ℝ) := by
      calc
         ∫ x in Set.Ioi z, g x ∂(volume : Measure ℝ)  =
            ∫ x in Set.Ioi z, m * gpos x ∂(volume : Measure ℝ) := by
              apply setIntegral_congr_fun measurableSet_Ioi
              intro x hx
              have hxpos : 0 < x := lt_trans hzpos hx
              simp [gpos, hxpos]
              field_simp [hmpos.ne']
        _ = m * ∫ x in Set.Ioi z, gpos x ∂(volume : Measure ℝ) := by
              rw [integral_const_mul]
    have htailpos_le :
        ∫ x in Set.Ioi z, gpos x ∂(volume : Measure ℝ) ≤
          ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) := by
      have hsplitF :
           ∫ x in Set.Iic z, f x ∂(volume : Measure ℝ)  +
            ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := f) (s := Set.Iic z) measurableSet_Iic hf
        simpa [compl_Iic, hunit_f] using hs
      have hsplitGpos :
           ∫ x in Set.Iic z, gpos x ∂(volume : Measure ℝ)  +
            ∫ x in Set.Ioi z, gpos x ∂(volume : Measure ℝ) = 1 := by
        have hs := integral_add_compl (μ := (volume : Measure ℝ))
          (f := gpos) (s := Set.Iic z) measurableSet_Iic hgpos
        simpa [compl_Iic, hunit_gpos] using hs
      linarith
    have htailpos_nonneg :
        0 ≤ ∫ x in Set.Ioi z, gpos x ∂(volume : Measure ℝ) :=
      setIntegral_nonneg measurableSet_Ioi fun x hx => hngpos x
    have htailg_le :
        ∫ x in Set.Ioi z, g x ∂(volume : Measure ℝ) ≤
          ∫ x in Set.Ioi z, f x ∂(volume : Measure ℝ) := by
      rw [htailScale]
      exact (mul_le_of_le_one_left htailpos_nonneg hmle).trans htailpos_le
    grind [integral_add_compl, measurableSet_Iic, compl_Iic]

/-- Completing the square shifts a heat density by the Gaussian exponential tilt. -/
theorem brownianHeatDensity_tilt {t : ℝ} (ht : 0 < t) :
    Real.exp (ν * z - ν ^ 2 * t / 2) * brownianHeatDensity t z =
      brownianHeatDensity t (z - ν * t) := by
  simp only [brownianHeatDensity, ht, ite_true]
  field_simp
  rw [← Real.exp_add, Real.exp_injective.eq_iff]
  grind

theorem brownianHeatDensity_shift_exp {t : ℝ} (ht : 0 < t) :
    Real.exp (-2 * ν * z) * brownianHeatDensity t (z - ν * t) =
      brownianHeatDensity t (z + ν * t) := by
  simp only [brownianHeatDensity, ht, ite_true]
  field_simp
  rw [← Real.exp_add, Real.exp_injective.eq_iff]
  grind

theorem integrable_brownianHeatDensity_translate {t : ℝ} (ht : 0 < t) :
    Integrable (fun y  => brownianHeatDensity t (y + a)) volume := by
  have hmapInt : Integrable (brownianHeatDensity t)
      (volume.map fun y  => y + a) := by
    rw [Measure.IsAddRightInvariant.map_add_right_eq_self a]
    exact integrable_brownianHeatDensity ht
  exact (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mp hmapInt

/-- The avoidance probability, conditional on the current positive state. -/
def lastExitAvoidanceFactor (ν c y : ℝ) : ℝ :=
  if c < y then conditionedH ν (y - c) / conditionedH ν y else 0

/-- The positive conditioned transition chain over an ordered list of absolute observation times.
The initial state is observed at time `t₀`; each later factor uses the elapsed time since the
preceding observation. -/
def conditionedPositiveTimeChainDensity (ν t₀ x₀ : ℝ) :
    List ℝ → List ℝ → ℝ
  | [], [] => 1
  | t :: ts, x :: xs =>
      conditionedPositiveTransitionDensity ν (t - t₀) x₀ x *
        conditionedPositiveTimeChainDensity ν t x ts xs
  | _, _ => 0
termination_by times _ => times.length

/-- The positive-coordinate form of the entrance finite-dimensional density. -/
def conditionedPositiveFDDDensity (ν : ℝ) : List ℝ → List ℝ → ℝ
  | [], [] => 1
  | t :: ts, x :: xs =>
      conditionedPositiveEntranceDensity ν t x *
        conditionedPositiveTimeChainDensity ν t x ts xs
  | _, _ => 0

/-- Reflecting the state and every later coordinate in the negative transition chain gives
exactly the positive Doob transition chain. -/
theorem negativeConditionedTransitionChainDensity_reflect (t : ℝ) (times values : List ℝ) :
    negativeConditionedTransitionChainDensity ν t (-x) times (values.map fun y => -y) =
      conditionedPositiveTimeChainDensity ν t x times values := by
  induction times generalizing t x values with
  | nil =>
      cases values <;>
        simp [negativeConditionedTransitionChainDensity,
          conditionedPositiveTimeChainDensity]
  | cons s ss ih =>
      cases values with
      | nil =>
          simp [negativeConditionedTransitionChainDensity,
            conditionedPositiveTimeChainDensity]
      | cons y ys =>
          simp_all [negativeConditionedTransitionChainDensity, conditionedPositiveTimeChainDensity, negativeConditionedTransitionDensity]

/-- The negative entrance density, after reflecting its coordinates, is the explicit
positive entrance density and transition chain. -/
theorem negativeConditionedFDDDensity_reflect (times values : List ℝ) :
    negativeConditionedFDDDensity ν times (values.map fun y => -y) =
      conditionedPositiveFDDDensity ν times values := by
  cases times with
  | nil =>
      cases values <;>
        simp [negativeConditionedFDDDensity, conditionedPositiveFDDDensity]
  | cons t ts =>
      cases values with
      | nil =>
          rfl
      | cons x xs =>
          simp [negativeConditionedFDDDensity, conditionedPositiveFDDDensity, negativeConditionedTransitionChainDensity_reflect]

/-- The positive finite-dimensional density factors at its first observation into the entrance
density and the successive transition densities. -/
theorem conditionedPositiveFDDDensity_cons (t : ℝ) (times values : List ℝ) :
    conditionedPositiveFDDDensity ν (t :: times) (x :: values) =
      conditionedPositiveEntranceDensity ν t x *
        conditionedPositiveTimeChainDensity ν t x times values := by
  rfl

/-- The final observation time after appending a finite ordered history to a starting time. -/
def conditionedPositiveLastTime (t₀ : ℝ) : List ℝ → ℝ
  | [] => t₀
  | t :: ts => conditionedPositiveLastTime t ts

/-- The final state after appending a finite state history to a starting state. -/
def conditionedPositiveLastState (x₀ : ℝ) : List ℝ → ℝ
  | [] => x₀
  | x :: xs => conditionedPositiveLastState x xs

/-- A continuous path stays in the closed half-line `[c,∞)` after `t` exactly when it does so at
all rational times after `t`. For strict avoidance of the boundary, a separate no-tangency result
is needed; continuity alone only gives this closed-barrier statement. -/
theorem continuous_path_ge_iff_rational_ge (t : ℝ) (ht : 0 ≤ t) :
    (∀ s : ℝ≥0, t < s → c ≤ p s) ↔
      ∀ q : ℚ, ∀ hq : t < (q : ℝ),
        c ≤ p ⟨q, le_trans ht hq.le⟩ := by
  constructor
  · bound
  · intro h s hts
    by_contra hnot
    let F (x : ℝ) := p ⟨max x 0, by positivity⟩
    have hFs : F (s : ℝ) = p s := by
      change p _ = _
      congr 1
      apply Subtype.ext <;> simp_all
    let U  := {x | t < x ∧ F x < c}
    have hUopen : IsOpen U := isOpen_Ioi.inter (isOpen_Iio.preimage (p.continuous.comp ((continuous_max.comp (continuous_id.prodMk continuous_const)).subtype_mk fun x => le_max_right x 0)))
    have hUnonempty : U.Nonempty := ⟨s, hts, by linarith⟩
    obtain ⟨q, hqU⟩ := Rat.denseRange_cast.exists_mem_open hUopen hUnonempty
    grind

/-- If the set of visits to `-c` is bounded, the last-exit time is at most `t` exactly when the
path does not visit `-c` at any later time. -/
theorem negativeLastExitTime_le_iff_no_future_visit (hbounded : BddAbove {u  | p u = -c}) :
    negativeLastExitTime p c ≤ t ↔ ∀ u , t < u → p u ≠ -c := by
  rw [negativeLastExitTime]
  let A  := {u | p u = -c}
  by_cases hA : A.Nonempty
  · constructor
    · intro hlast u htu hu
      have hu_le  := le_csSup hbounded hu
      grind
    grind [csSup_le]
  · constructor
    · intro _ u _ hu
      exact hA ⟨u, hu⟩
    simp [A, Set.not_nonempty_iff_eq_empty.mp hA]

/-- A finite last exit of a continuous path is attained. The hit set is closed, so its supremum
belongs to the set whenever it is nonempty and bounded above. -/
theorem negativeLastExitTime_mem_of_nonempty_bddAbove (hnonempty : ({u  | p u = -c}).Nonempty) (hbounded : BddAbove {u  | p u = -c}) :
    p (negativeLastExitTime p c) = -c := (isClosed_singleton.preimage p.continuous).csSup_mem hnonempty hbounded

/-- Right endpoint of the dyadic mesh cell strictly containing a nonnegative last-exit time.
The strict upper endpoint convention avoids any ambiguity when the last exit itself is dyadic. -/
def dyadicLastExitCeilingTime (n : ℕ) (L : ℝ≥0) : ℝ≥0 :=
  ⟨((Nat.floor ((L : ℝ) * (2 : ℝ) ^ n) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩

/-- The deterministic dyadic ceiling lies strictly after `L` and less than one mesh width
after it. Thus it converges to `L`; each ceiling is a deterministic time on its corresponding
mesh cell. -/
theorem dyadicLastExitCeilingTime_bounds :
    L < (dyadicLastExitCeilingTime n L : ℝ) ∧
      (dyadicLastExitCeilingTime n L : ℝ) ≤ L + 1 / 2 ^ n := by
  let a  := (2 : ℝ) ^ n
  have ha : 0 < a := by positivity
  have hfloor_le : (Nat.floor (_ * a) : ℝ) ≤ (L : ℝ) * a :=
    Nat.floor_le (by positivity)
  have hlt : L * a <  Nat.floor (L * a)  + 1 := by
    bound
  constructor
  · change _ <
      ((Nat.floor (_ * a) + 1 : ℕ) : ℝ) / a
    push_cast
    rw [lt_div_iff₀ ha]
    assumption
  · change ((Nat.floor (_ * a) + 1 : ℕ) : ℝ) / a ≤
      _ + 1 / a
    rw [div_le_iff₀ ha]
    grind

/-- The deterministic dyadic ceiling times converge to the given nonnegative time. -/
theorem dyadicLastExitCeilingTime_coe_tendsto :
    Tendsto (fun n  => (dyadicLastExitCeilingTime n L : ℝ)) atTop (𝓝 L) := by
  have hmesh : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using  tendsto_pow_atTop_nhds_zero_of_lt_one
                  (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add hmesh)
    (fun n => (dyadicLastExitCeilingTime_bounds ..).1.le)
    fun n => (dyadicLastExitCeilingTime_bounds ..).2

/-- Two finite measures on a product of coordinate spaces agree if they agree on every rectangle
whose factors are measurable cylinders. This is the π-system/monotone-class extension used to
turn finite past/future coordinate identities into a full path-history/future factorization. -/
theorem measure_eq_of_cylinder_rectangles {ι ι' : Type*} {α : ι → Type*} {β : ι' → Type*} [∀ i, MeasurableSpace (α i)] [∀ j, MeasurableSpace (β j)] {μ ν : Measure ((∀ i, α i) × (∀ j, β j))} [IsFiniteMeasure μ] (hrect : ∀ s ∈ MeasureTheory.measurableCylinders α,
      ∀ t ∈ MeasureTheory.measurableCylinders β, μ (s ×ˢ t) = ν (s ×ˢ t)) (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  apply MeasureTheory.ext_of_generate_finite (Set.image2 (· ×ˢ ·) (MeasureTheory.measurableCylinders α)
                                                (MeasureTheory.measurableCylinders β))  (_root_.generateFrom_eq_prod
                                                                                    (hC := MeasureTheory.generateFrom_measurableCylinders)
                                                                                    (hD := MeasureTheory.generateFrom_measurableCylinders) ⟨fun _ => Set.univ, fun _ => MeasureTheory.univ_mem_measurableCylinders α,
                                                                                                                                              by ext x; simp⟩ ⟨fun _ => Set.univ, fun _ => MeasureTheory.univ_mem_measurableCylinders β,
                                                                                                                                                     by ext x; simp⟩).symm  (by
      intro u hu v hv huv
      rcases hu with ⟨s, hs, t, ht, rfl⟩
      rcases hv with ⟨s', hs', t', ht', rfl⟩
      refine ⟨s ∩ s', MeasureTheory.inter_mem_measurableCylinders hs hs',
        t ∩ t', MeasureTheory.inter_mem_measurableCylinders ht ht', ?_⟩
      grind) ?_ huniv
  grind

/-- The positive-coordinate state of a negative conditioned path at time `t`. -/
def conditionedPositiveStateAt (t : ℝ≥0) (p : BrownianPath) : ℝ := -(p t)

/-- The positive-coordinate future path, with time origin moved to the deterministic time `t`. -/
def conditionedPositiveFuturePath (t : ℝ≥0) (p : BrownianPath) : BrownianPath :=
  ⟨fun s => -(p (t + s)), (p.continuous.comp (continuous_const.add continuous_id)).neg⟩

/-- The positive-coordinate future on nonnegative rational time offsets. -/
def conditionedPositiveFutureRationalEvals (t : ℝ≥0) (p : BrownianPath) : ℚ → ℝ :=
  fun q => conditionedPositiveFuturePath t p ⟨max (q : ℝ) 0, le_max_right _ _⟩

/-- The positive-coordinate process value at an absolute time. -/
def conditionedPositiveProcessValue (s : ℝ≥0) (p : BrownianPath) : ℝ := -(p s)

/-- The whole positive-coordinate history up to a deterministic time, recorded by its evaluations
on `Set.Iic t`. -/
def conditionedPositiveHistory (t : ℝ≥0) (p : BrownianPath) : Set.Iic t → ℝ :=
  fun s => conditionedPositiveProcessValue s.1 p

/-- The raw natural sigma algebra of the positive-coordinate process at time `t`. -/
@[instance_reducible]
def conditionedPositiveNaturalFiltration (t : ℝ≥0) : MeasurableSpace BrownianPath :=
  ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t),
    MeasurableSpace.comap (conditionedPositiveProcessValue s) inferInstance

theorem measurable_conditionedPositiveProcessValue :
    Measurable (conditionedPositiveProcessValue s) :=
  (ContinuousMap.measurable_eval s).neg

theorem measurable_conditionedPositiveHistory :
    Measurable (conditionedPositiveHistory t) := by
  apply measurable_pi_iff.mpr
  intro s
  exact measurable_conditionedPositiveProcessValue s.1

@[simp]
theorem conditionedPositiveHistory_current :
    conditionedPositiveHistory t p ⟨t, le_rfl⟩ = conditionedPositiveStateAt t p := rfl

/-- The sigma algebra generated by all rational evaluations of the positive-coordinate future. -/
@[instance_reducible]
def conditionedPositiveFutureRationalSigma (t : ℝ≥0) : MeasurableSpace BrownianPath :=
  MeasurableSpace.comap (conditionedPositiveFutureRationalEvals t) inferInstance

@[fun_prop]
theorem measurable_conditionedPositiveStateAt :
    Measurable (conditionedPositiveStateAt t) :=
  (ContinuousMap.measurable_eval t).neg

theorem measurable_conditionedPositiveFutureRationalEvals :
    Measurable (conditionedPositiveFutureRationalEvals t) := by
  apply measurable_pi_iff.mpr
  intro q
  exact (ContinuousMap.measurable_eval _).comp
    (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro s
      exact (ContinuousMap.measurable_eval _).neg)

/-- The conditional law of the rational future evaluation sequence given the current radial
state. -/
def conditionedPositiveFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] : Kernel ℝ (ℚ → ℝ) :=
  condDistrib (conditionedPositiveFutureRationalEvals t)
    (conditionedPositiveStateAt t) P

/-- The regular conditional law of the rational future sequence given the complete path history
up to deterministic time `t`. -/
def conditionedPositiveFutureHistoryKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    Kernel (Set.Iic t → ℝ) (ℚ → ℝ) :=
  condDistrib (conditionedPositiveFutureRationalEvals t)
    (conditionedPositiveHistory t) P

/-- The candidate Markov kernel that first reads the endpoint of a stopped history and then uses
the state-conditioned future kernel. -/
def conditionedPositiveEndpointFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    Kernel (Set.Iic t → ℝ) (ℚ → ℝ) :=
  conditionedPositiveFutureKernel t P ∘ₖ
    Kernel.deterministic (fun h : Set.Iic t → ℝ => h ⟨t, le_rfl⟩) (by fun_prop)

instance isMarkovKernel_conditionedPositiveFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    IsMarkovKernel (conditionedPositiveFutureKernel t P) := by
  dsimp [conditionedPositiveFutureKernel]
  infer_instance

instance isMarkovKernel_conditionedPositiveFutureHistoryKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    IsMarkovKernel (conditionedPositiveFutureHistoryKernel t P) := by
  dsimp [conditionedPositiveFutureHistoryKernel]
  infer_instance

instance isMarkovKernel_conditionedPositiveEndpointFutureKernel (t : ℝ≥0)
    (P : Measure BrownianPath) [IsFiniteMeasure P] :
    IsMarkovKernel (conditionedPositiveEndpointFutureKernel t P) := by
  dsimp [conditionedPositiveEndpointFutureKernel]
  infer_instance

/-- The state/future-coordinate law is the composition product of the state marginal and its
regular conditional future kernel. -/
theorem conditionedPositiveFutureKernel_compProd {P : Measure BrownianPath} [IsFiniteMeasure P] :
     P.map (conditionedPositiveStateAt t)  ⊗ₘ conditionedPositiveFutureKernel t P =
      P.map  fun p =>
        (conditionedPositiveStateAt t p, conditionedPositiveFutureRationalEvals t p)  := compProd_map_condDistrib
                                                                                     (by fun_prop)
                                                                                     (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable

/-- It is enough to check the full-history/future composition-product identity on rectangles
whose history and future factors are finite-coordinate cylinders. The preceding general π-system
theorem extends that finite-coordinate check to the complete product sigma algebra. -/
theorem conditionedPositiveFutureHistoryKernel_ae_eq_endpoint_of_cylinder_rectangles (P : Measure BrownianPath) [IsFiniteMeasure P] (hrect : ∀ s ∈ MeasureTheory.measurableCylinders
        (fun _ : Set.Iic t => ℝ),
      ∀ u ∈ MeasureTheory.measurableCylinders (fun _ : ℚ => ℝ),
        P.map (fun p =>
          (conditionedPositiveHistory t p, conditionedPositiveFutureRationalEvals t p))
            (s ×ˢ u) =
          ((P.map (conditionedPositiveHistory t)) ⊗ₘ
            conditionedPositiveEndpointFutureKernel t P) (s ×ˢ u)) :
    conditionedPositiveFutureHistoryKernel t P =ᵐ[P.map (conditionedPositiveHistory t)]
      conditionedPositiveEndpointFutureKernel t P := (show conditionedPositiveFutureHistoryKernel t P =ᵐ[P.map _] conditionedPositiveEndpointFutureKernel t P ↔ P.map _ =  P.map _  ⊗ₘ conditionedPositiveEndpointFutureKernel t P by
      exact  condDistrib_ae_eq_iff_measure_eq_compProd
              (μ := P)
              (hX := (measurable_conditionedPositiveHistory t).aemeasurable)
              (hY := (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable)
              (κ := conditionedPositiveEndpointFutureKernel t P)).mpr (by
                                                   apply measure_eq_of_cylinder_rectangles
                                                   · assumption
                                                   · simpa using  hrect Set.univ (MeasureTheory.univ_mem_measurableCylinders
                                                        fun _  => ℝ) Set.univ
                                                      (MeasureTheory.univ_mem_measurableCylinders fun _  => ℝ) )

/-- Once the history and endpoint conditional kernels are identified from the FDDs, the
full-filtration conditional expectation is the endpoint-kernel integral for every integrable
future functional. -/
theorem conditionedPositiveFutureHistoryKernel_condExp_of_ae_eq_endpoint {P : Measure BrownianPath} [IsFiniteMeasure P] {G : (ℚ → ℝ) → ℝ} (hG : StronglyMeasurable G) (hGint : Integrable (fun p => G (conditionedPositiveFutureRationalEvals t p)) P) (hkernel : ∀ᵐ p ∂P,
      conditionedPositiveFutureHistoryKernel t P (conditionedPositiveHistory t p) =
        conditionedPositiveFutureKernel t P (conditionedPositiveStateAt t p)) :
    P[fun p => G (conditionedPositiveFutureRationalEvals t p) |
        conditionedPositiveNaturalFiltration t] =ᵐ[P]
      fun p => ∫ x, G x ∂conditionedPositiveFutureKernel t P
        (conditionedPositiveStateAt t p) := by
  rw [← show MeasurableSpace.comap (conditionedPositiveHistory t) inferInstance = conditionedPositiveNaturalFiltration t by
      rw [MeasurableSpace.comap_process_pi]
      apply le_antisymm
      · refine iSup_le fun s => ?_
        exact le_iSup_of_le s.1 (le_iSup_of_le s.2 le_rfl)
      · refine iSup_le fun s => iSup_le fun hst => ?_
        exact le_iSup_of_le ⟨s, hst⟩ le_rfl]
  filter_upwards [  show P[fun p => G _ | (inferInstance : MeasurableSpace _).comap _] =ᵐ[P] fun p => ∫ x, G x ∂conditionedPositiveFutureHistoryKernel t P _ by
      exact  condExp_ae_eq_integral_condDistrib
              (μ := P)
              (hX := measurable_conditionedPositiveHistory t)
              (hY := (measurable_conditionedPositiveFutureRationalEvals t).aemeasurable)
              (f := G) hG hGint  , hkernel] with p hp hk
  grind

/-- The Brownian maximum reference density is Mathlib's exponential density at rate `2ν`. -/
theorem brownianMaximumReferenceLaw_eq_expMeasure :
    brownianMaximumReferenceLaw ν = ProbabilityTheory.expMeasure (2 * ν) := by
  apply withDensity_congr_ae
  filter_upwards [MeasureTheory.volume.ae_ne (0 : ℝ)] with x hx
  by_cases hxpos : 0 < x
  · simp_all [ProbabilityTheory.gammaPDF_eq, hxpos.le]
  grind [ProbabilityTheory.gammaPDF_eq]

/-- The Williams reference law is a probability measure whenever the drift is positive. -/
theorem isProbabilityMeasure_brownianMaximumReferenceLaw (hν : 0 < ν) :
    IsProbabilityMeasure (brownianMaximumReferenceLaw ν) := by
  grind [brownianMaximumReferenceLaw_eq_expMeasure, ProbabilityTheory.isProbabilityMeasure_expMeasure]

/-- Shift a continuous path by a nonnegative time and add a fixed level to all its values. -/
def shiftPathAddConstant (c : ℝ) (z : ℝ≥0 × BrownianPath) : BrownianPath :=
  ⟨fun t => z.2 (z.1 + t) + c, by
    exact (z.2.continuous.comp (continuous_const.add continuous_id)).add continuous_const⟩

/-- Joint continuity of shifting a path and adding a fixed level. -/
theorem continuous_shiftPathAddConstant :
    Continuous  fun z  => shiftPathAddConstant c z  := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun z : (_ × BrownianPath) × _ => _ + c
  fun_prop

/-- The last-exit recentering map is measurable for every fixed level. -/
theorem measurable_negativeConditionedPostLastExitPath :
    Measurable (negativeConditionedPostLastExitPath c) := (continuous_shiftPathAddConstant c).measurable.comp ((measurable_negativeLastExitTime_joint.comp
                                                                                                                  ((measurable_const (a := c)).prodMk measurable_id)).prodMk measurable_id)

/-- The dyadic ceiling map is measurable as a function of the last-exit time. -/
theorem measurable_dyadicLastExitCeilingTime :
    Measurable (dyadicLastExitCeilingTime n) := by
  unfold dyadicLastExitCeilingTime
  fun_prop

/-- Three continuous real paths, viewed as the coordinates of a vector path in `ℝ³`. -/
abbrev BrownianTriple := Fin 3 → BrownianPath

/-- The product of three copies of a one-dimensional path law. -/
def brownianTripleMeasure (W : Measure BrownianPath) : Measure BrownianTriple :=
  Measure.pi fun _ : Fin 3 => W

instance isProbabilityMeasure_brownianTripleMeasure (W : Measure BrownianPath)
    [IsProbabilityMeasure W] : IsProbabilityMeasure (brownianTripleMeasure W) := by
  unfold brownianTripleMeasure
  infer_instance

/-- The drifted vector at time `t`, with drift in the first coordinate. -/
def rogersPitmanVectorAt (μ : ℝ) (V : BrownianTriple) (t : ℝ≥0) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    V i t + (if i = 0 then μ * (t : ℝ) else 0))

/-- The continuous Rogers--Pitman radial path `t ↦ |V_t + μ t e₁|`. -/
def rogersPitmanPath (μ : ℝ) (V : BrownianTriple) : BrownianPath :=
  ⟨fun t => ‖rogersPitmanVectorAt μ V t‖, by
    apply Continuous.norm
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    split_ifs <;> fun_prop⟩

theorem measurable_rogersPitmanPath :
    Measurable  fun V  => rogersPitmanPath μ V  := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable fun V : BrownianTriple => ‖rogersPitmanVectorAt ..‖
  apply Measurable.norm
  apply (PiLp.continuous_toLp ..).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  split_ifs <;> exact ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).add_const _

theorem rogersPitmanPath_zero (V : BrownianTriple) (hV : ∀ i, V i 0 = 0) :
    rogersPitmanPath μ V 0 = 0 := by
  change ‖rogersPitmanVectorAt ..‖ = 0
  apply norm_eq_zero.mpr
  ext i
  simp [rogersPitmanVectorAt, hV]

/-- The probability candidate for the positive conditioned entrance path, obtained by mapping the
product of three Brownian path laws through the radial construction. -/
def rogersPitmanEntranceMeasure (μ : ℝ) (W : Measure BrownianPath) :
    Measure BrownianPath :=
  (brownianTripleMeasure W).map (rogersPitmanPath μ)

instance isProbabilityMeasure_rogersPitmanEntranceMeasure (μ : ℝ)
    (W : Measure BrownianPath) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (rogersPitmanEntranceMeasure μ W) := by
  unfold rogersPitmanEntranceMeasure
  infer_instance

/-- The negative conditioned path is the negative of the positive radial entrance path. -/
def negativeRogersPitmanPath (μ : ℝ) (V : BrownianTriple) : BrownianPath :=
  -(rogersPitmanPath μ V)

theorem measurable_negativeRogersPitmanPath :
    Measurable  fun V  => negativeRogersPitmanPath μ V  := (measurable_rogersPitmanPath μ).neg

/-- The negative entrance candidate is the pushforward under `-R`. -/
def negativeRogersPitmanEntranceMeasure (μ : ℝ) (W : Measure BrownianPath) :
    Measure BrownianPath :=
  (brownianTripleMeasure W).map (negativeRogersPitmanPath μ)

instance isProbabilityMeasure_negativeRogersPitmanEntranceMeasure (μ : ℝ)
    (W : Measure BrownianPath) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (negativeRogersPitmanEntranceMeasure μ W) := by
  unfold negativeRogersPitmanEntranceMeasure
  infer_instance

/-- The `i`th coordinate path under the three-fold product law has the original Brownian path
law. -/
theorem brownianTriple_coordinatePath_hasLaw
    (W : Measure BrownianPath) [IsProbabilityMeasure W] (i : Fin 3) :
    HasLaw (fun V  => V i) W (brownianTripleMeasure W) := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  simp [brownianTripleMeasure, Measure.pi_map_eval]

/-- Each deterministic endpoint has zero mass, without asserting an uncountable common event. -/
theorem lateralGMC_singleton_ae (hZ : IsLateralGMCOf P γ Z) : ∀ᵐ ω ∂P, Z ω {a} = 0 :=
  by
  have hS := (measurableSet_singleton a)
  have hm : AEMeasurable (fun ω => Z ω _) P :=
    (Measure.measurable_coe hS).comp_aemeasurable hZ.2.2.2.1
  apply (lintegral_eq_zero_iff' hm).1
  rw [show (∫⁻ ω, Z ω _ ∂P) = ENNReal.ofReal _ * volume _ by
      rw [← Measure.bind_apply hS hZ.2.2.2.1,
        show P.bind Z = ENNReal.ofReal _ • (volume : Measure ℝ) by
          have hI a b : a < b →
              (P.bind Z) (Ioc a b) = ENNReal.ofReal (2 * Real.pi * (b - a)) := by
            intro hab
            rw [Measure.bind_apply measurableSet_Ioc hZ.2.2.2.1]
            rcases hZ with ⟨_, _, _, _, _, _, _, hinterval, _⟩
            grind
          apply Measure.ext_of_Ioc'
          · simp_all
          · intro a b hab
            rw [hI a b hab, Measure.smul_apply, Real.volume_Ioc, smul_eq_mul,
              ENNReal.ofReal_mul (by positivity)], Measure.smul_apply, smul_eq_mul], (measure_singleton a), mul_zero]

/-- A fixed closed interval and its open-closed version agree almost surely. -/
theorem lateralGMC_Icc_eq_Ioc_ae (hZ : IsLateralGMCOf P γ Z) (hab : a ≤ b) :
    ∀ᵐ ω ∂P, Z ω (Icc a b) = Z ω (Ioc a b) := by
  filter_upwards [lateralGMC_singleton_ae a hZ] with ω hω
  rw [show Icc a b = {a} ∪ Ioc a b by grind, measure_union (by simp) measurableSet_Ioc, hω, zero_add]

/-- A deterministic real translate has exactly the same interval moment, for positive,
zero, and negative exponents. -/
theorem lateralGMC_interval_moment_translation_eq (hZ : IsLateralGMCOf P γ Z) (t : ℝ) :
     ∫⁻ ω,  Z ω (Ioc (a + t) (b + t))  ^ q ∂P  =
      ∫⁻ ω,  Z ω (Ioc a b)  ^ q ∂P := by
  let F (μ : Measure ℝ) := (μ (Ioc a b)) ^ q
  have hF : Measurable F :=
    ENNReal.continuous_rpow_const.measurable.comp (Measure.measurable_coe measurableSet_Ioc)
  let T (μ : Measure ℝ) := μ.map fun s  => s + (-t)
  have hTZ : AEMeasurable (fun ω => T _) P :=
    (Measure.measurable_map _ (by fun_prop)).comp_aemeasurable hZ.2.2.2.1
  have hstat : P.map (fun ω => T _) = _ := hZ.2.2.2.2.2.1 _
  have hpoint ω : F (T (Z ω)) = (Z ω (Ioc (a + t) (b + t))) ^ q := by
    dsimp [F, T]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioc, show (fun s  => s + (-t)) ⁻¹' Ioc a b = Ioc (a + t) (b + t) by simp]
  exact ((lintegral_congr fun ω => (hpoint ω).symm).trans ((lintegral_map' hF.aemeasurable hTZ).symm.trans (by grind))).trans (lintegral_map' hF.aemeasurable hZ.2.2.2.1)

/-- Fixed closed-interval masses have exactly the same moments as their open-closed versions. -/
theorem lateralGMC_Icc_moment_eq_Ioc (hZ : IsLateralGMCOf P γ Z) (hab : a ≤ b) :
     ∫⁻ ω,  Z ω (Icc a b)  ^ q ∂P  = ∫⁻ ω,  Z ω (Ioc a b)  ^ q ∂P := by
  apply lintegral_congr_ae
  filter_upwards [lateralGMC_Icc_eq_Ioc_ae a b hZ hab] with ω hω
  grind

/-- The polar projection of a finite source measure has finite mass on every compact interval.
The bound depends on the compact interval and the continuous radial path. -/
theorem lateralProjectedGMC_Icc_ne_top
    (γ : ℝ) (A : TwoSidedPath) (M : Measure ℂ) [IsFiniteMeasure M]
    (a b : ℝ) :
    lateralProjectedGMC γ A M (Set.Icc a b) < ⊤ := by
  by_cases hab : a ≤ b
  · obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hab) (continuous_abs.comp A.continuous).continuousOn
    let K  := |A s₀|
    let R  := max |a| |b|
    let C  := |γ| * K + |γ * Q γ| * R
    have hK_nonneg : 0 ≤ K := abs_nonneg _
    have hC_nonneg : 0 ≤ C := by
      positivity
    have hweight (x : ℂ)
        (hx : -Real.log ‖x‖ ∈ Set.Icc a b) :
        ENNReal.ofReal (if ‖x‖ = 0 then 0 else
          Real.exp (-γ * A (-Real.log ‖x‖) +
            γ * Q γ * |Real.log ‖x‖|)) ≤ ENNReal.ofReal (Real.exp C) := by
      by_cases hx0 : ‖x‖ = 0
      · simp [hx0]
      · have hAs : |A (-Real.log ‖x‖)| ≤ K := by
          bound
        have hlog : |Real.log ‖x‖| ≤ R := by
          grind
        have hexp : -γ * A (-Real.log ‖x‖) +
            γ * Q γ * |Real.log ‖x‖| ≤ C := by
          calc
            -γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖| ≤ abs γ * abs (A (-Real.log ‖x‖)) +
                  abs (γ * Q γ) * abs (Real.log ‖x‖) := (add_le_add (le_abs_self _) (le_abs_self _)).trans_eq (by simp)
            _ ≤ abs γ * K + abs (γ * Q γ) * R := by
                  gcongr
        bound
    let ρ (x : ℂ) := -Real.log ‖x‖
    have hρ : Measurable ρ := measurable_neg.comp (Real.measurable_log.comp measurable_norm)
    have hpre : MeasurableSet (ρ ⁻¹' Set.Icc a b) :=
      measurableSet_Icc.preimage hρ
    unfold lateralProjectedGMC
    rw [Measure.map_apply hρ measurableSet_Icc,
      withDensity_apply (fun x => ENNReal.ofReal (if ‖x‖ = 0 then 0 else
       Real.exp (-γ * A (ρ x) + γ * Q γ * |Real.log ‖x‖|))) hpre]
    exact lt_of_le_of_lt (by
        apply setLIntegral_mono' hpre
        assumption) (by
      rw [setLIntegral_const]
      apply ENNReal.mul_lt_top <;> simp_all)
  simp_all

/-- A finite random GMC source and any samplewise continuous radial path give the almost-sure
compact-interval finiteness clause of the lateral carrier. -/
theorem ae_lateralProjectedGMC_interval_ne_top (A : Ω → TwoSidedPath) (hM : ∀ ω, IsFiniteMeasure (M ω)) :
    ∀ᵐ ω ∂P, ∀ a b ,
      lateralProjectedGMC γ (A ω) (M ω) (Set.Icc a b) < ⊤ := Filter.Eventually.of_forall fun ω => @lateralProjectedGMC_Icc_ne_top γ _ _ (hM ω)

/-- Integrating any nonnegative measurable test against the lateral projection is equivalent to
integrating its logarithmic-radius pullback against the plane GMC with the radial Wick weight.
This is the full weighted pushforward identity behind the interval formula above. -/
theorem lateralProjectedGMC_lintegral_eq (M : Measure ℂ) (hf : Measurable f) :
    ∫⁻ s, f s ∂lateralProjectedGMC γ A M =
      ∫⁻ x,  ENNReal.ofReal (if ‖x‖ = 0 then 0 else
        Real.exp (-γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖|)) *
          f (-Real.log ‖x‖)  ∂M := by
  let ρ (x : ℂ) := -Real.log ‖x‖
  let w (x : ℂ) := ENNReal.ofReal (if ‖x‖ = 0 then 0 else
Real.exp (-γ * A (ρ x) + γ * Q γ * |Real.log ‖x‖|))
  have hρ : Measurable ρ := measurable_neg.comp (Real.measurable_log.comp measurable_norm)
  have hw : Measurable w := by
    dsimp [w, ρ]
    apply ENNReal.measurable_ofReal.comp
    refine Measurable.ite ?_ measurable_const ?_
    · simp
    fun_prop
  have hpull : Measurable  fun x : ℂ => f _  := hf.comp hρ
  change ∫⁻ s, _ ∂ (M.withDensity w).map ρ  =
    ∫⁻ x,  w x * f (ρ x)  ∂M
  simp [lintegral_map hf hρ, lintegral_withDensity_eq_lintegral_mul M hw hpull]

/-- If `f` is jointly measurable, integrating its sections against a varying finite measure is
jointly measurable in the section parameter and the measure. -/
theorem measurable_lintegral_finiteMeasure_parameter
    {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    {f : X × β → ℝ≥0∞} (hf : Measurable f) :
    Measurable  fun z : X × FiniteMeasure β =>
      ∫⁻ y, f (z.1, y) ∂z.2  := by
  classical
  let diracFinite : X → FiniteMeasure X := fun x =>
    ⟨Measure.dirac x, MeasureTheory.isFiniteMeasure_dirac⟩
  have hpair : Measurable (fun z : X × FiniteMeasure β => (diracFinite z.1, z.2)) := by
    fun_prop
  have hprodEval (s : Set (X × β)) (hs : MeasurableSet s) :
    Measurable (fun z : X × FiniteMeasure β =>
        ((diracFinite z.1).toMeasure.prod z.2.toMeasure) s) := (Measure.measurable_coe hs).comp ((FiniteMeasure.measurable_fun_prod).comp hpair)
  refine Measurable.ennreal_induction
    (motive := fun g : X × β → ℝ≥0∞ =>
      Measurable fun z : X × FiniteMeasure β =>
       ∫⁻ y, g (z.1, y) ∂(z.2 : Measure β)) ?_ ?_ ?_ hf
  · intro c s hs
    have hsec (x : X) : MeasurableSet (Prod.mk x ⁻¹' s) :=
      hs.preimage (measurable_const.prodMk measurable_id)
    have hprodSection (x : X) (μ : FiniteMeasure β) :
        (Measure.dirac x).prod (μ : Measure β) s =
      (μ : Measure β) (Prod.mk x ⁻¹' s) := by
      rw [Measure.prod_apply hs]
      exact lintegral_dirac' x (measurable_measure_prodMk_left hs)
    have hformula (x : X) (μ : FiniteMeasure β) :
        ∫⁻ y, (s.indicator fun _ => c) (x, y) ∂(μ : Measure β) =
          c * ((Measure.dirac x).prod (μ : Measure β) s) := by
      simp_all [← Set.indicator_comp_right]
    simpa only [hformula] using (by fun_prop)
  · rintro g k - hg hk hgm hkm
    simp
    have hsection_meas (z : X × FiniteMeasure β) : Measurable (fun y : β => g (z.1, y)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    measurability
  · intro g hg hgmono hgm
    have hsection_meas (n : ℕ) (z : X × FiniteMeasure β) :
        Measurable (fun y : β => g n (z.1, y)) :=
      (hg n).comp (measurable_const.prodMk measurable_id)
    have hmono (z : X × FiniteMeasure β) : Monotone fun n y => g n (z.1, y) :=
      fun i j hij y => hgmono hij _
    rw [show (fun z : X × FiniteMeasure β =>
        ∫⁻ y, (⨆ n, g ..) ∂(z.2 : Measure β)) =
      fun z => ⨆ n, ∫⁻ y, g .. ∂(z.2 : Measure β) by
        funext z
        exact lintegral_iSup (fun n => hsection_meas ..) (hmono z)]
    fun_prop

/-- Translation is jointly measurable on finite measures. The proof checks evaluations on
measurable sets and writes each evaluation as an integral of a jointly measurable indicator. -/
theorem measurable_translateFiniteMeasure :
    Measurable  fun z : ℝ × FiniteMeasure ℝ => z.2.map  fun s => s + z.1   := Measurable.subtype_mk (by
                                                                            apply Measure.measurable_of_measurable_coe
                                                                            intro A hA
                                                                            have hEq t μ :
                                                                                (μ.map fun s => s + t) A =
                                                                                  ∫⁻ s, A.indicator (fun _ => 1) (s + t) ∂(μ : Measure ℝ) := by
                                                                              rw [Measure.map_apply (by fun_prop) hA]
                                                                              exact (lintegral_indicator_one (by measurability)).symm.trans (by rfl)
                                                                            convert  measurable_lintegral_finiteMeasure_parameter (f :=  fun z => A.indicator (fun _ => 1) (z.2 + z.1) ) (by fun_prop)  using 1
                                                                            funext z
                                                                            exact hEq z.1 z.2)

/-- A bounded window used to approximate a locally finite measure on the line. -/
def translationWindow (n : ℕ) : Set ℝ := Set.Icc (-(n : ℝ)) (n : ℝ)

/-- Finiteness on the standard compact exhaustion of the real line. -/
def LocallyFiniteOnTranslationWindows (μ : Measure ℝ) : Prop :=
  ∀ n : ℕ, μ (translationWindow n) < ⊤

theorem measurableSet_locallyFiniteOnTranslationWindows :
    MeasurableSet {μ  | LocallyFiniteOnTranslationWindows μ} := by
  rw [show {μ  | LocallyFiniteOnTranslationWindows μ} =
      ⋂ n , {μ | μ (translationWindow n) < ⊤} by
        ext μ
        simp [LocallyFiniteOnTranslationWindows]]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_Iio.preimage
    (Measure.measurable_coe measurableSet_Icc)

/-- A countable measurable partition of the line obtained by disjointizing the compact windows. -/
def translationShell (n : ℕ) : Set ℝ := disjointed translationWindow n

theorem translationShell_subset_window :
    translationShell n ⊆ translationWindow n :=
  disjointed_subset _ _

theorem translationShell_pairwise_disjoint :
    Pairwise (Disjoint on translationShell) :=
  disjoint_disjointed _

theorem translationShell_iUnion :  ⋃ n, translationShell n  = Set.univ := by
  change  ⋃ n, disjointed ..  = Set.univ
  rw [iUnion_disjointed]
  ext x
  simp
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨n, abs_le.mp (by linarith)⟩

theorem measurableSet_translationShell (n : ℕ) : MeasurableSet (translationShell n) := by
  change MeasurableSet (disjointed ..)
  rw [disjointed_eq_inter_compl]
  refine measurableSet_Icc.inter ?_
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro hi
  exact measurableSet_Icc.compl

/-- Restrict a measure to a measurable set, retaining it as a finite measure when the mass is
finite and using zero as a measurable fallback otherwise. -/
def finiteRestrictionOnSet (A : Set ℝ) (μ : Measure ℝ) : FiniteMeasure ℝ :=
  if h : μ A < ⊤ then
    ⟨μ.restrict A, (MeasureTheory.isFiniteMeasure_restrict).2 (ne_of_lt h)⟩
  else 0

theorem measurable_finiteRestrictionOnSet {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (finiteRestrictionOnSet A) := by
  have hgood : MeasurableSet {μ : Measure ℝ | μ A < ⊤} :=
    (measurableSet_Iio : MeasurableSet _).preimage
      (Measure.measurable_coe hA)
  have hbase : Measurable  fun μ  => (finiteRestrictionOnSet A μ : Measure ℝ)  := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have heq : (fun μ  => (finiteRestrictionOnSet A μ : Measure ℝ) s) =
        fun μ => if h : μ A < ⊤ then μ (s ∩ A) else 0 := by
      funext μ
      by_cases h : μ A < ⊤
      · simp_all [finiteRestrictionOnSet]
      simp [finiteRestrictionOnSet, h]
    rw [heq]
    exact Measurable.ite hgood (Measure.measurable_coe (hs.inter hA)) measurable_const
  exact Measurable.subtype_mk hbase

/-- A globally measurable extension of translation to locally finite measures. It is the sum of
the translated restrictions to a measurable disjoint exhaustion; on locally finite measures this
agrees with translating the original measure. -/
def locallyFiniteTranslation (z : ℝ × Measure ℝ) : Measure ℝ :=
  Measure.sum (fun n =>
    ((finiteRestrictionOnSet (translationShell n) z.2).map (fun s => s + z.1) : Measure ℝ)
  )

theorem measurable_locallyFiniteTranslation : Measurable locallyFiniteTranslation := by
  let terms (z : ℝ × Measure ℝ) (n : ℕ) := ((finiteRestrictionOnSet (translationShell n) z.2).map  fun s => s + z.1  : Measure ℝ)
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hterm n : Measurable  fun z : ℝ × Measure ℝ => terms z n A  := by
    dsimp [terms]
    exact (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp (measurable_translateFiniteMeasure.comp (measurable_fst.prodMk ((measurable_finiteRestrictionOnSet (measurableSet_translationShell n)).comp
                                                                                                                                          measurable_snd))))
  have hsum z  :=
    Measure.sum_apply (terms z) hA
  convert Measurable.tsum (L := SummationFilter.unconditional ℕ) hterm using 1
  funext z
  exact hsum z

theorem locallyFiniteTranslation_eq_map
    (t : ℝ) (μ : Measure ℝ) (hμ : LocallyFiniteOnTranslationWindows μ) :
    locallyFiniteTranslation (t, μ) = μ.map  fun s => s + t  := by
  classical
  have hfinite n : μ (translationShell n) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono (translationShell_subset_window n))
    exact hμ n
  have hrestrict : Measure.sum (fun n => μ.restrict (translationShell n)) = μ := by
    rw [← Measure.restrict_iUnion translationShell_pairwise_disjoint measurableSet_translationShell, translationShell_iUnion, Measure.restrict_univ]
  have hterm n :
      ((finiteRestrictionOnSet (translationShell n) μ).map fun s => s + t) =
        (μ.restrict (translationShell n)).map  fun s => s + t  := by
    rw [show finiteRestrictionOnSet .. =
        ⟨μ.restrict _, (MeasureTheory.isFiniteMeasure_restrict).2 (ne_of_lt (hfinite n))⟩ by
        grind [finiteRestrictionOnSet]]
    rfl
  calc
    _ =
        Measure.sum  fun n => (μ.restrict (translationShell n)).map fun s => s + t  := by
          simp_all [locallyFiniteTranslation, translationShell]
    _ = _ := (Measure.map_sum (by fun_prop)).symm.trans (by grind)

/-- Pack the circle averages at the origin into a full continuous radial path. -/
def originRadialPath {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ)
    (ω : Ω) : TwoSidedPath :=
  ContinuousMap.mkD (fun s => Xc ω 0 s) 0

/-- One common continuity event identifies the packed path at every real radius. -/
theorem originRadialPath_eval_ae (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) :
    ∀ᵐ ω ∂P, ∀ s , originRadialPath Xc ω s = Xc ω 0 s := by
  filter_upwards [hcont] with ω hω s
  apply ContinuousMap.mkD_apply_of_continuous
  fun_prop

/-- Dense real evaluations detect almost-everywhere measurability of full radial paths. -/
theorem aemeasurable_twoSidedPath_of_eval {A : Ω → TwoSidedPath} (hA : ∀ s, AEMeasurable (fun ω => A ω s) P) : AEMeasurable A P := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let _ := hDc.to_subtype
  have hmE : Measurable (fun p t => p t.1 : TwoSidedPath →  D → ℝ ) := Measurable.of_eval  fun t => ContinuousMap.measurable_eval t.1 
  apply (hmE.measurableEmbedding (by
      intro p q hpq
      apply ContinuousMap.ext
      exact congrFun (hDd.denseRange_val.equalizer p.continuous q.continuous hpq))).aemeasurable_comp_iff.mp
  apply AEMeasurable.of_eval <;> simp_all

/-- The packed origin path is measurable up to a null set under the circle-average witness. -/
theorem originRadialPath_aemeasurable (hc : IsCircleAverage P X Xc) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) :
    AEMeasurable (originRadialPath Xc) P := by
  apply aemeasurable_twoSidedPath_of_eval
  intro s
  exact (hc.2.1 0 s).aemeasurable.congr
    ((originRadialPath_eval_ae hcont).mono fun ω hω => (hω s).symm)

/-- The radial path starts at the equator pin on the same probability space. -/
theorem originRadialPath_zero_ae (hc : IsCircleAverage P X Xc) (hcont : ∀ᵐ ω ∂P, Continuous  fun p : ℂ × ℝ => Xc ω p.1 p.2 ) :
    ∀ᵐ ω ∂P, originRadialPath Xc ω 0 = 0 := by
  filter_upwards [originRadialPath_eval_ae hcont,
    circleAverage_equator_ae_eq_zero X Xc hc] with ω hω hzero
  simp_all

/-- Both halves of the packed path have the Brownian path law. -/
theorem originRadialPath_isBrownian (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IsBrownianReal (fun t ω => originRadialPath Xc ω t) P ∧
      IsBrownianReal (fun t ω => originRadialPath Xc ω (-t)) P := by
  have hpre := circleAverage_origin_preBrownian hX hc
  have heq := originRadialPath_eval_ae hcont
  exact ⟨⟨hpre.1.congr fun t => heq.mono fun ω hω => (hω t).symm, ae_of_all P fun ω => (originRadialPath ..).continuous.comp NNReal.continuous_coe⟩, ⟨hpre.2.1.congr fun t => heq.mono fun ω hω => (hω _).symm, ae_of_all P fun ω =>
                                                                     (originRadialPath ..).continuous.comp NNReal.continuous_coe.neg⟩⟩

/-- The two full half-path coordinate families are independent. -/
theorem originRadialPath_halves_indep (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2)) :
    IndepFun (fun ω => fun t : ℝ≥0 => originRadialPath Xc ω t)
      (fun ω => fun t : ℝ≥0 => originRadialPath Xc ω (-t)) P := by
  apply (circleAverage_origin_preBrownian hX hc).2.2.1.congr
  · filter_upwards [originRadialPath_eval_ae hcont] with ω hω
    grind
  · filter_upwards [originRadialPath_eval_ae hcont] with ω hω
    grind

/-- The radial Wick weight, including its zero value at the origin. -/
def lateralRadialWeight (γ : ℝ) (A : TwoSidedPath) (x : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (if ‖x‖ = 0 then 0 else
    Real.exp (-γ * A (-Real.log ‖x‖) + γ * Q γ * |Real.log ‖x‖|))

/-- Joint measurability includes the radial path, charge, and spatial parameter. -/
theorem measurable_lateralRadialWeight :
    Measurable  fun p : (ℝ × TwoSidedPath) × ℂ =>
      lateralRadialWeight p.1.1 p.1.2 p.2  := by
  apply ENNReal.measurable_ofReal.comp
  apply Measurable.ite
  · measurability
  · fun_prop
  · fun_prop [Q]

/-- Polar projection is jointly measurable on finite plane measures. -/
theorem measurable_lateralProjectedGMC_finite :
    Measurable  fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      lateralProjectedGMC p.1.1 p.1.2 p.2  := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hρ : Measurable (fun x => -Real.log ‖x‖ : ℂ → ℝ) := measurable_neg.comp (Real.measurable_log.comp measurable_norm)
  have hpre  := hS.preimage hρ
  convert  measurable_lintegral_finiteMeasure_parameter (measurable_lateralRadialWeight.indicator
                                                                                                                      (hpre.preimage measurable_snd))  using 1
  funext p
  unfold lateralProjectedGMC
  rw [Measure.map_apply hρ hS, withDensity_apply _ hpre, ← lintegral_indicator hpre]
  rfl

/-- An arbitrary GMC version is almost-everywhere measurable as a measure. -/
theorem equatorGFF_GMC_aemeasurable (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) (hM : IsGMCOf P X γ M) : AEMeasurable M P := by
  obtain ⟨N, hNm, _, hMN⟩ := equatorGFF_GMC_measurable_version hX hγ hγ2 hM
  exact hNm.aemeasurable.congr (hMN.mono fun _ hω => hω.symm)

/-- Removing the radial Wick factor preserves measure-valued AE measurability. -/
theorem lateralProjectedGMC_aemeasurable {A : Ω → TwoSidedPath} (hA : AEMeasurable A P) (hMm : AEMeasurable M P) (hMf : ∀ ω, IsFiniteMeasure (M ω)) :
    AEMeasurable (fun ω => lateralProjectedGMC γ (A ω) (M ω)) P := by
  have hγa : AEMeasurable (fun _  => γ) P := aemeasurable_const
  have hr := measurable_lateralProjectedGMC_finite.comp_aemeasurable ((hγa.prodMk hA).prodMk (@AEMeasurable.subtype_mk Ω _ _ _ M P hMm
                                                                                                  {μ | IsFiniteMeasure μ} hMf))
  assumption

/-- The polar projection assigns no mass to the plane origin, before taking its pushforward. -/
theorem lateralRadialWeight_zero :
    lateralRadialWeight γ A 0 = 0 := by
  simp [lateralRadialWeight]

/-- Reinserting the radial factor cancels the removal weight exactly. -/
theorem lateralRadialWeight_cancel (x : ℂ) :
    lateralRadialWeight γ A x *
      ENNReal.ofReal (Real.exp (γ * A (-Real.log ‖x‖) - γ * Q γ * |Real.log ‖x‖|)) =
        if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [hx, lateralRadialWeight]
  · simp only [lateralRadialWeight, norm_ne_zero_iff.mpr hx, hx, reduceIte]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    simp

/-- The forward radial Wick factor on the full cylinder. -/
def lateralForwardWeight (γ : ℝ) (A : TwoSidedPath) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (γ * A s - γ * Q γ * |s|))

/-- The projected chaos recovers every nonnegative radial test of the original plane chaos,
with its possible atom at the origin removed. No lateral-law assertion is used in this identity. -/
theorem lateralProjectedGMC_reinsert_lintegral (M : Measure ℂ) (hf : Measurable f) :
     ∫⁻ s, lateralForwardWeight γ A s * f s ∂lateralProjectedGMC γ A M  =
      ∫⁻ x, if x = 0 then 0 else f (-Real.log ‖x‖) ∂M := by
  have hg : Measurable  fun s => _ * f s  :=
    (show Measurable (lateralForwardWeight γ A) by
      unfold lateralForwardWeight
      fun_prop).mul hf
  rw [lateralProjectedGMC_lintegral_eq  A M hg]
  apply lintegral_congr
  intro x
  change lateralRadialWeight .. *
    _ = _
  rw [← mul_assoc, show lateralForwardWeight .. =
      ENNReal.ofReal (Real.exp (γ * A (-Real.log ‖x‖) - γ * Q γ * |Real.log ‖x‖|)) by simp [lateralForwardWeight], lateralRadialWeight_cancel]
  simp

/-- The charge coefficient is exactly the polar Jacobian plus the radial Wick variance. -/
theorem gamma_mul_Q_eq (hγ : γ ≠ 0) : γ * Q γ = 2 + γ ^ 2 / 2 := by
  unfold Q
  field_simp

/-- Evaluate the two-sided conditioned path and its lateral mass on a single joint input point. -/
def twoSidedReflectionMassInput (γ : ℝ)
    (z : (BrownianPath × BrownianPath) × Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (Real.exp (γ *
    (if hs : 0 ≤ s then z.1.1 ⟨s, hs⟩ else z.1.2 ⟨-s, by linarith⟩))) ∂z.2

/-- On the physical charge interval, the associated conditioned drift is positive and the
reflection exponent is a positive subcritical moment order. -/
theorem reflectionExponent_in_subcritical_range {α : ℝ} (hγ : 0 < γ) (hα : γ / 2 < α ∧ α < Q γ) :
    0 < Q γ - α ∧ 0 < reflectionExponent γ α ∧
      reflectionExponent γ α < 4 / γ ^ 2 := by
  have hν  := sub_pos.mpr hα.2
  have hsub : Q γ - α < 2 / γ := by
    dsimp [Q]
    linarith
  have hp : 0 < reflectionExponent γ α := by
    unfold reflectionExponent
    positivity
  have hpupper : reflectionExponent γ α < 4 / γ ^ 2 := by
    calc
      2 * (Q γ - α) / γ < 2 * (2 / γ) / γ := by
        gcongr
      _ = _ := by
        ring
  grind

end DOZZ.Proofs
