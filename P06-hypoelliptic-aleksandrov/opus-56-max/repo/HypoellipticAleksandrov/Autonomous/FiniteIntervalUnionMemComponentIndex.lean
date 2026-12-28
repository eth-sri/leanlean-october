module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.ExitProbeValueLinearBound
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import HypoellipticAleksandrov.Evolution.MeasurableOfIntegralMeasurable
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Evolution.TerminalKernelDomainDominationOfMasterEq
public import HypoellipticAleksandrov.Green.GreenPotentials
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology CompactlySupported ENNReal ProbabilityTheory MatrixOrder

namespace KineticAleksandrovChallenge

/-- Nonnegative exit probes have nonnegative actual homogeneous values. -/
theorem exitProbeValueLinear_nonneg {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (f : exitProbeSubmodule) (hbd : ∀ p, 0 ≤ exitProbeCcLinear H T f p):
    0 ≤ exitProbeValueLinear A H E T e f := by
  have hn := exitProbeValue_le_of_boundary A H E hE T e (-f) 0
    (fun p hp => neg_nonpos.mpr (hbd ⟨p, hp⟩))
  have heq := (exitProbeValueLinear A H E T e).map_neg f
  change exitProbeValue A H E T e (-f) = -exitProbeValue A H E T e f at heq
  rw [heq] at hn
  exact neg_nonpos.mp hn

/-- The actual homogeneous values extend to exactly one positive contraction functional
on all compactly supported continuous exit data. -/
theorem existsUnique_stripBoundaryFunctional {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    ∃! ℓ : C_c(stripClosedExit H T, ℝ) →ₚ[ℝ] ℝ,
      (∀ f c, 0 ≤ c →
        (∀ p, |f p| ≤ c) → |ℓ f| ≤ c) ∧
      ∀ f , ℓ (exitProbeCcLinear H T f) = exitProbeValueLinear A H E T e f := by
  obtain ⟨ℓ, hbd, hagree⟩ := exists_positive_extension_of_dense (exitProbeCcLinear H T)
    (exitProbeValueLinear A H E T e)
    (exitProbeValueLinear_bound A H E hE T e)
    (exitProbeValueLinear_nonneg A H E hE T e)
    (exitProbeCc_sq H T) (exitProbeCc_dense H T)
  exact ⟨ℓ, ⟨hbd, hagree⟩, fun k hk => PositiveLinearMap.ext (LinearMap.congr_fun (eq_of_bounded_of_dense (exitProbeCcLinear H T) k.toLinearMap ℓ.toLinearMap
      hk.1 hbd (fun f => (hk.2 f).trans (hagree f).symm) (exitProbeCc_dense H T)))⟩

/-- The strip boundary functional is chosen only from its proved unique characterization. -/
def stripBoundaryFunctional {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    C_c(stripClosedExit H T, ℝ) →ₚ[ℝ] ℝ :=
  (existsUnique_stripBoundaryFunctional A H E hE T e).exists.choose

/-- Full contraction and smooth-probe characterization of the unique boundary functional. -/
theorem stripBoundaryFunctional_spec {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    (∀ f c, 0 ≤ c → (∀ p, |f p| ≤ c) →
      |stripBoundaryFunctional A H E hE T e f| ≤ c) ∧
    ∀ f , stripBoundaryFunctional A H E hE T e
      (exitProbeCcLinear H T f) = exitProbeValueLinear A H E T e f :=
  (existsUnique_stripBoundaryFunctional A H E hE T e).exists.choose_spec

/-- There is exactly one subprobability measure with the full boundary-functional action. -/
theorem existsUnique_strip_exit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    ∃! μ : Measure (stripClosedExit H T), μ univ ≤ 1 ∧
      ∀ f , ∫ p, f p ∂μ =
        stripBoundaryFunctional A H E hE T e f :=
  by
    refine ⟨RealRMK.rieszMeasure (stripBoundaryFunctional A H E hE T e),
      ⟨(by
          have hreg := RealRMK.regular_rieszMeasure (stripBoundaryFunctional A H E hE T e)
          rw [(MeasureTheory.Measure.Regular.innerRegular).measure_eq_iSup isOpen_univ]
          refine iSup_le fun K => iSup_le fun _ => iSup_le fun hKc => ?_
          obtain ⟨f, hf1, hfc, -, hf01⟩ :=
            exists_continuousMap_one_of_isCompact_subset_isOpen hKc isOpen_univ (subset_univ K)
          let g : C_c((↑(stripClosedExit H T)), ℝ) := ⟨f, hfc⟩
          have hg : ∀ x, 0 ≤ g x := fun x => (hf01 x).1
          refine (RealRMK.rieszMeasure_le_of_eq_one (stripBoundaryFunctional A H E hE T e) hg hKc fun x hx => hf1 hx).trans ?_
          have hb := (stripBoundaryFunctional_spec A H E hE T e).1 g 1 zero_le_one fun x => by
            rw [abs_of_nonneg (hg x)]
            exact (hf01 x).2
          calc ENNReal.ofReal ((stripBoundaryFunctional A H E hE T e) g) ≤ ENNReal.ofReal 1 :=
              ENNReal.ofReal_le_ofReal (le_of_abs_le hb)
            _ = 1 := ENNReal.ofReal_one),
        RealRMK.integral_rieszMeasure (stripBoundaryFunctional A H E hE T e)⟩,
      ?_⟩
    intro μ hμ
    let : IsFiniteMeasure μ := ⟨hμ.1.trans_lt (by simp)⟩
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f => by
      simp_all

/-- The exit measure is chosen only from the proved unique full compact-test characterization. -/
def stripExitMeasureOnBoundary {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    Measure (stripClosedExit H T) :=
  (existsUnique_strip_exit A H E hE T e).exists.choose

/-- Full characterization of the unique exit measure on its closed boundary carrier. -/
theorem stripExitMeasureOnBoundary_spec {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    stripExitMeasureOnBoundary A H E hE T e univ ≤ 1 ∧
      ∀ f ,
        ∫ p, f p ∂stripExitMeasureOnBoundary A H E hE T e =
          stripBoundaryFunctional A H E hE T e f :=
  (existsUnique_strip_exit A H E hE T e).exists.choose_spec

/-- Each uniquely characterized exit measure is finite. -/
instance stripExitMeasureOnBoundary_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    IsFiniteMeasure (stripExitMeasureOnBoundary A H E hE T e) :=
  ⟨lt_of_le_of_lt (stripExitMeasureOnBoundary_spec A H E hE T e).1 (by simp)⟩

/-- The physical exit measure is the image of that unique boundary measure. -/
def stripExitOfRealization {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T): Measure Point :=
  (stripExitMeasureOnBoundary A H E hE T e).map Subtype.val

/-- The physical exit measure is finite. -/
instance stripExitOfRealization_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    IsFiniteMeasure (stripExitOfRealization A H E hE T e) := by
  unfold stripExitOfRealization
  infer_instance

/-- Existence and uniqueness precede the definition of a canonical killed family. -/
theorem existsUnique_stripEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval):
    ∃! E , IsStripEvolution A H E := by
  -- The autonomous killed evolution is supplied by the full-coefficient existence theorem.
  obtain ⟨E, hE⟩ : ∃ E , IsStripEvolution A H E := by
    obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
      exists_terminalEvolution (A.evolutionData (intervalDomain_admissible H))
    exact ⟨(S, K), hc, hi, he, hcomp⟩
  -- Uniqueness holds for every realizing pair, rather than for a selected construction.
  exact ⟨E, hE, fun E' hE' => by
      obtain ⟨hS, hK⟩ := terminalEvolution_unique (intervalDomain H) (fun _ => 0)
        (intervalDomain_admissible H) (evolutionCoefficient A.a) (identityDrift 1)
        E'.1 E.1 E'.2 E.2 hE' hE
      grind⟩

/-- The canonical pair is chosen solely from its proved unique characterization. -/
def stripEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval): StripEvolution H :=
  (existsUnique_stripEvolution A H).exists.choose

/-- The canonical pair realizes precisely the autonomous operator on the interval. -/
theorem stripEvolution_spec {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval):
    IsStripEvolution A H (stripEvolution A H) :=
  (existsUnique_stripEvolution A H).exists.choose_spec

/-- The canonical exit measure uses the independently characterized autonomous evolution. -/
def stripExit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H (T : WithTop ℝ)): Measure Point :=
  stripExitOfRealization A H (stripEvolution A H)
    (stripEvolution_spec A H) T e

/-- Each canonical exit measure is finite. -/
instance stripExit_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H (T : WithTop ℝ)): IsFiniteMeasure (stripExit A H T e) := by
  unfold stripExit
  infer_instance

/-- Actual homogeneous probe values are exactly the physical exit integrals. -/
theorem stripExitOfRealization_probe_integral {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (f : exitProbeSubmodule):
    ∫ p, exitProbePhysical f p ∂stripExitOfRealization A H E hE T e =
      exitProbeValue A H E T e f := by
  unfold stripExitOfRealization
  rw [integral_map measurable_subtype_coe.aemeasurable
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable]
  change (∫ p, exitProbeCcLinear H T f p
    ∂stripExitMeasureOnBoundary A H E hE T e) = _
  rw [(stripExitMeasureOnBoundary_spec A H E hE T e).2,
    (stripBoundaryFunctional_spec A H E hE T e).2]
  rfl

/-- The physical measure is supported on the full closed terminal/lateral exit carrier. -/
theorem stripExitOfRealization_compl_closedExit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    stripExitOfRealization A H E hE T e (stripClosedExit H T)ᶜ = 0 := by
  unfold stripExitOfRealization
  rw [Measure.map_apply measurable_subtype_coe
    (isClosed_stripClosedExit H T).measurableSet.compl]
  simp

/-- Every derivative term in the packed operator vanishes outside the test's support. -/
theorem reconstruction_operator_zero_off_tsupport
    (B : FullKineticCoefficient 1) (b : Vec 1 → Vec 1)
    (f : EvolutionVec 1 → ℝ) (x : EvolutionVec 1) (hx : x ∉ tsupport f) :
    transportedOperator B b f x = 0 := by
  have hh (j : Fin 1) :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ)
      (fun h => hx (tsupport_fderiv_apply_subset ℝ (basisV j) h))
  simp [transportedOperator, (fderiv_of_notMem_tsupport (𝕜 := ℝ) hx), hh, Finset.sum_const_zero]

/-- The actual unique exit measure charges no point strictly before its pole. -/
theorem stripExitOfRealization_before_pole {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    stripExitOfRealization A H E hE T e {p | p.time < e.1.time} = 0 := by
  let Ω := stripExitOfRealization A H E hE T e
  let ν := Ω.map reconstructionPhysicalHomeomorph.symm
  let U := {x | evolutionTimeCoord 1 x < e.1.time}
  have hU : IsOpen U := isOpen_lt (evolutionTimeCoord 1).continuous continuous_const
  have hle : ν.restrict U ≤ 0 := by
    apply measure_le_of_smooth_integral_le hU (by rw [Measure.restrict_restrict
      hU.measurableSet, inter_self])
    intro f hf hc hs _
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have he : f (reconstructionPhysicalHomeomorph.symm e.1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have ht := hs hx
      aesop
    have hg : (forwardScalarOperator A.a (exitProbePhysical F)) =ᵐ[
        stripGreenOfKernel H E.2 T e] 0 := by
      filter_upwards [reconstruction_green_ae_time_gt H E.2 T e] with p hp
      rw [exitProbePhysical_operator]
      apply reconstruction_operator_zero_off_tsupport
      intro hx
      exact (not_lt_of_ge hp.le) (hs hx)
    have hz : exitProbeValue A H E T e F = 0 := by
      change f (reconstructionPhysicalHomeomorph.symm e.1) +
        (∫ p, forwardScalarOperator A.a (exitProbePhysical F) p
          ∂stripGreenOfKernel H E.2 T e) = 0
      rw [he, integral_congr_ae hg]
      simp
    have hm : (∫ x, f x ∂ν) = 0 := by
      rw [integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        hf.continuous.measurable.aestronglyMeasurable]
      exact (stripExitOfRealization_probe_integral A H E hE T e F).trans hz
    rw [integral_zero_measure,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))), hm]
  have hz : ν U = 0 := by
    simpa using Measure.le_iff.mp hle univ MeasurableSet.univ
  have hm : ν U = Ω {p | p.time < e.1.time} := by
    rw [Measure.map_apply reconstructionPhysicalHomeomorph.symm.continuous.measurable
      hU.measurableSet]
    rfl
  exact hm.symm.trans hz

/-- Almost every actual exit point has future time and velocity in the closed interval. -/
theorem stripExitOfRealization_ae_closed_future {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    ∀ᵐ p ∂stripExitOfRealization A H E hE T e,
      e.1.time ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi := by
  have hb : ∀ᵐ p ∂stripExitOfRealization A H E hE T e,
      p ∈ stripClosedExit H T := by
    rw [ae_iff]
    exact stripExitOfRealization_compl_closedExit A H E hE T e
  have ht : ∀ᵐ p ∂stripExitOfRealization A H E hE T e,
      e.1.time ≤ p.time := by
    rw [ae_iff]
    simpa using
      stripExitOfRealization_before_pole A H E hE T e
  filter_upwards [hb, ht] with p hp ht
  refine ⟨ht, ?_⟩
  rcases hp with hp | hp
  · simp_all
  · refine ⟨hp.1, ?_⟩
    rcases hp.2 with hv | hv <;> rw [hv]
    · exact ⟨le_rfl, H.ordered.le⟩
    · exact ⟨H.ordered.le, le_rfl⟩

open Metric in
/-- A fixed smooth scalar cutoff equal to one on the unit interval. -/
def reconstructionUnitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, by norm_num⟩

open Metric in
/-- Rescaled position cutoffs are globally smooth, between zero and one. -/
theorem reconstructionUnitBump_properties :
    ContDiff ℝ (⊤ : ℕ∞) reconstructionUnitBump ∧
      HasCompactSupport reconstructionUnitBump ∧
      (∀ x, 0 ≤ reconstructionUnitBump x ∧ reconstructionUnitBump x ≤ 1) ∧
      ∃ D , 0 ≤ D ∧ ∀ x, |deriv reconstructionUnitBump x| ≤ D := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) reconstructionUnitBump := reconstructionUnitBump.contDiff
  obtain ⟨D, hD⟩ := reconstructionUnitBump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  exact ⟨hs, reconstructionUnitBump.hasCompactSupport,
    fun x => ⟨reconstructionUnitBump.nonneg, reconstructionUnitBump.le_one⟩,
    max D 0, le_max_right _ _, fun x => (hD x).trans (le_max_left _ _)⟩

open Metric in
/-- A position cutoff with radius `R` and outer radius `2R`. -/
def reconstructionPositionBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  ⟨R, 2 * R, hR, by linarith⟩

/-- Rescale a scalar cutoff by its physical radius. -/
def scaledScalarCutoff (chi : ℝ → ℝ) (R : ℝ) : ℝ → ℝ := fun s => chi (s/R)

/-- The first derivative has the exact inverse-radius factor. -/
theorem scaledScalarCutoff_deriv (chi : ℝ → ℝ) (hchi : ContDiff ℝ 2 chi)
    (R s : ℝ) :
    deriv (scaledScalarCutoff chi R) s = deriv chi (s/R)/R := by
  change deriv (chi ∘ (fun t => t/R)) s = _
  simpa [div_eq_mul_inv] using ((hchi.differentiable (by norm_num) (s/R)).hasDerivAt.comp s ((hasDerivAt_id s).div_const R)).deriv

open Metric in
/-- Radius rescaling agrees with the previously verified scalar cutoff calculus. -/
theorem reconstructionPositionBump_eq_scaled (R : ℝ) (hR : 0 < R) :
    (reconstructionPositionBump R hR) =
      scaledScalarCutoff reconstructionUnitBump R := by
  funext x
  simp [ContDiffBump.apply, reconstructionPositionBump, reconstructionUnitBump,
    scaledScalarCutoff, sub_zero]
  grind

open Metric in
/-- The cutoff derivative has a uniform inverse-radius bound. -/
theorem reconstructionPositionBump_deriv_bound (R : ℝ) (hR : 0 < R) (D : ℝ)
    (hD : ∀ x, |deriv reconstructionUnitBump x| ≤ D) (x : ℝ) :
    |deriv (reconstructionPositionBump R hR) x| ≤ D / R := by
  rw [reconstructionPositionBump_eq_scaled]
  -- Uniform first-derivative bounds acquire one inverse-radius factor.
  rw [scaledScalarCutoff_deriv (↑reconstructionUnitBump) (reconstructionUnitBump_properties.1.of_le (by simp)), abs_div, abs_of_pos hR]
  exact div_le_div_of_nonneg_right (hD _) hR.le

open Metric in
/-- Expanding position cutoffs eventually equal one at every fixed position. -/
theorem reconstructionPositionBump_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => reconstructionPositionBump (n + 1) (by positivity) x)
      atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have hn := (tendsto_natCast_atTop_atTop.eventually_ge_atTop (|x|))
  filter_upwards [hn] with n hn
  symm
  apply (reconstructionPositionBump (n + 1) (by positivity)).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero]
  change |x| ≤ n + 1
  linarith

/-- Smoothness in packed coordinates supplies physical continuity. -/
theorem reconstruction_smooth_physical_continuous (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph)) :
    Continuous phi := by
  have hh := hphi.continuous.comp reconstructionPhysicalHomeomorph.symm.continuous
  have heq : (phi ∘ reconstructionPhysicalHomeomorph) ∘
      reconstructionPhysicalHomeomorph.symm = phi := by
    funext p
    exact congrArg phi (reconstructionPhysicalHomeomorph.apply_symm_apply p)
  rwa [heq] at hh

/-- The same endpoint bound needs only the physical time and position slice at the point. -/
theorem reconstruction_closed_velocity_slice_bound
    (H : Interval) (phi : Point → ℝ) (hc : Continuous phi) (M : ℝ)
    (p : Point) (hp : p.velocity 0 ∈ Icc H.lo H.hi)
    (hb : ∀ v ∈ H.carrier, |phi ⟨p.time, p.position, fun _ => v⟩| ≤ M) :
    |phi p| ≤ M := by
  let f : ℝ → ℝ := fun v => |phi ⟨p.time, p.position, fun _ => v⟩|
  have hf : Continuous f :=
    (hc.comp ((KineticPoint.homeomorphProd 1).symm.continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk
        (continuous_pi fun _ => continuous_id))))).abs
  have hcl : p.velocity 0 ∈ closure (Ioo H.lo H.hi) := by
    rw [closure_Ioo H.ordered.ne]
    exact hp
  have hh := le_on_closure (f := f) (g := fun _ => M) hb
    hf.continuousOn continuousOn_const hcl
  have he : (fun _ : Fin 1 => p.velocity 0) = p.velocity := by
    ext i
    rw [Fin.eq_zero i]
  simpa only [f, he] using hh

/-- Exact derivative of a scalar cutoff depending only on transported position. -/
theorem reconstruction_position_cutoff_fderiv (chi : ℝ → ℝ)
    (hchi : Differentiable ℝ chi) (x w : EvolutionVec 1) :
    fderiv ℝ (fun y => chi (transportedCoord 1 y 0)) x w =
      deriv chi (transportedCoord 1 x 0) * transportedCoord 1 w 0 := by
  let c :=
    (ContinuousLinearMap.proj 0).comp (transportedCoord 1)
  simpa only using! (congrArg (fun L => L w) ((hchi (c x)).hasDerivAt.comp_hasFDerivAt x c.hasFDerivAt).fderiv)

/-- Only the transport derivative contributes to a pure position cutoff product. -/
theorem reconstruction_position_cutoff_operator
    (B : FullKineticCoefficient 1) (b : Vec 1 → Vec 1)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ (⊤ : ℕ∞) chi)
    (f : EvolutionVec 1 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : EvolutionVec 1) :
    transportedOperator B b (fun y => chi (transportedCoord 1 y 0) * f y) x =
      chi (transportedCoord 1 x 0) * transportedOperator B b f x +
        b (diffusedCoord 1 x) 0 * deriv chi (transportedCoord 1 x 0) * f x := by
  let c := fun y => chi (transportedCoord 1 y 0)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c :=
    hchi.comp ((contDiff_apply ℝ ℝ 0).comp (transportedCoord 1).contDiff)
  have hcd := hc.differentiable (by simp)
  have hfd := hf.differentiable (by simp)
  have hcv (y : EvolutionVec 1) : fderiv ℝ c y (basisV 0) = 0 := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisV, transportedCoord_packPoint, Pi.zero_apply, mul_zero]
  have hct : fderiv ℝ c x basisT = 0 := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisT, transportedCoord_packPoint, Pi.zero_apply, mul_zero]
  have hcz : fderiv ℝ c x (basisZ 0) = deriv chi (transportedCoord 1 x 0) := by
    rw [reconstruction_position_cutoff_fderiv _ (hchi.differentiable (by simp))]
    simp only [basisZ, transportedCoord_packPoint, Pi.single_eq_same, mul_one]
  have hv : (fun y => fderiv ℝ (fun z => c z * f z) y (basisV 0)) =
      fun y => c y * fderiv ℝ f y (basisV 0) := by
    funext y
    rw [fderiv_fun_mul (hcd y) (hfd y)]
    simp_all
  have hfv : Differentiable ℝ (fun y => fderiv ℝ f y (basisV (0 : Fin 1))) :=
    ((hf.contDiff_fderiv_apply (m := (⊤ : ℕ∞)) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  simp only [transportedOperator, Fin.sum_univ_one]
  rw [hv, fderiv_fun_mul (hcd x) (hfd x), fderiv_fun_mul (hcd x) (hfv x)]
  simp only [add_apply, smul_apply,
    hcv, hct, hcz, mul_zero]
  ring

open Metric in
/-- An arbitrary smooth physical test becomes a compact probe, with no cutoff error
in time or velocity on the specified future closed slab. -/
theorem exists_reconstruction_position_probe {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (H : Interval) (a T : ℝ)
    (phi : Point → ℝ)
    (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph))
    (bx : ContDiffBump (0 : ℝ)) :
    ∃ F ,
      (∀ p, a ≤ p.time → p.time ≤ T → p.velocity 0 ∈ Icc H.lo H.hi →
        exitProbePhysical F p = bx (p.position 0) * phi p) ∧
      ∀ p, a ≤ p.time → p.time ≤ T → p.velocity 0 ∈ Icc H.lo H.hi →
        forwardScalarOperator A.a (exitProbePhysical F) p =
          bx (p.position 0) * forwardScalarOperator A.a phi p +
            p.velocity 0 * deriv bx (p.position 0) * phi p := by
  let Rt := max |a| |T| + 1
  let Rv := max |H.lo| |H.hi| + 1
  let bt := reconstructionPositionBump Rt (by positivity)
  let bv := reconstructionPositionBump Rv (by positivity)
  let f := phi ∘ reconstructionPhysicalHomeomorph
  let g := fun x =>
    bt (evolutionTimeCoord 1 x) * bv (diffusedCoord 1 x 0) * bx (transportedCoord 1 x 0) * f x
  have reconstruction_product_cutoff_compact : HasCompactSupport (fun x => bt (evolutionTimeCoord 1 x) * bv (diffusedCoord 1 x 0) *
        bx (transportedCoord 1 x 0) * f x) := by
    let R := max bt.rOut (max bv.rOut bx.rOut)
    apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 R)
      (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have hn : bt (evolutionTimeCoord 1 x) ≠ 0 ∧ bv (diffusedCoord 1 x 0) ≠ 0 ∧
        bx (transportedCoord 1 x 0) ≠ 0 := by
      simp_all
    have ht : |evolutionTimeCoord 1 x| < bt.rOut := by
      have hh : evolutionTimeCoord 1 x ∈ Function.support bt := hn.1
      rw [bt.support_eq] at hh
      simpa using hh
    have hv : |diffusedCoord 1 x 0| < bv.rOut := by
      have hh : diffusedCoord 1 x 0 ∈ Function.support bv := hn.2.1
      rw [bv.support_eq] at hh
      simpa using hh
    have hz : |transportedCoord 1 x 0| < bx.rOut := by
      have hh : transportedCoord 1 x 0 ∈ Function.support bx := hn.2.2
      rw [bx.support_eq] at hh
      simpa using hh
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (bt.rOut_pos.le.trans (le_max_left _ _))]
    intro i
    fin_cases i
    · exact ht.le.trans (le_max_left _ _)
    · exact hv.le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hz.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  let F : exitProbeSubmodule := ⟨g, ((bt.contDiff.comp (evolutionTimeCoord 1).contDiff).mul
      (bv.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp
        (diffusedCoord 1).contDiff))).mul
      (bx.contDiff.comp ((contDiff_apply ℝ ℝ 0).comp
        (transportedCoord 1).contDiff)) |>.mul hphi, reconstruction_product_cutoff_compact⟩
  have hloc (p : Point) (ha : a ≤ p.time) (hT : p.time ≤ T)
      (hv : p.velocity 0 ∈ Icc H.lo H.hi) :
      g =ᶠ[𝓝 (reconstructionPhysicalHomeomorph.symm p)]
        (fun x => bx (transportedCoord 1 x 0) * f x) := by
    have ht : |p.time| < Rt := by
      grind
    have hv' : |p.velocity 0| < Rv := by
      grind
    filter_upwards [((bt.eventuallyEq_one_of_mem_ball
      (show evolutionTimeCoord 1 (reconstructionPhysicalHomeomorph.symm p) ∈ ball 0 bt.rIn by
        rw [mem_ball, Real.dist_eq, sub_zero]
        exact ht)).comp_tendsto (evolutionTimeCoord 1).continuous.continuousAt), ((bv.eventuallyEq_one_of_mem_ball
      (by
        rw [mem_ball, Real.dist_eq, sub_zero]
        exact hv')).comp_tendsto
      (((continuous_apply 0).comp (diffusedCoord 1).continuous).continuousAt))] with x hx hy
    simp [Function.comp_apply, Pi.one_apply] at hx hy
    dsimp only [g]
    simp_all
  refine ⟨F, ?_, ?_⟩
  · intro p ha hT hv
    change g (reconstructionPhysicalHomeomorph.symm p) = _
    rw [(hloc p ha hT hv).eq_of_nhds]
    simp only [f, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  · intro p ha hT hv
    rw [exitProbePhysical_operator]
    rw [reconstruction_transportedOperator_congr _ _ (hloc p ha hT hv),
      reconstruction_position_cutoff_operator _ _ bx bx.contDiff f hphi]
    -- The physical operator of every smooth packed test agrees with the native packed operator.
    have reconstruction_physical_operator_packed : forwardScalarOperator A.a phi p =
          transportedOperator (evolutionCoefficient A.a) (identityDrift 1)
            (phi ∘ reconstructionPhysicalHomeomorph) (reconstructionPhysicalHomeomorph.symm p) := by
      let x := reconstructionPhysicalHomeomorph.symm p
      have heq : (phi ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 =
          phi ∘ reconstructionPhysicalHomeomorph := rfl
      have hs : ContDiffAt ℝ 2 ((phi ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x := by
        rw [heq]
        exact (hphi.of_le (by simp)).contDiffAt
      have hop := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hs
      rw [heq, reconstruction_scalar_operator_swap] at hop
      have hx : sectionTwoPoint (evolutionHomeomorph 1 x) = p :=
        reconstructionPhysicalHomeomorph.apply_symm_apply p
      grind
    rw [← reconstruction_physical_operator_packed]
    simp only [f, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl

/-- The actual identity holds for every globally smooth test bounded, together with its
operator, on the open velocity strip. No derivative of the coefficient enters the bound. -/
theorem strip_identity_bounded_smooth_future_of_realization {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (phi : Point → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph)) (hb : ∃ M , ∀ p, e.1.time ≤ p.time → p.time ≤ T →
      p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  obtain ⟨M, hM⟩ := hb
  let bx (n : ℕ) := reconstructionPositionBump (n + 1) (by positivity)
  choose F hF hK using fun n => exists_reconstruction_position_probe A H e.1.time T phi hphi
    (bx n)
  let Ω := stripExitOfRealization A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  have hΩ := stripExitOfRealization_ae_closed_future A H E hE T e
  have hΓ : ∀ᵐ p ∂Γ, e.1.time ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e,
      reconstruction_green_ae_time_gt H E.2 T e] with p hp ht
    exact ⟨ht.le, hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hval (n : ℕ) : (exitProbePhysical (F n)) =ᵐ[Ω]
      fun p => bx n (p.position 0) * phi p := by
    filter_upwards [hΩ] with p hp
    exact hF n p hp.1 hp.2.1 hp.2.2
  have hsrc (n : ℕ) : (forwardScalarOperator A.a (exitProbePhysical (F n))) =ᵐ[Γ]
      fun p => bx n (p.position 0) * forwardScalarOperator A.a phi p +
        p.velocity 0 * deriv (bx n) (p.position 0) * phi p := by
    filter_upwards [hΓ] with p hp
    exact hK n p hp.1 hp.2.1 hp.2.2
  have hvlim : Tendsto (fun n => ∫ p, exitProbePhysical (F n) p ∂Ω) atTop
      (𝓝 (∫ p, phi p ∂Ω)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
    · intro n
      exact (exitProbePhysical_continuous_compact (F n)).1.measurable.aestronglyMeasurable
    · simp
    · intro n
      filter_upwards [hval n, hΩ] with p hp hs
      rw [Real.norm_eq_abs, hp, abs_mul, abs_of_nonneg (bx n).nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (bx n).le_one).trans
        (reconstruction_closed_velocity_slice_bound H phi (reconstruction_smooth_physical_continuous phi hphi) M p hs.2.2
          (fun v hv => (hM ⟨p.time, p.position, fun _ => v⟩ hs.1 hs.2.1 hv).1))
    · filter_upwards [hΩ] with p hp
      have hq := (reconstructionPositionBump_tendsto (p.position 0)).mul_const (phi p)
      grind
  obtain ⟨D, hDn, hD⟩ := reconstructionUnitBump_properties.2.2.2
  let V := max |H.lo| |H.hi|
  have hV : 0 ≤ V := (abs_nonneg H.lo).trans (le_max_left _ _)
  have hvbd (p : Point) (hp : p.velocity 0 ∈ Icc H.lo H.hi) : |p.velocity 0| ≤ V := by
    grind
  have hsmeas (n : ℕ) : AEStronglyMeasurable
      (forwardScalarOperator A.a (exitProbePhysical (F n))) Γ :=
    (exitProbeOperatorDatum A (F n)).measurable.aestronglyMeasurable
  have hslim : Tendsto
      (fun n => ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ) atTop
      (𝓝 (∫ p, forwardScalarOperator A.a phi p ∂Γ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => M + V * D * M)
    · assumption
    · simp
    · intro n
      filter_upwards [hsrc n, stripGreenOfKernel_ae_mem_stripPast H E.2 T e, hΓ]
        with p hp hs ht
      have hh := hM p ht.1 ht.2.1 hs.2
      rw [hp]
      calc
        _ ≤ |bx n (p.position 0) * forwardScalarOperator A.a phi p| +
            |p.velocity 0 * deriv (bx n) (p.position 0) * phi p| := abs_add_le _ _
        _ ≤ M + V * D * M := by
          simp [abs_mul, abs_of_nonneg (bx n).nonneg]
          apply add_le_add
          · exact (mul_le_of_le_one_left (abs_nonneg _) (bx n).le_one).trans hh.2
          · exact mul_le_mul
              (mul_le_mul (hvbd p ⟨hs.2.1.le, hs.2.2.le⟩) ((reconstructionPositionBump_deriv_bound _ (by positivity) D hD _).trans (by
          apply (div_le_iff₀ (by positivity)).mpr
          nlinarith)) (abs_nonneg _) hV) hh.1 (abs_nonneg _)
              (mul_nonneg hV hDn)
    · filter_upwards [hΓ] with p hp
      have reconstructionPositionBump_deriv_tendsto : Tendsto (fun n : ℕ => deriv
            (reconstructionPositionBump (n + 1) (by positivity)) (p.position 0)) atTop (𝓝 0) := by
        obtain ⟨D, _, hD⟩ := reconstructionUnitBump_properties.2.2.2
        apply squeeze_zero_norm (fun n => ?_)
          (by
            simpa using
              tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D)
        rw [Real.norm_eq_abs]
        exact reconstructionPositionBump_deriv_bound _ (by positivity) D hD (p.position 0)
      have hq := ((reconstructionPositionBump_tendsto (p.position 0)).mul_const
        (forwardScalarOperator A.a phi p)).add
        (((reconstructionPositionBump_deriv_tendsto).const_mul
          (p.velocity 0)).mul_const (phi p))
      grind
  have hpole : Tendsto (fun n => exitProbePhysical (F n) e.1) atTop (𝓝 (phi e.1)) := by
    have ht := (WithTop.coe_lt_coe.mp e.2.1).le
    have hv : e.1.velocity 0 ∈ Icc H.lo H.hi := ⟨e.2.2.1.le, e.2.2.2.le⟩
    have hh := (reconstructionPositionBump_tendsto (e.1.position 0)).mul_const (phi e.1)
    grind
  have hi (n : ℕ) : exitProbePhysical (F n) e.1 =
      (∫ p, exitProbePhysical (F n) p ∂Ω) -
        ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ := by
    have hh := stripExitOfRealization_probe_integral A H E hE T e (F n)
    change (∫ p, exitProbePhysical (F n) p ∂Ω) =
      exitProbePhysical (F n) e.1 +
        ∫ p, forwardScalarOperator A.a (exitProbePhysical (F n)) p ∂Γ at hh
    linarith
  exact tendsto_nhds_unique hpole ((hvlim.sub hslim).congr (fun n => (hi n).symm))

/-- The bounded smooth identity under the source's time-uniform open-velocity bounds. -/
theorem strip_identity_bounded_smooth_of_realization {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (phi : Point → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ reconstructionPhysicalHomeomorph)) (hb : ∃ M , ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    phi e.1 = (∫ p, phi p ∂stripExitOfRealization A H E hE T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂stripGreenOfKernel H E.2 T e := by
  apply strip_identity_bounded_smooth_future_of_realization A H E hE T e phi hphi
  tauto

/-- The unique native coordinate direction agrees with scalar differentiation,
including Mathlib's total derivative convention at nonsmooth points. -/
theorem scalar_deriv_eq_native (f : Vec 1 → ℝ) (v : Vec 1) :
    deriv (fun t => f (fun _ => t)) (v 0) = (fderiv ℝ f v) (basisVec 0) := by
  have he := congrArg (fun L => L 1) (scalarToVecOneContinuousLinearEquiv.comp_right_fderiv
    (f := f) (x := v 0))
  have h1 : (scalarToVecOneContinuousLinearEquiv : ℝ →L[ℝ] Vec 1) 1 =
      basisVec 0 := scalarToVecOneContinuousLinearEquiv_one
  have hv : scalarToVecOneContinuousLinearEquiv (v 0) = v := by
    ext i
    have hi := Fin.eq_zero i
    subst i
    rfl
  rwa [ContinuousLinearMap.comp_apply, h1, hv] at he

/-- Native position differentiation is the scalar position derivative. -/
theorem kineticPositionGradient_scalar (u : Point → ℝ) (p : Point) :
    kineticPositionGradient u p 0 =
      deriv (fun x => u ⟨p.time, fun _ => x, p.velocity⟩) (p.position 0) := (scalar_deriv_eq_native (fun x => u ⟨p.time, x, p.velocity⟩) p.position).symm

/-- Native velocity differentiation is the scalar velocity derivative. -/
theorem kineticVelocityGradient_scalar (u : Point → ℝ) (p : Point) :
    kineticVelocityGradient u p 0 =
      deriv (fun v => u ⟨p.time, p.position, fun _ => v⟩) (p.velocity 0) := (scalar_deriv_eq_native (fun v => u ⟨p.time, p.position, v⟩) p.velocity).symm

/-- The native velocity Hessian is the second scalar velocity derivative. -/
theorem kineticVelocityHessian_scalar (u : Point → ℝ) (p : Point) :
    kineticVelocityHessian u p 0 0 =
      deriv (deriv (fun v => u ⟨p.time, p.position, fun _ => v⟩)) (p.velocity 0) := by
  let g :=
    fun v => kineticVelocityGradient u ⟨p.time, p.position, v⟩
  have hg : (fun t => g (fun _ => t) 0) =
      deriv (fun w => u ⟨p.time, p.position, fun _ => w⟩) := by
    funext t
    exact kineticVelocityGradient_scalar u ⟨p.time, p.position, fun _ => t⟩
  have he := scalar_deriv_eq_native (fun v => g v 0) p.velocity
  rw [hg] at he
  have hi : (fderiv ℝ (fun v => g v 0) p.velocity) (basisVec 0) =
      (fderiv ℝ g p.velocity (basisVec 0)) 0 := by
    let E := scalarToVecOneContinuousLinearEquiv.symm
    change (fderiv ℝ (E ∘ g) p.velocity) (basisVec 0) = _
    rw [E.comp_fderiv]
    rfl
  exact hi.symm.trans he.symm

/-- The literal physical kinetic operator annihilates constant tests. -/
theorem reconstruction_forwardScalarOperator_const (a : ℝ → ℝ → ℝ) (c : ℝ) (p : Point) :
    forwardScalarOperator a (fun _ => c) p = 0 := by
  simp [forwardScalarOperator, kineticTimeDerivative, kineticPositionGradient_scalar,
    kineticVelocityHessian_scalar]

/-- The actual finite-horizon exit measure is a probability measure. -/
theorem stripExitOfRealization_mass_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)):
    stripExitOfRealization A H E hE T e univ = 1 := by
  have hi := strip_identity_bounded_smooth_of_realization A H E hE T e
    (fun _ => 1) contDiff_const (by
      refine ⟨1, fun p _ => ?_⟩
      simp only [abs_one, le_refl, reconstruction_forwardScalarOperator_const, abs_zero,
        zero_le_one, and_self])
  simp only [reconstruction_forwardScalarOperator_const, integral_zero, sub_zero,
    integral_const, smul_eq_mul, mul_one, Measure.real] at hi
  exact (ENNReal.toReal_eq_one_iff _).mp hi.symm

/-- The actual exit measure carries the probability instance with no extra hypothesis. -/
instance stripExitOfRealization_isProbabilityMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)):
    IsProbabilityMeasure (stripExitOfRealization A H E hE T e) :=
  ⟨stripExitOfRealization_mass_one A H E hE T e⟩

/-- The canonical finite-horizon exit measure has total mass one. -/
theorem stripExit_mass_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H T): stripExit A H T e univ = 1 :=
  stripExitOfRealization_mass_one A H _
    (stripEvolution_spec A H) T e

/-- The canonical exit family consists of probability measures. -/
instance stripExit_isProbabilityMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H T): IsProbabilityMeasure (stripExit A H T e) :=
  ⟨stripExit_mass_one A H T e⟩

/-- The canonical autonomous Green measure uses the unique autonomous evolution. -/
def stripGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T): Measure Point :=
  stripGreenOfKernel H (stripEvolution A H).2 T e

/-- The canonical autonomous measure obeys the exact finite-horizon quadratic bound. -/
theorem stripGreen_finite_quadratic_mass {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) (e : StripPole H T):
    stripGreen A H T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) :=
  stripGreenOfRealization_quadratic_mass A H _
    (stripEvolution_spec A H) T e

/-- A finite valid pole is also valid for the infinite terminal horizon. -/
def stripPoleInfinite (H : Interval) (T : ℝ) (e : StripPole H T) :
    StripPole H ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩

/-- Truncating the actual infinite-horizon Green measure gives the finite-horizon measure. -/
theorem stripGreenOfKernel_horizonRestriction (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) :
    stripGreenOfKernel H K T e =
      (stripGreenOfKernel H K ⊤ (stripPoleInfinite H T e)).restrict {p | p.time < T} := by
  let R := ENNReal.ofReal (T - e.1.time)
  have hh := greenMeasure_horizonRestriction K e.1.time R ⊤ le_top
    (Measure.dirac (stripPoleState H T e))
    (greenMeasure K e.1.time R (stripHorizon_pos H T e) _)
    (greenMeasure K e.1.time ⊤ ENNReal.zero_lt_top _)
    (greenMeasure_spec K _ _ _ _) (greenMeasure_spec K _ _ _ _)
  have hm : Measurable (fun q : ElapsedTime R × EvolutionAmbientState 1 =>
      (elapsedInclusion (show R ≤ ⊤ from le_top) q.1, q.2)) :=
    ((measurable_elapsedInclusion le_top).comp measurable_fst).prodMk measurable_snd
  have hs : {q : ElapsedTime ⊤ × EvolutionAmbientState 1 | ENNReal.ofReal q.1.1 < R} =
      elapsedPhysicalPoint e.1.time ⁻¹' {p | p.time < T} := by
    ext q
    change ENNReal.ofReal q.1.1 < ENNReal.ofReal (T - e.1.time) ↔ e.1.time + q.1.1 < T
    rw [ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1))]
    constructor <;> intro h <;> linarith
  have hh' := congrArg (fun μ => μ.map (elapsedPhysicalPoint e.1.time)) hh
  rwa [Measure.map_map (measurable_elapsedPhysicalPoint _ _) hm, hs,
    ← Measure.restrict_map (measurable_elapsedPhysicalPoint _ _)
      (show MeasurableSet {p : Point | p.time < T} from
        (isOpen_Iio.preimage continuous_time).measurableSet)] at hh'

/-- The canonical Green measure has the exact quadratic bound at every admitted horizon. -/
theorem stripGreen_quadratic_mass {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T):
    stripGreen A H T e univ ≤
      ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam)) := by
  cases T with
  | top =>
    -- The quadratic barrier controls total Green mass even at the infinite horizon.
    show stripGreenOfKernel H (stripEvolution A H).2 ⊤ e univ ≤
        ENNReal.ofReal ((e.1.velocity 0 - H.lo) * (H.hi - e.1.velocity 0) / (2 * lam))
    let T (n : ℕ) := e.1.time + n + 1
    have ht (n : ℕ) : e.1.time < T n := by
      grind
    let pole (n : ℕ) : StripPole H (T n : WithTop ℝ) :=
      ⟨e.1, WithTop.coe_lt_coe.mpr (ht n), e.2.2⟩
    let B (n : ℕ) : Set Point := {p | p.time < T n}
    have hm : Monotone B := by
      intro n m hnm p hp
      have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
      grind
    have hun : (⋃ n, B n) = univ := by
      apply eq_univ_of_forall
      intro p
      obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
      apply mem_iUnion.mpr
      refine ⟨n, ?_⟩
      grind
    rw [← hun, hm.measure_iUnion]
    apply iSup_le
    intro n
    have hh := stripGreenOfKernel_horizonRestriction H (stripEvolution A H).2 (T n) (pole n)
    have he : stripPoleInfinite H (T n) (pole n) = e := rfl
    rw [he] at hh
    have hm := congrArg (fun μ => μ univ) hh
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
    rw [← hm]
    exact stripGreenOfRealization_quadratic_mass A H (stripEvolution A H) (stripEvolution_spec A H) (T n) (pole n)
  | coe t => exact stripGreen_finite_quadratic_mass A H t e

/-- Quadratic mass makes the unique Green measure finite at every horizon. -/
instance stripGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (e : StripPole H T):
    IsFiniteMeasure (stripGreen A H T e) :=
  ⟨lt_of_le_of_lt (stripGreen_quadratic_mass A H T e)
    ENNReal.ofReal_lt_top⟩

/-- A finite disjoint union is represented by its actual open interval components. -/
structure FiniteIntervalUnion where
  count : ℕ
  component : Fin count → Interval
  disjoint : Pairwise (fun i j => Disjoint (component i).carrier (component j).carrier)

/-- The physical velocity carrier of the finite union. -/
def FiniteIntervalUnion.carrier (H : FiniteIntervalUnion) : Set ℝ :=
  ⋃ i, (H.component i).carrier

/-- A physical pole for a finite disjoint union retains the same time convention. -/
abbrev FiniteUnionPole (H : FiniteIntervalUnion) (T : WithTop ℝ) :=
  {p : Point // p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- A velocity in the union belongs to exactly one component. -/
theorem FiniteIntervalUnion.existsUnique_component (H : FiniteIntervalUnion)
    {v : ℝ} (hv : v ∈ H.carrier) : ∃! i, v ∈ (H.component i).carrier := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hv
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (H.disjoint hji) hj hi

/-- The selected component is chosen from proved unique geometric membership. -/
def FiniteIntervalUnion.componentIndex (H : FiniteIntervalUnion)
    (v : ℝ) (hv : v ∈ H.carrier) : Fin H.count :=
  (H.existsUnique_component hv).exists.choose

/-- The component selected by a physical union pole. -/
def finiteUnionPoleIndex (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (e : FiniteUnionPole H T) : Fin H.count := H.componentIndex (e.1.velocity 0) e.2.2

/-- The selected component contains the given physical velocity. -/
theorem FiniteIntervalUnion.mem_componentIndex (H : FiniteIntervalUnion)
    (v : ℝ) (hv : v ∈ H.carrier) : v ∈ (H.component (H.componentIndex v hv)).carrier :=
  (H.existsUnique_component hv).exists.choose_spec

end KineticAleksandrovChallenge
