module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.ReconstructionIntervalAbsLe
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Green.GreenPotentials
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
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Occupation.HasLineDerivAtZIndepSpatial
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import HypoellipticAleksandrov.Evolution.EventuallyJointTerminalProbeSliceAdmissible
public import HypoellipticAleksandrov.Occupation.GreenPhase

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal CompactlySupported ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- The spatial supersolution absorbs the proper exponential forcing on the native strip. -/
theorem reconstructionSpatialBarrier_operator_le (a : ℝ → ℝ → ℝ) (H : Interval)
    (T : ℝ) (p : Point)
    (hp : p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T) p ≤
        -reconstructionSpatialWeight (p.velocity 0) := by
  let V := max |H.lo| |H.hi|
  have hv : H.lo ≤ p.position 0 ∧ p.position 0 ≤ H.hi := by
    have hi : p.position ∈ intervalDomain H := by
      simpa [mem_movingDomain_iff, mem_translateSet_iff_sub_mem] using hp.2
    exact intervalDomain_closure_bounds H (subset_closure hi)
  have hvb := abs_le.mp (reconstruction_interval_abs_le H hv)
  have hplus := mul_le_mul_of_nonneg_right hvb.2 (Real.exp_pos (p.velocity 0)).le
  have hminus := mul_le_mul_of_nonneg_right hvb.1 (Real.exp_pos (-p.velocity 0)).le
  have htr : p.position 0 * (Real.exp (p.velocity 0) - Real.exp (-p.velocity 0)) ≤
      V * reconstructionSpatialWeight (p.velocity 0) := by
    unfold reconstructionSpatialWeight
    linarith
  have hw : 0 ≤ reconstructionSpatialWeight (p.velocity 0) :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hex : 1 ≤ Real.exp ((V + 1) * (T - p.time)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hp.1.le))
  rw [reconstructionSpatialBarrier_operator]
  nlinarith

/-- Absolute-time source integration against the canonical, uniquely characterized Green measure. -/
theorem duhamelPotential_eq_greenMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ) (T : ℝ) (g : KineticPoint d → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (hg : Continuous g) (hc : HasCompactSupport g)
    (s : ℝ) (hs : s < T) (p : EvolutionState Ω γ s) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂greenMeasure K s (ENNReal.ofReal (T - s))
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)) (Measure.dirac p) := by
  obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hc
  exact duhamelPotential_eq_green K hΩ hγ T g hgn hg.measurable (fun q => hC (mem_range_self q)) s hs p _
    (greenMeasure_spec K s _ _ (Measure.dirac p))

/-- Outside the open starting fiber the zero extension vanishes by definition. -/
theorem duhamelPotential_eq_zero_of_not_mem {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d)
    (hp : p.position ∉ movingDomain Ω γ p.time) :
    duhamelPotential K τplus g p = 0 := by
  have hz : duhamelIntegrand K g p = 0 := by
    funext r
    exact dite_eq_right (fun h => hp h.2)
  simp [duhamelPotential, hz, Pi.zero_apply, integral_zero]

/-- The full kinetic Duhamel lemma (Lemma 2.3), relative to the named Hörmander hypothesis
and the supplied terminal evolution, with source normalization and zero traces. -/
theorem kinetic_duhamel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ) {lam Lam m Lb : ℝ} (hlam : 0 < lam) (hm : 0 < m) (B : FullKineticCoefficient d) (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B) (b : Vec d → Vec d) (hb : IsSmoothDrift b) (hbounds : HasTransportBounds m Lb b) (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ) (hreal : RealizesTerminalEvolution Ω γ
      (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B b S K) (T : ℝ) (g : KineticPoint d → ℝ) (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω γ T):
    (∃ C , 0 ≤ C ∧ ∀ p, |duhamelPotential K T g p| ≤ C) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (duhamelPotential K T g ∘ evolutionHomeomorph d)
      (evolutionHomeomorph d ⁻¹' evolutionPastOpenCylinder Ω γ T) ∧
    (∀ p ∈ evolutionPastOpenCylinder Ω γ T,
      transportedForwardOperator B b (duhamelPotential K T g) p = -g p) ∧
    ContinuousOn (duhamelPotential K T g) (evolutionPastClosedCylinder Ω γ T) ∧
    (∀ p , p.time = T → duhamelPotential K T g p = 0) ∧
    ∀ p , p.position ∈ frontier (movingDomain Ω γ p.time) →
      duhamelPotential K T g p = 0 := by
  have hΩm := measurableSet_of_isAdmissibleEvolutionDomain hΩ
  have hg : Continuous g := by
    convert hgs.continuous.comp (KineticPoint.homeomorphProd d).continuous using 1
    funext p
    rfl
  obtain ⟨hs, he⟩ := duhamelPotential_contDiffOn hΩ hΩm hγ.1 B b S K hreal hB hBs hb
    g hgn hg hgc hgs T hgU hlam hm hell hbounds.2
  refine ⟨?_, hs, he, continuousOn_duhamelPotential hΩ hΩm hγ.1 B b S K hreal g hgn hg hgc hgs T hgU,
    fun p hp => duhamelPotential_eq_zero_of_terminal_le K T g p hp.ge,
    fun p hp => duhamelPotential_eq_zero_of_not_mem K T g p ?_⟩
  · obtain ⟨C, hC⟩ := hg.bddAbove_range_of_hasCompactSupport hgc
    obtain ⟨a, b, hab, hgt⟩ := exists_time_window_of_hasCompactSupport g hgc
    refine ⟨(b - a) * max C 0, mul_nonneg (sub_nonneg.mpr hab) (le_max_right C 0), ?_⟩
    intro p
    have hnon : 0 ≤ duhamelPotential K T g p :=
      integral_nonneg (duhamelIntegrand_nonneg K g hgn p)
    rw [abs_of_nonneg hnon]
    -- A finite source time window gives a uniform bound on the entire Duhamel potential.
    let f := (Icc a b).indicator (fun _ => (max C 0))
    have hf : Integrable f :=
      (integrableOn_const
        (by simp)).integrable_indicator measurableSet_Icc
    have hfn : ∀ r, 0 ≤ f r := indicator_nonneg (fun _ _ => (le_max_right C 0))
    have hn : ∀ r, ‖duhamelIntegrand K g p r‖ ≤ f r := by
      intro r
      by_cases hr : r ∈ Icc a b
      · rw [Real.norm_eq_abs, abs_of_nonneg (duhamelIntegrand_nonneg K g hgn p r)]
        exact (duhamelIntegrand_le K g hgn (max C 0) (le_max_right C 0) (fun q => (hC (mem_range_self q)).trans (le_max_left C 0)) p r).trans_eq
          (indicator_of_mem hr (fun _ => (max C 0))).symm
      · rw [duhamelIntegrand_eq_zero_of_time_not_mem K g a b hgt p r hr]
        simp_all
    have hnorm := norm_integral_le_of_norm_le
      (μ := volume.restrict (Ioc p.time T))
      (hf.mono_measure Measure.restrict_le_self) (Filter.Eventually.of_forall hn)
    calc
      duhamelPotential K T g p ≤ ∫ r in Ioc p.time T, f r := by
        change |duhamelPotential K T g p| ≤ _ at hnorm
        grind
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall hfn) hf
      _ = (b - a) * (max C 0) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const]
        simp_all
  · rw [(isOpen_movingDomain_of_isAdmissibleEvolutionDomain γ hΩ p.time).frontier_eq] at hp
    exact hp.2

/-- A nonnegative supersolution dominates the Duhamel potential of a smaller source. -/
theorem duhamel_le_barrier {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) {Ω : Set (Vec 1)}
    (hΩ : IsAdmissibleEvolutionDomain Ω) {S : TerminalOperatorFamily Ω (fun _ => 0)}
    {K : MovingFiberKernel Ω (fun _ => 0)}
    (hreal : RealizesTerminalEvolution Ω (fun _ => 0) (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
      (evolutionCoefficient A.a) (identityDrift 1) S K) (T : ℝ) (g q : Point → ℝ)
    (hgn : ∀ p, 0 ≤ g p) (hgs : ContDiff ℝ (⊤ : ℕ∞) (rawLift g)) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ evolutionPastOpenCylinder Ω (fun _ => 0) T) (hqc : Continuous q)
    (hqr : ∀ p, p.time ≤ T → IsSliceRegularAt q p)
    (hqn : ∀ p ∈ evolutionPastClosedCylinder Ω (fun _ => 0) T, 0 ≤ q p)
    (hqo : ∀ p ∈ evolutionPastOpenCylinder Ω (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1) q p ≤ -g p)
    (p₀ : Point) (hp₀ : p₀ ∈ evolutionPastOpenCylinder Ω (fun _ => 0) T) :
    duhamelPotential K T g p₀ ≤ q p₀ := by
  obtain ⟨⟨C, -, hCb⟩, hsm, heq, hc, ht, hl⟩ := kinetic_duhamel hΩ (zeroCurve_piecewiseC1 1)
    A.hlam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
    (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
    (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1) S K hreal T g hgn hgs hgc hgU
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  have hs : movingClosedSlab Ω (fun _ => 0) p₀.time T ⊆
      evolutionPastClosedCylinder Ω (fun _ => 0) T := fun _ hp => ⟨hp.2.1, hp.2.2⟩
  have hreg p (hp : p ∈ movingActiveSlab Ω (fun _ => 0) p₀.time T) :=
    reconstruction_slice_regular_of_contDiffOn (isOpen_duhamelCylinder hΩo continuous_const T) hsm p
      ⟨hp.2.1, hp.2.2⟩
  exact sub_nonpos.mp (growth_comparison hΩo continuous_const A.hlam (evolutionCoefficient_bounds A)
    (identityDrift_bounds 1).1 (le_refl 0) zero_le_one (u := fun p => duhamelPotential K T g p - q p)
    ⟨C, fun p hp => by grind⟩ ((hc.mono hs).sub hqc.continuousOn)
    (fun p hp => (hreg p hp).sub (hqr p hp.2.1.le))
    (fun p hp => by
      rw [viscousTransportedOperator_sub (hreg p hp) (hqr p hp.2.1.le),
        viscousTransportedOperator_zero, viscousTransportedOperator_zero, heq p ⟨hp.2.1, hp.2.2⟩]
      linarith [hqo p ⟨hp.2.1, hp.2.2⟩])
    (fun p hp hpt => by grind) (fun p hp hpf => by grind) p₀
    ⟨le_rfl, hp₀.1.le, subset_closure hp₀.2⟩)

/-- Integrating a smooth nonnegative profile against the actual Green measure is bounded
by any smooth native supersolution profile. -/
theorem reconstruction_green_lintegral_le_barrier {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (k q : Point → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) (rawLift k)) (hkn : ∀ p, 0 ≤ k p) (hqc : Continuous q) (hqr : ∀ p, IsSliceRegularAt q p) (hqn : ∀ p ∈ evolutionPastClosedCylinder (intervalDomain H) (fun _ => 0) T, 0 ≤ q p) (hqo : ∀ p ∈ evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T,
      transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      q p ≤ -k p):
    ∫⁻ p, ENNReal.ofReal (k (sectionTwoPoint p)) ∂stripGreenOfKernel H E.2 T e ≤
      ENNReal.ofReal (q (sectionTwoPoint e.1)) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD : IsOpen D := isOpen_duhamelCylinder
     (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  obtain ⟨χ, hχ, hb, hmono, hcover⟩ := exists_increasing_smooth_interior_cutoffs hU
  let g (n : ℕ) (p : Point) :=
    χ n (KineticPoint.equivProd 1 p) * k p
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    ((hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hgs (n : ℕ) :=
    (hχ n).1.mul hk
  have hgcont (n : ℕ) : Continuous (g n) :=
    ((hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous).mul
      (hk.continuous.comp
    (KineticPoint.homeomorphProd 1).continuous)
  have hgn (n : ℕ) (p : Point) : 0 ≤ g n p := mul_nonneg (hb n _).1 (hkn _)
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := by
    intro p hp
    have hu := (hχ n).2.2 ((tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) (tsupport_mul_subset_left hp))
    assumption
  have hgb (n : ℕ) : ∃ C , 0 ≤ C ∧ ∀ p, |g n p| ≤ C := by
    obtain ⟨B, hB⟩ := (hgcont n).bounded_above_of_compact_support (hgc n)
    refine ⟨max B 0, le_max_right _ _, fun p => ?_⟩
    simp_all
  let F (n : ℕ) : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable, by
        obtain ⟨C, hC, hh⟩ := hgb n
        grind⟩
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q (sectionTwoPoint e.1) := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hcmp := duhamel_le_barrier A (intervalDomain_admissible H) hE T (g n)
      q (hgn n) (hgs n) (hgc n) (hgD n) hqc (fun p _ => hqr p) hqn
      (fun z hz => (hqo z hz).trans (neg_le_neg
        (mul_le_of_le_one_left (hkn _) (hb n _).2))) p ⟨heT, (stripPoleState H T e).2.1⟩
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact (duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
      continuous_const T (g n) (hgn n) (hgcont n) (hgc n)
      e.1.time heT (stripPoleState H T e)).symm
    linarith
  have hfun : (fun p => ENNReal.ofReal (k (sectionTwoPoint p))) =ᵐ[
      stripGreenOfKernel H E.2 T e] fun p => ⨆ n, ENNReal.ofReal (F n p) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply mem_translateSet_iff_sub_mem.mpr
      simpa [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
        vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      assumption
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply le_antisymm
    · apply le_iSup_of_le N
      grind
    · apply iSup_le
      intro n
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hkn _) (hb n _).2)
  rw [lintegral_congr_ae hfun, lintegral_iSup]
  · apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (stripGreen_integrable_boundedBorel H E.2 T e (F n))
      (Eventually.of_forall (fun p => hgn n (sectionTwoPoint p)))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  · intro n
    exact (F n).measurable.ennreal_ofReal
  · intro i j hij p
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hmono _ hij) (hkn _))

/-- Actual Green occupation has a finite proper spatial exponential moment. -/
theorem reconstruction_green_spatial_weight_bound {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    ∫⁻ p, ENNReal.ofReal (reconstructionSpatialWeight (p.position 0))
        ∂stripGreenOfKernel H E.2 T e ≤
      ENNReal.ofReal (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
        reconstructionSpatialWeight (e.1.position 0)) := reconstruction_green_lintegral_le_barrier A H E hE T e
    (fun p => reconstructionSpatialWeight (p.velocity 0))
    (reconstructionSpatialBarrier (max |H.lo| |H.hi| + 1) T)
    (reconstructionSpatialWeight_smooth.comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.snd))
    (fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (reconstructionSpatialBarrier_continuous _ _)
    (reconstructionSpatialBarrier_regular _ _)
    (fun p _ => mul_nonneg (Real.exp_pos _).le
      (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    (reconstructionSpatialBarrier_operator_le A.a H T)

/-- The proper spatial weight is integrable against the actual finite Green measure. -/
theorem reconstruction_green_spatial_integrable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T):
    Integrable (fun p => reconstructionSpatialWeight (p.position 0))
      (stripGreenOfKernel H E.2 T e) := by
  refine ⟨(reconstructionSpatialWeight_smooth.continuous.comp
      ((continuous_apply 0).comp continuous_position)).measurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).mpr ?_⟩
  exact lt_of_le_of_lt
    (reconstruction_green_spatial_weight_bound A H E hE T e)
    ENNReal.ofReal_lt_top

/-- Inside the closed interval each exponential weight is at most one. -/
theorem reconstructionCollarWeight_le_two (H : Interval) {δ v : ℝ}
    (hδ : 0 < δ) (hv : H.lo ≤ v ∧ v ≤ H.hi) :
    reconstructionCollarWeight H δ v ≤ 2 := (add_le_add (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.1) hδ.le)) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv.2) hδ.le))).trans_eq (by norm_num)

/-- The two exponential collar weights are globally smooth. -/
theorem reconstructionCollarWeight_smooth (H : Interval) (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reconstructionCollarWeight H δ) :=
  ((contDiff_const.sub contDiff_id).div_const δ).exp.add
    ((contDiff_id.sub contDiff_const).div_const δ).exp

/-- The exponential velocity collar is integrable even though its ambient extension grows. -/
theorem reconstruction_green_collar_integrable (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun p => reconstructionCollarWeight H δ (p.velocity 0))
      (stripGreenOfKernel H K T e) := by
  have hm : Continuous (fun p : Point => reconstructionCollarWeight H δ (p.velocity 0)) :=
    (reconstructionCollarWeight_smooth H δ).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)
  apply (integrable_const 2).mono' hm.measurable.aestronglyMeasurable
  filter_upwards [stripGreenOfKernel_ae_mem_stripPast H K T e] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (reconstructionCollarWeight_nonneg _ _ _)]
  exact reconstructionCollarWeight_le_two H hδ ⟨hp.2.1.le, hp.2.2.le⟩

/-- Scalar diffused profile of the collar supersolution. -/
def reconstructionCollarProfile (H : Interval) (lam δ v : ℝ) : ℝ :=
  δ ^ 2 / lam * (2 - reconstructionCollarWeight H δ v)

/-- The collar profile is smooth on the whole scalar line. -/
theorem reconstructionCollarProfile_smooth (H : Interval) (lam δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (reconstructionCollarProfile H lam δ) :=
  contDiff_const.mul (contDiff_const.sub
    (((contDiff_const.sub contDiff_id).div_const δ).exp.add
      ((contDiff_id.sub contDiff_const).div_const δ).exp))

/-- The collar profile is nonnegative and uniformly small on the closed interval. -/
theorem reconstructionCollarProfile_bounds (H : Interval) {lam δ v : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) (hv : H.lo ≤ v ∧ v ≤ H.hi) :
    0 ≤ reconstructionCollarProfile H lam δ v ∧
      reconstructionCollarProfile H lam δ v ≤ 2 * δ ^ 2 / lam := by
  have hc := div_nonneg (sq_nonneg δ) hlam.le
  exact ⟨mul_nonneg hc (sub_nonneg.mpr (reconstructionCollarWeight_le_two H hδ hv)), (mul_le_mul_of_nonneg_left
    (sub_le_self 2 (reconstructionCollarWeight_nonneg H δ v)) hc).trans_eq (by ring)⟩

/-- A scalar velocity profile, written in the native diffused coordinate. -/
def reconstructionProfile (f : ℝ → ℝ) (p : Point) : ℝ := f (p.position 0)

theorem profile_gradient {f : ℝ → ℝ} (hf : Differentiable ℝ f) (y : Vec 1) :
    classicalGradient (fun z => f (z 0)) y =
      fun _ => deriv f (y 0) := by
  ext i
  change fderiv ℝ (fun z => f (z 0)) y (basisVec i) = _
  have hd : fderiv ℝ (fun z => f (z 0)) y =
      deriv f (y 0) • ContinuousLinearMap.proj 0 := by
    simpa only using! ((hf (y 0)).hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply 0 y)).fderiv
  rw [hd]
  fin_cases i
  simp

theorem profile_hessian {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (y : Vec 1) :
    sliceHessian (fun z => f (z 0)) y 0 0 = deriv (deriv f) (y 0) := by
  unfold sliceHessian
  rw [funext (profile_gradient (hf.differentiable (by norm_num)))]
  have hd : fderiv ℝ (fun z => fun _ => deriv f (z 0)) y =
      ContinuousLinearMap.pi (fun _ : Fin 1 =>
        deriv (deriv f) (y 0) • ContinuousLinearMap.proj 0) := by
    simpa only using! (hasFDerivAt_pi.mpr (fun _ => (hf.differentiable_deriv_two (y 0)).hasDerivAt.comp_hasFDerivAt y
    (hasFDerivAt_apply (𝕜 := ℝ) 0 y))).fderiv
  simp_all

/-- The scalar profile operator is exactly the coefficient times its second derivative. -/
theorem reconstructionProfile_operator (a : ℝ → ℝ → ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (reconstructionProfile f) p = a (p.velocity 0) (p.position 0) *
        deriv (deriv f) (p.position 0) := by
  have hg : kineticVelocityGradient (reconstructionProfile f) p = 0 := by
    ext i
    change fderiv ℝ (fun _ => f (p.position 0)) p.velocity (basisVec i) = 0
    simp
  rw [transportedForwardOperator_apply, hg]
  simp [kineticTimeDerivative, reconstructionProfile, vecDot, add_zero]
  rw [diffusedHessian_eq_sliceHessian]
  simp only [evolutionCoefficient, matrixContraction,
    Fin.sum_univ_one, reconstructionProfile]
  rw [profile_hessian hf]

theorem collar_left_deriv (H : Interval) (δ v : ℝ) :
    HasDerivAt (fun w => Real.exp ((H.lo - w) / δ))
      (Real.exp ((H.lo - v) / δ) * (-1 / δ)) v := by
  simpa only [zero_sub] using!
    (((hasDerivAt_const v H.lo).sub (hasDerivAt_id v)).div_const δ).exp

theorem collar_right_deriv (H : Interval) (δ v : ℝ) :
    HasDerivAt (fun w => Real.exp ((w - H.hi) / δ))
      (Real.exp ((v - H.hi) / δ) * (1 / δ)) v := by
  simpa only [sub_zero] using!
    (((hasDerivAt_id v).sub (hasDerivAt_const v H.hi)).div_const δ).exp

theorem collar_profile_deriv (H : Interval) (lam δ v : ℝ) :
    deriv (reconstructionCollarProfile H lam δ) v =
      δ ^ 2 / lam * (Real.exp ((H.lo - v) / δ) - Real.exp ((v - H.hi) / δ)) / δ := by
  have h := ((hasDerivAt_const v 2).sub
    ((collar_left_deriv H δ v).add (collar_right_deriv H δ v))).const_mul (δ ^ 2 / lam)
  change HasDerivAt (reconstructionCollarProfile H lam δ) _ v at h
  rw [h.deriv]
  ring

/-- The second derivative exactly absorbs the collar weights. -/
theorem reconstructionCollarProfile_secondDeriv (H : Interval) (lam : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (v : ℝ) :
    deriv (deriv (reconstructionCollarProfile H lam δ)) v =
      -reconstructionCollarWeight H δ v / lam := by
  rw [funext (collar_profile_deriv H lam δ)]
  have h := (((collar_left_deriv H δ v).sub (collar_right_deriv H δ v)).const_mul
    (δ ^ 2 / lam)).div_const δ
  simp at h
  rw [h.deriv]
  unfold reconstructionCollarWeight
  grind

/-- The actual native collar barrier dominates its positive forcing weight. -/
theorem reconstructionCollarProfile_operator_le {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) {δ : ℝ} (hδ : 0 < δ) (p : Point):
    transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionProfile (reconstructionCollarProfile H lam δ)) p ≤
        -reconstructionCollarWeight H δ (p.position 0) := by
  rw [reconstructionProfile_operator A.a
    ((reconstructionCollarProfile_smooth H lam δ).of_le (by simp)),
    reconstructionCollarProfile_secondDeriv H lam hδ]
  have ha := (A.bounds (p.velocity 0) (p.position 0)).1
  have hr : 1 ≤ A.a (p.velocity 0) (p.position 0) / lam :=
    (le_div_iff₀ A.hlam).mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_right hr (reconstructionCollarWeight_nonneg H δ (p.position 0))
  grind

/-- Uniformly bounded pointwise-convergent Borel sources pass to their Green potentials. -/
theorem stripPotentialOfKernel_tendsto (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) (g : ℕ → BoundedBorel Point)
    (f : BoundedBorel Point) (C : ℝ) (hg : ∀ n p, |g n p| ≤ C)
    (hlim : ∀ᵐ p ∂stripGreenOfKernel H K T e,
      Tendsto (fun n => g n p) atTop (𝓝 (f p))) :
    Tendsto (fun n => stripPotentialOfKernel H K T (g n) e) atTop
      (𝓝 (stripPotentialOfKernel H K T f e)) := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (g n).measurable.aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall fun p => by
      simp_all) hlim

/-- A twice smooth scalar profile has the required native slice regularity. -/
theorem reconstructionProfile_regular {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : Point) :
    IsSliceRegularAt (reconstructionProfile f) p := by
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ => f (p.position 0)) p.time
    exact differentiableAt_const _
  · exact (hf.comp (contDiff_apply ℝ ℝ 0)).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ => f (p.position 0)) p.velocity
    exact contDiffAt_const

/-- A continuous scalar profile is continuous on native spacetime. -/
theorem reconstructionProfile_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (reconstructionProfile f) :=
  hf.comp ((continuous_apply 0).comp continuous_position)

/-- Integrating a smooth nonnegative profile against the actual Green measure is bounded
by any smooth native supersolution profile. -/
theorem reconstruction_green_le_profile {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (k q : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkn : ∀ v, 0 ≤ k v) (hkb : ∀ v ∈ H.carrier, k v ≤ C) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hqn : ∀ v, H.lo ≤ v → v ≤ H.hi → 0 ≤ q v) (hqo : ∀ p, transportedForwardOperator (evolutionCoefficient A.a) (identityDrift 1)
      (reconstructionProfile q) p ≤ -k (p.position 0)):
    ∫ p, k (p.velocity 0) ∂stripGreenOfKernel H E.2 T e ≤ q (e.1.velocity 0) := by
  classical
  let D := evolutionPastOpenCylinder (intervalDomain H) (fun _ => 0) T
  let U := (KineticPoint.equivProd 1).symm ⁻¹' D
  have hD : IsOpen D := isOpen_duhamelCylinder
     (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H))
    continuous_const T
  have hU := hD.preimage (KineticPoint.homeomorphProd 1).symm.continuous
  obtain ⟨χ, hχ, hb, -, hcover⟩ := exists_increasing_smooth_interior_cutoffs hU
  let g (n : ℕ) (p : Point) :=
    χ n (KineticPoint.equivProd 1 p) * k (p.position 0)
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    ((hχ n).2.1.comp_homeomorph (KineticPoint.homeomorphProd 1)).mul_right
  have hgs (n : ℕ) :=
    (hχ n).1.mul (hk.comp ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst))
  have hgcont (n : ℕ) :=
    ((hχ n).1.continuous.comp (KineticPoint.homeomorphProd 1).continuous).mul
      (reconstructionProfile_continuous hk.continuous)
  have hgn (n : ℕ) (p : Point) : 0 ≤ g n p := mul_nonneg (hb n _).1 (hkn _)
  have hgD (n : ℕ) : tsupport (g n) ⊆ D := by
    intro p hp
    have hu := (hχ n).2.2 ((tsupport_comp_subset_preimage (χ n)
      (KineticPoint.homeomorphProd 1).continuous) (tsupport_mul_subset_left hp))
    assumption
  have hgb (n : ℕ) (p : Point) : |g n p| ≤ C := by
    rw [abs_of_nonneg (hgn n p)]
    by_cases hz : g n p = 0
    · linarith
    · have hv : p.position 0 ∈ H.carrier := by
        simpa [mem_movingDomain_iff, intervalDomain,
          mem_oneDimensionalAxisBox_iff, vecOneCoordinate, Interval.carrier] using (hgD n (subset_tsupport _ hz)).2
      exact (mul_le_of_le_one_left (hkn _) (hb n _).2).trans (hkb _ hv)
  let F (n : ℕ) : BoundedBorel Point :=
    ⟨g n ∘ sectionTwoPoint,
      (hgcont n).measurable.comp (continuous_sectionTwoPoint 1).measurable,
      ⟨C, hC, fun p => hgb n _⟩⟩
  let K : BoundedBorel Point :=
    ⟨fun p => if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0,
      (hk.continuous.measurable.comp ((continuous_apply 0).comp
        continuous_velocity).measurable).piecewise
        (isOpen_Ioo.measurableSet.preimage
          ((continuous_apply 0).comp continuous_velocity).measurable) measurable_const,
      ⟨C, hC, fun p => by
        grind⟩⟩
  have hlim : ∀ᵐ p ∂stripGreenOfKernel H E.2 T e,
      Tendsto (fun n => F n p) atTop (𝓝 (K p)) := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    have hnp : sectionTwoPoint p ∈ D := by
      refine ⟨hp.1, ?_⟩
      apply mem_translateSet_iff_sub_mem.mpr
      simpa [intervalDomain, mem_oneDimensionalAxisBox_iff,
        vecOneCoordinate, sectionTwoPoint, Interval.carrier] using hp.2
    have hnU : KineticPoint.equivProd 1 (sectionTwoPoint p) ∈ U := by
      assumption
    obtain ⟨N, hN⟩ := hcover _ hnU
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    change (if p.velocity 0 ∈ H.carrier then k (p.velocity 0) else 0) =
      χ n (KineticPoint.equivProd 1 (sectionTwoPoint p)) * k (p.velocity 0)
    rw [ite_eq_left hp.2, hN n hn, one_mul]
  have hbound (n : ℕ) : stripPotentialOfKernel H E.2 T (F n) e ≤ q (e.1.velocity 0) := by
    have heT := WithTop.coe_lt_coe.mp e.2.1
    let p := sectionTwoPoint e.1
    have hIeq : stripPotentialOfKernel H E.2 T (F n) e = duhamelPotential E.2 T (g n) p := by
      rw [stripPotentialOfKernel, stripGreenOfKernel,
        integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
          (F n).measurable.aestronglyMeasurable]
      exact (duhamelPotential_eq_greenMeasure E.2 (intervalDomain_measurable H)
      continuous_const T (g n) (hgn n) (hgcont n) (hgc n)
      e.1.time heT (stripPoleState H T e)).symm
    rw [hIeq]
    exact duhamel_le_barrier A (intervalDomain_admissible H) hE T (g n)
      (reconstructionProfile q) (hgn n) (hgs n) (hgc n) (hgD n)
      (reconstructionProfile_continuous hq.continuous)
      (fun p _ => reconstructionProfile_regular (hq.of_le (by simp)) p)
      (fun z hz => by
        have hv := intervalDomain_closure_bounds H
          (by simpa [mem_closure_movingDomain_iff, sub_zero] using hz.2)
        exact hqn _ hv.1 hv.2)
      (fun z _ => (hqo z).trans (neg_le_neg
        (mul_le_of_le_one_left (hkn _) (hb n _).2))) p ⟨heT, (stripPoleState H T e).2.1⟩
  have hle := le_of_tendsto (stripPotentialOfKernel_tendsto H E.2 T e F K C
    (fun n p => hgb n _) hlim) (Eventually.of_forall hbound)
  have heq : stripPotentialOfKernel H E.2 T K e =
      ∫ p, k (p.velocity 0) ∂stripGreenOfKernel H E.2 T e := by
    apply integral_congr_ae
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    exact ite_eq_left hp.2
  linarith

/-- Restricting elapsed times can only decrease the Lebesgue mass of an absolute-time set. -/
theorem elapsedVolume_absoluteTime_le (R : ℝ≥0∞) (s : ℝ) (J : Set ℝ):
    elapsedVolume R {τ | s + τ.1 ∈ J} ≤ volume J := by
  rw [elapsedVolume_apply R _]
  calc
    _ ≤ volume ((fun t => s + t) ⁻¹' J) := by
      apply measure_mono
      grind
    _ = volume J := by
      simp

/-- The literal killed kernel has physical-time marginal at most Lebesgue measure. -/
theorem stripGreenOfKernel_timeMarginal (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) (J : Set ℝ) (hJ : MeasurableSet J) :
    stripGreenOfKernel H K T e {p | p.time ∈ J} ≤ volume J := by
  rw [stripGreenOfKernel, Measure.map_apply (measurable_elapsedPhysicalPoint _ _)
    (show MeasurableSet {p : Point | p.time ∈ J} from
      hJ.preimage continuous_time.measurable)]
  calc
    _ ≤ (Measure.dirac (stripPoleState H T e)) univ *
        elapsedVolume (stripHorizon T e.1.time) {τ | e.1.time + τ.1 ∈ J} :=
      greenMeasure_timeMarginal_le K e.1.time _ _ _
        (greenMeasure_spec K _ _ _ _) _ ((measurable_const.add measurable_subtype_coe) hJ)
    _ = elapsedVolume (stripHorizon T e.1.time) {τ | e.1.time + τ.1 ∈ J} := by
      simp
    _ ≤ _ := elapsedVolume_absoluteTime_le _ _ J

/-- A pointwise source approximation gives an explicit actual potential approximation. -/
theorem reconstruction_green_potential_error {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T a : ℝ) (e : StripPole H T) (ha : a ≤ e.1.time) (g f : BoundedBorel Point) (C : ℝ) (hC : 0 ≤ C) {δ R ε : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hε : 0 ≤ ε) (hgf : ∀ p, a ≤ p.time → |g p - f p| ≤ ε + C * reconstructionErrorWeight H T δ R
      (KineticPoint.equivProd 1 (sectionTwoPoint p))):
    |stripPotentialOfKernel H E.2 T g e - stripPotentialOfKernel H E.2 T f e| ≤
      ε * (T - e.1.time) + C * (Real.exp 1 * (2 * δ ^ 2 / lam) + δ +
        (Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
          reconstructionSpatialWeight (e.1.position 0)) / R) := by
  -- The integrated collar error is finite for the actual Green measure.
  have reconstruction_green_error_integrable : Integrable (fun p => reconstructionErrorWeight H T δ R
        (KineticPoint.equivProd 1 (sectionTwoPoint p))) (stripGreenOfKernel H E.2 T e) := by
    classical
    have ht : Integrable (fun p => if T - δ < p.time then (1 : ℝ) else 0)
        (stripGreenOfKernel H E.2 T e) := by
      have hm : Measurable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0) :=
        measurable_const.piecewise (measurableSet_lt measurable_const continuous_time.measurable)
          measurable_const
      apply (integrable_const 1).mono' hm.aestronglyMeasurable
      exact Eventually.of_forall fun p => by split_ifs <;> norm_num
    exact (((reconstruction_green_collar_integrable H E.2 T e hδ).const_mul
      (Real.exp 1)).add ht).add
        ((reconstruction_green_spatial_integrable A H E hE T e).div_const R)
  have hi := reconstruction_green_error_integrable
  have hh := norm_integral_le_of_norm_le ((integrable_const ε).add (hi.const_mul C))
    (f := fun p => g p - f p) (by
      filter_upwards [reconstruction_green_ae_time_gt H E.2 T e] with p hp
      simpa only using! hgf p (ha.trans hp.le))
  rw [integral_sub (stripGreen_integrable_boundedBorel H E.2 T e g)
    (stripGreen_integrable_boundedBorel H E.2 T e f), Real.norm_eq_abs] at hh
  simp at hh
  rw [integral_add (integrable_const ε) (hi.const_mul C), integral_const,
    integral_const_mul, smul_eq_mul] at hh
  have hm : (stripGreenOfKernel H E.2 T e).real univ ≤ T - e.1.time := by
    simpa [Measure.real, ENNReal.toReal_ofReal (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (stripGreenOfKernel_finite_time_mass H E.2 T e)
  -- Integrated localization error, with no unspecified analytic estimate.
  exact hh.trans (add_le_add
    (by nlinarith)
    (mul_le_mul_of_nonneg_left
      (by
          classical
          have hc := reconstruction_green_collar_integrable H E.2 T e hδ
          have ht : Integrable (fun p => if T - δ < p.time then (1 : ℝ) else 0)
              (stripGreenOfKernel H E.2 T e) := by
            have hm : Measurable (fun p : Point => if T - δ < p.time then (1 : ℝ) else 0) :=
              measurable_const.piecewise (measurableSet_lt measurable_const continuous_time.measurable)
                measurable_const
            apply (integrable_const 1).mono' hm.aestronglyMeasurable
            exact Eventually.of_forall fun p => by split_ifs <;> norm_num
          change (∫ p, Real.exp 1 * reconstructionCollarWeight H δ (p.velocity 0) +
            (if T - δ < p.time then 1 else 0) + reconstructionSpatialWeight (p.position 0) / R
              ∂stripGreenOfKernel H E.2 T e) ≤ _
          have hadd₁ := integral_add (hc.const_mul (Real.exp 1)) ht
          have hadd₂ := integral_add ((hc.const_mul (Real.exp 1)).add ht) ((reconstruction_green_spatial_integrable A H E hE T e).div_const R)
          simp at hadd₁ hadd₂
          rw [hadd₂, hadd₁, integral_const_mul, integral_div]
          -- The spatial moment bound also holds for the ordinary integral.
          -- Exponential collar occupation is uniformly quadratic in the collar width.
          -- The terminal time layer has actual Green mass at most its thickness.
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left
              ((reconstruction_green_le_profile A H E hE T e
                    (reconstructionCollarWeight H δ) (reconstructionCollarProfile H lam δ) 2 (by norm_num)
                    (reconstructionCollarWeight_smooth H δ) (reconstructionCollarWeight_nonneg H δ)
                    (fun v hv => reconstructionCollarWeight_le_two H hδ ⟨hv.1.le, hv.2.le⟩)
                    (reconstructionCollarProfile_smooth H lam δ)
                    (fun v hlo hhi => (reconstructionCollarProfile_bounds H A.hlam hδ ⟨hlo, hhi⟩).1)
                    (reconstructionCollarProfile_operator_le A H hδ)).trans (reconstructionCollarProfile_bounds H A.hlam hδ ⟨e.2.2.1.le, e.2.2.2.le⟩).2) (Real.exp_pos _).le)
              (by
                  classical
                  let J : Set Point := {p | p.time ∈ Ioo (T - δ) T}
                  have hJ : MeasurableSet J := measurableSet_Ioo.preimage continuous_time.measurable
                  have heq : (∫ p, (if T - δ < p.time then 1 else 0)
                      ∂stripGreenOfKernel H E.2 T e) = (stripGreenOfKernel H E.2 T e).real J := by
                    rw [← integral_indicator_one hJ]
                    apply integral_congr_ae
                    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
                    simp [J, indicator_apply, and_iff_left hp.1, Pi.one_apply]
                  rw [heq]
                  have hm := stripGreenOfKernel_timeMarginal H E.2 T e (Ioo (T - δ) T) measurableSet_Ioo
                  have hv : volume (Ioo (T - δ) T) = ENNReal.ofReal δ := by
                    simp
                  rw [hv] at hm
                  simpa only [Measure.real, ENNReal.toReal_ofReal hδ.le] using
                    ENNReal.toReal_mono ENNReal.ofReal_ne_top hm))
            (div_le_div_of_nonneg_right
              (by
                  have h := reconstruction_green_spatial_weight_bound A H E hE T e
                  rw [← ofReal_integral_eq_lintegral_ofReal
                    (reconstruction_green_spatial_integrable A H E hE T e)
                    (Eventually.of_forall fun p => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] at h
                  have hr : 0 ≤ Real.exp ((max |H.lo| |H.hi| + 1) * (T - e.1.time)) *
                      reconstructionSpatialWeight (e.1.position 0) := by
                    unfold reconstructionSpatialWeight
                    positivity
                  simp_all) hR.le)) hC))

end KineticAleksandrovChallenge
