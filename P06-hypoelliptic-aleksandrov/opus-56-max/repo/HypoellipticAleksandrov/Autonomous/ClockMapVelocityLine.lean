module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Autonomous.NestedIntervalDomainFrontierOfEndpoint
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Green.GreenPotentials
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology Classical NNReal ProbabilityTheory MatrixOrder CompactlySupported

namespace KineticAleksandrovChallenge

/-- Compact source potentials are continuous on the literal physical closed past and zero
on both terminal and lateral exits of their own interval. -/
theorem nestedSourcePotential_continuous_zero_exit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆ {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}):
    ContinuousOn (nestedSourcePotential H E T f)
      {p | p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∧
    (∀ p, p.time = T → nestedSourcePotential H E T f p = 0) ∧
    (∀ p, p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi →
      nestedSourcePotential H E T f p = 0) := by
  obtain ⟨-, -, -, hc, ht, hv⟩ :=
    kinetic_duhamel (intervalDomain_admissible H) (zeroCurve_piecewiseC1 1)
      A.hlam one_pos (evolutionCoefficient A.a) (evolutionCoefficient_smooth A)
      (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
      (identityDrift 1) (identityDrift_smooth 1) (identityDrift_bounds 1)
      E.1 E.2 hE T (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph
    (sectionTwoHomeomorph 1)) (nested_native_probe_source_support H T f hs)
  refine ⟨hc.comp (continuous_sectionTwoPoint 1).continuousOn ?_,
    fun p hp => ht (sectionTwoPoint p) hp, fun p hp => hv (sectionTwoPoint p) ?_⟩
  · intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_closure_movingDomain_iff, sub_zero]
    exact (nested_intervalDomain_closure_iff H p.velocity).mpr hp.2
  · rw [mem_frontier_movingDomain_iff, sub_zero]
    exact nested_intervalDomain_frontier_of_endpoint H p.velocity hp

/-- Smaller-strip interior points lie in the physical closed past of the larger interval. -/
theorem nested_strip_union_exit_subset_closed (H1 H2 : Interval)
    (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) :
    reconstructionStrip H1 sMinus T ∪ reconstructionExit H1 sMinus T ⊆
      {p | p.time ≤ T ∧ p.velocity 0 ∈ Icc H2.lo H2.hi} := by
  have hcl : Icc H1.lo H1.hi ⊆ Icc H2.lo H2.hi := by
    have hc := closure_mono hsub
    change closure (Ioo H1.lo H1.hi) ⊆ closure (Ioo H2.lo H2.hi) at hc
    rwa [closure_Ioo H1.ordered.ne, closure_Ioo H2.ordered.ne] at hc
  intro p hp
  rcases hp with hp | hp
  · have hv := hsub hp.2.2
    exact ⟨hp.2.1.le, hv.1.le, hv.2.le⟩
  · rcases hp with hp | hp
    · grind
    · refine ⟨hp.2.1.le, hcl ?_⟩
      rcases hp.2.2 with hv | hv <;> rw [hv]
      · exact ⟨le_rfl, H1.ordered.le⟩
      · exact ⟨H1.ordered.le, le_rfl⟩

/-- The actual larger Green measure is the smaller Green plus the actual internal restart Green. -/
theorem nestedIntervalGreen_identity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier) (sMinus T : ℝ) (e : StripPole H1 T) (he : sMinus < e.1.time):
    stripGreen A H2 T (nestedPoleInclusion H1 H2 hsub T e) =
      stripGreen A H1 T e +
        nestedIntervalRestartGreen A H1 H2 sMinus T e := by
  let D := stripPast H2 T
  have hs (ep : StripPole H2 T) :=
    stripGreenOfKernel_ae_mem_stripPast H2 (stripEvolution A H2).2 T ep
  have hsmall : ∀ᵐ p ∂stripGreen A H1 T e, p ∈ D := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
      (stripEvolution A H1).2 T e] with p hp
    exact ⟨hp.1, hsub hp.2⟩
  have hrestart : ∀ᵐ p ∂nestedIntervalRestartGreen A H1 H2 sMinus T e,
      p ∈ D := by
    rw [ae_iff]
    refine (Measure.bind_apply (isOpen_stripPast H2 T).measurableSet.compl
      (Measure.measurable_measure.mpr (fun B hB =>
        stripGreen_measurable_apply A H2 T B hB)).aemeasurable).trans ?_
    apply lintegral_eq_zero_of_ae_eq_zero
    exact Filter.Eventually.of_forall (fun ep => ae_iff.mp (hs ep))
  apply nested_physical_measure_eq D (isOpen_stripPast H2 T)
    (hs (nestedPoleInclusion H1 H2 hsub T e))
  · simp_all
  · intro f hfs hfn
    rw [integral_add_measure (nestedProbe_integrable A f _)
      (nestedProbe_integrable A f _)]
    -- Compact interior tests satisfy the exact Green decomposition with the true restart mixture.
    let E := stripEvolution A H2
    let u := nestedSourcePotential H2 E T f
    let τ := nestedIntervalRestartPoles A H1 H2 sMinus T e
    -- The larger Green source integral is the smaller integral plus its true internal restart.
    -- The restart measure is the smaller exit measure restricted to the literal internal boundary.
    have hid := by
      let u := nestedSourcePotential H2 (stripEvolution A H2) T f
      have hp : ∀ᵐ p ∂stripExit A H1 T e,
          p ∈ reconstructionExit H1 sMinus T := by
        rw [ae_iff]
        exact (strip_exit_probability A H1 sMinus T e he.le).2.1
      have heq : u =ᵐ[stripExit A H1 T e]
          (nestedIntervalInternalExit H1 H2 sMinus T).indicator u := by
        filter_upwards [hp] with p hp
        by_cases hm : p ∈ nestedIntervalInternalExit H1 H2 sMinus T
        · simp_all
        · rw [indicator_of_notMem hm]
          -- Outside the internal restart boundary the larger source potential is zero at smaller exits.
          show nestedSourcePotential H2 (stripEvolution A H2) T f p = 0
          have hz := nestedSourcePotential_continuous_zero_exit A H2 (stripEvolution A H2) (stripEvolution_spec A H2) T f hfn hfs
          rcases hp with hp | hp
          · simp_all
          · have hv := fun hv => hm ⟨hp.1, hp.2.1, hp.2.2, hv⟩
            have hc := (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T
              (Or.inr (Or.inr hp))).2
            apply hz.2.2 p
            by_cases hl : p.velocity 0 = H2.lo
            · grind
            · exact Or.inr (le_antisymm hc.2 (by
                by_contra hm
                exact hv ⟨lt_of_le_of_ne hc.1 (Ne.symm hl), lt_of_not_ge hm⟩))
      -- The genuine larger-strip compact-source potential satisfies the smaller-strip identity.
      -- The strict lower-time condition is the source's open-strip hypothesis.
      have nestedSourcePotential_small_identity : (∫ p, exitProbePhysical f p ∂stripGreen A H2 T
            (nestedPoleInclusion H1 H2 hsub T e)) =
            (∫ p, exitProbePhysical f p ∂stripGreen A H1 T e) +
            ∫ p, nestedSourcePotential H2 (stripEvolution A H2) T f p
              ∂stripExit A H1 T e := by
        let E := stripEvolution A H2
        have hE := stripEvolution_spec A H2
        let u := nestedSourcePotential H2 E T f
        obtain ⟨⟨C, hC⟩, hu, hop⟩ :=
          nestedSourcePotential_regular_source A H2 E hE T f hfn hfs
        have hi : reconstructionStrip H1 sMinus T ⊆
            {p | p.time < T ∧ p.velocity 0 ∈ H2.carrier} :=
          fun _ hp => ⟨hp.2.1, hsub hp.2.2⟩
        obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
        have hb : ∃ M , ∀ p ∈ reconstructionStrip H1 sMinus T,
            |u p| ≤ M ∧ |forwardScalarOperator A.a u p| ≤ M := by
          refine ⟨max C M, fun p hp => ⟨(hC p).trans (le_max_left _ _), ?_⟩⟩
          grind
        have hid := strip_identity_C112 A H1 sMinus T e he u ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
            fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
            hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
            hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩
          ((nestedSourcePotential_continuous_zero_exit
 A H2 E hE T f hfn hfs).1.mono (nested_strip_union_exit_subset_closed H1 H2 hsub sMinus T)) hb
        have hg : (forwardScalarOperator A.a u) =ᵐ[
            stripGreen A H1 T e] fun p => -exitProbePhysical f p := by
          filter_upwards [stripGreenOfKernel_ae_mem_stripPast H1
            (stripEvolution A H1).2 T e] with p hp
          exact hop p hp.1 (hsub hp.2)
        rw [integral_congr_ae hg, integral_neg] at hid
        have hr := nestedSourcePotential_eq_green A H2 E T f
          (nestedPoleInclusion H1 H2 hsub T e)
        change u e.1 = ∫ p, exitProbePhysical f p ∂stripGreen A H2 T
          (nestedPoleInclusion H1 H2 hsub T e) at hr
        linarith
      have hid := nestedSourcePotential_small_identity
      rwa [integral_congr_ae heq,
        integral_indicator (measurableSet_nestedIntervalInternalExit H1 H2 sMinus T)] at hid
    have hmap : (∫ p, u p ∂(stripExit A H1 T e).restrict
        (nestedIntervalInternalExit H1 H2 sMinus T)) = ∫ ep, u ep.1 ∂τ := by
      rw [← nestedIntervalRestartPoles_map A H1 H2 sMinus T e]
      exact integral_map measurable_subtype_coe.aemeasurable
        (nestedSourcePotential_measurable H2 E T f).aestronglyMeasurable
    have hrep : (fun ep => u ep.1) =
        fun ep => ∫ p, exitProbePhysical f p ∂stripGreen A H2 T ep := by
      funext ep
      exact nestedSourcePotential_eq_green A H2 E T f ep
    rwa [hmap, hrep, ← nested_integral_bind τ (stripGreen A H2 T)
      (Measure.measurable_measure.mpr (fun B hB =>
        stripGreen_measurable_apply A H2 T B hB))
      (exitProbePhysical f)
      (nestedProbe_integrable A f
        (nestedIntervalRestartGreen A H1 H2 sMinus T e))] at hid

/-- The actual Green measure increases jointly with its domain and terminal horizon. -/
theorem stripGreen_mono {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (hsub : H1.carrier ⊆ H2.carrier) (T1 T2 : WithTop ℝ) (hT : T1 ≤ T2) (e : StripPole H1 T1):
    stripGreen A H1 T1 e ≤
      stripGreen A H2 T2 (stripEnlargePole H1 H2 hsub T1 T2 hT e) := by
  let ei : StripPole H1 ⊤ := ⟨e.1, WithTop.coe_lt_top _, e.2.2⟩
  -- Domain monotonicity survives the genuine increasing-limit construction of infinite Green.
  have stripGreen_domain_mono_infinite : stripGreen A H1 ⊤ ei ≤
        stripGreen A H2 ⊤ (nestedPoleInclusion H1 H2 hsub ⊤ ei) := by
    rw [stripGreen_infinite_eq_iSup A H1 ei]
    apply iSup_le
    intro T
    apply iSup_le
    intro ht
    have hfinite : nestedPoleInclusion H1 H2 hsub T (stripPoleFinite H1 ei T ht) =
        stripPoleFinite H2 (nestedPoleInclusion H1 H2 hsub ⊤ ei) T ht := by
      rfl
    -- The actual finite Green measure increases when the velocity interval is enlarged.
    have stripGreen_domain_mono_finite : stripGreen A H1 T (stripPoleFinite H1 ei T ht) ≤
          stripGreen A H2 T (nestedPoleInclusion H1 H2 hsub T (stripPoleFinite H1 ei T ht)) := by
      have h := nestedIntervalGreen_identity A H1 H2 hsub
        ((stripPoleFinite H1 ei T ht).1.time - 1) T (stripPoleFinite H1 ei T ht) (by linarith)
      apply Measure.le_iff.mpr
      simp_all
    exact (stripGreen_domain_mono_finite).trans ((congrArg (stripGreen A H2 T) hfinite) ▸ (stripGreen_finite_restrict_infinite A H2
      (nestedPoleInclusion H1 H2 hsub ⊤ ei) T ht).symm ▸ Measure.restrict_le_self)
  have hd := stripGreen_domain_mono_infinite
  cases T1 with
  | top =>
    have he := top_le_iff.mp hT
    aesop
  | coe t1 =>
    have ht1 := WithTop.coe_lt_coe.mp e.2.1
    apply ((congrArg (stripGreen A H1 t1) (Subtype.ext rfl)).symm.trans (stripGreen_finite_restrict_infinite A H1 ei t1 ht1)) ▸ le_trans (Measure.restrict_mono_measure hd _)
    cases T2 with
    | top => exact Measure.restrict_le_self
    | coe t2 =>
      have ht12 := WithTop.coe_le_coe.mp hT
      exact ((congrArg (stripGreen A H2 t2) (Subtype.ext rfl)).symm.trans (stripGreen_finite_restrict_infinite A H2
        (nestedPoleInclusion H1 H2 hsub ⊤ ei) t2 (ht1.trans_le ht12))).symm ▸ Measure.restrict_mono_set _ (fun p hp => hp.trans_le ht12)

/-- Kinetic volume is sigma finite through its literal product-coordinate equivalence. -/
theorem density_volume_sigmaFinite : SigmaFinite (volume : Measure Point) := (KineticPoint.homeomorphProd 1).symm.measurableEmbedding.sigmaFinite_map

/-- The affine clock is continuous for the existing physical topology. -/
theorem Clock.continuous_map (c : Clock) (e : Point) : Continuous (c.map e) := by
  have hx : Continuous (fun p : Point => p.position 0) :=
    (continuous_apply 0).comp continuous_position
  exact KineticPoint.continuous_mk
    ((hx.sub continuous_const).div_const _)
    (continuous_pi fun _ =>
      ((hx.sub continuous_const).sub (continuous_const.mul
        (continuous_time.sub continuous_const))).div_const _)
    (continuous_pi fun _ => (((continuous_apply 0).comp continuous_velocity).sub continuous_const).div_const _)

/-- A weighted compact normalized probe expressed in physical coordinates. -/
def clockWeightedProbe (c : Clock) (e : Point) (f : exitProbeSubmodule) : Point → ℝ :=
  fun p => |p.velocity 0| * exitProbePhysical f (c.map e p)

/-- The physical velocity weight is Borel. -/
theorem clock_velocity_weight_measurable :
    Measurable (fun p : Point => ENNReal.ofReal |p.velocity 0|) :=
  (((continuous_apply 0).comp continuous_velocity).abs.measurable).ennreal_ofReal

/-- The normalized physical support is the open positive-time active strip. -/
def clockGreenSupport : Set Point := {p | 0 < p.time ∧ p.velocity 0 ∈ normalizedActive}

/-- The support used for determining the clock Green measure is open. -/
theorem isOpen_clockGreenSupport : IsOpen clockGreenSupport :=
  (isOpen_lt continuous_const continuous_time).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))

/-- The clock test is the genuine normalized killed Duhamel potential. -/
def clockSourcePotential {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (T : ℝ) (f : exitProbeSubmodule): Point → ℝ :=
  duhamelPotential (clockEvolution A c e).2 T
    (exitProbePhysical f ∘ sectionTwoPoint)

/-- The affine transport coordinate used to detect finite-speed violations. -/
def reconstructionConeCoordinate (alpha beta gamma : ℝ) (p : Point) : ℝ :=
  alpha * p.time + beta * p.position 0 + gamma

open Real in
/-- The source's cone probe has a uniform unit bound. -/
theorem reconstructionConeTransition_bound (x : ℝ) :
    expNegInvGlue x ≤ 1 := by
  refine ?_
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact zero_le_one
  · rw [expNegInvGlue, ite_eq_right hx]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp hx).le))

open Real in
/-- The exact derivative of the cone transition. -/
theorem reconstructionConeTransition_deriv (x : ℝ) :
    deriv expNegInvGlue x = x⁻¹ ^ 2 * expNegInvGlue x := by
  have hh := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x).deriv
  simpa using hh

open Real in
/-- The derivative is bounded and strictly positive exactly on the positive axis. -/
theorem reconstructionConeTransition_deriv_bounds (x : ℝ) :
    0 ≤ deriv expNegInvGlue x ∧ deriv expNegInvGlue x ≤ 2 ∧
      (0 < x → 0 < deriv expNegInvGlue x) := by
  rw [reconstructionConeTransition_deriv]
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg x), ?_, ?_⟩
  · by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]
      norm_num
    · have hx' : 0 < x := not_le.mp hx
      have hh := Real.pow_div_factorial_le_exp x⁻¹ (inv_pos.mpr hx').le 2
      norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
      have hm := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-x⁻¹)).le
      rw [expNegInvGlue, ite_eq_right hx]
      have he : Real.exp x⁻¹ * Real.exp (-x⁻¹) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
  · intro hx
    exact mul_pos (sq_pos_of_pos (inv_pos.mpr hx)) (expNegInvGlue.pos_of_pos hx)

/-- Composition with the cone transition is a genuine globally smooth physical test. -/
theorem reconstructionConeProbe_smooth (alpha beta gamma : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) ((expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) ∘
      reconstructionPhysicalHomeomorph) := by
  apply expNegInvGlue.contDiff.comp
  exact ((contDiff_const.mul (evolutionTimeCoord 1).contDiff).add
    (contDiff_const.mul ((contDiff_apply ℝ ℝ 0).comp
      (transportedCoord 1).contDiff))).add contDiff_const

/-- A pure transport-coordinate probe has no velocity Hessian contribution. -/
theorem reconstructionConeProbe_operator (a : ℝ → ℝ → ℝ) (alpha beta gamma : ℝ)
    (p : Point) :
    forwardScalarOperator a (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p =
      (alpha + p.velocity 0 * beta) *
        deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) := by
  have hd (x : ℝ) :=
    ((expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).differentiable (by simp) x)
  have ht : kineticTimeDerivative
      (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p =
      deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) * alpha := by
    simpa only [mul_one] using! ((hd _).hasDerivAt.comp p.time
      ((((hasDerivAt_id p.time).const_mul alpha).add_const (beta * p.position 0)).add_const gamma)).deriv
  have hx : kineticPositionGradient
      (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p 0 =
      deriv expNegInvGlue (reconstructionConeCoordinate alpha beta gamma p) * beta := by
    rw [kineticPositionGradient_scalar]
    simpa only [id_eq, mul_one] using! ((hd _).hasDerivAt.comp (p.position 0)
      ((((hasDerivAt_id (p.position 0)).const_mul beta).const_add (alpha * p.time)).add_const gamma)).deriv
  have hv : kineticVelocityHessian
      (expNegInvGlue ∘ reconstructionConeCoordinate alpha beta gamma) p 0 0 = 0 := by
    rw [kineticVelocityHessian_scalar]
    change deriv (deriv (fun _ => expNegInvGlue
      (alpha * p.time + beta * p.position 0 + gamma))) (p.velocity 0) = 0
    simp
  unfold forwardScalarOperator
  grind

/-- A strict negative transport direction kills both actual measures on its positive side. -/
theorem reconstruction_strict_transport_cone_ae {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (alpha beta gamma delta : ℝ) (hdelta : 0 < delta) (he : reconstructionConeCoordinate alpha beta gamma e.1 = 0) (hdir : ∀ v ∈ H.carrier, alpha + v * beta ≤ -delta):
    (∀ᵐ p ∂stripExitOfRealization A H E hE T e,
      reconstructionConeCoordinate alpha beta gamma p ≤ 0) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
  let rho := reconstructionConeCoordinate alpha beta gamma
  let phi := expNegInvGlue ∘ rho
  let Ω := stripExitOfRealization A H E hE T e
  let Γ := stripGreenOfKernel H E.2 T e
  let V := max |H.lo| |H.hi|
  let C := |alpha| + V * |beta|
  have hv (v : ℝ) (hv : v ∈ H.carrier) : |v| ≤ V := abs_le.mpr ⟨((neg_le_neg (le_max_left |H.lo| |H.hi|)).trans (neg_abs_le H.lo)).trans hv.1.le,
      hv.2.le.trans ((le_abs_self H.hi).trans (le_max_right _ _))⟩
  have hop (p : Point) :=
    reconstructionConeProbe_operator A.a alpha beta gamma p
  have hbd (p : Point) (hp : p.velocity 0 ∈ H.carrier) :
      |forwardScalarOperator A.a phi p| ≤ C * 2 := by
    rw [hop, abs_mul, abs_of_nonneg (reconstructionConeTransition_deriv_bounds _).1]
    apply mul_le_mul _ (reconstructionConeTransition_deriv_bounds _).2.1
      (reconstructionConeTransition_deriv_bounds _).1 (add_nonneg (abs_nonneg _) (mul_nonneg ((abs_nonneg H.lo).trans (le_max_left _ _)) (abs_nonneg _)))
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hv _ hp) (abs_nonneg _)))
  have hi := strip_identity_bounded_smooth_of_realization A H E hE T e phi
    (reconstructionConeProbe_smooth alpha beta gamma) (by
      refine ⟨max 1 (C * 2), fun p hp => ?_⟩
      constructor
      · change |expNegInvGlue (rho p)| ≤ _
        rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
        exact (reconstructionConeTransition_bound _).trans (le_max_left _ _)
      grind)
  have hpn : ∀ p, 0 ≤ phi p := fun p => expNegInvGlue.nonneg _
  have hint : Integrable phi Ω := by
    apply Integrable.mono' (integrable_const 1)
      ((reconstruction_smooth_physical_continuous phi
        (reconstructionConeProbe_smooth _ _ _)).measurable.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpn p)]
      exact (reconstructionConeTransition_bound _))
  have hkn : forwardScalarOperator A.a phi ≤ᵐ[Γ] 0 := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
    rw [hop]
    exact mul_nonpos_of_nonpos_of_nonneg ((hdir _ hp.2).trans (neg_nonpos.mpr hdelta.le))
      (reconstructionConeTransition_deriv_bounds _).1
  have hpos := integral_nonneg_of_ae (μ := Ω) (Filter.Eventually.of_forall hpn)
  have hneg := integral_nonpos_of_ae hkn
  have hzero : phi e.1 = 0 := by
    change expNegInvGlue (reconstructionConeCoordinate alpha beta gamma e.1) = 0
    simp_all
  rw [hzero] at hi
  have hkint : (∫ p, forwardScalarOperator A.a phi p ∂Γ) = 0 := by linarith
  constructor
  · filter_upwards [((integral_eq_zero_iff_of_nonneg hpn hint).mp (by linarith))] with p hp
    exact expNegInvGlue.zero_iff_nonpos.mp hp
  · have hkintg : Integrable (forwardScalarOperator A.a phi) Γ := by
      apply Integrable.mono' (integrable_const (C * 2)) ((((continuous_const.add
        (((continuous_apply 0).comp continuous_velocity).mul continuous_const)).mul
          (((expNegInvGlue.contDiff : ContDiff ℝ (⊤ : ℕ∞) expNegInvGlue).continuous_deriv (by simp)).comp (((continuous_const.mul continuous_time).add
        (continuous_const.mul ((continuous_apply 0).comp continuous_position))).add continuous_const)))).measurable.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall (fun p => (hop p).symm)))
      filter_upwards [stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp
      rw [Real.norm_eq_abs]
      exact hbd p hp.2
    have hz := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hkn] with p hp; exact neg_nonneg.mpr hp) hkintg.neg).mp
        (by
          change (∫ p, -forwardScalarOperator A.a phi p ∂Γ) = 0
          rw [integral_neg, hkint, neg_zero])
    filter_upwards [hz, stripGreenOfKernel_ae_mem_stripPast H E.2 T e] with p hp hs
    by_contra hposrho
    have hn := mul_neg_of_neg_of_pos ((hdir _ hs.2).trans_lt (neg_neg_of_pos hdelta)) ((reconstructionConeTransition_deriv_bounds (rho p)).2.2 (not_le.mp hposrho))
    rw [← hop] at hn
    change -forwardScalarOperator A.a phi p = 0 at hp
    linarith

/-- A nonpositive transport direction gives closed-cone support for both actual measures. -/
theorem reconstruction_transport_cone_ae {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H T) (alpha beta gamma : ℝ) (he : reconstructionConeCoordinate alpha beta gamma e.1 = 0) (hdir : ∀ v ∈ H.carrier, alpha + v * beta ≤ 0):
    (∀ᵐ p ∂stripExitOfRealization A H E hE T e,
      reconstructionConeCoordinate alpha beta gamma p ≤ 0) ∧
    ∀ᵐ p ∂stripGreenOfKernel H E.2 T e, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by positivity
  have hn (n : ℕ) := reconstruction_strict_transport_cone_ae A H E hE T e
    (alpha - r n) beta (gamma + r n * e.1.time) (r n) (hr n)
    (by dsimp only [reconstructionConeCoordinate] at he ⊢; nlinarith)
    (fun v hv => by grind)
  have hlimit (μ : Measure Point)
      (ha : ∀ n, ∀ᵐ p ∂μ,
        reconstructionConeCoordinate (alpha - r n) beta (gamma + r n * e.1.time) p ≤ 0) :
      ∀ᵐ p ∂μ, reconstructionConeCoordinate alpha beta gamma p ≤ 0 := by
    filter_upwards [(ae_all_iff.mpr ha)] with p hp
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n => reconstructionConeCoordinate alpha beta gamma p -
        r n * p.time + r n * e.1.time) atTop
        (𝓝 (reconstructionConeCoordinate alpha beta gamma p)) := by
      simpa using
        (tendsto_const_nhds.sub (hr0.mul_const p.time)).add (hr0.mul_const e.1.time)
    have hρ : Tendsto (fun n => reconstructionConeCoordinate (alpha - r n) beta
        (gamma + r n * e.1.time) p) atTop
        (𝓝 (reconstructionConeCoordinate alpha beta gamma p)) := by
      apply ht.congr
      intro n
      dsimp only [reconstructionConeCoordinate]
      ring
    exact le_of_tendsto hρ (Filter.Eventually.of_forall hp)
  simp_all

/-- Every active velocity advances the normalized position clock at a rate at least one half. -/
theorem Clock.active_ratio_lower (c : Clock) {v : ℝ} (hv : v ∈ c.active) :
    1 / 2 ≤ v / c.vbar := by
  rcases lt_or_gt_of_ne c.nonzero with hneg | hpos
  · apply (le_div_iff_of_neg hneg).mpr
    have hr := c.radius
    rw [abs_of_neg hneg] at hr
    have hv' := hv.2
    nlinarith
  · apply (le_div_iff₀ hpos).mpr
    have hr := c.radius
    rw [abs_of_pos hpos] at hr
    have hv' := hv.1
    nlinarith

/-- The source's physical forward cone implies a lower bound on elapsed position-clock time. -/
theorem clock_forward_cone_finite {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (T : ℝ) (e : StripPole c.activeInterval T):
    (∀ᵐ p ∂stripExit A c.activeInterval T e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time) ∧
    ∀ᵐ p ∂stripGreen A c.activeInterval T e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
  have hh := reconstruction_transport_cone_ae A c.activeInterval
    (stripEvolution A c.activeInterval)
    (stripEvolution_spec A c.activeInterval) T e
    1 (-2 / c.vbar) (2 * e.1.position 0 / c.vbar - e.1.time)
    (by dsimp only [reconstructionConeCoordinate]; ring) (fun v hv => by
      have hr := c.active_ratio_lower hv
      grind)
  have hb (p : Point)
      (hp : reconstructionConeCoordinate 1 (-2 / c.vbar)
        (2 * e.1.position 0 / c.vbar - e.1.time) p ≤ 0) :
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
    have he : 2 * c.r ^ 2 * (c.map e.1 p).time =
        2 * (p.position 0 - e.1.position 0) / c.vbar := by
      dsimp [Clock.map]
      field_simp [c.nonzero, ne_of_gt c.positive]
    rw [he]
    have hp' : p.time - e.1.time -
        2 * (p.position 0 - e.1.position 0) / c.vbar ≤ 0 := by
      convert hp using 1
      · dsimp only [reconstructionConeCoordinate]
        ring
    linarith
  exact ⟨hh.1.mono hb, hh.2.mono hb⟩

/-- The advancing-clock cone holds on the actual infinite physical Green measure. -/
theorem clock_forward_cone_infinite {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : StripPole c.activeInterval ⊤):
    ∀ᵐ p ∂stripGreen A c.activeInterval ⊤ e,
      p.time - e.1.time ≤ 2 * c.r ^ 2 * (c.map e.1 p).time := by
  apply stripGreen_infinite_ae_of_finite A c.activeInterval e
  intro T ht
  exact (clock_forward_cone_finite A c T
    (stripPoleFinite c.activeInterval e T ht)).2

/-- A compact physical probe has a strictly positive cutoff above its entire time support. -/
theorem clock_probe_cutoff (f : exitProbeSubmodule) :
    ∃ R : ℝ, 0 < R ∧
      (∀ p ∈ tsupport (exitProbePhysical f), p.time < R) ∧
      (∀ p, R ≤ p.time → exitProbePhysical f p = 0) := by
  have hc := (exitProbePhysical_continuous_compact f).2
  obtain ⟨b, hb⟩ := (hc.image continuous_time).bddAbove
  refine ⟨max b 0 + 1, by have := le_max_right b 0; linarith, ?_, ?_⟩
  · intro p hp
    have ht := hb (show p.time ∈ KineticPoint.time '' tsupport (exitProbePhysical f)
      from ⟨p, hp, rfl⟩)
    have := le_max_left b 0
    linarith
  · intro p hp
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have ht := hb (show p.time ∈ KineticPoint.time '' tsupport (exitProbePhysical f)
      from ⟨p, hs, rfl⟩)
    have := le_max_left b 0
    linarith

/-- Reconstruct a kinetic point from scalar coordinates. -/
def scalarPoint (p : Fin 3 → ℝ) : Point := ⟨p 0, fun _ => p 1, fun _ => p 2⟩

/-- A source vanishing after a time has an actual Duhamel potential vanishing after that time. -/
theorem clock_duhamel_zero_after {Ω : Set (Vec 1)} {γ : ℝ → Vec 1}
    (K : MovingFiberKernel Ω γ) (T R : ℝ) (g : Point → ℝ)
    (hg : ∀ p, R ≤ p.time → g p = 0) (p : Point) (hp : R ≤ p.time) :
    duhamelPotential K T g p = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  unfold duhamelIntegrand
  split
  · unfold duhamelSourceIntegral
    have hz : (fun w : EvolutionAmbientState 1 => g ⟨r, w.1, w.2⟩) = 0 := by
      funext w
      exact hg ⟨r, w.1, w.2⟩ (hp.trans hr.1.le)
    rw [hz]
    exact integral_zero' _ _
  · rfl

/-- Smooth native normalized potentials are smooth in literal physical scalar coordinates. -/
theorem clock_native_smooth_to_scalar (u : Point → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      {x : EvolutionVec 1 | (evolutionHomeomorph 1 x).position ∈
        intervalDomain clockNormalizedInterval}) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ scalarPoint)
      {q : Fin 3 → ℝ | q 2 ∈ normalizedActive} := by
  let c : (Fin 3 → ℝ) → EvolutionVec 1 := fun q =>
    (evolutionProdCLE 1).symm (q 0, (fun _ => q 2), (fun _ => q 1))
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := (evolutionProdCLE 1).symm.contDiff.comp
    ((contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_pi.mpr (fun _ => contDiff_apply ℝ ℝ (2 : Fin 3))).prodMk
        (contDiff_pi.mpr (fun _ => contDiff_apply ℝ ℝ (1 : Fin 3)))))
  have he (q : Fin 3 → ℝ) : evolutionHomeomorph 1 (c q) = sectionTwoPoint (scalarPoint q) := by
    apply (KineticPoint.equivProd 1).injective
    change evolutionProdCLE 1 ((evolutionProdCLE 1).symm _) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have hm : MapsTo c {q : Fin 3 → ℝ | q 2 ∈ normalizedActive}
      {x : EvolutionVec 1 | (evolutionHomeomorph 1 x).position ∈
        intervalDomain clockNormalizedInterval} := by
    intro q hq
    change (evolutionHomeomorph 1 (c q)).position ∈ intervalDomain clockNormalizedInterval
    rw [he q, intervalDomain, mem_oneDimensionalAxisBox_iff]
    exact hq
  have h := hu.comp hc.contDiffOn hm
  have heq : (u ∘ evolutionHomeomorph 1) ∘ c = (u ∘ sectionTwoPoint) ∘ scalarPoint := by
    funext q
    exact congrArg u (he q)
  rwa [heq] at h

/-- A native function zero on a late half-space has zero transported operator strictly inside it. -/
theorem clock_transport_operator_zero_after
    (B : FullKineticCoefficient 1) (b : Vec 1 → Vec 1) (u : Point → ℝ)
    (R : ℝ) (hz : ∀ p, R ≤ p.time → u p = 0) (p : Point) (hp : R < p.time) :
    transportedForwardOperator B b u p = 0 := by
  have ht : kineticTimeDerivative u p = 0 := by
    have hn : ∀ᶠ t in 𝓝 p.time, R < t := isOpen_Ioi.mem_nhds hp
    have heq : (fun t => u ⟨t, p.position, p.velocity⟩) =ᶠ[𝓝 p.time]
        (fun _ => (0 : ℝ)) := hn.mono (fun t ht => hz _ ht.le)
    change deriv (fun t => u ⟨t, p.position, p.velocity⟩) p.time = 0
    rw [heq.deriv_eq]
    simp
  have hgrad : (fun y => kineticPositionGradient u ⟨p.time, y, p.velocity⟩) =
      fun _ => 0 := by
    funext y
    ext i
    have hi := Fin.eq_zero i
    subst i
    rw [kineticPositionGradient_scalar]
    have heq : (fun v : ℝ => u ⟨p.time, fun _ => v, p.velocity⟩) = fun _ => 0 :=
      funext (fun _ => hz _ hp.le)
    simp_all
  have hv : diffusedHessian u p 0 0 = 0 := by
    simp_all
  have hx : kineticVelocityGradient u p 0 = 0 := by
    rw [kineticVelocityGradient_scalar]
    have heq : (fun z : ℝ => u ⟨p.time, p.position, fun _ => z⟩) = fun _ => 0 :=
      funext (fun _ => hz _ hp.le)
    simp_all
  simp only [transportedForwardOperator_apply, matrixContraction, Fin.sum_univ_one,
    vecDot, ht, hv, hx, mul_zero, add_zero]

/-- The actual clock test is bounded, smooth on the whole normalized strip, vanishes late,
and solves the literal extended transported equation there. -/
theorem clockSourcePotential_regular {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T : ℝ) (hRT : R < T) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0):
    (∃ C , 0 ≤ C ∧ ∀ p,
      |clockSourcePotential A c e T f p| ≤ C) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      ((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘ scalarPoint)
      {q | q 2 ∈ normalizedActive} ∧
    (∀ p, R ≤ p.time → clockSourcePotential A c e T f p = 0) ∧
    (∀ p, p.position ∈ intervalDomain clockNormalizedInterval →
      transportedForwardOperator (zIndependentCoefficient (c.extendedCoefficient lam A.a e))
        c.extendedVectorDrift (clockSourcePotential A c e T f) p =
          -exitProbePhysical f (sectionTwoPoint p)) := by
  have hlam := A.hlam
  have hLam := A.hLam
  let E := clockEvolution A c e
  have hsetting := c.extended_sourceSetting A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hsetting.1
  obtain ⟨⟨C, hC, hb⟩, hsm, hop, -⟩ :=
    kinetic_duhamel
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      (by positivity)
      (by norm_num)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) hBs hBsym hBell
      c.extendedVectorDrift hsetting.2.1 hsetting.2.2.2.2.1 E.1 E.2
      (clockEvolution_spec A c e) T
      (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f) ((exitProbePhysical_continuous_compact f).2.comp_homeomorph
    (sectionTwoHomeomorph 1))
      (nested_native_probe_source_support clockNormalizedInterval T f hs)
  have hzero := fun p hp => clock_duhamel_zero_after E.2 T R (exitProbePhysical f ∘ sectionTwoPoint)
      (fun q hq => hz (sectionTwoPoint q) hq) p hp
  -- Smoothness below a terminal time and exact vanishing on an earlier half-space imply
  -- smoothness throughout the native open velocity strip.
  refine ⟨⟨C, hC, hb⟩,
    clock_native_smooth_to_scalar _
      (by
          intro x hx
          by_cases ht : (evolutionHomeomorph 1 x).time < T
          · have hmem : evolutionHomeomorph 1 x ∈
                evolutionPastOpenCylinder (intervalDomain clockNormalizedInterval) (fun _ => 0) T := by
              refine ⟨ht, ?_⟩
              rw [mem_movingDomain_iff, sub_zero]
              exact hx
            exact ((hsm x hmem).contDiffAt
              (((isOpen_duhamelCylinder
              (isOpen_of_isAdmissibleEvolutionDomain (intervalDomain_admissible clockNormalizedInterval))
              (continuous_const) T).preimage (evolutionHomeomorph 1).continuous).mem_nhds hmem)).contDiffWithinAt
          · have hRx := hRT.trans_le (not_lt.mp ht)
            have hn : ∀ᶠ y in 𝓝 x, R < (evolutionHomeomorph 1 y).time :=
              (isOpen_lt continuous_const (continuous_time.comp (evolutionHomeomorph
                1).continuous)).mem_nhds
                hRx
            have heq :=
              hn.mono (fun y hy => hzero _ hy.le)
            exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt), hzero, ?_⟩
  intro p hp
  by_cases ht : p.time < T
  · exact hop p ⟨ht, mem_movingDomain_iff.mpr (by simpa using hp)⟩
  · have hRp := hRT.trans_le (not_lt.mp ht)
    exact (clock_transport_operator_zero_after _ _ _ R hzero p hRp).trans
      (by rw [hz (sectionTwoPoint p) hRp.le]; simp)

/-- The local normalized scalar diffusion on the full coefficient carrier. -/
def Clock.normalizedCoefficient (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) :
    FullKineticCoefficient 1 := fun s y _ _ _ => c.diffusion a e s (y 0)

/-- The local normalized scalar transport on the drift carrier. -/
def Clock.normalizedDrift (c : Clock) : Vec 1 → Vec 1 :=
  fun y _ => c.drift (y 0)

/-- Physical scalar coordinates on the existing kinetic point carrier. -/
def scalarCoordinates (p : Point) : Fin 3 → ℝ := ![p.time, p.position 0, p.velocity 0]

/-- The literal inverse position clock of `e:clock-inverse`. -/
def Clock.inverse (c : Clock) (e p : Point) : Point :=
  ⟨e.time + c.r ^ 2 * p.time - c.r ^ 3 / c.vbar * p.position 0,
    fun _ => e.position 0 + c.vbar * c.r ^ 2 * p.time,
    fun _ => c.vbar + c.r * p.velocity 0⟩

/-- Applying the inverse after the clock recovers the physical point. -/
theorem Clock.inverse_map (c : Clock) (e p : Point) : c.inverse e (c.map e p) = p := by
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  ext i
  · simp [Clock.inverse, Clock.map]
    grind
  · have hi := Fin.eq_zero i
    subst i
    simp [Clock.inverse, Clock.map]
    grind
  · have hi := Fin.eq_zero i
    subst i
    simp [Clock.inverse, Clock.map]
    grind

/-- The scalar-coordinate direction corresponding to a named field. -/
def coordinateDirection (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- The directional derivative in native scalar coordinates. -/
def directional (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f q d

/-- Clock direction when physical time alone varies. -/
def Clock.timeDirection (c : Clock) : Fin 3 → ℝ :=
  (-c.vbar / c.r ^ 3) • coordinateDirection 1

/-- Clock direction when physical position alone varies. -/
def Clock.positionDirection (c : Clock) : Fin 3 → ℝ :=
  (1 / (c.vbar * c.r ^ 2)) • coordinateDirection 0 +
    (1 / c.r ^ 3) • coordinateDirection 1

/-- Clock direction when physical velocity alone varies. -/
def Clock.velocityDirection (c : Clock) : Fin 3 → ℝ :=
  (1 / c.r) • coordinateDirection 2

theorem directional_smul (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ)
    (k : ℝ) : directional f (k • d) q = k * directional f d q := by
  simp [directional, map_smul, smul_eq_mul]

/-- The first chain rule along an affine line, with local differentiability only. -/
theorem deriv_coordinateLine (f : (Fin 3 → ℝ) → ℝ) (q d : Fin 3 → ℝ)
    (t₀ : ℝ) (hf : DifferentiableAt ℝ f q) :
    deriv (fun t => f (q + (t-t₀) • d)) t₀ = directional f d q := by
  have hq : q + (t₀-t₀) • d = q := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f q) (q + (t₀-t₀) • d) := by
    simpa only [hq] using! hf.hasFDerivAt
  -- Exact derivative of a straight scalar-coordinate line.
  simpa only using! (hf'.comp_hasDerivAt t₀ (by
      apply hasDerivAt_pi.mpr
      intro i
      simpa only [sub_zero, one_mul] using!
        (((hasDerivAt_id t₀).sub_const t₀).mul_const (d i)).const_add (q i))).deriv

/-- A named partial derivative is the scalar derivative on its coordinate line. -/
theorem deriv_coordinate_slice (f : (Fin 3 → ℝ) → ℝ) (q : Fin 3 → ℝ)
    (i : Fin 3) (hf : DifferentiableAt ℝ f q) :
    deriv (fun t => f (Function.update q i t)) (q i) =
      directional f (coordinateDirection i) q := by
  have he : (fun t => f (Function.update q i t)) =
      fun t => f (q + (t-q i) • coordinateDirection i) := by
    funext t
    congr 1
    ext j
    by_cases hij : j = i
    · subst j
      simp [coordinateDirection]
    · simp [coordinateDirection, hij]
  rw [he]
  exact deriv_coordinateLine f q (coordinateDirection i) (q i) hf

/-- The second directional chain rule; finite C-two regularity supplies the neighborhood. -/
theorem deriv_deriv_coordinateLine (f : (Fin 3 → ℝ) → ℝ) (q d : Fin 3 → ℝ)
    (t₀ : ℝ) (hf : ContDiffAt ℝ 2 f q) :
    deriv (deriv (fun t => f (q + (t-t₀) • d))) t₀ =
      directional (directional f d) d q := by
  have hc : ContinuousAt (fun t => q + (t-t₀) • d) t₀ := by fun_prop
  have hq : q + (t₀-t₀) • d = q := by simp
  change Filter.Tendsto _ (𝓝 t₀) (𝓝 (q + (t₀-t₀) • d)) at hc
  rw [hq] at hc
  have he : deriv (fun t => f (q + (t-t₀) • d)) =ᶠ[𝓝 t₀]
      fun t => directional f d (q + (t-t₀) • d) := by
    filter_upwards [(hc.eventually (hf.eventually (by norm_num)))] with t ht
    have hl := deriv_coordinateLine f (q + (t-t₀) • d) d t
      (ht.differentiableAt (by norm_num))
    have heq : (fun s => f ((q + (t-t₀) • d) + (s-t) • d)) =
        fun s => f (q + (s-t₀) • d) := by
      funext s
      congr 1
      ext i
      simp
      ring
    simp_all
  rw [he.deriv_eq]
  have hd : ContDiffAt ℝ 1 (directional f d) q := (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact deriv_coordinateLine (directional f d) q d t₀
    (hd.differentiableAt (by norm_num))

/-- Every scalar coordinate slice reconstructs its literal kinetic slice. -/
theorem scalarPoint_update (p : Point) (i : Fin 3) (t : ℝ) :
    scalarPoint (Function.update (scalarCoordinates p) i t) =
      match i with
      | 0 => ⟨t, p.position, p.velocity⟩
      | 1 => ⟨p.time, fun _ => t, p.velocity⟩
      | 2 => ⟨p.time, p.position, fun _ => t⟩ := by
  fin_cases i <;> ext j
  all_goals try (have hj := Fin.eq_zero j; subst j)
  all_goals simp [scalarPoint, scalarCoordinates]

/-- Native kinetic derivatives equal the three scalar-coordinate directional derivatives. -/
theorem kinetic_derivatives_directional (h : Point → ℝ) (p : Point)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates p)) :
    kineticTimeDerivative h p =
        directional (h ∘ scalarPoint) (coordinateDirection 0) (scalarCoordinates p) ∧
      kineticPositionGradient h p 0 =
        directional (h ∘ scalarPoint) (coordinateDirection 1) (scalarCoordinates p) ∧
      kineticVelocityHessian h p 0 0 =
        directional (directional (h ∘ scalarPoint) (coordinateDirection 2))
          (coordinateDirection 2) (scalarCoordinates p) := by
  have hf := hh.differentiableAt (by norm_num)
  have h0 := deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 0 hf
  have h1 := deriv_coordinate_slice (h ∘ scalarPoint) (scalarCoordinates p) 1 hf
  -- The second named partial derivative is likewise the scalar second slice derivative.
  have deriv_deriv_coordinate_slice : deriv (deriv (fun t => (h ∘ scalarPoint) (Function.update (scalarCoordinates p) 2 t))) ((scalarCoordinates p) 2) =
        directional (directional (h ∘ scalarPoint) (coordinateDirection 2)) (coordinateDirection 2) (scalarCoordinates p) := by
    have he : (fun t => (h ∘ scalarPoint) (Function.update (scalarCoordinates p) 2 t)) =
        fun t => (h ∘ scalarPoint) ((scalarCoordinates p) + (t-(scalarCoordinates p) 2) • coordinateDirection 2) := by
      funext t
      congr 1
      ext j
      by_cases hij : j = 2
      · subst j
        simp [coordinateDirection]
      · simp [coordinateDirection, hij]
    rw [he]
    exact deriv_deriv_coordinateLine (h ∘ scalarPoint) (scalarCoordinates p) (coordinateDirection 2) ((scalarCoordinates p) 2) hh
  have h2 := deriv_deriv_coordinate_slice
  simp [Function.comp_apply, scalarPoint_update] at h0 h1 h2
  exact ⟨h0, (kineticPositionGradient_scalar h p).trans h1,
    (kineticVelocityHessian_scalar h p).trans h2⟩

/-- The physical time slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_time_line (c : Clock) (e p : Point) (t : ℝ) :
    scalarCoordinates (c.map e ⟨t, p.position, p.velocity⟩) =
      scalarCoordinates (c.map e p) + (t-p.time) • c.timeDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.timeDirection, coordinateDirection]
  all_goals ring

/-- The physical position slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_position_line (c : Clock) (e p : Point) (x : ℝ) :
    scalarCoordinates (c.map e ⟨p.time, fun _ => x, p.velocity⟩) =
      scalarCoordinates (c.map e p) + (x-p.position 0) • c.positionDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.positionDirection, coordinateDirection]
  all_goals ring

/-- The physical velocity slice is the explicit affine line in clock coordinates. -/
theorem Clock.map_velocity_line (c : Clock) (e p : Point) (v : ℝ) :
    scalarCoordinates (c.map e ⟨p.time, p.position, fun _ => v⟩) =
      scalarCoordinates (c.map e p) + (v-p.velocity 0) • c.velocityDirection := by
  ext i
  fin_cases i
  all_goals simp [scalarCoordinates, Clock.map, Clock.velocityDirection, coordinateDirection]
  all_goals ring

end KineticAleksandrovChallenge
