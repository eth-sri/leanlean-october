module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ExitFunctionalDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.StripMass
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateReflection
import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonLinear
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open HypoellipticAleksandrov Set

variable (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))

section
open MeasureTheory Parabolic SectionTwo TheoremA Evolution
open scoped Topology
/-- The actual scalar kinetic source of a probe, as bounded Borel data. -/
def exitProbeOperatorDatum {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) : BoundedBorel Point :=
  ⟨forwardScalarOperator A.a (exitProbePhysical f), by
    have hm := (exitProbe_operator_smooth_compact A f).1.continuous.measurable.comp
      reconstructionPhysicalHomeomorph.symm.continuous.measurable
    have heq := funext (exitProbePhysical_operator A f)
    rw [heq]
    exact hm, by
    obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
    exact ⟨max M 0, le_max_right _ _, fun p => (hM p).2.trans (le_max_left _ _)⟩⟩

/-- The homogeneous value is the actual test value plus its actual kinetic-source integral. -/
def exitProbeValue {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (f : exitProbeSubmodule) : ℝ :=
  exitProbePhysical f e.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
    ∂stripGreenOfKernel H E.2 T e

private theorem probe_operator_add {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f g : exitProbeSubmodule) :
    forwardScalarOperator A.a (exitProbePhysical (f + g)) =
      fun p => forwardScalarOperator A.a (exitProbePhysical f) p +
        forwardScalarOperator A.a (exitProbePhysical g) p := by
  funext p
  have h := comparison_forwardOperator_add
    (exitProbePhysical_isKineticC112On f univ isOpen_univ)
    (exitProbePhysical_isKineticC112On g univ isOpen_univ) (autonomousCoefficient A.a) (mem_univ p)
  simp only [forwardOperator_autonomous] at h
  exact h

private theorem probe_operator_smul {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (c : ℝ) (f : exitProbeSubmodule) :
    forwardScalarOperator A.a (exitProbePhysical (c • f)) =
      fun p => c * forwardScalarOperator A.a (exitProbePhysical f) p := by
  funext p
  have h := comparison_forwardOperator_const_mul
    (exitProbePhysical_isKineticC112On f univ isOpen_univ) c (autonomousCoefficient A.a)
      (mem_univ p)
  simp only [forwardOperator_autonomous] at h
  exact h

/-- Homogeneous probe values form a linear functional before boundary restriction. -/
def exitProbeValueLinear {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    exitProbeSubmodule →ₗ[ℝ] ℝ where
  toFun := exitProbeValue A H E T e
  map_add' f g := by
    unfold exitProbeValue
    rw [probe_operator_add]
    have hf : Integrable (forwardScalarOperator A.a (exitProbePhysical f))
        (stripGreenOfKernel H E.2 T e) :=
      stripGreen_integrable_boundedBorel H E.2 T e (exitProbeOperatorDatum A f)
    have hg : Integrable (forwardScalarOperator A.a (exitProbePhysical g))
        (stripGreenOfKernel H E.2 T e) :=
      stripGreen_integrable_boundedBorel H E.2 T e (exitProbeOperatorDatum A g)
    rw [integral_add hf hg]
    change exitProbePhysical f e.1 + exitProbePhysical g e.1 + _ = _
    ring
  map_smul' c f := by
    unfold exitProbeValue
    rw [probe_operator_smul, integral_const_mul]
    change c * exitProbePhysical f e.1 + _ = c * _
    ring

/-- Boundary order bounds the actual homogeneous value of each smooth compact probe. -/
theorem exitProbeValue_le_of_boundary
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (f : exitProbeSubmodule) (c : ℝ)
    (hbd : ∀ p ∈ stripClosedExit H T, exitProbePhysical f p ≤ c) :
    exitProbeValue A H E T e f ≤ c := by
  obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
  have h := reconstruction_boundary_comparison hH hlam hLam A H E hE
    (e.1.time - 1) T e (by linarith) (exitProbePhysical f)
    (exitProbePhysical_isKineticC112On f _ (isOpen_reconstructionStrip H _ T))
    (exitProbePhysical_continuous_compact f).1
    ⟨M, fun p _ => hM p⟩ M (fun p => (hM p).1) c hbd
  simpa only [exitProbeValue, integral_neg, sub_neg_eq_add] using h
end

section
open scoped CompactlySupported
/-- The actual homogeneous probe value is bounded by its boundary supremum. -/
theorem exitProbeValueLinear_bound
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (f : exitProbeSubmodule) (c : ℝ) (_hc : 0 ≤ c)
    (hbd : ∀ p, |exitProbeCcLinear H T f p| ≤ c) :
    |exitProbeValueLinear A H E T e f| ≤ c := by
  have hu := exitProbeValue_le_of_boundary hH hlam hLam A H E hE T e f c
    (fun p hp => (le_abs_self _).trans (hbd ⟨p, hp⟩))
  have hn := exitProbeValue_le_of_boundary hH hlam hLam A H E hE T e (-f) c
    (fun p hp => by
      change -exitProbePhysical f p ≤ c
      exact (neg_le_abs _).trans (hbd ⟨p, hp⟩))
  have heq := (exitProbeValueLinear A H E T e).map_neg f
  change exitProbeValue A H E T e (-f) = -exitProbeValue A H E T e f at heq
  rw [heq] at hn
  exact abs_le.mpr ⟨neg_le.mp hn, hu⟩

/-- Nonnegative exit probes have nonnegative actual homogeneous values. -/
theorem exitProbeValueLinear_nonneg
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ))
    (f : exitProbeSubmodule) (hbd : ∀ p, 0 ≤ exitProbeCcLinear H T f p) :
    0 ≤ exitProbeValueLinear A H E T e f := by
  have hn := exitProbeValue_le_of_boundary hH hlam hLam A H E hE T e (-f) 0
    (fun p hp => by
      change -exitProbePhysical f p ≤ 0
      exact neg_nonpos.mpr (hbd ⟨p, hp⟩))
  have heq := (exitProbeValueLinear A H E T e).map_neg f
  change exitProbeValue A H E T e (-f) = -exitProbeValue A H E T e f at heq
  rw [heq] at hn
  exact neg_nonpos.mp hn

/-- The actual homogeneous values extend to exactly one positive contraction functional
on all compactly supported continuous exit data. -/
theorem existsUnique_stripBoundaryFunctional
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    ∃! ℓ : C_c(stripClosedExit H T, ℝ) →ₚ[ℝ] ℝ,
      (∀ (f : C_c(stripClosedExit H T, ℝ)) (c : ℝ), 0 ≤ c →
        (∀ p, |f p| ≤ c) → |ℓ f| ≤ c) ∧
      ∀ f : exitProbeSubmodule, ℓ (exitProbeCcLinear H T f) = exitProbeValueLinear A H E T e f := by
  obtain ⟨ℓ, hbd, hagree⟩ := exists_positive_extension_of_dense (exitProbeCcLinear H T)
    (exitProbeValueLinear A H E T e)
    (exitProbeValueLinear_bound hH hlam hLam A H E hE T e)
    (exitProbeValueLinear_nonneg hH hlam hLam A H E hE T e)
    (exitProbeCc_sq H T) (exitProbeCc_dense H T)
  refine ⟨ℓ, ⟨hbd, hagree⟩, fun k hk => ?_⟩
  have hlin :=
    eq_of_bounded_of_dense (exitProbeCcLinear H T) k.toLinearMap ℓ.toLinearMap
      hk.1 hbd (fun f => (hk.2 f).trans (hagree f).symm) (exitProbeCc_dense H T)
  exact PositiveLinearMap.ext (fun f => LinearMap.congr_fun hlin f)

/-- The strip boundary functional is chosen only from its proved unique characterization. -/
def stripBoundaryFunctional
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    C_c(stripClosedExit H T, ℝ) →ₚ[ℝ] ℝ :=
  (existsUnique_stripBoundaryFunctional hH hlam hLam A H E hE T e).exists.choose

/-- Full contraction and smooth-probe characterization of the unique boundary functional. -/
theorem stripBoundaryFunctional_spec :
    (∀ (f : C_c(stripClosedExit H T, ℝ)) (c : ℝ), 0 ≤ c → (∀ p, |f p| ≤ c) →
      |stripBoundaryFunctional hH hlam hLam A H E hE T e f| ≤ c) ∧
    ∀ f : exitProbeSubmodule, stripBoundaryFunctional hH hlam hLam A H E hE T e
      (exitProbeCcLinear H T f) = exitProbeValueLinear A H E T e f :=
  (existsUnique_stripBoundaryFunctional hH hlam hLam A H E hE T e).exists.choose_spec
end

section
open MeasureTheory
open scoped CompactlySupported ENNReal
/-- The closed exit carrier inherits local compactness from kinetic spacetime. -/
instance stripClosedExit_locallyCompactSpace (H : Interval) (T : ℝ) :
    LocallyCompactSpace (stripClosedExit H T) := by
  let : LocallyCompactSpace Point :=
    (KineticPoint.homeomorphProd 1).isClosedEmbedding.locallyCompactSpace
  exact (isClosed_stripClosedExit H T).locallyCompactSpace

/-- The closed exit carrier has a countable topological basis. -/
instance stripClosedExit_secondCountableTopology (H : Interval) (T : ℝ) :
    SecondCountableTopology (stripClosedExit H T) := by
  let : SecondCountableTopology Point := (KineticPoint.homeomorphProd 1).secondCountableTopology
  infer_instance

/-- There is exactly one subprobability measure with the full boundary-functional action. -/
theorem existsUnique_strip_exit :
    ∃! μ : Measure (stripClosedExit H T), μ univ ≤ 1 ∧
      ∀ f : C_c(stripClosedExit H T, ℝ), ∫ p, f p ∂μ =
        stripBoundaryFunctional hH hlam hLam A H E hE T e f :=
  existsUnique_boundaryFunctional_measure (stripBoundaryFunctional hH hlam hLam A H E hE T e)
    (stripBoundaryFunctional_spec hH hlam hLam A H E hE T e).1

/-- The exit measure is chosen only from the proved unique full compact-test characterization. -/
def stripExitMeasureOnBoundary
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    Measure (stripClosedExit H T) :=
  (existsUnique_strip_exit hH hlam hLam A H E hE T e).exists.choose

/-- Full characterization of the unique exit measure on its closed boundary carrier. -/
theorem stripExitMeasureOnBoundary_spec :
    stripExitMeasureOnBoundary hH hlam hLam A H E hE T e univ ≤ 1 ∧
      ∀ f : C_c(stripClosedExit H T, ℝ),
        ∫ p, f p ∂stripExitMeasureOnBoundary hH hlam hLam A H E hE T e =
          stripBoundaryFunctional hH hlam hLam A H E hE T e f :=
  (existsUnique_strip_exit hH hlam hLam A H E hE T e).exists.choose_spec

/-- Each uniquely characterized exit measure is finite. -/
instance stripExitMeasureOnBoundary_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    IsFiniteMeasure (stripExitMeasureOnBoundary hH hlam hLam A H E hE T e) :=
  ⟨lt_of_le_of_lt (stripExitMeasureOnBoundary_spec hH hlam hLam A H E hE T e).1 (by simp)⟩

/-- The physical exit measure is the image of that unique boundary measure. -/
def stripExitOfRealization
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) : Measure Point :=
  (stripExitMeasureOnBoundary hH hlam hLam A H E hE T e).map Subtype.val

/-- The physical exit measure is finite. -/
instance stripExitOfRealization_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    IsFiniteMeasure (stripExitOfRealization hH hlam hLam A H E hE T e) := by
  unfold stripExitOfRealization
  infer_instance

/-- The physical exit measure has mass at most one. -/
theorem stripExitOfRealization_mass_le_one :
    stripExitOfRealization hH hlam hLam A H E hE T e univ ≤ 1 := by
  unfold stripExitOfRealization
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ]
  exact (stripExitMeasureOnBoundary_spec hH hlam hLam A H E hE T e).1

/-- The physical measure is supported on the full closed terminal/lateral exit carrier. -/
theorem stripExitOfRealization_compl_closedExit :
    stripExitOfRealization hH hlam hLam A H E hE T e (stripClosedExit H T)ᶜ = 0 := by
  unfold stripExitOfRealization
  rw [Measure.map_apply measurable_subtype_coe
    (isClosed_stripClosedExit H T).measurableSet.compl]
  have heq : (Subtype.val : stripClosedExit H T → Point) ⁻¹' (stripClosedExit H T)ᶜ = ∅ := by norm_num
  rw [heq, measure_empty]

/-- Actual homogeneous probe values are exactly the physical exit integrals. -/
theorem stripExitOfRealization_probe_integral
    (f : exitProbeSubmodule) :
    ∫ p, exitProbePhysical f p ∂stripExitOfRealization hH hlam hLam A H E hE T e =
      exitProbeValue A H E T e f := by
  unfold stripExitOfRealization
  rw [integral_map measurable_subtype_coe.aemeasurable
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable]
  change (∫ p, exitProbeCcLinear H T f p
    ∂stripExitMeasureOnBoundary hH hlam hLam A H E hE T e) = _
  rw [(stripExitMeasureOnBoundary_spec hH hlam hLam A H E hE T e).2,
    (stripBoundaryFunctional_spec hH hlam hLam A H E hE T e).2]
  rfl
end

section
open MeasureTheory SectionTwo TheoremA Evolution
open scoped CompactlySupported ENNReal
/-- Fixed bounded Borel sources have Borel Green potentials as functions of the pole. -/
theorem reconstruction_green_potential_measurable (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ) (g : BoundedBorel Point) :
    Measurable (fun e : StripPole H (T : WithTop ℝ) => stripPotentialOfKernel H K T g e) := by
  have hΓ :=
    Measure.measurable_measure.mpr (stripGreenOfKernel_measurable_apply H K T)
  have hp := (Measure.measurable_lintegral g.measurable.ennreal_ofReal).comp hΓ
  have hn := (Measure.measurable_lintegral g.measurable.neg.ennreal_ofReal).comp hΓ
  have heq : (fun e : StripPole H (T : WithTop ℝ) => stripPotentialOfKernel H K T g e) =
      fun e => (∫⁻ p, ENNReal.ofReal (g p) ∂stripGreenOfKernel H K T e).toReal -
        (∫⁻ p, ENNReal.ofReal (-g p) ∂stripGreenOfKernel H K T e).toReal := by
    funext e
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (stripGreen_integrable_boundedBorel H K T e g)
  rw [heq]
  exact hp.ennreal_toReal.sub hn.ennreal_toReal

/-- The unique homogeneous value of any fixed smooth exit probe depends measurably on its pole. -/
theorem exitProbeValue_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : Interval) (E : StripEvolution H) (T : ℝ) (f : exitProbeSubmodule) :
    Measurable (fun e : StripPole H (T : WithTop ℝ) => exitProbeValue A H E T e f) :=
  ((exitProbePhysical_continuous_compact f).1.measurable.comp measurable_subtype_coe).add
    (reconstruction_green_potential_measurable H E.2 T (exitProbeOperatorDatum A f))

/-- The unique physical exit family is a Borel measure family. -/
theorem stripExitOfRealization_measurable
    (hH : HormanderHypoellipticityStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
    (hE : IsStripEvolution A H E) (T : ℝ) :
    Measurable (fun e : StripPole H (T : WithTop ℝ) =>
      stripExitOfRealization hH hlam hLam A H E hE T e) := by
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T
  let ν (e : StripPole H (T : WithTop ℝ)) : Measure (EvolutionVec 1) :=
    (Ω e).map reconstructionPhysicalHomeomorph.symm
  have hν : ∀ e, IsFiniteMeasure (ν e) := fun e => by dsimp [ν, Ω]; infer_instance
  let (e : StripPole H (T : WithTop ℝ)) : IsFiniteMeasure (ν e) := hν e
  have hm (e : StripPole H (T : WithTop ℝ)) : ν e univ ≤ 1 := by
    dsimp only [ν]
    rw [Measure.map_apply reconstructionPhysicalHomeomorph.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ]
    exact stripExitOfRealization_mass_le_one hH hlam hLam A H E hE T e
  have htest (f : C_c(EvolutionVec 1, ℝ)) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
      Measurable (fun e => ∫ x, f x ∂ν e) := by
    let F : exitProbeSubmodule := ⟨f, hf, f.hasCompactSupport⟩
    have heq : (fun e => ∫ x, f x ∂ν e) = fun e => exitProbeValue A H E T e F := by
      funext e
      dsimp only [ν]
      rw [integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        (show AEStronglyMeasurable (fun x => f x) _ from
          f.continuous.measurable.aestronglyMeasurable)]
      exact stripExitOfRealization_probe_integral hH hlam hLam A H E hE T e F
    rw [heq]
    exact exitProbeValue_measurable A H E T F
  have hv := measurable_measure_family_of_smooth_tests ν hm htest
  have hh := (Measure.measurable_map reconstructionPhysicalHomeomorph
    reconstructionPhysicalHomeomorph.continuous.measurable).comp hv
  have heq : (fun e => (ν e).map reconstructionPhysicalHomeomorph) = Ω := by
    funext e
    dsimp only [ν]
    rw [Measure.map_map reconstructionPhysicalHomeomorph.continuous.measurable
      reconstructionPhysicalHomeomorph.symm.continuous.measurable]
    have hid : reconstructionPhysicalHomeomorph ∘ reconstructionPhysicalHomeomorph.symm =
        (id : Point → Point) := funext reconstructionPhysicalHomeomorph.apply_symm_apply
    rw [hid, Measure.map_id]
  change Measurable (fun e => (ν e).map reconstructionPhysicalHomeomorph) at hh
  rwa [heq] at hh
end

section
open MeasureTheory SectionTwo
/-- The canonical exit measure uses the independently characterized autonomous evolution. -/
def stripExit
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) : Measure Point :=
  stripExitOfRealization hH hlam hLam A H (stripEvolution hH hLE hlam hLam A H)
    (stripEvolution_spec hH hLE hlam hLam A H) T e

/-- Each canonical exit measure is finite. -/
instance stripExit_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ)
    (e : StripPole H (T : WithTop ℝ)) : IsFiniteMeasure (stripExit hH hLE hlam hLam A H T e) := by
  unfold stripExit
  infer_instance

/-- The canonical family has Borel dependence on its valid pole. -/
theorem stripExit_measurable
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ) :
    Measurable (stripExit hH hLE hlam hLam A H T) :=
  stripExitOfRealization_measurable hH hlam hLam A H _
    (stripEvolution_spec hH hLE hlam hLam A H) T
end

section
open MeasureTheory SectionTwo TheoremA Evolution
/-- Every derivative term in the packed operator vanishes outside the test's support. -/
theorem reconstruction_operator_zero_off_tsupport
    (B : FullKineticCoefficient 1) (b : PDE.Vec 1 → PDE.Vec 1)
    (f : EvolutionVec 1 → ℝ) (x : EvolutionVec 1) (hx : x ∉ tsupport f) :
    transportedOperator B b f x = 0 := by
  have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hx
  have hh (j : Fin 1) :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ)
      (fun h => hx (tsupport_fderiv_apply_subset ℝ (basisV j) h))
  simp only [transportedOperator, hd, hh, zero_apply,
    mul_zero, Finset.sum_const_zero, add_zero]

/-- The actual unique exit measure charges no point strictly before its pole. -/
theorem stripExitOfRealization_before_pole :
    stripExitOfRealization hH hlam hLam A H E hE T e {p | p.time < e.1.time} = 0 := by
  let Ω := stripExitOfRealization hH hlam hLam A H E hE T e
  let ν : Measure (EvolutionVec 1) := Ω.map reconstructionPhysicalHomeomorph.symm
  let U : Set (EvolutionVec 1) := {x | timeCoord 1 x < e.1.time}
  have hU : IsOpen U := isOpen_lt (timeCoord 1).continuous continuous_const
  have hle : ν.restrict U ≤ 0 := by
    apply measure_le_of_smooth_integral_le hU (by rw [Measure.restrict_restrict
      hU.measurableSet, inter_self])
    intro f hf hc hs _
    let F : exitProbeSubmodule := ⟨f, hf, hc⟩
    have he : f (reconstructionPhysicalHomeomorph.symm e.1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      have ht := hs hx
      change e.1.time < e.1.time at ht
      exact lt_irrefl _ ht
    have hg : (fun p => forwardScalarOperator A.a (exitProbePhysical F) p) =ᵐ[
        stripGreenOfKernel H E.2 T e] 0 := by
      filter_upwards [reconstruction_green_ae_time_gt H E.2 T e] with p hp
      rw [exitProbePhysical_operator]
      apply reconstruction_operator_zero_off_tsupport
      intro hx
      have ht := hs hx
      change p.time < e.1.time at ht
      exact (not_lt_of_ge hp.le) ht
    have hi := stripExitOfRealization_probe_integral hH hlam hLam A H E hE T e F
    have hz : exitProbeValue A H E T e F = 0 := by
      change f (reconstructionPhysicalHomeomorph.symm e.1) +
        (∫ p, forwardScalarOperator A.a (exitProbePhysical F) p
          ∂stripGreenOfKernel H E.2 T e) = 0
      rw [he, integral_congr_ae hg]
      simp only [Pi.zero_apply, integral_zero, zero_add]
    have hm : (∫ x, f x ∂ν) = 0 := by
      rw [integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        hf.continuous.measurable.aestronglyMeasurable]
      exact hi.trans hz
    rw [integral_zero_measure,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))), hm]
  have hz : ν U = 0 := by
    have hh := Measure.le_iff.mp hle univ MeasurableSet.univ
    simpa using hh
  have hm : ν U = Ω {p | p.time < e.1.time} := by
    rw [Measure.map_apply reconstructionPhysicalHomeomorph.symm.continuous.measurable
      hU.measurableSet]
    rfl
  exact hm.symm.trans hz

/-- Almost every actual exit point has future time and velocity in the closed interval. -/
theorem stripExitOfRealization_ae_closed_future :
    ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      e.1.time ≤ p.time ∧ p.time ≤ T ∧ p.velocity 0 ∈ Icc H.lo H.hi := by
  have hb : ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      p ∈ stripClosedExit H T := by
    rw [ae_iff]
    exact stripExitOfRealization_compl_closedExit hH hlam hLam A H E hE T e
  have ht : ∀ᵐ p ∂stripExitOfRealization hH hlam hLam A H E hE T e,
      e.1.time ≤ p.time := by
    rw [ae_iff]
    simpa only [not_le] using
      stripExitOfRealization_before_pole hH hlam hLam A H E hE T e
  filter_upwards [hb, ht] with p hp ht
  refine ⟨ht, ?_⟩
  rcases hp with hp | hp
  · exact ⟨hp.1.le, hp.2⟩
  · refine ⟨hp.1, ?_⟩
    rcases hp.2 with hv | hv <;> rw [hv]
    · exact ⟨le_rfl, H.ordered.le⟩
    · exact ⟨H.ordered.le, le_rfl⟩
end

section
open Parabolic SectionTwo TheoremA Evolution
/-- The coordinate exchange is a smooth linear map on the existing Euclidean packing. -/
def nestedSwapPacked : EvolutionVec 1 → EvolutionVec 1 := fun x =>
  (evolutionProdCLE 1).symm
    ((evolutionProdCLE 1 x).1, (evolutionProdCLE 1 x).2.2, (evolutionProdCLE 1 x).2.1)

/-- The packed exchange is globally C-infinity. -/
theorem nestedSwapPacked_contDiff : ContDiff ℝ (⊤ : ℕ∞) nestedSwapPacked :=
  (evolutionProdCLE 1).symm.contDiff.comp
    ((evolutionProdCLE 1).contDiff.fst.prodMk
      ((evolutionProdCLE 1).contDiff.snd.snd.prodMk (evolutionProdCLE 1).contDiff.snd.fst))

/-- The packed linear exchange is exactly the established physical coordinate exchange. -/
theorem nestedSwapPacked_physical (x : EvolutionVec 1) :
    evolutionHomeomorph 1 (nestedSwapPacked x) = sectionTwoPoint (evolutionHomeomorph 1 x) := by
  simp [nestedSwapPacked, evolutionHomeomorph, sectionTwoPoint, KineticPoint.homeomorphProd,
    KineticPoint.isometryEquivProd, KineticPoint.equivProd]
  rfl

section
variable {u : Point → ℝ} {D : Set Point}

/-- Native smoothness transfers to physical smoothness on the exchanged open set. -/
theorem nested_physical_contDiffOn
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' (sectionTwoPoint ⁻¹' D)) := by
  have hm : MapsTo nestedSwapPacked
      (evolutionHomeomorph 1 ⁻¹' (sectionTwoPoint ⁻¹' D))
      (evolutionHomeomorph 1 ⁻¹' D) := by
    intro x hx
    change evolutionHomeomorph 1 (nestedSwapPacked x) ∈ D
    rw [nestedSwapPacked_physical]
    exact hx
  have hs := hu.comp nestedSwapPacked_contDiff.contDiffOn hm
  have heq : (u ∘ evolutionHomeomorph 1) ∘ nestedSwapPacked =
      (u ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 := by
    funext x
    change u (evolutionHomeomorph 1 (nestedSwapPacked x)) = _
    rw [nestedSwapPacked_physical]
    rfl
  rwa [heq] at hs

/-- The same physical smoothness supplies the literal anisotropic C112 interface. -/
theorem nested_physical_isKineticC112On
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) :
    IsKineticC112On (u ∘ sectionTwoPoint) (sectionTwoPoint ⁻¹' D) :=
  isKineticC112On_of_contDiffOn (hD.preimage (continuous_sectionTwoPoint 1))
    (nested_physical_contDiffOn hu)

/-- Raw physical smoothness on an open set supplies the literal C112 interface. -/
theorem nested_raw_isKineticC112On
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' D)) : IsKineticC112On u D := by
  apply isKineticC112On_of_contDiffOn hD
  have hm : MapsTo (evolutionProdCLE 1) (evolutionHomeomorph 1 ⁻¹' D)
      (KineticPoint.equivProd 1 '' D) := by
    intro x hx
    exact ⟨evolutionHomeomorph 1 x, hx, rfl⟩
  exact hu.comp (evolutionProdCLE 1).contDiff.contDiffOn hm
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
