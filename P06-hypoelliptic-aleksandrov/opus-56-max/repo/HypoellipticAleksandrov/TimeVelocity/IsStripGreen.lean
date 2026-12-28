module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Maximum.TruncLe
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Green.GreenPotentials
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import HypoellipticAleksandrov.Green.BorelKineticBoundaryNonempty
public import HypoellipticAleksandrov.Occupation.HasLineDerivAtZIndepSpatial
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import HypoellipticAleksandrov.Maximum.ComparisonBoundaryLimit
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal MatrixOrder Matrix.Norms.Elementwise CompactlySupported Convolution Pointwise ContDiff BoundedContinuousFunction ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- The continuous linear scalar-to-native-one-coordinate equivalence. -/
def scalarToVecOneContinuousLinearEquiv : ℝ ≃L[ℝ] Vec 1 :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).symm

@[simp] theorem scalarToVecOneContinuousLinearEquiv_apply (t : ℝ) :
    scalarToVecOneContinuousLinearEquiv t = scalarToVecOne t := by
  funext i
  rw [scalarToVecOneContinuousLinearEquiv,
    ContinuousLinearEquiv.piUnique_symm_apply]
  rfl

@[simp] theorem scalarToVecOneContinuousLinearEquiv_one :
    scalarToVecOneContinuousLinearEquiv (1 : ℝ) = basisVec (0 : Fin 1) := by
  rw [scalarToVecOneContinuousLinearEquiv_apply]
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [scalarToVecOne, basisVec]

/-- The source error function, using the oriented integral also for negative arguments. -/
def intervalErf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in 0..x, Real.exp (-t ^ 2)

/-- The half-line heat barrier; derivative statements require positive ellipticity and time. -/
def intervalHeat (lam θ x : ℝ) : ℝ :=
  intervalErf (x / (2 * Real.sqrt (lam * θ)))

/-- The regularized terminal barrier based at an endpoint, with inward orientation `s`. -/
def endpointHeat (lam τ ε s e : ℝ) (p : TimeVelocity 1) : ℝ :=
  intervalHeat lam (τ - p.1 + ε) (s * (p.2 0 - e))

/-- The existing physical one-dimensional spacetime carrier. -/
abbrev Point := KineticPoint 1

/-- A source velocity interval, with ordered finite endpoints. -/
structure Interval where
  lo : ℝ
  hi : ℝ
  ordered : lo < hi

/-- The open interval denoted by the endpoint data. -/
def Interval.carrier (H : Interval) : Set ℝ := Set.Ioo H.lo H.hi

/-- The literal interval in the one-dimensional diffused coordinate. -/
def intervalDomain (H : Interval) : Set (Vec 1) :=
  oneDimensionalAxisBox H.lo H.hi

/-- A valid physical pole; no value is assigned to an invalid source point. -/
abbrev StripPole (H : Interval) (T : WithTop ℝ) :=
  {e : Point // e.time < T ∧ e.velocity 0 ∈ H.carrier}

/-- The elapsed horizon of a valid pole. -/
def stripHorizon (T : WithTop ℝ) (s : ℝ) : ℝ≥0∞ :=
  match T with
  | ⊤ => ⊤
  | (t : ℝ) => ENNReal.ofReal (t - s)

/-- Valid poles have strictly positive elapsed horizons. -/
theorem stripHorizon_pos (H : Interval) (T : WithTop ℝ) (e : StripPole H T) :
    0 < stripHorizon T e.1.time := by
  cases T with
  | top => exact ENNReal.zero_lt_top
  | coe t =>
    apply ENNReal.ofReal_pos.mpr
    exact sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)

/-- The pole's native state, with physical velocity first. -/
def stripPoleState (H : Interval) (T : WithTop ℝ) (e : StripPole H T) :
    EvolutionState (intervalDomain H) (fun _ => 0) e.1.time :=
  ⟨(e.1.velocity, e.1.position), by
    refine ⟨?_, mem_univ _⟩
    apply mem_translateSet_iff_sub_mem.mpr
    simpa [sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff,
      Interval.carrier, mem_Ioo, vecOneCoordinate] using e.2.2⟩

/-- Restore absolute time and physical position-velocity order. -/
def elapsedPhysicalPoint (s : ℝ) {R : ℝ≥0∞}
    (q : ElapsedTime R × EvolutionAmbientState 1) : Point :=
  ⟨s + q.1.1, q.2.2, q.2.1⟩

/-- The physical Green measure of a supplied killed kernel, uniquely fixed by its action. -/
def stripGreenOfKernel (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) : Measure Point :=
  (greenMeasure K e.1.time (stripHorizon T e.1.time) (stripHorizon_pos H T e)
    (Measure.dirac (stripPoleState H T e))).map (elapsedPhysicalPoint e.1.time)

/-- Finite-horizon mass bound uses the initial mass and the unnormalized time length. -/
theorem greenMeasure_mass_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (σ₀ S : ℝ) (hS : 0 < S)
    (μ : Measure (EvolutionState Ω γ σ₀)) [IsFiniteMeasure μ]
    (Γ : Measure (ElapsedTime (ENNReal.ofReal S) × EvolutionAmbientState d))
    (hΓ : IsGreenMeasure K σ₀ (ENNReal.ofReal S) μ Γ) :
    Γ Set.univ ≤ μ Set.univ * ENNReal.ofReal S := by
  simpa [preimage_univ, elapsedVolume_univ S hS] using
    greenMeasure_timeMarginal_le K σ₀ (ENNReal.ofReal S) μ Γ hΓ univ MeasurableSet.univ

/-- The elapsed-to-physical coordinate map is Borel. -/
theorem measurable_elapsedPhysicalPoint (s : ℝ) (R : ℝ≥0∞) :
    Measurable (elapsedPhysicalPoint s (R := R)) := (KineticPoint.measurable_equivProd_symm 1).comp
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))

/-- Finite time bounds the actual killed Green measure, without a normalization factor. -/
theorem stripGreenOfKernel_finite_time_mass (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : ℝ) (e : StripPole H (T : WithTop ℝ)) :
    stripGreenOfKernel H K T e univ ≤ ENNReal.ofReal (T - e.1.time) := by
  have hR : 0 < T - e.1.time := sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1)
  rw [stripGreenOfKernel, Measure.map_apply (measurable_elapsedPhysicalPoint _ _)
    MeasurableSet.univ, preimage_univ]
  have h := greenMeasure_mass_le K e.1.time (T - e.1.time) hR
    (Measure.dirac (stripPoleState H T e)) _
    (greenMeasure_spec K e.1.time _ (stripHorizon_pos H T e) _)
  simpa only [Measure.dirac_apply_of_mem (mem_univ _), one_mul] using! h

/-- Every finite-horizon physical Green measure is finite by its proved time bound. -/
instance stripGreenOfKernel_isFiniteMeasure (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) :
    IsFiniteMeasure (stripGreenOfKernel H K T e) :=
  ⟨lt_of_le_of_lt (stripGreenOfKernel_finite_time_mass H K T e) ENNReal.ofReal_lt_top⟩

/-- Starting-point/source-time pairs on which the existing master query is valid. -/
def boundedSourcePairSet {d : ℕ} (Ω : Set (Vec d)) (γ : ℝ → Vec d) :
    Set (KineticPoint d × ℝ) :=
  {q | q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time}

/-- The valid-pair carrier excludes invalid kernel queries. -/
abbrev BoundedSourcePair {d : ℕ} (Ω : Set (Vec d)) (γ : ℝ → Vec d) :=
  {q // q ∈ boundedSourcePairSet Ω γ}

/-- Turn a valid starting-point/source-time pair into the existing query carrier. -/
def boundedSourcePairQuery {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (q : BoundedSourcePair Ω γ) : EvolutionQuery Ω γ :=
  ⟨(q.1.1.time, (q.1.2, (q.1.1.position, q.1.1.velocity))), q.2.1, q.2.2, mem_univ _⟩

/-- The query conversion is jointly measurable in starting point and source time. -/
theorem measurable_boundedSourcePairQuery {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} : Measurable (@boundedSourcePairQuery d Ω γ) := by
  apply Measurable.subtype_mk
  exact (continuous_time.measurable.comp measurable_subtype_coe.fst).prodMk
    (measurable_subtype_coe.snd.prodMk
      ((continuous_position.measurable.comp measurable_subtype_coe.fst).prodMk
        (continuous_velocity.measurable.comp measurable_subtype_coe.fst)))

/-- The master kernel pulled back to valid starting-point/source-time pairs. -/
def boundedSourcePairKernel {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) :
    ProbabilityTheory.Kernel (BoundedSourcePair Ω γ) (EvolutionAmbientState d) :=
  K.master.comap boundedSourcePairQuery measurable_boundedSourcePairQuery

/-- The joint source output is packed in (time, diffused, transported) coordinate order. -/
def boundedSourceOutput {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (q : BoundedSourcePair Ω γ × EvolutionAmbientState d) :
    ℝ × EvolutionAmbientState d := (q.1.1.2, q.2)

/-- Positive starting mass transported through the Duhamel source-time kernel. -/
def boundedSourceActionMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (ν : Measure (KineticPoint d)) (a T : ℝ) : Measure (ℝ × EvolutionAmbientState d) :=
  (((ν.prod (volume.restrict (Ioo a T))).comap
    ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)).compProd
      (boundedSourcePairKernel K)).map boundedSourceOutput

/-- A finite starting measure and finite time window produce a finite source measure. -/
instance boundedSourceActionMeasure_isFinite {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ) :
    IsFiniteMeasure (boundedSourceActionMeasure K ν a T) := by
  have : ProbabilityTheory.IsFiniteKernel (boundedSourcePairKernel K) := by
    unfold boundedSourcePairKernel
    infer_instance
  unfold boundedSourceActionMeasure
  infer_instance

/-- The physical coordinate homeomorphism associated to the native Euclidean packing. -/
def reconstructionPhysicalHomeomorph : EvolutionVec 1 ≃ₜ Point :=
  (evolutionHomeomorph 1).trans (sectionTwoHomeomorph 1)

/-- The inverse map packs physical velocity before physical position. -/
@[simp] theorem reconstructionPhysicalHomeomorph_symm_apply (p : Point) :
    reconstructionPhysicalHomeomorph.symm p = packPoint p.time p.velocity p.position := rfl

/-- The closed exit carrier contains the whole past lateral faces and the terminal face.
The actual measure's future-time support is a separate theorem. -/
def stripClosedExit (H : Interval) (T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ Icc H.lo H.hi} ∪
    {p | p.time ≤ T ∧ (p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi)}

/-- The full exit carrier is closed in physical kinetic spacetime. -/
theorem isClosed_stripClosedExit (H : Interval) (T : ℝ) : IsClosed (stripClosedExit H T) :=
  ((isClosed_eq continuous_time continuous_const).inter
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_velocity))).union
    ((isClosed_le continuous_time continuous_const).inter
      ((isClosed_eq ((continuous_apply 0).comp continuous_velocity) continuous_const).union
        (isClosed_eq ((continuous_apply 0).comp continuous_velocity) continuous_const)))

/-- The closed exit carrier inherits local compactness from kinetic spacetime. -/
instance stripClosedExit_locallyCompactSpace (H : Interval) (T : ℝ) :
    LocallyCompactSpace (stripClosedExit H T) := by
  let :=
    (KineticPoint.homeomorphProd 1).isClosedEmbedding.locallyCompactSpace
  exact (isClosed_stripClosedExit H T).locallyCompactSpace

/-- The closed exit carrier has a countable topological basis. -/
instance stripClosedExit_secondCountableTopology (H : Interval) (T : ℝ) :
    SecondCountableTopology (stripClosedExit H T) := by
  let := (KineticPoint.homeomorphProd 1).secondCountableTopology
  infer_instance

/-- Smooth scalar coefficients with the source pointwise ellipticity bounds. -/
structure SmoothAutonomous (lam Lam : ℝ) where
  hlam : 0 < lam
  a : ℝ → ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry a)
  bounds : ∀ x v, lam ≤ a x v ∧ a x v ≤ Lam

theorem SmoothAutonomous.hLam {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) : lam ≤ Lam :=
  (A.bounds 0 0).1.trans (A.bounds 0 0).2

/-- A pair of operator and kernel families on the stationary interval. -/
abbrev StripEvolution (H : Interval) :=
  TerminalOperatorFamily (intervalDomain H) (fun _ => 0) ×
    MovingFiberKernel (intervalDomain H) (fun _ => 0)

/-- Exchange physical position and velocity for the Section Two evolution carrier. -/
def evolutionCoefficient (a : ℝ → ℝ → ℝ) : FullKineticCoefficient 1 :=
  fun _ y z _ _ => a (z 0) (y 0)

/-- A nonempty bounded velocity interval is an admissible evolution domain. -/
theorem intervalDomain_admissible (H : Interval) :
    IsAdmissibleEvolutionDomain (intervalDomain H) :=
  Or.inr (Or.inr ⟨rfl, H.lo, H.hi, H.ordered, rfl⟩)

/-- The literal interval domain is Borel. -/
theorem intervalDomain_measurable (H : Interval) : MeasurableSet (intervalDomain H) :=
  measurableSet_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)

/-- The autonomous realization, with the physical position and velocity correctly exchanged. -/
def IsStripEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) : Prop :=
  RealizesTerminalEvolution (intervalDomain H) (fun _ => 0) (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2

/-- Ambient smooth compact scalar functions form the exit probe vector space. -/
def exitProbeSubmodule : Submodule ℝ (EvolutionVec 1 → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun _c _f hf => ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- The physical test supplied by an ambient exit probe. -/
def exitProbePhysical (f : exitProbeSubmodule) : Point → ℝ :=
  f.1 ∘ reconstructionPhysicalHomeomorph.symm

/-- A physical probe is globally continuous and compactly supported. -/
theorem exitProbePhysical_continuous_compact (f : exitProbeSubmodule) :
    Continuous (exitProbePhysical f) ∧ HasCompactSupport (exitProbePhysical f) :=
  ⟨f.2.1.continuous.comp reconstructionPhysicalHomeomorph.symm.continuous,
    f.2.2.comp_homeomorph reconstructionPhysicalHomeomorph.symm⟩

/-- Restriction of an ambient smooth probe to the closed physical exit carrier. -/
def exitProbeCc (H : Interval) (T : ℝ) (f : exitProbeSubmodule) :
    C_c(stripClosedExit H T, ℝ) where
  toFun p := exitProbePhysical f p.1
  continuous_toFun := (exitProbePhysical_continuous_compact f).1.comp continuous_subtype_val
  hasCompactSupport' := (exitProbePhysical_continuous_compact f).2.comp_isClosedEmbedding
    (isClosed_stripClosedExit H T).isClosedEmbedding_subtypeVal

/-- Exit restriction is a linear map on the ambient probe vector space. -/
def exitProbeCcLinear (H : Interval) (T : ℝ) :
    exitProbeSubmodule →ₗ[ℝ] C_c(stripClosedExit H T, ℝ) where
  toFun := exitProbeCc H T
  map_add' f g := by rfl
  map_smul' c f := by rfl

/-- The scalar forward operator, retaining the kinetic derivative evaluators. -/
def forwardScalarOperator (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) : ℝ :=
  kineticTimeDerivative u p +
    p.velocity 0 * kineticPositionGradient u p 0 +
      a (p.position 0) (p.velocity 0) * kineticVelocityHessian u p 0 0

/-- A bounded Borel source is integrable against every finite strip Green measure. -/
theorem stripGreen_integrable_boundedBorel (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) (g : BoundedBorel Point) :
    Integrable g (stripGreenOfKernel H K T e) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  apply (integrable_const C).mono' g.measurable.aestronglyMeasurable
  simp_all

theorem probe_derivative_smooth {f : EvolutionVec 1 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (v : EvolutionVec 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x v) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

/-- The actual packed kinetic operator of a smooth compact probe is smooth and compact. -/
theorem exitProbe_operator_smooth_compact {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (f : exitProbeSubmodule) :
    ContDiff ℝ (⊤ : ℕ∞) (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1) ∧
    HasCompactSupport (transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1) := by
  have ht := probe_derivative_smooth f.2.1 basisT
  have hz := probe_derivative_smooth f.2.1 (basisZ 0)
  have hh := probe_derivative_smooth (probe_derivative_smooth f.2.1 (basisV 0)) (basisV 0)
  have hvc : HasCompactSupport (fun x => fderiv ℝ f.1 x (basisV (0 : Fin 1))) :=
    f.2.2.fderiv_apply ℝ _
  have hhc := hvc.fderiv_apply ℝ (basisV 0)
  have haa :=
    A.smooth.comp (((contDiff_apply ℝ ℝ 0).comp (transportedCoord 1).contDiff).prodMk
      ((contDiff_apply ℝ ℝ 0).comp (diffusedCoord 1).contDiff))
  have probe_operator_formula : transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1 =
        fun x => fderiv ℝ f.1 x basisT +
          A.a (transportedCoord 1 x 0) (diffusedCoord 1 x 0) *
            fderiv ℝ (fun y => fderiv ℝ f.1 y (basisV 0)) x (basisV 0) +
          diffusedCoord 1 x 0 * fderiv ℝ f.1 x (basisZ 0) := by
    funext x
    simp [transportedOperator, evolutionCoefficient, identityDrift]
  rw [probe_operator_formula]
  constructor
  · fun_prop
  · exact ((f.2.2.fderiv_apply ℝ basisT).add hhc.mul_left).add
      (f.2.2.fderiv_apply ℝ (basisZ 0)).mul_left

/-- The physical scalar operator is the native transported operator after coordinate exchange. -/
theorem reconstruction_scalar_operator_swap (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (u ∘ sectionTwoPoint) p = forwardScalarOperator a u (sectionTwoPoint p) := by
  rw [forwardScalarOperator]
  simp [matrixContraction, vecDot, identityDrift]
  change kineticTimeDerivative u (sectionTwoPoint p) +
      a (p.velocity 0) (p.position 0) * kineticVelocityHessian u (sectionTwoPoint p) 0 0 +
      p.position 0 * kineticPositionGradient u (sectionTwoPoint p) 0 = _
  dsimp only [sectionTwoPoint]
  ring

/-- The scalar physical operator is exactly the packed probe operator under the fixed map. -/
theorem exitProbePhysical_operator {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) (p : Point) :
    forwardScalarOperator A.a (exitProbePhysical f) p =
      transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f.1
        (reconstructionPhysicalHomeomorph.symm p) := by
  let x := reconstructionPhysicalHomeomorph.symm p
  have heq : (exitProbePhysical f ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1 = f.1 := by
    funext y
    exact congrArg f.1 (reconstructionPhysicalHomeomorph.symm_apply_apply y)
  have hs : ContDiffAt ℝ 2 ((exitProbePhysical f ∘ sectionTwoPoint) ∘ evolutionHomeomorph 1) x := by
    rw [heq]
    exact (f.2.1.of_le (by simp)).contDiffAt
  have hop := transportedOperator_comp (B := evolutionCoefficient A.a) (b := identityDrift 1) hs
  rw [heq, reconstruction_scalar_operator_swap] at hop
  have hx : sectionTwoPoint (evolutionHomeomorph 1 x) = p :=
    reconstructionPhysicalHomeomorph.apply_symm_apply p
  grind

/-- A compact probe and its actual kinetic operator satisfy the bounded source hypotheses. -/
theorem exitProbePhysical_bounded_source {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) :
    ∃ M , ∀ p, |exitProbePhysical f p| ≤ M ∧
      |forwardScalarOperator A.a (exitProbePhysical f) p| ≤ M := by
  obtain ⟨B, hB⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  obtain ⟨C, hC⟩ := (exitProbe_operator_smooth_compact A f).2.exists_bound_of_continuous
    (exitProbe_operator_smooth_compact A f).1.continuous
  refine ⟨max B C, fun p => ⟨(hB _).trans (le_max_left _ _), ?_⟩⟩
  rw [exitProbePhysical_operator A f p]
  simp_all

/-- The actual scalar kinetic source of a probe, as bounded Borel data. -/
def exitProbeOperatorDatum {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f : exitProbeSubmodule) : BoundedBorel Point :=
  ⟨forwardScalarOperator A.a (exitProbePhysical f), by
    rw [funext (exitProbePhysical_operator A f)]
    exact (exitProbe_operator_smooth_compact A f).1.continuous.measurable.comp
      reconstructionPhysicalHomeomorph.symm.continuous.measurable, by
    obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
    exact ⟨max M 0, le_max_right _ _, fun p => (hM p).2.trans (le_max_left _ _)⟩⟩

/-- The homogeneous value is the actual test value plus its actual kinetic-source integral. -/
def exitProbeValue {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) (T : ℝ) (e : StripPole H T)
    (f : exitProbeSubmodule) : ℝ :=
  exitProbePhysical f e.1 + ∫ p, forwardScalarOperator A.a (exitProbePhysical f) p
    ∂stripGreenOfKernel H E.2 T e

/-- Lift the scalar autonomous coefficient to the full coefficient carrier. -/
def autonomousCoefficient (a : ℝ → ℝ → ℝ) : FullKineticCoefficient 1 :=
  fun _ x v _ _ => a (x 0) (v 0)

/-- The full forward operator agrees with the scalar forward evaluator. -/
theorem forwardOperator_autonomous (a : ℝ → ℝ → ℝ) (u : Point → ℝ) (p : Point) :
    forwardKineticOperator (autonomousCoefficient a) u p = forwardScalarOperator a u p := by
  simp only [forwardKineticOperator, forwardScalarOperator, autonomousCoefficient,
    fullKineticCoefficientAt, matrixContraction, vecDot, Fin.sum_univ_one]

/-- Smooth ambient probes supply genuine global physical C112 tests. -/
theorem exitProbePhysical_isKineticC112On (f : exitProbeSubmodule) (D : Set Point)
    (hD : IsOpen D) : IsKineticC112On (exitProbePhysical f) D := by
  have probe_native_smooth : ContDiff ℝ (⊤ : ℕ∞) (exitProbePhysical f ∘ evolutionHomeomorph 1) := by
    have heq : exitProbePhysical f ∘ evolutionHomeomorph 1 =
        (f.1 ∘ (evolutionProdCLE 1).symm) ∘
          (fun q => (q.1, q.2.2, q.2.1)) ∘ evolutionProdCLE 1 := by
      rfl
    rw [heq]
    exact f.2.1.comp ((evolutionProdCLE 1).symm.contDiff.comp
      ((contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)).comp
        (evolutionProdCLE 1).contDiff))
  exact isKineticC112On_of_contDiffOn hD (probe_native_smooth).contDiffOn

theorem probe_operator_add {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (f g : exitProbeSubmodule) :
    forwardScalarOperator A.a (exitProbePhysical (f + g)) =
      fun p => forwardScalarOperator A.a (exitProbePhysical f) p +
        forwardScalarOperator A.a (exitProbePhysical g) p := by
  funext p
  have h := comparison_forwardOperator_add
    (exitProbePhysical_isKineticC112On f univ isOpen_univ)
    (exitProbePhysical_isKineticC112On g univ isOpen_univ) (autonomousCoefficient A.a) (mem_univ p)
  simp [forwardOperator_autonomous] at h
  exact h

theorem probe_operator_smul {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (c : ℝ) (f : exitProbeSubmodule) :
    forwardScalarOperator A.a (exitProbePhysical (c • f)) =
      fun p => c * forwardScalarOperator A.a (exitProbePhysical f) p := by
  funext p
  have h := comparison_forwardOperator_const_mul
    (exitProbePhysical_isKineticC112On f univ isOpen_univ) c (autonomousCoefficient A.a)
      (mem_univ p)
  simp [forwardOperator_autonomous] at h
  exact h

/-- Homogeneous probe values form a linear functional before boundary restriction. -/
def exitProbeValueLinear {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) (T : ℝ) (e : StripPole H T) :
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

/-- The dense restriction family is closed under squaring. -/
theorem exitProbeCc_sq (H : Interval) (T : ℝ) (f : exitProbeSubmodule) :
    ∃ g ,
      exitProbeCcLinear H T g = exitProbeCcLinear H T f * exitProbeCcLinear H T f := by
  refine ⟨⟨fun x => f.1 x * f.1 x, f.2.1.mul f.2.1, f.2.2.mul_left⟩, ?_⟩
  ext p
  rfl

/-- Smooth compact ambient restrictions uniformly approximate every compact exit datum. -/
theorem exitProbeCc_dense (H : Interval) (T : ℝ) (g : C_c(stripClosedExit H T, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f , ∀ p, |exitProbeCcLinear H T f p - g p| ≤ ε := by
  let j : stripClosedExit H T → EvolutionVec 1 :=
    fun p => reconstructionPhysicalHomeomorph.symm p.1
  have hj : Topology.IsClosedEmbedding j := reconstructionPhysicalHomeomorph.symm.isClosedEmbedding.comp
    (isClosed_stripClosedExit H T).isClosedEmbedding_subtypeVal
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
    g.toBoundedContinuousFunction hj
  have hK :=
    g.hasCompactSupport.isCompact.image hj.continuous
  obtain ⟨χ, hχ, hc, -, -, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  let F : C_c(EvolutionVec 1, ℝ) :=
    ⟨⟨fun x => χ x * G x, hχ.continuous.mul G.continuous⟩, hc.mul_right⟩
  have hFg (p : stripClosedExit H T) : F (j p) = g p := by
    have hh : G (j p) = g p := congrFun hG p
    by_cases hp : g p = 0
    · change χ (j p) * G (j p) = g p
      rw [hh, hp, mul_zero]
    · change χ (j p) * G (j p) = g p
      rw [hone _ ⟨p, subset_tsupport _ hp, rfl⟩, one_mul, hh]
  obtain ⟨f, hf, hclose⟩ := exists_smooth_compact_probe_close F ε hε
  refine ⟨⟨f, hf, f.hasCompactSupport⟩, fun p => ?_⟩
  have hh := hclose (j p)
  rw [hFg p] at hh
  exact hh

/-- The physical finite strip, open at both time endpoints. -/
def reconstructionStrip (H : Interval) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The physical open past strip, without an artificial lower time endpoint. -/
def stripPast (H : Interval) (T : ℝ) : Set Point :=
  {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The physical past strip is open in the native topology. -/
theorem isOpen_stripPast (H : Interval) (T : ℝ) : IsOpen (stripPast H T) :=
  (isOpen_Iio.preimage continuous_time).inter
    (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))

/-- The reconstruction regularity domain is open. -/
theorem isOpen_reconstructionStrip (H : Interval) (sMinus T : ℝ) :
    IsOpen (reconstructionStrip H sMinus T) :=
  (isOpen_Ioi.preimage continuous_time).inter (isOpen_stripPast H T)

theorem scalar_matrix_le {a b : ℝ} (hab : a ≤ b) :
    Matrix.diagonal (fun _ : Fin 1 => a) ≤ Matrix.diagonal (fun _ => b) := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  grind

theorem scalar_diagonal (a : ℝ) :
    Matrix.diagonal (fun _ : Fin 1 => a) = fun _ _ => a := by
  ext i j
  have hi := Fin.eq_zero i
  have hj := Fin.eq_zero j
  simp_all

theorem scalar_smul_identity (a : ℝ) :
    a • (1 : Mat 1) = fun _ _ => a := by
  ext i j
  have hi := Fin.eq_zero i
  have hj := Fin.eq_zero j
  simp_all

/-- The physical bounds survive the Section Two coordinate exchange. -/
theorem evolutionCoefficient_bounds {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    HasEverywhereLoewnerBounds lam Lam (evolutionCoefficient A.a) := by
  intro t y z
  simp [scalar_smul_identity]
  have heq : evolutionCoefficient A.a t y z =
      Matrix.diagonal (fun _ : Fin 1 => A.a (z 0) (y 0)) :=
    (scalar_diagonal _).symm
  rw [← scalar_diagonal lam, ← scalar_diagonal Lam, heq]
  exact ⟨scalar_matrix_le (A.bounds (z 0) (y 0)).1,
    scalar_matrix_le (A.bounds (z 0) (y 0)).2⟩

/-- The physical Green action, stated with positive elapsed times and absolute-time points. -/
def IsStripGreen (H : Interval) (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) (Γ : Measure Point) : Prop :=
  ∀ F , Measurable F →
    (∫⁻ p, F p ∂Γ) = ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
      ∂K.master (elapsedQuery e.1.time (stripPoleState H T e) τ)
      ∂elapsedVolume (stripHorizon T e.1.time)

end KineticAleksandrovChallenge
