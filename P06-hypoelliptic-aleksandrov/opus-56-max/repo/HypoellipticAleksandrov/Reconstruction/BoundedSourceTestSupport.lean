module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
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
public import HypoellipticAleksandrov.Green.GreenPotentials
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Occupation.GreenPhase
public import HypoellipticAleksandrov.Maximum.AffineMemEuclideanClosedBallIffOfPos
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import HypoellipticAleksandrov.Evolution.IntegralRegularizedAdjointOfJets
public import HypoellipticAleksandrov.Occupation.PotentialEqIntegralIoi
public import HypoellipticAleksandrov.Evolution.DifferentiableAtDiffusionField
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ProbabilityTheory CompactlySupported Topology MatrixOrder

namespace KineticAleksandrovChallenge

/-- The coordinate image of the unique Green measure has the exact Green action. -/
theorem stripGreenOfKernel_spec (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : WithTop ℝ) (e : StripPole H T) :
    IsStripGreen H K T e (stripGreenOfKernel H K T e) := by
  intro F hF
  rw [stripGreenOfKernel, lintegral_map hF (measurable_elapsedPhysicalPoint _ _)]
  have hs := greenMeasure_spec K e.1.time (stripHorizon T e.1.time)
    (stripHorizon_pos H T e) (Measure.dirac (stripPoleState H T e))
    (fun q => F (elapsedPhysicalPoint e.1.time q))
    (hF.comp (measurable_elapsedPhysicalPoint _ _))
  simp_all

/-- Green almost every physical point lies in the open past strip. -/
theorem stripGreenOfKernel_ae_mem_stripPast (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) :
    ∀ᵐ p ∂stripGreenOfKernel H K T e, p ∈ stripPast H T := by
  rw [ae_iff]
  -- Killing and elapsed-time truncation support the actual measure on the open past strip.
  show stripGreenOfKernel H K T e (stripPast H T)ᶜ = 0
  have hD := (isOpen_stripPast H T).measurableSet
  rw [← lintegral_indicator_one hD.compl]
  rw [stripGreenOfKernel_spec H K T e _ (measurable_one.indicator hD.compl)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Eventually.of_forall
  intro τ
  dsimp only
  rw [← K.terminal_support (elapsedQuery e.1.time (stripPoleState H T e) τ)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem
    (measurableSet_evolutionStateSet (intervalDomain_measurable H) (e.1.time + τ.1))]
    with w hw
  have elapsedPhysicalPoint_mem_stripPast : elapsedPhysicalPoint e.1.time (τ, w) ∈ stripPast H T := by
    refine ⟨?_, ?_⟩
    · have hτ := (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr (WithTop.coe_lt_coe.mp e.2.1))).mp τ.2.2
      change e.1.time + τ.1 < T
      linarith
    · have hv : w.1 ∈ intervalDomain H := by
        simpa [movingDomain, mem_translateSet_iff_sub_mem] using hw.1
      aesop
  have hn := not_not.mpr (elapsedPhysicalPoint_mem_stripPast)
  simp_all

/-- The bounded-source potential is the integral against the actual physical Green measure. -/
def stripPotentialOfKernel (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (g : BoundedBorel Point) (e : StripPole H T) : ℝ :=
  ∫ p, g p ∂stripGreenOfKernel H K T e

/-- Closing the native interval gives precisely the scalar endpoint inequalities. -/
theorem intervalDomain_closure_bounds (H : Interval) {v : Vec 1}
    (hv : v ∈ closure (intervalDomain H)) : H.lo ≤ v 0 ∧ v 0 ≤ H.hi := by
  exact ⟨closure_minimal (fun y hy =>
      (mem_oneDimensionalAxisBox_iff.mp hy).1.le)
      (isClosed_le continuous_const (continuous_apply 0)) hv, closure_minimal (fun y hy =>
      (mem_oneDimensionalAxisBox_iff.mp hy).2.le)
      (isClosed_le (continuous_apply 0) continuous_const) hv⟩

/-- Exchange physical position and velocity in a bounded Borel source. -/
def nativeStripSource (g : BoundedBorel Point) : BoundedBorel Point :=
  ⟨g ∘ sectionTwoPoint, g.measurable.comp (continuous_sectionTwoPoint 1).measurable, by
    obtain ⟨C, hC, hg⟩ := g.exists_bound
    exact ⟨C, hC, fun p => hg _⟩⟩

/-- The physical source potential is the actual Duhamel potential in native coordinates. -/
def stripSourcePotential (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : ℝ) (g : BoundedBorel Point) (p : Point) : ℝ :=
  duhamelPotential K T (nativeStripSource g) (sectionTwoPoint p)

/-- A bounded real Borel function is integrable against a finite measure. -/
theorem integrable_bounded_real {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (f : E → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ x, |f x| ≤ M) : Integrable f μ := by
  refine ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  simp_all

/-- Sub-Markov contraction bounds a signed source integral in absolute value. -/
theorem abs_duhamelSourceIntegral_le {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (q : EvolutionQuery Ω γ) :
    |duhamelSourceIntegral K g q| ≤ M := by
  have hn : ‖duhamelSourceIntegral K g q‖ ≤ M * (K.master q).real univ := by
    apply norm_integral_le_of_norm_le_const
    simp_all
  have hm : (K.master q).real univ ≤ 1 := by
    simpa [Measure.real] using
      ENNReal.toReal_mono ENNReal.one_ne_top (K.mass_le_one q)
  rw [Real.norm_eq_abs] at hn
  nlinarith

/-- Signed contraction also holds for the existing zero extension off the starting fiber. -/
theorem abs_duhamelIntegrand_le {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (p : KineticPoint d) (r : ℝ) :
    |duhamelIntegrand K g p r| ≤ M := by
  unfold duhamelIntegrand
  split
  · exact abs_duhamelSourceIntegral_le K g M hM hgb _
  grind

/-- A bounded Borel source has an integrable source-time integrand on finite intervals. -/
theorem integrableOn_duhamelIntegrand_bounded {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ) (g : KineticPoint d → ℝ)
    (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hgb : ∀ p, |g p| ≤ M)
    (p : KineticPoint d) (T : ℝ) :
    IntegrableOn (duhamelIntegrand K g p) (Ioc p.time T) := by
  refine ⟨((measurable_duhamelIntegrand K hΩ hγ g hg).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  exact Filter.Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs]
    exact abs_duhamelIntegrand_le K g M hM hgb p r

theorem sourceSlice_integrable (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (g : BoundedBorel Point)
    (q : EvolutionQuery (intervalDomain H) (fun _ => 0)) :
    Integrable (fun w => g ⟨q.1.2.1, w.1, w.2⟩) (K.master q) := by
  obtain ⟨C, -, hg⟩ := g.exists_bound
  apply integrable_bounded_real (K.master q) _ _ C (fun w => hg _)
  exact g.measurable.comp ((KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk measurable_id))

/-- The actual finite-horizon Duhamel potential is linear under bounded-source subtraction. -/
theorem strip_duhamel_sub (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (g f : BoundedBorel Point)
    (p : Point) (T : ℝ) :
    duhamelPotential K T (g - f : BoundedBorel Point) p =
      duhamelPotential K T g p - duhamelPotential K T f p := by
  have hi : duhamelIntegrand K (g - f : BoundedBorel Point) p = fun r =>
      duhamelIntegrand K g p r - duhamelIntegrand K f p r := by
    funext r
    unfold duhamelIntegrand
    split
    · exact integral_sub (sourceSlice_integrable H K g _) (sourceSlice_integrable H K f _)
    · simp
  obtain ⟨Cg, hCg, hg⟩ := g.exists_bound
  obtain ⟨Cf, hCf, hf⟩ := f.exists_bound
  unfold duhamelPotential
  rw [hi]
  exact integral_sub
    (integrableOn_duhamelIntegrand_bounded K (intervalDomain_measurable H)
      continuous_const g g.measurable Cg hCg hg p T)
    (integrableOn_duhamelIntegrand_bounded K (intervalDomain_measurable H)
      continuous_const f f.measurable Cf hCf hf p T)

/-- Every bounded signed Borel source has the exact actual Green representation. -/
theorem duhamelPotential_eq_green_bounded (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (g : BoundedBorel Point) (s : ℝ) (hs : s < T)
    (p : EvolutionState (intervalDomain H) (fun _ => 0) s)
    (Γ : Measure (ElapsedTime (ENNReal.ofReal (T - s)) × EvolutionAmbientState 1))
    (hΓ : IsGreenMeasure K s (ENNReal.ofReal (T - s)) (Measure.dirac p) Γ) :
    duhamelPotential K T g ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, g ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
  obtain ⟨C, hC, hg⟩ := g.exists_bound
  let c : BoundedBorel Point := BoundedBorel.const C
  have hp0 : ∀ q, 0 ≤ (g + c) q := by
    intro q
    change 0 ≤ g q + C
    grind
  have : IsFiniteMeasure Γ := ⟨lt_of_le_of_lt (greenMeasure_mass_le K s (T - s) (sub_pos.mpr hs) (Measure.dirac p) Γ hΓ) (by simp)⟩
  have hi (f : BoundedBorel Point) :
      Integrable (fun q => f ⟨s + q.1.1, q.2.1, q.2.2⟩) Γ := by
    obtain ⟨B, -, hb⟩ := f.exists_bound
    apply integrable_bounded_real Γ _ _ B (fun q => hb _)
    exact f.measurable.comp ((KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).prodMk measurable_snd))
  have hgr (f : BoundedBorel Point) (hf : ∀ q, 0 ≤ f q) : duhamelPotential K T f ⟨s, p.1.1, p.1.2⟩ =
      ∫ q, f ⟨s + q.1.1, q.2.1, q.2.2⟩ ∂Γ := by
    obtain ⟨B, -, hb⟩ := f.exists_bound
    exact duhamelPotential_eq_green K (intervalDomain_measurable H) continuous_const T f hf
      f.measurable (fun q => (le_abs_self _).trans (hb q)) s hs p Γ hΓ
  have hsub := strip_duhamel_sub H K (g + c) c ⟨s, p.1.1, p.1.2⟩ T
  rw [add_sub_cancel_right] at hsub
  rw [hsub, hgr (g + c) hp0, hgr c (fun _ => hC), ← integral_sub (hi (g + c)) (hi c)]
  simp

/-- Every valid physical pole has the actual signed bounded-source Green representation. -/
theorem stripSourcePotential_eq_green (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (g : BoundedBorel Point) (e : StripPole H T) :
    stripSourcePotential H K T g e.1 = stripPotentialOfKernel H K T g e := by
  rw [stripPotentialOfKernel, stripGreenOfKernel,
    integral_map (measurable_elapsedPhysicalPoint _ _).aemeasurable
      (g.measurable.aestronglyMeasurable)]
  exact duhamelPotential_eq_green_bounded H K T (nativeStripSource g)
    e.1.time (WithTop.coe_lt_coe.mp e.2.1) (stripPoleState H T e)
    (greenMeasure K e.1.time _ (stripHorizon_pos H T e) _)
    (greenMeasure_spec K _ _ _ _)

/-- The prescribed exit omits the initial velocity face. -/
def reconstructionExit (H : Interval) (sMinus T : ℝ) : Set Point :=
  {p | p.time = T ∧ p.velocity 0 ∈ Set.Icc H.lo H.hi} ∪
    {p | sMinus < p.time ∧ p.time < T ∧
      (p.velocity 0 = H.lo ∨ p.velocity 0 = H.hi)}

/-- The actual pointwise difference used in homogeneous reconstruction. -/
def stripReconstructionCandidate (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0))
    (T : ℝ) (phi : Point → ℝ) (g : BoundedBorel Point) (p : Point) : ℝ :=
  phi p - stripSourcePotential H K T g p

/-- Convert a packed native point to the physical `(time, position, velocity)` point. -/
def reconstructionPhysicalPoint (x : EvolutionVec 1) : Point :=
  ⟨evolutionTimeCoord 1 x, transportedCoord 1 x, diffusedCoord 1 x⟩

/-- The physical unpacking map is continuous. -/
theorem continuous_reconstructionPhysicalPoint : Continuous reconstructionPhysicalPoint :=
  continuous_sectionTwoPoint 1 |>.comp (evolutionHomeomorph 1).continuous

/-- Joint native smoothness supplies the slice regularity used by comparison. -/
theorem reconstruction_slice_regular_of_contDiffOn {u : Point → ℝ} {D : Set Point}
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph 1)
      (evolutionHomeomorph 1 ⁻¹' D)) (p : Point) (hp : p ∈ D) :
    IsSliceRegularAt u p := by
  have hx : (evolutionHomeomorph 1).symm p ∈ evolutionHomeomorph 1 ⁻¹' D := by
    simp_all
  have h := ((hu.contDiffAt
    ((hD.preimage (evolutionHomeomorph 1).continuous).mem_nhds hx)).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
    (p.time, p.position, p.velocity) (evolutionProdCLE 1).symm.contDiff.contDiffAt
  apply IsSliceRegularAt.of_contDiffAt
  have heq : (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q)) =
      rawLift u := by
    funext q
    simp [evolutionHomeomorph]
    rfl
  change ContDiffAt ℝ 2
    (fun q => (u ∘ evolutionHomeomorph 1) ((evolutionProdCLE 1).symm q))
    (p.time, p.position, p.velocity) at h
  grind

/-- Every Green source time is strictly later than its pole time. -/
theorem reconstruction_green_ae_time_gt (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : ℝ)
    (e : StripPole H T) :
    ∀ᵐ p ∂stripGreenOfKernel H K T e, e.1.time < p.time := by
  apply (ae_map_iff (measurable_elapsedPhysicalPoint _ _).aemeasurable
    (measurableSet_lt measurable_const continuous_time.measurable)).2
  exact Eventually.of_forall fun q => lt_add_of_pos_right _ q.1.2.1

/-- A C112 test has a continuous scalar kinetic operator on its regularity set. -/
theorem continuousOn_forwardScalarOperator {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {D : Set Point} {phi : Point → ℝ} (hphi : IsKineticC112On phi D) :
    ContinuousOn (forwardScalarOperator A.a phi) D := by
  have hv : Continuous (fun p : Point => p.velocity 0) :=
    (continuous_apply 0).comp continuous_velocity
  exact (hphi.continuousOn_kineticTimeDerivative.add (hv.continuousOn.mul ((continuous_apply 0).comp_continuousOn
    hphi.continuousOn_kineticPositionGradient))).add
    ((A.smooth.continuous.comp (((continuous_apply 0).comp continuous_position).prodMk hv)).continuousOn.mul ((continuous_apply 0).comp_continuousOn
    ((continuous_apply 0).comp_continuousOn hphi.continuousOn_kineticVelocityHessian)))

/-- The source assumptions supply an actual zero-extended bounded Borel negative operator. -/
theorem exists_bounded_reconstruction_source {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : Interval) (sMinus T : ℝ) (phi : Point → ℝ)
    (hphi : IsKineticC112On phi (reconstructionStrip H sMinus T))
    (hb : ∃ M , ∀ p ∈ reconstructionStrip H sMinus T,
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M) :
    ∃ g : BoundedBorel Point,
      (∀ p ∈ reconstructionStrip H sMinus T, g p = -forwardScalarOperator A.a phi p) ∧
      (∀ p ∉ reconstructionStrip H sMinus T, g p = 0) := by
  classical
  obtain ⟨M, hM⟩ := hb
  let D := reconstructionStrip H sMinus T
  let f := D.piecewise (fun p => -forwardScalarOperator A.a phi p) (fun _ => 0)
  have hm : Measurable f :=
    (continuousOn_forwardScalarOperator A hphi).neg.measurable_piecewise
      continuous_const.continuousOn (isOpen_reconstructionStrip H sMinus T).measurableSet
  have hb' : ∀ p, |f p| ≤ max M 0 := by
    intro p
    by_cases hp : p ∈ D
    · dsimp only [f]
      rw [piecewise_eq_of_mem D _ _ hp, abs_neg]
      exact (hM p hp).2.trans (le_max_left _ _)
    · dsimp only [f]
      rw [piecewise_eq_of_notMem D _ _ hp, abs_zero]
      exact le_max_right _ _
  let g : BoundedBorel Point := ⟨f, hm, ⟨max M 0, le_max_right _ _, hb'⟩⟩
  refine ⟨g, ?_, ?_⟩
  · intro p hp
    change f p = _
    exact piecewise_eq_of_mem D _ _ hp
  · intro p hp
    change f p = _
    exact piecewise_eq_of_notMem D _ _ hp

/-- Swapping physical coordinates preserves smoothness for the evolution convention. -/
theorem evolutionCoefficient_smooth {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    IsSmoothFullKineticCoefficient (evolutionCoefficient A.a) := fun i j => A.smooth.comp
    (((contDiff_apply ℝ ℝ 0).comp (contDiff_snd.snd)).prodMk
      ((contDiff_apply ℝ ℝ 0).comp (contDiff_snd.fst)))

/-- The evolution coefficient is symmetric too. -/
theorem evolutionCoefficient_symmetric (a : ℝ → ℝ → ℝ) :
    IsSymmetricFullKineticCoefficient (evolutionCoefficient a) := by
  tauto

/-- The evolution hypotheses for an autonomous coefficient with identity transport. -/
theorem SmoothAutonomous.evolutionData {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) {Ω : Set (Vec 1)}
    (hΩ : IsAdmissibleEvolutionDomain Ω) :
    EvolutionData lam Lam 1 1 Ω (fun _ => 0) (evolutionCoefficient A.a) (identityDrift 1) :=
  ⟨le_rfl, A.hlam, A.hLam, one_pos, le_rfl, hΩ, zeroCurve_piecewiseC1 1,
    evolutionCoefficient_smooth A, evolutionCoefficient_symmetric A.a, evolutionCoefficient_bounds A,
    identityDrift_smooth 1, (identityDrift_bounds 1).1, (identityDrift_bounds 1).2⟩

/-- The homogeneous weak difference has a smooth almost-everywhere representative. -/
theorem homogeneous_weak_smooth_representative {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u : EvolutionVec 1 → ℝ} (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      u (fun _ => 0)):
    ∃ f , ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f := exists_smooth_representative_transported_source A.hlam
    (evolutionCoefficient_smooth A) (evolutionCoefficient_bounds A)
    (identityDrift_smooth 1) zero_lt_one (identityDrift_bounds 1).2 hU hu
    contDiffOn_const

/-- The smooth representative of a homogeneous weak solution solves the equation pointwise. -/
theorem homogeneous_weak_smooth_solution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) {U : Set (EvolutionVec 1)} (hU : IsOpen U) {u : EvolutionVec 1 → ℝ} (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      u (fun _ => 0)):
    ∃ f , ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f ∧
      ∀ x ∈ U, transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨f, hf, hae⟩ := homogeneous_weak_smooth_representative A hU hu
  have hw : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      f (fun _ => 0) := by
    refine ⟨hf.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
    intro ψ hψ hc hs
    refine (integral_congr_ae ?_).trans (hu.2 ψ hψ hc hs)
    filter_upwards [hae] with x hx
    grind
  exact ⟨f, hf, hae, operator_eq_of_smooth_weak hU
    (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
    (identityDrift_smooth 1) hf continuousOn_const hw⟩

theorem integrableOn_weak_mul_test {U : Set (EvolutionVec 1)}
    {u ψ : EvolutionVec 1 → ℝ} (hu : LocallyIntegrableOn u U volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    IntegrableOn (fun x => u x * ψ x) U volume := by
  have hglobal : Integrable (fun x => u x * ψ x) volume := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp ((hu.integrableOn_compact_subset hs hc.isCompact).mul_continuousOn hψ.continuousOn hc.isCompact)
    intro x hx
    exact tsupport_mul_subset_right (subset_closure hx)
  exact hglobal.integrableOn

/-- Two weak transported solutions with the same source have homogeneous difference. -/
theorem weak_same_source_sub {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    {U : Set (EvolutionVec 1)} {u v g : EvolutionVec 1 → ℝ}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g)
    (hv : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U v g) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      (fun x => u x - v x) (fun _ => 0) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro ψ hψ hc hs
  have hLc := (contDiff_transportedAdjoint (evolutionCoefficient_smooth A)
    (identityDrift_smooth 1) hψ).continuous
  have hLk := hasCompactSupport_transportedAdjoint
    (B := evolutionCoefficient A.a) (b := identityDrift 1) hc
  have hLs : tsupport (transportedAdjoint (evolutionCoefficient A.a)
      (identityDrift 1) ψ) ⊆ U := by
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans hs
    intro x hx
    by_contra hn
    exact hx (transportedAdjoint_eq_zero_of_notMem_tsupport ψ hn)
  simp_rw [sub_mul]
  rw [integral_sub (integrableOn_weak_mul_test hu.1 hLc hLk hLs) (integrableOn_weak_mul_test hv.1 hLc hLk hLs), hu.2 ψ hψ hc hs, hv.2 ψ hψ hc hs, sub_self]
  simp

/-- The absolute-time Duhamel potential is Borel for every measurable source. -/
theorem measurable_duhamelPotential {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)
    (hγ : Continuous γ) (τplus : ℝ) (g : KineticPoint d → ℝ) (hg : Measurable g) :
    Measurable (duhamelPotential K τplus g) := by
  let D : Set (KineticPoint d × ℝ) := {q | q.1.time < q.2 ∧ q.2 ≤ τplus}
  have hD : MeasurableSet D :=
    (measurableSet_lt (continuous_time.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hi := ((measurable_duhamelIntegrand K hΩ hγ g hg).indicator hD).stronglyMeasurable
  convert (hi.integral_prod_right' (ν := (volume : Measure ℝ))).measurable using 1
  funext p
  rw [duhamelPotential, ← integral_indicator measurableSet_Ioc]
  rfl

/-- At and after the terminal time the zero-extended potential vanishes. -/
theorem duhamelPotential_eq_zero_of_terminal_le {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (τplus : ℝ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) (hp : τplus ≤ p.time) :
    duhamelPotential K τplus g p = 0 := by
  rw [duhamelPotential, Ioc_eq_empty_of_le hp, Measure.restrict_empty, integral_zero_measure]

/-- The finite-horizon Duhamel estimate holds for signed bounded sources. -/
theorem abs_duhamelPotential_le {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (p : KineticPoint d) (T : ℝ) (hp : p.time ≤ T) :
    |duhamelPotential K T g p| ≤ (T - p.time) * M := by
  have hn := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Ioc p.time T))
    (C := M) (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]
      exact abs_duhamelIntegrand_le K g M hM hgb p r)
  change |∫ r, duhamelIntegrand K g p r ∂volume.restrict (Ioc p.time T)| ≤ _
  rw [Real.norm_eq_abs] at hn
  simpa [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hp), mul_comm] using hn

/-- An absolute time distance dominates the potential on the entire starting space. -/
theorem abs_duhamelPotential_le_abs_time {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (p : KineticPoint d) (T : ℝ) :
    |duhamelPotential K T g p| ≤ |T - p.time| * M := by
  by_cases hp : p.time ≤ T
  · simpa [abs_of_nonneg (sub_nonneg.mpr hp)] using
      abs_duhamelPotential_le K g M hM hgb p T hp
  · rw [duhamelPotential_eq_zero_of_terminal_le K T g p (le_of_not_ge hp), abs_zero]
    positivity

/-- The past moving cylinder in product coordinates used by the source-action measure. -/
def boundedSourcePast {d : ℕ} (Ω : Set (Vec d)) (γ : ℝ → Vec d) (T : ℝ) :
    Set (ℝ × EvolutionAmbientState d) :=
  {q | q.1 < T ∧ q.2.1 ∈ movingDomain Ω γ q.1}

/-- The positive part of a compact test defines a positive source measure. -/
def sourcePositiveMeasure {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ) :
    Measure (ℝ × EvolutionAmbientState d) :=
  volume.withDensity (fun q => ENNReal.ofReal (max (Λ q) 0))

/-- Integrable positive parts give finite test weights. -/
theorem sourcePositiveMeasure_isFinite {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) :
    IsFiniteMeasure (sourcePositiveMeasure Λ) := by
  have hint : Integrable (fun q => max (Λ q) 0) :=
    (hΛ.max continuous_const).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun r : ℝ => max r 0) (max_self 0))
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun q => le_max_right (Λ q) 0)]
  exact ENNReal.ofReal_ne_top

/-- The same test weight on physical starting points uses the coordinate equivalence. -/
def sourcePositiveStartMeasure {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ) :
    Measure (KineticPoint d) :=
  (sourcePositiveMeasure Λ).map (KineticPoint.equivProd d).symm

/-- Positive compact test weights are finite also in the starting-point carrier. -/
theorem sourcePositiveStartMeasure_isFinite {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) :
    IsFiniteMeasure (sourcePositiveStartMeasure Λ) := by
  have := sourcePositiveMeasure_isFinite Λ hΛ hc
  unfold sourcePositiveStartMeasure
  infer_instance

/-- Integrals against positive test weights are the ordinary weighted integrals. -/
theorem integral_sourcePositiveMeasure {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Measurable Λ) (f : ℝ × EvolutionAmbientState d → ℝ) :
    (∫ q, f q ∂sourcePositiveMeasure Λ) = ∫ q, max (Λ q) 0 * f q := by
  unfold sourcePositiveMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((hΛ.max measurable_const).ennreal_ofReal)
    (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul]

/-- Below-start source times contribute zero, and the diagonal has zero time measure. -/
theorem duhamelPotential_eq_integral_window {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (p : KineticPoint d) {a T : ℝ} (ha : a ≤ p.time) :
    duhamelPotential K T g p = ∫ r in Ioo a T, duhamelIntegrand K g p r := by
  rw [duhamelPotential, integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
    (fun r hr => ⟨ha.trans_lt hr.1, hr.2⟩)
  filter_upwards [volume.ae_ne p.time] with r hne
  intro hr
  -- The Duhamel integrand vanishes strictly before its starting time.
  exact dite_eq_right (fun h => (not_le_of_gt (lt_of_le_of_ne (le_of_not_gt (fun h => hr.2 ⟨h, hr.1.2⟩)) hne)) h.1)

/-- The valid pair set is Borel. -/
theorem measurableSet_boundedSourcePairSet {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (hγ : Continuous γ) :
    MeasurableSet (boundedSourcePairSet Ω γ) := by
  have ht : MeasurableSet {q : KineticPoint d × ℝ | q.1.time ≤ q.2} :=
    measurableSet_le (continuous_time.measurable.comp measurable_fst) measurable_snd
  have hp : MeasurableSet {q : KineticPoint d × ℝ | q.1.position - γ q.1.time ∈ Ω} :=
    hΩ.preimage ((continuous_position.measurable.comp measurable_fst).sub
      (hγ.measurable.comp (continuous_time.measurable.comp measurable_fst)))
  convert ht.inter hp using 1
  ext q
  simp [boundedSourcePairSet, mem_ofPred_eq, mem_inter_iff, movingDomain,
    mem_translateSet_iff_sub_mem]

/-- Packing source output is measurable. -/
theorem measurable_boundedSourceOutput {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} : Measurable (@boundedSourceOutput d Ω γ) :=
  (measurable_subtype_coe.snd.comp measurable_fst).prodMk measurable_snd

/-- A compact test's lower time bound identifies its action with the Duhamel potential. -/
theorem integral_boundedSourceAction_positive_potential {d : ℕ}
    {Ω : Set (Vec d)} {γ : ℝ → Vec d}
    (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ)
    (hc : HasCompactSupport Λ) (a T : ℝ) (hfloor : ∀ q, Λ q ≠ 0 → a ≤ q.1)
    (g : KineticPoint d → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ p, |g p| ≤ M) :
    (∫ q, g ⟨q.1, q.2.1, q.2.2⟩
      ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) =
      ∫ q, max (Λ q) 0 * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩ := by
  -- Compact-test source weights reproduce the weighted Duhamel window integral.
  have integral_boundedSourceAction_positive_weight : (∫ q, g ⟨q.1, q.2.1, q.2.2⟩
        ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) =
        ∫ q, max (Λ q) 0 *
          (∫ r in Ioo a T, duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r) := by
    have := sourcePositiveStartMeasure_isFinite Λ hΛ hc
    -- The source-action measure reproduces the jointly measurable Duhamel integral.
    have integral_boundedSourceActionMeasure : (∫ q, g ⟨q.1, q.2.1, q.2.2⟩ ∂boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T) =
          ∫ p, (∫ r in Ioo a T, duhamelIntegrand K g p r) ∂(sourcePositiveStartMeasure Λ) := by
      let ρ := (sourcePositiveStartMeasure Λ).prod (volume.restrict (Ioo a T))
      let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
      let κ := boundedSourcePairKernel K
      have : ProbabilityTheory.IsFiniteKernel κ := by
        dsimp only [κ, boundedSourcePairKernel]
        infer_instance
      let f : ℝ × EvolutionAmbientState d → ℝ := fun q => g ⟨q.1, q.2.1, q.2.2⟩
      have hf : Measurable f :=
        hg.comp ((KineticPoint.measurable_equivProd_symm d).comp
          (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
      have hD := measurableSet_boundedSourcePairSet hΩ hγ
      have hcoe : (fun q =>
          ∫ w, f (boundedSourceOutput (q,w)) ∂κ q) =
          fun q => duhamelIntegrand K g q.1.1 q.1.2 := by
        funext q
        unfold duhamelIntegrand
        have hq : q.1.1.time ≤ q.1.2 ∧
            q.1.1.position ∈ movingDomain Ω γ q.1.1.time := q.2
        rw [dite_eq_left hq]
        rfl
      have hind : (boundedSourcePairSet Ω γ).indicator
          (fun q => duhamelIntegrand K g q.1 q.2) =
          fun q => duhamelIntegrand K g q.1 q.2 := by
        funext q
        by_cases hq : q ∈ boundedSourcePairSet Ω γ
        · simp_all
        · rw [indicator_of_notMem hq]
          unfold duhamelIntegrand
          change ¬(q.1.time ≤ q.2 ∧ q.1.position ∈ movingDomain Ω γ q.1.time) at hq
          grind
      change (∫ q, f q ∂(η.compProd κ).map boundedSourceOutput) = _
      rw [integral_map measurable_boundedSourceOutput.aemeasurable hf.aestronglyMeasurable]
      change (∫ q, (f ∘ boundedSourceOutput) q ∂η.compProd κ) = _
      rw [Measure.integral_compProd (integrable_bounded_real _ _ (hf.comp measurable_boundedSourceOutput) M (fun q => hb _))]
      simp
      rw [hcoe]
      rw [integral_subtype_comap hD
        (fun q => duhamelIntegrand K g q.1 q.2), ← integral_indicator hD, hind]
      exact integral_prod _ (integrable_bounded_real _ _ (measurable_duhamelIntegrand K hΩ hγ g hg) M
          (fun q => abs_duhamelIntegrand_le K g M hM hb q.1 q.2))
    rw [integral_boundedSourceActionMeasure]
    -- The finite-window source action is Borel as a function of starting point.
    -- A starting-coordinate weight integrates by the literal coordinate permutation.
    unfold sourcePositiveStartMeasure
    rw [integral_map (KineticPoint.measurable_equivProd_symm d).aemeasurable
      (((measurable_duhamelIntegrand K hΩ hγ g hg).stronglyMeasurable.integral_prod_right'
            ).measurable).aestronglyMeasurable]
    exact integral_sourcePositiveMeasure Λ hΛ.measurable _
  rw [integral_boundedSourceAction_positive_weight]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  change max (Λ q) 0 *
    (∫ r in Ioo a T, duhamelIntegrand K g ⟨q.1, q.2.1, q.2.2⟩ r) =
      max (Λ q) 0 * duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩
  by_cases hq : Λ q = 0
  · grind
  · rw [duhamelPotential_eq_integral_window K g ⟨q.1, q.2.1, q.2.2⟩ (hfloor q hq)]

/-- A measurable function bounded on a compact test's support is integrable with that weight. -/
theorem integrable_compact_weight_bounded {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) (f : ℝ × EvolutionAmbientState d → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ q, Λ q ≠ 0 → |f q| ≤ C): Integrable (fun q => Λ q * f q) := by
  apply ((hΛ.integrable_of_hasCompactSupport hc).norm.const_mul C).mono' (hΛ.measurable.mul hf).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro q
  change ‖Λ q * f q‖ ≤ C * ‖Λ q‖
  rw [norm_mul]
  by_cases hq : Λ q = 0
  · simp_all
  · exact (mul_le_mul_of_nonneg_left (hb q hq) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Positive-part weights remain continuous with compact support. -/
theorem positive_weight_compact {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ)
    (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) :
    Continuous (fun q => max (Λ q) 0) ∧ HasCompactSupport (fun q => max (Λ q) 0) :=
  ⟨hΛ.max continuous_const, hc.comp_left (g := fun r : ℝ => max r 0) (max_self 0)⟩

/-- Positive and negative compact weights recover the signed weighted integral. -/
theorem integral_positive_negative_weight_sub {d : ℕ} (Λ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ) (hc : HasCompactSupport Λ) (f : ℝ × EvolutionAmbientState d → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ q, Λ q ≠ 0 → |f q| ≤ C):
    (∫ q, max (Λ q) 0 * f q) - (∫ q, max (-Λ q) 0 * f q) = ∫ q, Λ q * f q := by
  obtain ⟨hpcont, hpcomp⟩ := positive_weight_compact Λ hΛ hc
  obtain ⟨hncont, hncomp⟩ := positive_weight_compact (fun q => -Λ q) hΛ.neg hc.neg
  rw [← integral_sub (integrable_compact_weight_bounded _ hpcont hpcomp f hf C (fun q hq => by
      grind)) (integrable_compact_weight_bounded _ hncont hncomp f hf C (fun q hq => by
      grind))]
  grind

/-- The source past set is Borel. -/
theorem measurableSet_boundedSourcePast {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (T : ℝ) : MeasurableSet (boundedSourcePast Ω γ T) := by
  have ht : MeasurableSet {q : ℝ × EvolutionAmbientState d | q.1 < T} :=
    measurableSet_lt measurable_fst measurable_const
  have hp : MeasurableSet {q : ℝ × EvolutionAmbientState d | q.2.1 - γ q.1 ∈ Ω} :=
    hΩ.preimage (measurable_snd.fst.sub (hγ.measurable.comp measurable_fst))
  convert ht.inter hp using 1
  ext q
  simp [boundedSourcePast, mem_ofPred_eq, mem_inter_iff, movingDomain,
    mem_translateSet_iff_sub_mem]

/-- An open moving domain gives an open past cylinder in product coordinates. -/
theorem isOpen_boundedSourcePast {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (hΩ : IsOpen Ω) (hγ : Continuous γ) (T : ℝ) :
    IsOpen (boundedSourcePast Ω γ T) := by
  have ht : IsOpen {q : ℝ × EvolutionAmbientState d | q.1 < T} :=
    isOpen_lt continuous_fst continuous_const
  have hp : IsOpen {q : ℝ × EvolutionAmbientState d | q.2.1 - γ q.1 ∈ Ω} :=
    hΩ.preimage (continuous_snd.fst.sub (hγ.comp continuous_fst))
  convert ht.inter hp using 1
  ext q
  simp [boundedSourcePast, mem_ofPred_eq, mem_inter_iff, movingDomain,
    mem_translateSet_iff_sub_mem]

/-- The two positive source measures in a signed weak identity. -/
def weakSourcePositiveMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (Λ Ψ : ℝ × EvolutionAmbientState d → ℝ) (a T : ℝ) :
    Measure (ℝ × EvolutionAmbientState d) :=
  boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T + sourcePositiveMeasure Ψ

/-- The source-action measure retains the terminal support of the master kernel. -/
theorem boundedSourceActionMeasure_compl_past {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (ν : Measure (KineticPoint d)) [IsFiniteMeasure ν] (a T : ℝ) :
    boundedSourceActionMeasure K ν a T (boundedSourcePast Ω γ T)ᶜ = 0 := by
  let ρ := ν.prod (volume.restrict (Ioo a T))
  let η := ρ.comap ((↑) : BoundedSourcePair Ω γ → KineticPoint d × ℝ)
  let κ := boundedSourcePairKernel K
  have : ProbabilityTheory.IsFiniteKernel κ := by
    dsimp only [κ, boundedSourcePairKernel]
    infer_instance
  have hU := measurableSet_boundedSourcePast hΩ hγ T
  have hrη : ∀ᵐ q ∂η, q.1.2 ∈ Ioo a T := by
    have hmapped : ∀ᵐ q ∂Measure.map Subtype.val η, q.2 ∈ Ioo a T := by
      rw [map_comap_subtype_coe (measurableSet_boundedSourcePairSet hΩ hγ)]
      exact ae_restrict_of_ae ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).2
      (Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioo))
    exact ae_of_ae_map
      measurable_subtype_coe.aemeasurable hmapped
  have houtput : ∀ᵐ q ∂η.compProd κ,
      boundedSourceOutput q ∈ boundedSourcePast Ω γ T := by
    apply (Measure.ae_compProd_iff (hU.preimage measurable_boundedSourceOutput)).2
    filter_upwards [hrη] with q hq
    have hstate : ∀ᵐ w ∂κ q,
        w ∈ evolutionStateSet Ω γ q.1.2 := by
      change ∀ᵐ w ∂K.master (boundedSourcePairQuery q),
        w ∈ evolutionStateSet Ω γ q.1.2
      rw [← K.terminal_support (boundedSourcePairQuery q)]
      exact ae_restrict_mem (measurableSet_evolutionStateSet hΩ _)
    filter_upwards [hstate] with w hw
    exact ⟨hq.2, hw.1⟩
  change (Measure.map boundedSourceOutput (η.compProd κ)) _ = 0
  rw [measure_eq_zero_iff_ae_notMem]
  simpa using
    (ae_map_iff (p := fun q => q ∈ boundedSourcePast Ω γ T)
      measurable_boundedSourceOutput.aemeasurable hU).2 houtput

/-- Positive test weights vanish outside every set containing their closed support. -/
theorem sourcePositiveMeasure_compl_eq_zero {d : ℕ}
    (Ψ : ℝ × EvolutionAmbientState d → ℝ) {U : Set (ℝ × EvolutionAmbientState d)}
    (hU : MeasurableSet U) (hs : tsupport Ψ ⊆ U) : sourcePositiveMeasure Ψ Uᶜ = 0 := by
  rw [sourcePositiveMeasure, withDensity_apply _ hU.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem hU.compl] with q hq
  have hz := image_eq_zero_of_notMem_tsupport (fun h => hq (hs h))
  simp_all

/-- Negating a compact weight preserves its closed support. -/
theorem tsupport_neg_weight {d : ℕ} (Ψ : ℝ × EvolutionAmbientState d → ℝ) :
    tsupport (fun q => -Ψ q) = tsupport Ψ := by
  simp

/-- The negative source measure uses the negative weights, without source-value cutoffs. -/
def weakSourceNegativeMeasure {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ)
    (Λ Ψ : ℝ × EvolutionAmbientState d → ℝ) (a T : ℝ) :
    Measure (ℝ × EvolutionAmbientState d) :=
  weakSourcePositiveMeasure K (fun q => -Λ q) (fun q => -Ψ q) a T

/-- Smooth compact-source identities determine the corresponding finite source measures.
The consumer supplies this identity from the proved smooth Duhamel theorem. -/
theorem weakSourceMeasures_eq_of_smooth_identity {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (hΩ : IsOpen Ω) (hγ : Continuous γ) (Λ Ψ : ℝ × EvolutionAmbientState d → ℝ) (hΛ : Continuous Λ) (hΛc : HasCompactSupport Λ) (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) (a T : ℝ) (hfloor : ∀ q, Λ q ≠ 0 → a ≤ q.1) (hΛU : tsupport Λ ⊆ boundedSourcePast Ω γ T) (hΨU : tsupport Ψ ⊆ boundedSourcePast Ω γ T) (hidentity : ∀ φ ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ boundedSourcePast Ω γ T → (∀ q, 0 ≤ φ q ∧ φ q ≤ 1) →
      (∫ q, Λ q * duhamelPotential K T (φ ∘ KineticPoint.equivProd d)
        ⟨q.1, q.2.1, q.2.2⟩) = -(∫ q, Ψ q * φ q)):
    weakSourcePositiveMeasure K Λ Ψ a T = weakSourceNegativeMeasure K Λ Ψ a T := by
  have hΛstart := sourcePositiveStartMeasure_isFinite Λ hΛ hΛc
  have hΛnstart := sourcePositiveStartMeasure_isFinite (fun q => -Λ q) hΛ.neg hΛc.neg
  have hΨfin := sourcePositiveMeasure_isFinite Ψ hΨ hΨc
  have hΨnfin := sourcePositiveMeasure_isFinite (fun q => -Ψ q) hΨ.neg hΨc.neg
  let μ := boundedSourceActionMeasure K (sourcePositiveStartMeasure Λ) a T
  let μn := boundedSourceActionMeasure K (sourcePositiveStartMeasure (fun q => -Λ q)) a T
  change μ + sourcePositiveMeasure Ψ = μn + sourcePositiveMeasure (fun q => -Ψ q)
  have hU := measurableSet_boundedSourcePast hΩ.measurableSet hγ T
  apply measure_eq_of_smooth_integral_eq (isOpen_boundedSourcePast hΩ hγ T)
  · rw [Measure.add_apply, boundedSourceActionMeasure_compl_past K hΩ.measurableSet hγ,
      sourcePositiveMeasure_compl_eq_zero Ψ hU hΨU, add_zero]
  · rw [Measure.add_apply, boundedSourceActionMeasure_compl_past K hΩ.measurableSet hγ,
      sourcePositiveMeasure_compl_eq_zero (fun q => -Ψ q) hU
        (by rw [tsupport_neg_weight]; exact hΨU), add_zero]
  intro φ hφ hφc hφU hφr
  have hφb : ∀ q, |φ q| ≤ 1 := fun q => by
    grind
  have hφm := hφ.continuous.measurable
  rw [integral_add_measure (integrable_bounded_real μ φ hφm 1 hφb) (integrable_bounded_real (sourcePositiveMeasure Ψ) φ hφm 1 hφb), integral_add_measure (integrable_bounded_real μn φ hφm 1 hφb) (integrable_bounded_real (sourcePositiveMeasure (fun q => -Ψ q)) φ hφm 1 hφb)]
  let g := φ ∘ KineticPoint.equivProd d
  have hgm := hφm.comp (KineticPoint.measurable_equivProd d)
  have hgb : ∀ p, |g p| ≤ 1 := fun p => hφb _
  have hact := integral_boundedSourceAction_positive_potential K hΩ.measurableSet hγ
    Λ hΛ hΛc a T hfloor g hgm 1 zero_le_one hgb
  have hactn := integral_boundedSourceAction_positive_potential K hΩ.measurableSet hγ
    (fun q => -Λ q) hΛ.neg hΛc.neg a T (fun q hq => hfloor q (neg_ne_zero.mp hq)) g hgm 1 zero_le_one hgb
  have hbase := integral_sourcePositiveMeasure Ψ hΨ.measurable φ
  have hbasen := integral_sourcePositiveMeasure (fun q => -Ψ q) hΨ.neg.measurable φ
  have hWm : Measurable (fun q : ℝ × EvolutionAmbientState d =>
      duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩) :=
    (measurable_duhamelPotential K hΩ.measurableSet hγ T g hgm).comp
      (KineticPoint.measurable_equivProd_symm d)
  have hWb : ∀ q, Λ q ≠ 0 →
      |duhamelPotential K T g ⟨q.1, q.2.1, q.2.2⟩| ≤ T - a := by
    intro q hq
    have hbnd := abs_duhamelPotential_le K g 1 zero_le_one hgb
      ⟨q.1, q.2.1, q.2.2⟩ T (hΛU (subset_tsupport Λ hq)).1.le
    grind
  have hsub := integral_positive_negative_weight_sub Λ hΛ hΛc _ hWm
    (T - a) hWb
  have hsubbase := integral_positive_negative_weight_sub Ψ hΨ hΨc φ hφm
    1 (fun q _ => hφb q)
  have hid := hidentity φ hφ hφc hφU hφr
  change (∫ q, φ q ∂μ) = _ at hact
  change (∫ q, φ q ∂μn) = _ at hactn
  linarith

/-- Product-coordinate test sources retain their closed support under the homeomorphism. -/
theorem boundedSourceTest_support {d : ℕ} (φ : ℝ × EvolutionAmbientState d → ℝ) :
    tsupport (φ ∘ KineticPoint.equivProd d) =
      (KineticPoint.equivProd d) ⁻¹' tsupport φ := by
  change tsupport (φ ∘ KineticPoint.homeomorphProd d) = _
  rw [tsupport_comp_eq_preimage]
  rfl

end KineticAleksandrovChallenge
