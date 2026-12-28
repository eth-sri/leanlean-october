module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.TietzeExtension
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Green.GreenPotentials
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst
public import HypoellipticAleksandrov.Evolution.IsOpenEvolutionPastOpenCylinder
public import HypoellipticAleksandrov.Autonomous.NestedIntervalDomainFrontierOfEndpoint
public import HypoellipticAleksandrov.Evolution.IntegralTransportedAdjointContDiffOn
public import HypoellipticAleksandrov.Autonomous.ReconstructionGreenPotentialError
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import HypoellipticAleksandrov.Decay.FourierKernelComposition

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology MatrixOrder CompactlySupported ENNReal ProbabilityTheory NNReal

namespace KineticAleksandrovChallenge

/-- The pulled-back kinetic derivatives are the three derivatives on the explicit clock lines. -/
theorem Clock.pullback_derivatives (c : Clock) (e p : Point) (h : Point → ℝ)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates (c.map e p))) :
    kineticTimeDerivative (h ∘ c.map e) p =
        directional (h ∘ scalarPoint) c.timeDirection (scalarCoordinates (c.map e p)) ∧
      kineticPositionGradient (h ∘ c.map e) p 0 =
        directional (h ∘ scalarPoint) c.positionDirection (scalarCoordinates (c.map e p)) ∧
      kineticVelocityHessian (h ∘ c.map e) p 0 0 =
        directional (directional (h ∘ scalarPoint) c.velocityDirection)
          c.velocityDirection (scalarCoordinates (c.map e p)) := by
  have ht : (fun t => h (c.map e ⟨t, p.position, p.velocity⟩)) =
      fun t => (h ∘ scalarPoint)
        (scalarCoordinates (c.map e p) + (t-p.time) • c.timeDirection) := by
    funext t
    rw [← c.map_time_line e p t]
    rfl
  have hx : (fun x => h (c.map e ⟨p.time, fun _ => x, p.velocity⟩)) =
      fun x => (h ∘ scalarPoint)
        (scalarCoordinates (c.map e p) + (x-p.position 0) • c.positionDirection) := by
    funext x
    rw [← c.map_position_line e p x]
    rfl
  have hv : (fun v => h (c.map e ⟨p.time, p.position, fun _ => v⟩)) =
      fun v => (h ∘ scalarPoint)
        (scalarCoordinates (c.map e p) + (v-p.velocity 0) • c.velocityDirection) := by
    funext v
    rw [← c.map_velocity_line e p v]
    rfl
  rw [kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  change deriv _ p.time = _ ∧ deriv _ (p.position 0) = _ ∧ deriv (deriv _) (p.velocity 0) = _
  simp
  rw [ht, hx, hv]
  exact ⟨deriv_coordinateLine _ _ _ _ (hh.differentiableAt (by norm_num)),
    deriv_coordinateLine _ _ _ _ (hh.differentiableAt (by norm_num)),
    deriv_deriv_coordinateLine _ _ _ _ hh⟩

theorem second_directional_smul (f : (Fin 3 → ℝ) → ℝ) (d q : Fin 3 → ℝ)
    (k : ℝ) (hf : ContDiffAt ℝ 2 f q) :
    directional (directional f (k • d)) (k • d) q =
      k ^ 2 * directional (directional f d) d q := by
  have hd : DifferentiableAt ℝ (directional f d) q :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [funext (fun q => directional_smul f d q k), directional_smul]
  change k * (fderiv ℝ (fun q => k * directional f d q) q) d = _
  rw [fderiv_const_mul hd k]
  simp [smul_eq_mul, directional]
  ring

/-- Exact pointwise conjugacy; C-two at the image suffices for this internal chain-rule lemma. -/
theorem Clock.conjugacy_at (c : Clock) (a : ℝ → ℝ → ℝ) (e p : Point)
    (h : Point → ℝ) (hp : p.velocity 0 ∈ c.active)
    (hh : ContDiffAt ℝ 2 (h ∘ scalarPoint) (scalarCoordinates (c.map e p))) :
    forwardScalarOperator a (h ∘ c.map e) p =
      |p.velocity 0| / (|c.vbar| * c.r ^ 2) *
        c.normalizedOperator a e h (c.map e p) := by
  have ht := c.pullback_derivatives e p h hh
  have hn := kinetic_derivatives_directional h (c.map e p) hh
  rw [forwardScalarOperator, Clock.normalizedOperator, ht.1, ht.2.1, ht.2.2,
    hn.1, hn.2.1, hn.2.2]
  have hx : directional (h ∘ scalarPoint) c.positionDirection
      (scalarCoordinates (c.map e p)) =
      (1 / (c.vbar * c.r ^ 2)) *
        directional (h ∘ scalarPoint) (coordinateDirection 0)
          (scalarCoordinates (c.map e p)) +
      (1 / c.r ^ 3) * directional (h ∘ scalarPoint) (coordinateDirection 1)
        (scalarCoordinates (c.map e p)) := by
    simp only [Clock.positionDirection, directional, map_add, map_smul, smul_eq_mul]
  rw [hx, Clock.timeDirection, directional_smul, Clock.velocityDirection,
    second_directional_smul _ _ _ _ hh]
  have hpos : e.position 0 + c.vbar * c.r ^ 2 * (c.map e p).time = p.position 0 := by
    have he := congrArg (fun q => q.position 0) (c.inverse_map e p)
    exact he
  have hvel : c.vbar + c.r * (c.map e p).velocity 0 = p.velocity 0 := by
    have he := congrArg (fun q => q.velocity 0) (c.inverse_map e p)
    exact he
  simp only [Clock.diffusion, Clock.drift, hpos, hvel]
  have hr := ne_of_gt c.positive
  have hv := c.nonzero
  have hpne : p.velocity 0 ≠ 0 := by
    have hb := (c.active_abs_bounds hp).1
    have hbpos := abs_pos.mpr c.nonzero
    apply abs_pos.mp
    linarith only [hb, hbpos]
  have hs := c.active_distance hp
  rcases lt_or_gt_of_ne c.nonzero with hc | hc
  · have hpneg : p.velocity 0 < 0 := by
      rw [abs_of_neg hc] at hs
      have hh' := (abs_lt.mp hs).2
      linarith only [hh', hc]
    rw [abs_of_neg hc, abs_of_neg hpneg]
    simp only [Clock.map]
    field_simp [hr, hv, hpne]
    ring
  · have hppos : 0 < p.velocity 0 := by
      rw [abs_of_pos hc] at hs
      have hh' := (abs_lt.mp hs).1
      linarith only [hh', hc]
    rw [abs_of_pos hc, abs_of_pos hppos]
    simp only [Clock.map]
    field_simp [hr, hv, hpne]
    ring

/-- Exact field-order identification with the Section Two operator. -/
theorem Clock.normalizedOperator_eq_transport (c : Clock) (a : ℝ → ℝ → ℝ)
    (e q : Point) (h : Point → ℝ) :
    c.normalizedOperator a e h q =
      transportedForwardOperator (c.normalizedCoefficient a e) c.normalizedDrift
        (h ∘ sectionTwoPoint) (sectionTwoPoint q) := by
  simp [matrixContraction, vecDot]
  rfl

/-- The source conjugacy for every function smooth on the normalized open velocity strip. -/
theorem Clock.conjugacy (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) (h : Point → ℝ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (h ∘ scalarPoint)
      {q | q 2 ∈ normalizedActive})
    (p : Point) (hp : p.velocity 0 ∈ c.active) :
    forwardScalarOperator a (h ∘ c.map e) p =
      |p.velocity 0| / (|c.vbar| * c.r ^ 2) *
        transportedForwardOperator (c.normalizedCoefficient a e) c.normalizedDrift
          (h ∘ sectionTwoPoint) (sectionTwoPoint (c.map e p)) := by
  have hmem :=
    (c.mem_active_iff (p.velocity 0)).mp hp
  rw [← c.normalizedOperator_eq_transport a e (c.map e p) h]
  exact c.conjugacy_at a e p h hp (((hh _ hmem).contDiffAt ((isOpen_Ioo.preimage (continuous_apply 2)).mem_nhds hmem)).of_le (by norm_num))

/-- The cutoff equals one throughout the normalized active interval. -/
theorem clockCutoff_eq_one {y : ℝ} (hy : |y| ≤ 3 / 4) : clockCutoff y = 1 := by
  apply clockCutoff.one_of_mem_closedBall
  aesop

/-- The extension agrees with the raw diffusion on the normalized active interval. -/
theorem Clock.extendedDiffusion_eq {lam : ℝ} (c : Clock) (a : ℝ → ℝ → ℝ)
    (e : Point) (s y : ℝ) (hy : y ∈ normalizedActive) :
    c.extendedDiffusion lam a e s y = c.diffusion a e s y := by
  have hy' := hy
  simp [Clock.extendedDiffusion, clockCutoff_eq_one (abs_lt.mpr
    ⟨by linarith only [hy'.1], hy'.2⟩).le, add_zero]

/-- The integrated transport extension agrees with the original drift on `J*`. -/
theorem Clock.extendedDrift_eq (c : Clock) {y : ℝ} (hy : y ∈ normalizedActive) :
    c.extendedDrift y = c.drift y := by
  have hy' := hy
  have hd : ∀ t ∈ Set.uIcc 0 y, |t| ≤ 3 / 4 := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonneg ht.1]
      exact ht.2.trans hy'.2.le
    · rw [abs_of_nonpos ht.2]
      linarith only [ht.1, hy'.1]
  have hh : ∀ t ∈ Set.uIcc 0 y,
      HasDerivAt c.drift (c.extendedDriftDerivative t) t := by
    intro t ht
    have hb := hd t ht
    simpa only [Clock.extendedDriftDerivative, clockCutoff_eq_one hb, one_mul,
      add_sub_cancel_right] using! c.hasDerivAt_drift (by linarith)
  simpa [Clock.extendedDrift, Clock.drift, zero_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hh
    (c.extendedDriftDerivative_smooth.continuous.intervalIntegrable 0 y)

/-- Local and extended normalized operators agree on the normalized active strip. -/
theorem clock_extended_operator_eq {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (c : Clock) (e : Point) (u : Point → ℝ) (p : Point)
    (hp : p.position 0 ∈ normalizedActive) :
    transportedForwardOperator (c.normalizedCoefficient A.a e) c.normalizedDrift u p =
      transportedForwardOperator (zIndependentCoefficient (c.extendedCoefficient lam A.a e))
        c.extendedVectorDrift u p := by
  have hB : fullKineticCoefficientAt (c.normalizedCoefficient A.a e) p =
      fullKineticCoefficientAt (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) p := by
    ext i j
    exact (c.extendedDiffusion_eq A.a e p.time (p.position 0) hp).symm
  have hb : c.normalizedDrift p.position = c.extendedVectorDrift p.position := by
    ext i
    exact (c.extendedDrift_eq hp).symm
  simp_all

/-- The actual normalized compact-source test obeys the exact physical weighted source equation. -/
theorem clockSourcePotential_physical_equation {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T : ℝ) (hRT : R < T) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) (p : Point) (hp : p.velocity 0 ∈ c.active):
    forwardScalarOperator A.a
      ((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘ c.map e) p =
        -(|p.velocity 0| / (|c.vbar| * c.r ^ 2)) * exitProbePhysical f (c.map e p) := by
  obtain ⟨-, hsm, -, hop⟩ :=
    clockSourcePotential_regular A c e R T hRT f hfn hs hz
  rw [c.conjugacy A.a e _ hsm p hp]
  have hi :=
    (c.mem_active_iff (p.velocity 0)).mp hp
  rw [clock_extended_operator_eq A c e _ _ hi]
  have heq : (clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘
      sectionTwoPoint = clockSourcePotential A c e T f := by
    rfl
  rw [heq, hop]
  · rw [sectionTwoPoint_involutive]
    ring
  tauto

/-- Raw physical smoothness on an open set supplies the literal C112 interface. -/
theorem nested_raw_isKineticC112On {u : Point → ℝ} {D : Set Point}
    (hD : IsOpen D)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd 1).symm)
      (KineticPoint.equivProd 1 '' D)) : IsKineticC112On u D := by
  apply isKineticC112On_of_contDiffOn hD
  have hm : MapsTo (evolutionProdCLE 1) (evolutionHomeomorph 1 ⁻¹' D)
      (KineticPoint.equivProd 1 '' D) := by
    intro x hx
    aesop
  exact hu.comp (evolutionProdCLE 1).contDiff.contDiffOn hm

/-- Scalar coordinates retain all information on the one-dimensional kinetic carrier. -/
theorem scalarPoint_coordinates (p : Point) : scalarPoint (scalarCoordinates p) = p := by
  ext i
  · rfl
  · have hi := Fin.eq_zero i
    subst i
    rfl
  · have hi := Fin.eq_zero i
    subst i
    rfl

/-- The forward clock in the same native scalar coordinates as its inverse. -/
def Clock.mapCoordinates (c : Clock) (e : Point) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  scalarCoordinates (c.map e (scalarPoint q))

/-- Smoothness of the global forward coordinate map. -/
theorem Clock.mapCoordinates_smooth (c : Clock) (e : Point) :
    ContDiff ℝ (⊤ : ℕ∞) (c.mapCoordinates e) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;>
    dsimp [Clock.mapCoordinates, scalarCoordinates] <;> fun_prop

/-- The inverse affine clock is continuous too. -/
theorem Clock.continuous_inverse (c : Clock) (e : Point) : Continuous (c.inverse e) := KineticPoint.continuous_mk
    ((continuous_const.add (continuous_const.mul continuous_time)).sub
      (continuous_const.mul ((continuous_apply 0).comp continuous_position)))
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul continuous_time))
    (continuous_pi fun _ => continuous_const.add (continuous_const.mul ((continuous_apply 0).comp continuous_velocity)))

/-- Applying the clock after its inverse recovers the normalized point. -/
theorem Clock.map_inverse (c : Clock) (e p : Point) : c.map e (c.inverse e p) = p := by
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

/-- The clock is a global equivalence; its strip restriction is supplied below. -/
def Clock.equiv (c : Clock) (e : Point) : Point ≃ Point where
  toFun := c.map e
  invFun := c.inverse e
  left_inv := c.inverse_map e
  right_inv := c.map_inverse e

/-- The clock homeomorphism uses the same maps as the algebraic inverse theorem. -/
def Clock.homeomorph (c : Clock) (e : Point) : Point ≃ₜ Point where
  toEquiv := c.equiv e
  continuous_toFun := c.continuous_map e
  continuous_invFun := c.continuous_inverse e

/-- Past closed-strip continuity and an earlier zero half-space give full closed-strip
  continuity. -/
theorem clock_continuous_of_zero_after (u : Point → ℝ) (R T : ℝ) (hRT : R < T)
    (hu : ContinuousOn u {p | p.time ≤ T ∧
      p.position ∈ closure (intervalDomain clockNormalizedInterval)})
    (hz : ∀ p, R ≤ p.time → u p = 0) :
    ContinuousOn u {p | p.position ∈ closure (intervalDomain clockNormalizedInterval)} := by
  intro p hp
  by_cases ht : p.time < T
  · apply (hu p ⟨ht.le, hp⟩).mono_of_mem_nhdsWithin
    have hn : ∀ᶠ q in 𝓝 p, q.time < T :=
      (isOpen_lt continuous_time continuous_const).mem_nhds ht
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hmem
    grind
  · have hRp := hRT.trans_le (not_lt.mp ht)
    have hn : ∀ᶠ q in 𝓝 p, R < q.time :=
      (isOpen_lt continuous_const continuous_time).mem_nhds hRp
    have heq := hn.mono (fun q hq => hz q hq.le)
    exact (continuousAt_const.congr_of_eventuallyEq heq).continuousWithinAt

/-- The actual normalized test is continuous on the full closed velocity strip and zero on
both lateral faces; the boundary conclusions come from the genuine Duhamel theorem. -/
theorem clockSourcePotential_boundary {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T : ℝ) (hRT : R < T) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0):
    ContinuousOn (clockSourcePotential A c e T f)
      {p | p.position ∈ closure (intervalDomain clockNormalizedInterval)} ∧
    (∀ p, p.position 0 = -3 / 4 ∨ p.position 0 = 3 / 4 →
      clockSourcePotential A c e T f p = 0) := by
  have hlam := A.hlam
  have hLam := A.hLam
  let E := clockEvolution A c e
  have hsetting := c.extended_sourceSetting A e
  obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
    (c.extendedCoefficient lam A.a e) hsetting.1
  obtain ⟨-, -, -, hc, -, hv⟩ :=
    kinetic_duhamel
      (intervalDomain_admissible clockNormalizedInterval) (zeroCurve_piecewiseC1 1)
      (by positivity)
      (by norm_num)
      (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) hBs hBsym hBell
      c.extendedVectorDrift hsetting.2.1 hsetting.2.2.2.2.1 E.1 E.2
      (clockEvolution_spec A c e) T
      (exitProbePhysical f ∘ sectionTwoPoint) (fun p => hfn _)
      (nested_native_probe_raw_smooth f)
      ((exitProbePhysical_continuous_compact f).2.comp_homeomorph (sectionTwoHomeomorph 1))
      (nested_native_probe_source_support clockNormalizedInterval T f hs)
  refine ⟨clock_continuous_of_zero_after _ R T hRT ?_ (clockSourcePotential_regular A c e R T hRT
    f hfn hs hz).2.2.1, ?_⟩
  · apply hc.mono
    intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_closure_movingDomain_iff, sub_zero]
    exact hp.2
  · intro p hp
    apply hv p
    rw [mem_frontier_movingDomain_iff, sub_zero]
    exact nested_intervalDomain_frontier_of_endpoint clockNormalizedInterval p.position hp

/-- The literal clock maps the closed physical active interval to the normalized closed interval. -/
theorem Clock.closed_active_image (c : Clock) (e p : Point)
    (hp : p.velocity 0 ∈ Icc c.activeInterval.lo c.activeInterval.hi) :
    (sectionTwoPoint (c.map e p)).position ∈ closure (intervalDomain clockNormalizedInterval) := by
  apply (nested_intervalDomain_closure_iff clockNormalizedInterval _).mpr
  change -3 / 4 ≤ (p.velocity 0 - c.vbar) / c.r ∧
    (p.velocity 0 - c.vbar) / c.r ≤ 3 / 4
  constructor
  · apply (le_div_iff₀ c.positive).mpr
    have hh : c.vbar - 3 * c.r / 4 ≤ p.velocity 0 := hp.1
    linarith
  · apply (div_le_iff₀ c.positive).mpr
    have hh : p.velocity 0 ≤ c.vbar + 3 * c.r / 4 := hp.2
    linarith

/-- Restrict literal physical C112 regularity to a smaller set. -/
theorem clock_C112_mono {u : Point → ℝ} {D E : Set Point}
    (hu : IsKineticC112On u D) (hi : E ⊆ D) : IsKineticC112On u E :=
  ⟨hu.1.mono hi, fun p hp => hu.2.1 p (hi hp),
    fun p hp => hu.2.2.1 p (hi hp), fun p hp => hu.2.2.2.1 p (hi hp),
    hu.2.2.2.2.1.mono hi, hu.2.2.2.2.2.1.mono hi,
    hu.2.2.2.2.2.2.1.mono hi, hu.2.2.2.2.2.2.2.mono hi⟩

/-- Each physical lateral face maps to its matching actual normalized Dirichlet face. -/
theorem clockSourcePotential_pullback_zero_faces {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T : ℝ) (hRT : R < T) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0) (p : Point) (hp : p.velocity 0 = c.activeInterval.lo ∨
      p.velocity 0 = c.activeInterval.hi):
    clockSourcePotential A c e T f (sectionTwoPoint (c.map e p)) = 0 := by
  apply (clockSourcePotential_boundary A c e R T hRT f hfn hs hz).2
  change (p.velocity 0 - c.vbar) / c.r = -3 / 4 ∨
    (p.velocity 0 - c.vbar) / c.r = 3 / 4
  rcases hp with hp | hp
  · left
    rw [hp]
    dsimp [Clock.activeInterval]
    field_simp [ne_of_gt c.positive]
    ring
  · right
    rw [hp]
    dsimp [Clock.activeInterval]
    field_simp [ne_of_gt c.positive]
    ring

/-- The literal full-test strip identity gives the weighted compact-probe integral.
All regularity, boundedness and the zero exit term are proved from the actual normalized solver. -/
theorem clock_weighted_test_finite {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (R T U : ℝ) (hRT : R < T) (hU : e.time + 2 * c.r ^ 2 * R ≤ U) (ep : StripPole c.activeInterval U) (hep : ep.1 = e) (f : exitProbeSubmodule) (hfn : ∀ p, 0 ≤ exitProbePhysical f p) (hs : tsupport (exitProbePhysical f) ⊆
      {p | p.time < T ∧ p.velocity 0 ∈ clockNormalizedInterval.carrier}) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0):
    (∫ p, clockWeightedProbe c e f p ∂stripGreen A c.activeInterval U ep) =
      (|c.vbar| * c.r ^ 2) * clockSourcePotential A c e T f
        (sectionTwoPoint (c.map e e)) := by
  let u := (clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘ c.map e
  -- The genuine clock potential and its literal physical source are bounded on the active strip.
  obtain ⟨M, hM⟩ : ∃ M , ∀ p, p.velocity 0 ∈ c.active →
        |((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘
          c.map e) p| ≤ M ∧
        |forwardScalarOperator A.a
          ((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘
            c.map e) p| ≤ M := by
    obtain ⟨C, -, hb⟩ :=
      (clockSourcePotential_regular A c e R T hRT f hfn hs hz).1
    obtain ⟨M, hM⟩ := exitProbePhysical_bounded_source A f
    let D := |c.vbar| * c.r ^ 2
    have hD := mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive)
    refine ⟨max C ((3 * |c.vbar| / 2 / D) * max M 0), ?_⟩
    intro p hp
    refine ⟨(hb _).trans (le_max_left _ _), ?_⟩
    rw [clockSourcePotential_physical_equation A c e R T hRT
      f hfn hs hz p hp, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (abs_nonneg _) hD.le)]
    apply le_trans _ (le_max_right _ _)
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (c.active_abs_bounds hp).2 hD.le
    · grind
    · simp
    positivity
  have heU := WithTop.coe_lt_coe.mp ep.2.1
  -- Actual normalized Duhamel boundary continuity transfers to the entire physical closed strip.
  have clockSourcePotential_pullback_continuous : ContinuousOn
        ((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘ c.map e)
        {p | p.velocity 0 ∈ Icc c.activeInterval.lo c.activeInterval.hi} := by
    apply (clockSourcePotential_boundary A c e R T hRT
      f hfn hs hz).1.comp ((continuous_sectionTwoPoint 1).comp (c.homeomorph e).continuous).continuousOn
    intro p hp
    exact c.closed_active_image e p hp
  -- Scalar-coordinate smoothness of a normalized test gives literal physical C112 smoothness
  -- of its clock pullback throughout the physical active strip.
  have hi := strip_identity_C112 A c.activeInterval (ep.1.time - 1) U ep (by linarith) u (clock_C112_mono (by
        let l : (ℝ × Vec 1 × Vec 1) → (Fin 3 → ℝ) := fun q =>
          ![q.1, q.2.1 0, q.2.2 0]
        have hl : ContDiff ℝ (⊤ : ℕ∞) l := by
          apply contDiff_pi.mpr
          intro i
          fin_cases i
          · exact contDiff_fst
          · exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst
          · exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd.snd
        have hm : MapsTo (c.mapCoordinates e ∘ l)
            (KineticPoint.equivProd 1 '' {p | p.velocity 0 ∈ c.active})
            {q | q 2 ∈ normalizedActive} := by
          rintro q ⟨p, hp, rfl⟩
          change (c.map e (scalarPoint (l (KineticPoint.equivProd 1 p)))).velocity 0 ∈
            normalizedActive
          have heq : scalarPoint (l (KineticPoint.equivProd 1 p)) = p := scalarPoint_coordinates p
          rw [heq]
          exact (c.mem_active_iff (p.velocity 0)).mp hp
        have hs := (clockSourcePotential_regular A c e R T hRT f hfn hs hz).2.1.comp ((c.mapCoordinates_smooth e).comp hl).contDiffOn hm
        have heq : ((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘ scalarPoint) ∘ (c.mapCoordinates e ∘ l) =
            ((clockSourcePotential A c e T f ∘ sectionTwoPoint) ∘ c.map e) ∘ (KineticPoint.equivProd 1).symm := by
          rfl
        apply nested_raw_isKineticC112On
          (isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_velocity))
        rwa [heq] at hs)
    (fun _ hp => hp.2.2))
    ((clockSourcePotential_pullback_continuous).mono (fun p hp => (nested_strip_union_exit_subset_closed c.activeInterval
      c.activeInterval subset_rfl (ep.1.time - 1) U hp).2))
    ⟨M, fun p hp => hM p hp.2.2⟩
  -- The genuine test has zero exit integral at every physical horizon past the clock cutoff.
  have clock_test_exit_zero : (∫ p, clockSourcePotential A c e T f
        (sectionTwoPoint (c.map e p)) ∂stripExit A c.activeInterval U ep) = 0 := by
    have hex : ∀ᵐ p ∂stripExit A c.activeInterval U ep,
        p ∈ reconstructionExit c.activeInterval (ep.1.time - 1) U := by
      rw [ae_iff]
      exact (strip_exit_probability A c.activeInterval
        (ep.1.time - 1) U ep (by linarith)).2.1
    apply integral_eq_zero_of_ae
    filter_upwards [(clock_forward_cone_finite A c U ep).1, hex] with p hp hx
    rcases hx with hx | hx
    · have ht : R ≤ (c.map e p).time := by
        have hp' : p.time - e.time ≤ 2 * c.r ^ 2 * (c.map e p).time := by
          simpa [hep] using hp
        have hsqr := sq_pos_of_pos c.positive
        rw [hx.1] at hp'
        nlinarith
      exact (clockSourcePotential_regular A c e R T hRT
        f hfn hs hz).2.2.1 _ ht
    · exact clockSourcePotential_pullback_zero_faces A c e R T hRT
        f hfn hs hz p hx.2.2
  have hzero := clock_test_exit_zero
  have hsource : (forwardScalarOperator A.a u) =ᵐ[
      stripGreen A c.activeInterval U ep]
      fun p => -(1 / (|c.vbar| * c.r ^ 2)) * clockWeightedProbe c e f p := by
    filter_upwards [stripGreenOfKernel_ae_mem_stripPast c.activeInterval
      (stripEvolution A c.activeInterval).2 U ep] with p hp
    exact (clockSourcePotential_physical_equation A c e R T hRT
      f hfn hs hz p hp.2).trans (by dsimp [clockWeightedProbe]; ring)
  rw [integral_congr_ae hsource, integral_const_mul] at hi
  change (∫ p, u p ∂stripExit A c.activeInterval U ep) = 0 at hzero
  rw [hzero] at hi
  have hv :=
    ne_of_gt (mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive))
  grind

/-- The physical normalized initial pole has time and transported coordinate zero. -/
def clockPhysicalPole (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    StripPole clockNormalizedInterval ⊤ :=
  ⟨⟨0, fun _ => 0, fun _ => (e.velocity 0 - c.vbar) / c.r⟩,
    WithTop.coe_lt_top _, (c.mem_active_iff (e.velocity 0)).mp he⟩

/-- The actual physical normalized Green is exactly the established strip map of the same kernel. -/
theorem clockGreen_eq_stripGreenOfKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    clockGreen A c e he =
      stripGreenOfKernel clockNormalizedInterval (clockEvolution A c e).2
        ⊤ (clockPhysicalPole c e he) := rfl

/-- Late vanishing identifies the genuine clock test value with the actual infinite Green
  integral. -/
theorem clockSourcePotential_eq_infinite_green {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) (R T : ℝ) (hT : 0 < T) (hRT : R < T) (f : exitProbeSubmodule) (hz : ∀ p, R ≤ p.time → exitProbePhysical f p = 0):
    clockSourcePotential A c e T f (sectionTwoPoint (c.map e e)) =
      ∫ p, exitProbePhysical f p ∂clockGreen A c e he := by
  let ep := stripPoleFinite clockNormalizedInterval (clockPhysicalPole c e he) T hT
  have hleft : clockSourcePotential A c e T f
      (sectionTwoPoint (c.map e e)) = nestedSourcePotential clockNormalizedInterval
        (clockEvolution A c e) T f ep.1 := by
    -- The literal position clock sends its source pole to the normalized initial pole.
    rw [(by ext i <;> simp [Clock.map, clockPhysicalPole] : c.map e e = (clockPhysicalPole c e he).1)]
    rfl
  have hep : stripPoleInfinite clockNormalizedInterval T ep = clockPhysicalPole c e he :=
    Subtype.ext rfl
  have heq := congrArg (stripGreenOfKernel clockNormalizedInterval
    (clockEvolution A c e).2 ⊤) hep
  exact hleft.trans ((nestedSourcePotential_eq_green A clockNormalizedInterval
    (clockEvolution A c e) T f ep).trans ((congrArg (fun μ =>
    ∫ p, exitProbePhysical f p ∂μ) ((stripGreenOfKernel_horizonRestriction clockNormalizedInterval
    (clockEvolution A c e).2 T ep).trans ((congrArg (fun μ => μ.restrict {p | p.time < T}) heq).trans
    (congrArg (fun μ => μ.restrict {p | p.time < T})
      (clockGreen_eq_stripGreenOfKernel A c e he).symm)))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      hz p (hRT.le.trans (not_lt.mp hp))))))

/-- Finite-horizon zero-set statements pass to the actual infinite-horizon Green measure. -/
theorem reconstruction_green_infinite_zero_of_finite
    (H : Interval) (E : StripEvolution H) (e : StripPole H ⊤)
    (B : Set Point) (hB : MeasurableSet B)
    (hz : ∀ T , ∀ hT : e.1.time < T,
      stripGreenOfKernel H E.2 T ⟨e.1, WithTop.coe_lt_coe.mpr hT, e.2.2⟩ B = 0) :
    stripGreenOfKernel H E.2 ⊤ e B = 0 := by
  let t (n : ℕ) := e.1.time + n + 1
  have ht (n : ℕ) : e.1.time < t n := by
    grind
  have hzero (n : ℕ) : stripGreenOfKernel H E.2 ⊤ e (B ∩ {p | p.time < t n}) = 0 := by
    have hh := hz (t n) (ht n)
    rwa [stripGreenOfKernel_horizonRestriction, Measure.restrict_apply hB] at hh
  have hcover : B = ⋃ n , B ∩ {p | p.time < t n} := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_gt (p.time - e.1.time)
      apply mem_iUnion.mpr
      refine ⟨n, hp, ?_⟩
      change p.time < t n
      linarith
    simp_all
  rw [hcover]
  apply le_antisymm _ bot_le
  exact (measure_iUnion_le _).trans (by simp [hzero])

/-- The literal position clock pushes velocity-weighted physical Green to the actual normalized
Green with factor exactly `|vbar| r²`. No density or analytic bridge is a premise. -/
theorem clock_green_pushforward {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    Measure.map (c.map e) ((stripGreen A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|)) =
      ENNReal.ofReal (|c.vbar| * c.r ^ 2) • clockGreen A c e he := by
  have :=
    clockWeightedGreen_isFiniteMeasure A c e he
  have := Measure.isFiniteMeasure_map
    ((stripGreen A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
      (fun p => ENNReal.ofReal |p.velocity 0|)) (c.map e)
  have := Measure.smul_finite (clockGreen A c e he)
    (ENNReal.ofReal_ne_top : ENNReal.ofReal (|c.vbar| * c.r ^ 2) ≠ ⊤)
  -- The weighted physical measure, pushed through the literal clock, has the same open support.
  -- The actual normalized Green is supported inside its positive-time active strip.
  apply nested_physical_measure_eq clockGreenSupport isOpen_clockGreenSupport
    (by
        apply (c.homeomorph e).measurableEmbedding.ae_map_iff.mpr
        apply (ae_withDensity_iff clock_velocity_weight_measurable).mpr
        filter_upwards [stripGreen_infinite_ae_future_carrier A c.activeInterval
          ⟨e, WithTop.coe_lt_top _, he⟩,
          clock_forward_cone_infinite A c
            ⟨e, WithTop.coe_lt_top _, he⟩] with p hp hc _
        refine ⟨?_, (c.mem_active_iff (p.velocity 0)).mp hp.2⟩
        change 0 < (c.map e p).time
        nlinarith)
    (Measure.ae_smul_measure (by
        rw [ae_iff]
        exact (congrArg (fun μ => μ clockGreenSupportᶜ)
          (clockGreen_eq_stripGreenOfKernel A c e he)).trans ((reconstruction_green_infinite_zero_of_finite clockNormalizedInterval
          (clockEvolution A c e) (clockPhysicalPole c e he)
          clockGreenSupportᶜ isOpen_clockGreenSupport.measurableSet.compl) (fun T ht => by
          apply (ae_iff ).mp
          filter_upwards [reconstruction_green_ae_time_gt clockNormalizedInterval
            (clockEvolution A c e).2 T
            ⟨(clockPhysicalPole c e he).1, WithTop.coe_lt_coe.mpr ht,
              (clockPhysicalPole c e he).2.2⟩,
            stripGreenOfKernel_ae_mem_stripPast clockNormalizedInterval
              (clockEvolution A c e).2 T
              ⟨(clockPhysicalPole c e he).1, WithTop.coe_lt_coe.mpr ht,
                (clockPhysicalPole c e he).2.2⟩] with p hp hq
          exact ⟨hp, hq.2⟩))) _)
  intro f hs hn
  have hweight := integral_withDensity_eq_integral_toReal_smul
    (μ := stripGreen A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩)
    clock_velocity_weight_measurable
    (Filter.Eventually.of_forall (fun p => ENNReal.ofReal_lt_top))
    (fun p => exitProbePhysical f (c.map e p))
  have hweight' : (∫ p, exitProbePhysical f (c.map e p)
      ∂(stripGreen A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩).withDensity
        (fun p => ENNReal.ofReal |p.velocity 0|)) =
      ∫ p, clockWeightedProbe c e f p ∂stripGreen A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩ := by
    simpa [clockWeightedProbe]
      using hweight
  -- Compact nonnegative normalized interior tests satisfy the genuine infinite weighted identity.
  have clock_weighted_test_infinite : (∫ p, clockWeightedProbe c e f p ∂stripGreen A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩) =
        (|c.vbar| * c.r ^ 2) * ∫ p, exitProbePhysical f p
          ∂clockGreen A c e he := by
    obtain ⟨R, hR, htimes, hz⟩ := clock_probe_cutoff f
    let ei : StripPole c.activeInterval ⊤ := ⟨e, WithTop.coe_lt_top _, he⟩
    let U := e.time + 2 * c.r ^ 2 * R + 1
    have hU : e.time < U := by
      have hpositive : 0 < 2 * c.r ^ 2 * R :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_pos c.positive)) hR
      linarith
    let ep := stripPoleFinite c.activeInterval ei U hU
    have hf := clock_weighted_test_finite A c e R (R + 1) U
      (by linarith) (by linarith) ep rfl f hn (fun p hp => ⟨by linarith [htimes p hp], (hs hp).2⟩) hz
    have hv := clockSourcePotential_eq_infinite_green A c e he R (R + 1)
      (by linarith) (by linarith) f hz
    have hr := stripGreen_finite_restrict_infinite A c.activeInterval ei U hU
    have hstab : (∫ p, clockWeightedProbe c e f p
        ∂(stripGreen A c.activeInterval ⊤ ei).restrict {p | p.time < U}) =
        ∫ p, clockWeightedProbe c e f p ∂stripGreen A c.activeInterval ⊤ ei := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [clock_forward_cone_infinite A c ei] with p hp hlate
      have hclock : R ≤ (c.map e p).time := by
        nlinarith
      change |p.velocity 0| * exitProbePhysical f (c.map e p) = 0
      simp_all
    grind
  exact (integral_map
     (c.continuous_map e).measurable.aemeasurable
    (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable).trans (hweight'.trans ((clock_weighted_test_infinite).trans (by rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_pos (abs_pos.mpr c.nonzero) (sq_pos_of_pos c.positive)).le]; rfl)))

/-- The inverse velocity weight is masked to the actual physical active interval. -/
def poleInverseVelocity (c : Clock) (p : Point) : ℝ :=
  by
    classical
    exact if p.velocity 0 ∈ c.active then 1 / |p.velocity 0| else 0

/-- The literal physical pole density obtained by removing the velocity weight. -/
def polePhysicalDensity (c : Clock) (e : Point) (F : Point → ℝ) (p : Point) : ℝ :=
  ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p)) * poleInverseVelocity c p

/-- The masked inverse velocity weight is Borel. -/
theorem poleInverseVelocity_measurable (c : Clock) : Measurable (poleInverseVelocity c) := by
  classical
  exact Measurable.ite (isOpen_Ioo.preimage ((continuous_apply 0).comp
    continuous_velocity)).measurableSet
    (measurable_const.div (((continuous_apply 0).comp continuous_velocity).abs.measurable))
    measurable_const

/-- The physical density formula is Borel. -/
theorem polePhysicalDensity_measurable (c : Clock) (e : Point) (F : Point → ℝ)
    (hF : Measurable F) : Measurable (polePhysicalDensity c e F) :=
  (measurable_const.mul (hF.comp (c.continuous_map e).measurable)).mul
    (poleInverseVelocity_measurable c)

/-- The physical density formula is nonnegative when the normalized density is nonnegative. -/
theorem polePhysicalDensity_nonneg (c : Clock) (e : Point) (F : Point → ℝ)
    (hF : ∀ p, 0 ≤ F p) (p : Point) : 0 ≤ polePhysicalDensity c e F p := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg c.positive.le _)))
    (hF _)) (by
        unfold poleInverseVelocity
        positivity)

/-- Extend a native Green density to the actual physical clock space by zero at nonpositive
  times. -/
def poleDensityExtend (G : GreenCarrier 1 → ℝ≥0∞) : Point → ℝ≥0∞ :=
  Function.extend (elapsedPhysicalPoint 0) G (fun _ => 0)

/-- Native product coordinates become physical coordinates by exchanging the spatial fields. -/
def poleDensityPhysicalHomeomorph : (ℝ × Vec 1 × Vec 1) ≃ₜ Point :=
  ((Homeomorph.refl ℝ).prodCongr (Homeomorph.prodComm (Vec 1) (Vec 1))).trans
    (KineticPoint.homeomorphProd 1).symm

/-- The established Green elapsed-to-physical map is a measurable embedding at clock time zero. -/
theorem poleDensityElapsed_measurableEmbedding :
    MeasurableEmbedding (elapsedPhysicalPoint 0 (R := ⊤)) := by
  have hc := poleDensityPhysicalHomeomorph.measurableEmbedding.comp ((MeasurableEmbedding.subtype_coe (measurableSet_elapsedTime ⊤)).prodMap
    MeasurableEmbedding.id)
  have heq : (poleDensityPhysicalHomeomorph ∘
      Prod.map (Subtype.val : ElapsedTime ⊤ → ℝ) id) = elapsedPhysicalPoint 0 := by
    funext q
    apply (KineticPoint.equivProd 1).injective
    change (q.1.1, q.2.2, q.2.1) = (0 + q.1.1, q.2.2, q.2.1)
    simp
  simp_all

/-- Zero extension through the actual elapsed embedding is Borel. -/
theorem poleDensityExtend_measurable {G : GreenCarrier 1 → ℝ≥0∞} (hG : Measurable G) :
    Measurable (poleDensityExtend G) :=
  poleDensityElapsed_measurableEmbedding.measurable_extend hG measurable_const

/-- The uniform constant obtained by logarithmic averaging of the killed moment. -/
def killedGreenConstant (A δ k q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal A * (∫⁻ T in Ioi 0, ENNReal.ofReal
    (T ^ (δ - 1) * Real.exp (-k * T))) *
      (ENNReal.ofReal (Real.log 2))⁻¹) ^ (1 / q)

/-- The whole-space carrier used by the adapter is measurable. -/
theorem intervalWholeSpace_measurable : MeasurableSet (wholeSpace 1) := MeasurableSet.univ

/-- Include a literal interval query in the stationary whole-space query carrier. -/
def intervalQueryInclusion {a c : ℝ} :
    EvolutionQuery (oneDimensionalAxisBox a c) stationary →
      EvolutionQuery (wholeSpace 1) (fun _ => 0) :=
  fun q => ⟨q.1, q.2.1, by rw [movingDomain_wholeSpace]; trivial, q.2.2.2⟩

/-- Inclusion of interval queries is a measurable embedding. -/
theorem intervalQueryInclusion_measurableEmbedding {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c)) :
    MeasurableEmbedding (intervalQueryInclusion (a := a) (c := c)) := by
  have hq : MeasurableSet {q : RawEvolutionQuery 1 |
      q.1 ≤ q.2.1 ∧ q.2.2.1 ∈ movingDomain (oneDimensionalAxisBox a c)
        stationary q.1 ∧ q.2.2.2 ∈ univ} := by
    simp only [movingDomain_stationary, mem_univ, and_true]
    exact (measurableSet_le
      (show Measurable (fun q : RawEvolutionQuery 1 => q.1) from by fun_prop)
      (by fun_prop)).inter
      (hJ.preimage (by fun_prop))
  have he := MeasurableEmbedding.subtype_coe hq
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    exact congrArg (fun r => r.1) hpq
  · exact Measurable.subtype_mk measurable_subtype_coe
  · intro A hA
    have heq : intervalQueryInclusion '' A =
        Subtype.val ⁻¹' (Subtype.val '' A) := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        tauto
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, Subtype.ext he⟩
    rw [heq]
    exact (he.measurableSet_image.2 hA).preimage measurable_subtype_coe

/-- Zero-extended master kernel, with the same ambient terminal state measure. -/
def intervalExtensionMaster {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary) :
    ProbabilityTheory.Kernel
      (EvolutionQuery (wholeSpace 1) (fun _ => 0)) (EvolutionAmbientState 1) where
  toFun := Function.extend intervalQueryInclusion K.master (fun _ => 0)
  measurable' := (intervalQueryInclusion_measurableEmbedding hJ).measurable_extend
    K.master.measurable measurable_const

/-- The zero extension agrees exactly with the interval master at interior queries. -/
theorem intervalExtensionMaster_inside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (q : EvolutionQuery (oneDimensionalAxisBox a c) stationary) :
    intervalExtensionMaster hJ K (intervalQueryInclusion q) = K.master q := by
  change Function.extend intervalQueryInclusion K.master (fun _ => 0)
    (intervalQueryInclusion q) = K.master q
  exact (intervalQueryInclusion_measurableEmbedding hJ).injective.extend_apply _ _ q

/-- The adapted kernel has whole-space carriers and zero transitions outside the interval. -/
def intervalExtension {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary) :
    MovingFiberKernel (wholeSpace 1) (fun _ => 0) where
  master := intervalExtensionMaster hJ K
  terminal_support := by
    intro q
    simp [evolutionStateSet, movingDomain_wholeSpace, univ_prod_univ]
  mass_le_one := by
    intro q
    by_cases hq : ∃ p : EvolutionQuery (oneDimensionalAxisBox a c) stationary,
      intervalQueryInclusion p = q
    · obtain ⟨p, rfl⟩ := hq
      rw [intervalExtensionMaster_inside]
      exact K.mass_le_one p
    · change (Function.extend intervalQueryInclusion K.master (fun _ => 0) q) univ ≤ 1
      rw [Function.extend_apply' _ _ _ hq]
      exact zero_le

/-- Include an interval state in the whole-space fiber at the same time. -/
def intervalStateInclusion {a c : ℝ} (σ : ℝ) :
    EvolutionState (oneDimensionalAxisBox a c) stationary σ →
      EvolutionState (wholeSpace 1) (fun _ => 0) σ :=
  fun p => ⟨p.1, by rw [evolutionStateSet, movingDomain_wholeSpace]; trivial⟩

/-- The fixed-time state inclusion is measurable. -/
theorem measurable_intervalStateInclusion {a c : ℝ} (σ : ℝ) :
    Measurable (intervalStateInclusion (a := a) (c := c) σ) :=
  measurable_subtype_coe.subtype_mk

/-- Interior extended fibers are literal pushforwards of the original interval fibers. -/
theorem intervalExtension_fiber_inside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (p : EvolutionState (oneDimensionalAxisBox a c) stationary σ) :
    (intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable σ τ hστ
      (intervalStateInclusion σ p) =
      (K.fiberKernel hJ σ τ hστ p).map (intervalStateInclusion τ) := by
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_evolutionStateSet intervalWholeSpace_measurable τ)).map_injective
  rw [(intervalExtension hJ K).map_fiberKernel_eq_master intervalWholeSpace_measurable,
    Measure.map_map measurable_subtype_coe (measurable_intervalStateInclusion τ)]
  change intervalExtensionMaster hJ K
    (intervalQueryInclusion (evolutionQueryOfState (oneDimensionalAxisBox a c)
      stationary σ τ hστ p)) =
    (K.fiberKernel hJ σ τ hστ p).map Subtype.val
  rw [intervalExtensionMaster_inside, K.map_fiberKernel_eq_master]

/-- Exterior queries have zero master measure under the extension. -/
theorem intervalExtensionMaster_outside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (q : EvolutionQuery (wholeSpace 1) (fun _ => 0))
    (hq : q.1.2.2.1 ∉ oneDimensionalAxisBox a c) :
    intervalExtensionMaster hJ K q = 0 := by
  apply Function.extend_apply'
  rintro ⟨p, hp⟩
  have he : p.1 = q.1 := congrArg Subtype.val hp
  apply hq
  rw [← he]
  simpa using p.2.2.1

/-- Starting outside the interval gives the zero fixed-time fiber. -/
theorem intervalExtension_fiber_outside {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (p : EvolutionState (wholeSpace 1) (fun _ => 0) σ)
    (hp : p.1.1 ∉ oneDimensionalAxisBox a c) :
    (intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable σ τ hστ p = 0 := by
  rw [MovingFiberKernel.fiberKernel_apply]
  change Measure.comap Subtype.val (intervalExtensionMaster hJ K
    (evolutionQueryOfState (wholeSpace 1) (fun _ => 0) σ τ hστ p)) = 0
  rw [intervalExtensionMaster_outside hJ K _ hp, Measure.comap_zero]

/-- Zero extension preserves the composition law of the interval kernel. -/
theorem intervalExtension_composition {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hcomp : K.HasComposition hJ) :
    (intervalExtension hJ K).HasComposition intervalWholeSpace_measurable := by
  intro σ r τ hσr hrτ
  apply ProbabilityTheory.Kernel.ext
  intro p
  apply Measure.ext
  intro A hA
  by_cases hp : p.1.1 ∈ oneDimensionalAxisBox a c
  · let pj : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
      ⟨p.1, by simpa only [evolutionStateSet, mem_prod, movingDomain_stationary,
        mem_univ, and_true] using hp⟩
    have he : intervalStateInclusion σ pj = p := Subtype.ext rfl
    rw [← he, intervalExtension_fiber_inside,
      Measure.map_apply (measurable_intervalStateInclusion τ) hA,
      hcomp σ r τ hσr hrτ,
      ProbabilityTheory.Kernel.comp_apply' _ _ _
        (hA.preimage (measurable_intervalStateInclusion τ)),
      ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
      intervalExtension_fiber_inside,
      lintegral_map
        (((intervalExtension hJ K).fiberKernel intervalWholeSpace_measurable r τ
          hrτ).measurable_coe hA)
        (measurable_intervalStateInclusion r)]
    apply lintegral_congr_ae
    refine Filter.Eventually.of_forall fun w => ?_
    dsimp only
    rw [intervalExtension_fiber_inside,
      Measure.map_apply (measurable_intervalStateInclusion τ) hA]
  · rw [intervalExtension_fiber_outside hJ K σ τ (hσr.trans hrτ) p hp,
      ProbabilityTheory.Kernel.comp_apply' _ _ _ hA,
      intervalExtension_fiber_outside hJ K σ r hσr p hp]
    simp only [Measure.coe_zero, Pi.zero_apply, lintegral_zero_measure]

/-- Inclusion of interval states commutes with position translation. -/
theorem intervalStateInclusion_shift {a c : ℝ} (σ : ℝ) (z : Vec 1)
    (p : EvolutionState (oneDimensionalAxisBox a c) stationary σ) :
    evolutionStateShift (wholeSpace 1) (fun _ => (0 : Vec 1)) σ z
      (intervalStateInclusion σ p) =
      intervalStateInclusion σ
        (evolutionStateShift (oneDimensionalAxisBox a c) stationary σ z p) := rfl

/-- Literal zero extension preserves position-translation covariance. -/
theorem intervalExtension_covariance {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hc : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c)
      stationary hJ K) :
    IsTranslationCovariantEvolution (wholeSpace 1) (fun _ => (0 : Vec 1))
      intervalWholeSpace_measurable (intervalExtension hJ K) := by
  intro σ τ hστ z p
  by_cases hp : p.1.1 ∈ oneDimensionalAxisBox a c
  · let pj : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
      ⟨p.1, by simpa only [evolutionStateSet, mem_prod, movingDomain_stationary,
        mem_univ, and_true] using hp⟩
    have he : intervalStateInclusion σ pj = p := Subtype.ext rfl
    rw [← he, intervalStateInclusion_shift, intervalExtension_fiber_inside,
      intervalExtension_fiber_inside,
      Measure.map_map (measurable_evolutionStateShift _ _ τ z)
        (measurable_intervalStateInclusion τ),
      ← hc σ τ hστ z pj,
      Measure.map_map (measurable_intervalStateInclusion τ)
        (measurable_evolutionStateShift _ _ τ z)]
    rfl
  · have hs : (evolutionStateShift (wholeSpace 1) (fun _ => (0 : Vec 1)) σ z p).1.1
        ∉ oneDimensionalAxisBox a c := hp
    rw [intervalExtension_fiber_outside hJ K σ τ hστ p hp,
      intervalExtension_fiber_outside hJ K σ τ hστ _ hs, Measure.map_zero]

end KineticAleksandrovChallenge
