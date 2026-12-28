module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import Mathlib.Tactic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Holder.IsComparable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Occupation.VariationLeRemainderAddOfCancellation
public import HypoellipticAleksandrov.Decay.VecDotSmulRight
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import HypoellipticAleksandrov.Decay.FourierKernelComposition
public import HypoellipticAleksandrov.Decay.VecDotMulVecLowerOfLoewner
public import HypoellipticAleksandrov.Decay.ComparisonClosureForwardCylinderEq

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Classical Topology ENNReal MatrixOrder ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- The complete source clock-pushforward proposition, currently a conditional premise. -/
def PushforwardStatement : Prop :=
  ∀
    lam Lam (_hlam : 0 < lam) (hLam : lam ≤ Lam),
    ∀ q, (1 < q ∧ q < 3 / 2) →
      ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c e
        he,
        ∃ G , Measurable G ∧ (∀ z, 0 ≤ G z) ∧
          stripGreen A c.activeInterval ⊤ (densityClockPole c e he) =
            (volume.restrict (densityClockStrip c e)).withDensity
              (fun z => ENNReal.ofReal (G z)) ∧
          MemLp G (ENNReal.ofReal q) (volume.restrict (densityClockStrip c e)) ∧
          (eLpNorm G (ENNReal.ofReal q)
            (volume.restrict (densityClockStrip c e))).toReal ≤ C * c.r ^ (6 / q - 4)

/-- An empty finite union, with no artificial nonempty component. -/
def visitEmptyUnion : FiniteIntervalUnion where
  count := 0
  component := Fin.elim0
  disjoint := fun i => Fin.elim0 i

/-- A clipped interval is represented by zero components when its endpoints overlap. -/
def visitIntervalUnion (lo hi : ℝ) : FiniteIntervalUnion :=
  if h : lo < hi then (⟨lo, hi, h⟩ : Interval).toFiniteUnion else visitEmptyUnion

/-- The active velocity intersection in the original physical coordinate. -/
def visitActiveUnion (c : Clock) (J : Interval) : FiniteIntervalUnion :=
  visitIntervalUnion (max (c.vbar - 3 * c.r / 4) J.lo)
    (min (c.vbar + 3 * c.r / 4) J.hi)

/-- Two certified disjoint interval components in the existing finite-union API. -/
def visitPairUnion (L R : Interval) (hd : Disjoint L.carrier R.carrier) :
    FiniteIntervalUnion where
  count := 2
  component := fun i => if i = 0 then L else R
  disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa using hd
    · simpa using hd.symm
    · exact False.elim (hij rfl)

/-- The two possible waiting components are disjoint, even before clipping to the outer strip. -/
theorem visitWaiting_components_disjoint (c : Clock) (J : Interval)
    (hl : J.lo < min J.hi (c.vbar - c.r / 2))
    (hr : max J.lo (c.vbar + c.r / 2) < J.hi) :
    Disjoint (⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩ : Interval).carrier
      (⟨max J.lo (c.vbar + c.r / 2), J.hi, hr⟩ : Interval).carrier := by
  apply Set.disjoint_left.mpr
  intro v hv hw
  linarith only [hv.2, hw.1, (le_max_right J.lo (c.vbar + c.r / 2)), (min_le_right J.hi (c.vbar - c.r / 2)), c.positive]

/-- The waiting domain has zero, one, or two actual nonempty interval components. -/
def visitWaitingUnion (c : Clock) (J : Interval) : FiniteIntervalUnion :=
  if hl : J.lo < min J.hi (c.vbar - c.r / 2) then
    if hr : max J.lo (c.vbar + c.r / 2) < J.hi then
      visitPairUnion ⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩
        ⟨max J.lo (c.vbar + c.r / 2), J.hi, hr⟩
        (visitWaiting_components_disjoint c J hl hr)
    else (⟨J.lo, min J.hi (c.vbar - c.r / 2), hl⟩ : Interval).toFiniteUnion
  else visitIntervalUnion (max J.lo (c.vbar + c.r / 2)) J.hi

/-- Internal velocity boundary in the literal open physical time slab. -/
def visitBoundary (s T : ℝ) (I J : Interval) : Set Point :=
  {p | s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ frontier I.carrier ∩ J.carrier}

/-- The clock entrance interval in the existing scalar interval API. -/
def visitEntranceInterval (c : Clock) : Interval :=
  ⟨c.vbar - c.r / 2, c.vbar + c.r / 2, by linarith [c.positive]⟩

/-- The clock active interval in the existing scalar interval API. -/
def visitActiveInterval (c : Clock) : Interval :=
  ⟨c.vbar - 3 * c.r / 4, c.vbar + 3 * c.r / 4, by linarith [c.positive]⟩

/-- Valid physical poles before a finite horizon, including the initial time. -/
def enlargedVisitPoleSet (H : FiniteIntervalUnion) (T : ℝ) : Set Point :=
  {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- Physical poles enter the canonical finite-union pole carrier. -/
def enlargedVisitPole (H : FiniteIntervalUnion) (T : ℝ)
    (p : enlargedVisitPoleSet H T) : FiniteUnionPole H T :=
  ⟨p.1, WithTop.coe_lt_coe.mpr p.2.1, p.2.2⟩

/-- The enlarged visit pole carrier is measurable. -/
theorem measurableSet_enlargedVisitPoleSet (H : FiniteIntervalUnion) (T : ℝ) :
    MeasurableSet (enlargedVisitPoleSet H T) :=
  (isOpen_lt continuous_time continuous_const).measurableSet.inter
    (H.isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The physical pole inclusion is measurable. -/
theorem measurable_enlargedVisitPole (H : FiniteIntervalUnion) (T : ℝ) :
    Measurable (enlargedVisitPole H T) := measurable_subtype_coe.subtype_mk

/-- Canonical exit kernel extended by zero only outside its valid pole carrier. -/
def enlargedVisitExitKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ):
    Kernel Point Point :=
  visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => finiteUnionExit A H T (enlargedVisitPole H T p))
    ((finiteUnionExit_measurable A H T).comp
      (measurable_enlargedVisitPole H T))

/-- Every enlarged exit kernel has mass at most one. -/
instance enlargedVisitExitKernel_isFiniteKernel {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ):
    IsFiniteKernel (enlargedVisitExitKernel A H T) := by
  refine ⟨1, by simp , ?_⟩
  intro p
  change (if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit A H T (enlargedVisitPole H T ⟨p, hp⟩)
    else 0) univ ≤ 1
  split
  · simp
  · exact zero_le

/-- Entrance number `n+1` in the literal enlarged-strip alternating recursion. -/
def enlargedVisitEntrance {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ): Measure Point :=
  visitGamma P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (enlargedVisitExitKernel A (visitActiveUnion c J) T)
    (enlargedVisitExitKernel A (visitWaitingUnion c J) T) n

/-- Each individual entrance is finite; finiteness of the full sum is a separate estimate. -/
instance enlargedVisitEntrance_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ):
    IsFiniteMeasure (enlargedVisitEntrance A c J s T P n) := by
  unfold enlargedVisitEntrance
  infer_instance

/-- The actual larger exit mixture restarted from the smaller internal boundary. -/
def nestedIntervalRestartExit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 T): Measure Point :=
  (nestedIntervalRestartPoles A H1 H2 sMinus T e).bind
    (stripExit A H2 T)

/-- The actual restarted exit mixture is finite. -/
instance nestedIntervalRestartExit_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 T):
    IsFiniteMeasure (nestedIntervalRestartExit A H1 H2 sMinus T e) := by
  constructor
  unfold nestedIntervalRestartExit
  rw [Measure.bind_apply MeasurableSet.univ
    (stripExit_measurable A H2 T).aemeasurable]
  simp only [stripExit_mass_one, lintegral_const, one_mul]
  exact measure_lt_top _ _

/-- The actual internal exit of a single union pole, on the larger union pole carrier. -/
def finiteUnionPointRestartPoles {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) (e : FiniteUnionPole H1 T): Measure (FiniteUnionPole H2 T) :=
  ((finiteUnionExit A H1 T e).restrict
    (finiteUnionInternalExit H1 H2 sMinus T)).comap Subtype.val

/-- Single-pole internal exits are finite. -/
instance finiteUnionPointRestartPoles_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) (e : FiniteUnionPole H1 (T : WithTop ℝ)):
    IsFiniteMeasure (finiteUnionPointRestartPoles A H1 H2 sMinus T e) := by
  unfold finiteUnionPointRestartPoles
  infer_instance

/-- Pull back an actual physical source to the existing finite-union pole subtype. -/
def visitUnionPoleMeasure (H : FiniteIntervalUnion) (T : ℝ) (mu : Measure Point) :
    Measure (FiniteUnionPole H T) := mu.comap Subtype.val

/-- Pullback to physical poles preserves finite source mass. -/
instance visitUnionPoleMeasure_isFiniteMeasure (H : FiniteIntervalUnion) (T : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu] : IsFiniteMeasure (visitUnionPoleMeasure H T mu) := by
  unfold visitUnionPoleMeasure
  infer_instance

/-- Active outgoing pieces of the canonical enlarged alternating recursion. -/
def enlargedVisitOutgoing {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ): Measure Point :=
  visitBeta P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (enlargedVisitExitKernel A (visitActiveUnion c J) T)
    (enlargedVisitExitKernel A (visitWaitingUnion c J) T) n

/-- Every individual outgoing piece is finite. -/
instance enlargedVisitOutgoing_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ):
    IsFiniteMeasure (enlargedVisitOutgoing A c J s T P n) := by
  unfold enlargedVisitOutgoing
  infer_instance

/-- The quadratic test vanishing at the active interval's endpoints. -/
def visitQuadratic (c : Clock) (v : ℝ) : ℝ :=
  (v - (c.vbar - 3 * c.r / 4)) * (c.vbar + 3 * c.r / 4 - v)

/-- Centered form of the visit-counting quadratic. -/
theorem visitQuadratic_centered (c : Clock) (v : ℝ) :
    visitQuadratic c v = 9 * c.r ^ 2 / 16 - (v - c.vbar) ^ 2 := by
  unfold visitQuadratic
  ring

/-- The test is bounded above by its central maximum on every velocity. -/
theorem visitQuadratic_le (c : Clock) (v : ℝ) :
    visitQuadratic c v ≤ 9 * c.r ^ 2 / 16 := by
  rw [visitQuadratic_centered]
  nlinarith

/-- The literal coordinate product makes physical spacetime second countable. -/
instance positionPoint_secondCountableTopology : SecondCountableTopology Point :=
  (KineticPoint.homeomorphProd 1).secondCountableTopology

/-- The selected clock pair realizes exactly the extended case-I coefficient and drift. -/
theorem clockEvolution_spec {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point):
    IsClockEvolution A c e (clockEvolution A c e) :=
  (existsUnique_clockEvolution A c e).exists.choose_spec

/-- Every nonempty bounded open interval is an admissible evolution domain. -/
theorem interval_admissible {a c : ℝ} (hac : a < c) :
    IsAdmissibleEvolutionDomain (oneDimensionalAxisBox a c) :=
  Or.inr (Or.inr ⟨rfl, a, c, hac, rfl⟩)

/-- The clauses hold for every kernel realizing the same interval problem. -/
theorem interval_evolution_clauses
    {lam Lam m Lb a c : ℝ} (hac : a < c)
    (B : CoefficientField 1) (b : Vec 1 → Vec 1)
    (hs : SourceSetting lam Lam m Lb (oneDimensionalAxisBox a c) B b)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hr : RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K) :
    IsDomainMonotoneEvolution (oneDimensionalAxisBox a c) stationary
      (zIndependentCoefficient B) b K ∧
    HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K ∧
    IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K := by
  -- Stationary interval evolution with all its structural clauses on the same kernel.
  obtain ⟨S₀, K₀, hr₀, hm, hp, hc⟩ : ∃ (S : TerminalOperatorFamily (oneDimensionalAxisBox a c) stationary)
          (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary),
          RealizesTerminalEvolution (oneDimensionalAxisBox a c) stationary
            (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
            (zIndependentCoefficient B) b S K ∧
          IsDomainMonotoneEvolution (oneDimensionalAxisBox a c) stationary
            (zIndependentCoefficient B) b K ∧
          HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary
            (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac))
            (zIndependentCoefficient B) K ∧
          IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary
            (measurableSet_of_isAdmissibleEvolutionDomain (interval_admissible hac)) K := exists_unitBlock_evolution
                (by norm_num) lam Lam m Lb (oneDimensionalAxisBox a c) B b hs (oneDimensionalAxisBox a c) stationary (interval_admissible hac) (zeroCurve_piecewiseC1 1)
  have hK := (terminalEvolution_unique (oneDimensionalAxisBox a c) stationary
    (interval_admissible hac) (zIndependentCoefficient B) b S S₀ K K₀ hr hr₀).2
  subst K₀
  exact ⟨hm, hp, hc⟩

/-- Scalar marginal mass equals the ambient master mass of the same query. -/
theorem interval_parabolic_mass_eq_master {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v z : Vec 1)
    (hv : v ∈ movingDomain (oneDimensionalAxisBox a c) stationary σ) :
    P K hJ (scalarQuery σ τ hστ v hv) univ =
      K.master (movingQuery σ τ hστ v z hv) univ := by
  obtain ⟨Q, hfirst, _⟩ := hp (fun _ _ _ _ => rfl)
  unfold P parabolicMarginalAmbientMeasure
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
  exact master_mass_eq_marginal_mass hJ K σ τ hστ v z hv (hfirst σ τ hστ ⟨v, hv⟩ z)

/-- The displacement Fourier measure, with initial position zero and velocity in `J`. -/
def intervalFourierKernel {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) : ComplexMeasure (Vec 1) :=
  fourierProjection K (movingQuery σ τ hστ v.1 0
    (by simp)) ξ

/-- Characterization by the same ambient master measure and Fourier phase. -/
theorem intervalFourierKernel_spec {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) :
    IsFourierProjection K (movingQuery σ τ hστ v.1 0
      (by simp)) ξ
      (intervalFourierKernel K σ τ hστ ξ v) :=
  fourierProjection_spec K _ ξ

/-- A full zero-mode equality usable for vector-measure rewriting. -/
theorem fourierProjection_zero_measure {d : ℕ} {Ω : Set (Vec d)}
    {γ : ℝ → Vec d} (K : MovingFiberKernel Ω γ) (q : EvolutionQuery Ω γ)
    (ν : ComplexMeasure (Vec d)) (hν : IsFourierProjection K q 0 ν) :
    ν = (K.firstMarginal q).withDensityᵥ (fun _ => 1) := by
  have hm : IsFiniteMeasure (K.firstMarginal q) := by
    change IsFiniteMeasure ((K.master q).map Prod.fst)
    infer_instance
  apply VectorMeasure.ext
  intro E hE
  -- The zero frequency is the positive velocity marginal.
  have fourierProjection_zero : ν E = (K.firstMarginal q E).toReal := by
    have hz : fourierPhase 0 q.1.2.2.2 = fun _ => 1 := by
      funext w
      simp [fourierPhase, vecDot, Complex.exp_zero]
    rw [hν E hE, hz]
    change _ = (((Measure.map Prod.fst (K.master q)) E).toReal : ℂ)
    rw [Measure.map_apply measurable_fst hE]
    have hset : (Prod.fst : EvolutionAmbientState d → Vec d) ⁻¹' E = E ×ˢ univ := by
      aesop
    rw [hset]
    simp [measureReal_def, Complex.real_smul]
  rw [fourierProjection_zero, withDensityᵥ_apply (integrable_const 1) hE]
  simp [measureReal_def, Complex.real_smul]

/-- At zero frequency the kernel is exactly its positive velocity marginal. -/
theorem intervalFourierKernel_zero {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    intervalFourierKernel K σ τ hστ 0 v =
      (K.firstMarginal (movingQuery σ τ hστ v.1 0
        (by simp))).withDensityᵥ
          (fun _ => 1) :=
  fourierProjection_zero_measure K _ _ (intervalFourierKernel_spec K σ τ hστ 0 v)

/-- Zero-frequency total variation equals the positive scalar mass. -/
theorem interval_zero_tv_eq_mass {a c : ℝ}
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (B : CoefficientField 1)
    (hp : HasParabolicMarginalBundle (oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) K)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    TV (intervalFourierKernel K σ τ hστ 0 v) =
      (P K hJ (scalarQuery σ τ hστ v.1
        (by simp))).real univ := by
  let q : EvolutionQuery (oneDimensionalAxisBox a c) stationary := movingQuery σ τ hστ v.1 0
    (by simp)
  have hm : K.firstMarginal q univ = K.master q univ := by
    rw [MovingFiberKernel.firstMarginal, ProbabilityTheory.Kernel.fst_apply,
      Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have : IsFiniteMeasure (K.firstMarginal q) :=
    ⟨by simp_all⟩
  rw [intervalFourierKernel_zero]
  change (((K.firstMarginal q).withDensityᵥ (fun _ => (1 : ℂ))).variation univ).toReal = _
  rw [Measure.variation_withDensityᵥ (integrable_const 1)]
  simp only [enorm_one]
  change (((K.firstMarginal q).withDensity 1) univ).toReal = _
  rw [withDensity_one, hm]
  unfold Measure.real
  rw [interval_parabolic_mass_eq_master hJ K B hp σ τ hστ v.1 0]

/-- The error function vanishes at the origin. -/
@[simp] theorem intervalErf_zero : intervalErf 0 = 0 := by
  simp [intervalErf, intervalIntegral.integral_same]

/-- The killed Fourier kernel is a contraction. -/
theorem intervalFourierKernel_totalVariation_le_one {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) :
    totalVariationNorm (intervalFourierKernel K σ τ hστ ξ v) ≤ 1 :=
  fourierProjection_totalVariation_le_one K _ ξ _
    (intervalFourierKernel_spec K σ τ hστ ξ v)

/-- Extend the killed interval Fourier kernel by the zero measure outside the interval. -/
def intervalFourierKernelZero {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1) :
    Vec 1 → ComplexMeasure (Vec 1) :=
  Function.extend Subtype.val (intervalFourierKernel K σ τ hστ ξ) (fun _ => 0)

/-- The zero extension agrees with the actual kernel at every interval velocity. -/
theorem intervalFourierKernelZero_coe {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (v : oneDimensionalAxisBox a c) :
    intervalFourierKernelZero K σ τ hστ ξ v.1 =
      intervalFourierKernel K σ τ hστ ξ v :=
  Subtype.val_injective.extend_apply _ _ v

/-- Outside the interval the extension is the zero measure. -/
theorem intervalFourierKernelZero_of_notMem {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ v : Vec 1)
    (hv : v ∉ oneDimensionalAxisBox a c) :
    intervalFourierKernelZero K σ τ hστ ξ v = 0 := Function.extend_apply' _ _ v (by
    grind)

/-- Evaluations of the killed zero extension are measurable on ambient velocity space. -/
theorem measurable_intervalFourierKernelZero_apply {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (σ τ : ℝ) (hστ : σ ≤ τ) (ξ : Vec 1)
    (E : Set (Vec 1)) (hE : MeasurableSet E) :
    Measurable (fun v => intervalFourierKernelZero K σ τ hστ ξ v E) := by
  -- The interval kernel is Borel in its starting velocity.
  convert ((MeasurableEmbedding.subtype_coe hJ).measurable_extend
    ((measurable_fourierProjection_apply K ξ E hE).comp
          ((measurable_const.prodMk (measurable_const.prodMk
            (measurable_subtype_coe.prodMk measurable_const))).subtype_mk))
    (measurable_const )) using 1
  funext v
  by_cases hv : v ∈ oneDimensionalAxisBox a c
  · exact (congrArg (fun ν => ν E)
      (intervalFourierKernelZero_coe K σ τ hστ ξ ⟨v, hv⟩)).trans (Subtype.val_injective.extend_apply
      (fun w => intervalFourierKernel K σ τ hστ ξ w E) (fun _ => 0) ⟨v, hv⟩).symm
  · rw [intervalFourierKernelZero_of_notMem K σ τ hστ ξ v hv]
    simp_all

/-- Temporal Fourier composition contracts total variation by the largest terminal norm. -/
theorem intervalFourierKernel_totalVariation_composition {a c : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ) (ξ : Vec 1) (v : oneDimensionalAxisBox a c) :
    totalVariationNorm (intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v) ≤
      totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) *
        ⨆ v' ,
          totalVariationNorm (intervalFourierKernel K r τ hrτ ξ v') := by
  classical
  let ν := intervalFourierKernel K σ r hσr ξ v
  let ν' := intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v
  let C := ⨆ v' ,
    totalVariationNorm (intervalFourierKernel K r τ hrτ ξ v')
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    simp
  by_contra hn
  obtain ⟨P, _, hPd, hPm, hPgt⟩ :=
    VectorMeasure.exists_lt_sum_of_lt_variation ν' MeasurableSet.univ (lt_of_not_ge hn)
  have hsum : ∑ E ∈ P, ‖ν' E‖ₑ ≤ totalVariationNorm ν * C := by
    calc
      _ ≤ ∑ E ∈ P, ∫⁻ v', ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        apply Finset.sum_le_sum
        intro E hEP
        -- Chapman--Kolmogorov on an interval, integrating the killed zero extension.
        have intervalFourierKernel_composition : intervalFourierKernel K σ τ (hσr.trans hrτ) ξ v E =
              ∫ᵛ v', intervalFourierKernelZero K r τ hrτ ξ v' E
                ∂[ContinuousLinearMap.mul ℝ ℂ; intervalFourierKernel K σ r hσr ξ v] := by
          let p : EvolutionState (oneDimensionalAxisBox a c) stationary σ :=
            ⟨(v.1, 0), ⟨by simp, mem_univ _⟩⟩
          let f := fun v' => intervalFourierKernelZero K r τ hrτ ξ v' E
          let g := (E ×ˢ univ).indicator (fourierPhase ξ 0)
          have hf := measurable_intervalFourierKernelZero_apply K hJ r τ hrτ ξ E (hPm E hEP)
          have hgb : ∃ C , ∀ w, ‖g w‖ ≤ C := by
            refine ⟨1, fun w => ?_⟩
            by_cases hw : w ∈ E ×ˢ univ
            · simpa [g, indicator_of_mem hw] using (norm_fourierPhase ξ 0 w).le
            · simp [g, indicator_of_notMem hw, zero_le_one]
          -- The zero extension retains the uniform evaluation bound.
          rw [fourierProjection_integral_complex K _ ξ _
            (intervalFourierKernel_spec K σ r hσr ξ v) f hf ⟨1, fun v' => (by
                by_cases hv : v' ∈ oneDimensionalAxisBox a c
                · -- Every interval Fourier kernel evaluation has norm at most one.
                  exact (intervalFourierKernelZero_coe K r τ hrτ ξ ⟨v', hv⟩ ▸
                    (by
                        have he :=
                          (measure_mono (subset_univ E)).trans
                            (intervalFourierKernel_totalVariation_le_one K r τ hrτ ξ ⟨v', hv⟩)
                        have hn := VectorMeasure.norm_measure_le_variation
                           (ne_of_lt (he.trans_lt ENNReal.one_lt_top))
                        exact hn.trans (by simpa [Measure.real] using
                          ENNReal.toReal_mono ENNReal.one_ne_top he)))
                · rw [intervalFourierKernelZero_of_notMem K r τ hrτ ξ v' hv]
                  simp : ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ ≤ 1)⟩]
          change _ = ∫ w, f w.1 * fourierPhase ξ 0 w
            ∂K.master (evolutionQueryOfState (oneDimensionalAxisBox a c)
              stationary σ r hσr p)
          rw [intervalFourierKernel_spec K σ τ (hσr.trans hrτ) ξ v E (hPm E hEP),
            ← integral_indicator ((hPm E hEP).prod MeasurableSet.univ)]
          change (∫ w, g w ∂K.master
            (evolutionQueryOfState (oneDimensionalAxisBox a c)
              stationary σ τ (hσr.trans hrτ) p)) = _
          rw [master_integral_composition K hJ hcomp σ r τ hσr hrτ p g ((continuous_fourierPhase ξ 0).measurable.indicator
            ((hPm E hEP).prod MeasurableSet.univ)) hgb,
            master_integral_eq_fiber K hJ σ r hσr p
              (fun w => f w.1 * fourierPhase ξ 0 w)
              ((hf.comp measurable_fst).mul (continuous_fourierPhase ξ 0).measurable)]
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro w
          let wv : oneDimensionalAxisBox a c :=
            ⟨w.1.1, by simpa using w.2.1⟩
          change (∫ w', g w' ∂K.master
            (movingQuery r τ hrτ wv.1 w.1.2
              (by simp))) =
            intervalFourierKernelZero K r τ hrτ ξ wv.1 E * fourierPhase ξ 0 w.1
          -- Covariance removes the initial position on the interval, without changing its geometry.
          have intervalFourierKernel_eq_startingPosition : fourierProjection K (movingQuery r τ hrτ wv.1 w.1.2
                (by simp)) ξ =
                intervalFourierKernel K r τ hrτ ξ wv := by
            let p : EvolutionState (oneDimensionalAxisBox a c) stationary r :=
              ⟨(wv.1, 0), ⟨by simp, mem_univ _⟩⟩
            have hq : evolutionQueryOfState (oneDimensionalAxisBox a c) stationary r τ hrτ
                (evolutionStateShift (oneDimensionalAxisBox a c) stationary r w.1.2 p) =
                movingQuery r τ hrτ wv.1 w.1.2
                  (by simp) := by
              apply Subtype.ext
              simp [evolutionQueryOfState, evolutionStateShift, evolutionAmbientStateShift,
                p]
            have ht := fourierProjection_translation hJ K hcov r τ hrτ p w.1.2 ξ
            aesop
          rw [intervalFourierKernelZero_coe K r τ hrτ ξ wv, ← intervalFourierKernel_eq_startingPosition,
            fourierProjection_spec K _ ξ E (hPm E hEP),
            ← integral_indicator ((hPm E hEP).prod MeasurableSet.univ), ← integral_mul_const]
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro w'
          by_cases hw' : w'.1 ∈ E
          · simp only [g, indicator_of_mem (show w' ∈ E ×ˢ univ from ⟨hw', mem_univ _⟩)]
            rw [fourierPhase_factor ξ 0 w.1 w', mul_comm]
            rfl
          · simp [g, indicator_of_notMem
              (show w' ∉ E ×ˢ univ from fun hw => hw' hw.1), zero_mul]
        rw [intervalFourierKernel_composition]
        exact (VectorMeasure.enorm_integral_le_lintegral_enorm).trans
          (by
            simpa only [one_mul] using
              (mul_le_mul' hB (le_refl
                (∫⁻ v', ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation))))
      _ = ∫⁻ v', ∑ E ∈ P, ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ ∂ν.variation := by
        rw [lintegral_finsetSum P (fun E hEP =>
          (measurable_intervalFourierKernelZero_apply K hJ r τ hrτ ξ E (hPm E hEP)).enorm)]
      _ ≤ ∫⁻ v', C ∂ν.variation := by
        apply lintegral_mono
        intro v'
        change (∑ E ∈ P, ‖intervalFourierKernelZero K r τ hrτ ξ v' E‖ₑ) ≤ C
        by_cases hv' : v' ∈ oneDimensionalAxisBox a c
        · rw [intervalFourierKernelZero_coe K r τ hrτ ξ ⟨v', hv'⟩]
          exact (VectorMeasure.le_variation (intervalFourierKernel K r τ hrτ ξ ⟨v', hv'⟩)
            MeasurableSet.univ (fun E _ => subset_univ E) hPd).trans
            (le_iSup (fun x => totalVariationNorm (intervalFourierKernel K r τ hrτ ξ x))
              ⟨v', hv'⟩)
        · simp [intervalFourierKernelZero_of_notMem K r τ hrτ ξ v' hv',
            zero_le]
      _ = totalVariationNorm ν * C := by
        rw [lintegral_const, mul_comm]
  exact (not_lt_of_ge hsum) hPgt

/-- Each full block contributes its contraction; the leftover interval contributes at most one. -/
theorem interval_natural_block_iteration {a b : ℝ} (K : MovingFiberKernel (oneDimensionalAxisBox a b) stationary) (hJ : MeasurableSet (oneDimensionalAxisBox a b)) (hcomp : K.HasComposition hJ) (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a b) stationary hJ K) (ξ : Vec 1) {T c : ℝ} (hT : 0 < T) (hstep : ∀ s v,
      totalVariationNorm (intervalFourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤
        ENNReal.ofReal c) (k : ℕ) (σ τ : ℝ) (hστ : σ ≤ τ) (hk : k * T ≤ τ - σ) (v : oneDimensionalAxisBox a b):
    totalVariationNorm (intervalFourierKernel K σ τ hστ ξ v) ≤ ENNReal.ofReal c ^ k := by
  induction k generalizing σ τ v with
  | zero => simpa using intervalFourierKernel_totalVariation_le_one K σ τ hστ ξ v
  | succ k ih =>
    let r := σ + T
    have hσr : σ ≤ r := le_add_of_nonneg_right hT.le
    have hrτ : r ≤ τ := by
      rw [Nat.cast_succ] at hk
      nlinarith
    have hremain : k * T ≤ τ - r := by
      grind
    calc
      _ ≤ totalVariationNorm (intervalFourierKernel K σ r hσr ξ v) *
          ⨆ w ,
            totalVariationNorm (intervalFourierKernel K r τ hrτ ξ w) :=
        intervalFourierKernel_totalVariation_composition K hJ hcomp hcov σ r τ hσr hrτ ξ v
      _ ≤ _ := mul_le_mul' (hstep σ v) (iSup_le (ih r τ hrτ hremain))
      _ = ENNReal.ofReal c ^ (k + 1) := by ring

/-- Full-block contractions imply exponential decay, including durations shorter than a block. -/
theorem interval_exponential_of_blocks {a c T q : ℝ}
    (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary)
    (hJ : MeasurableSet (oneDimensionalAxisBox a c))
    (hcomp : K.HasComposition hJ)
    (hcov : IsTranslationCovariantEvolution (oneDimensionalAxisBox a c) stationary hJ K)
    (hT : 0 < T) (hq : 0 < q) (hq1 : q ≤ 1) (ξ : Vec 1)
    (hsteps : ∀ s v,
      TV (intervalFourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤ q)
    (σ τ : ℝ) (hστ : σ ≤ τ) (v : oneDimensionalAxisBox a c) :
    TV (intervalFourierKernel K σ τ hστ ξ v) ≤
      q⁻¹ * Real.exp (-(-Real.log q / T) * (τ - σ)) := by
  let x := (τ - σ) / T
  have hk : (Nat.floor x) * T ≤ τ - σ := by
    calc (Nat.floor x) * T ≤ x * T :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg (sub_nonneg.mpr hστ) hT.le)) hT.le
      _ = _ := div_mul_cancel₀ _ hT.ne'
  have hstep : ∀ s w,
      totalVariationNorm (intervalFourierKernel K s (s + T)
        (le_add_of_nonneg_right hT.le) ξ w) ≤ ENNReal.ofReal q := by
    intro s w
    rw [← ENNReal.ofReal_toReal (ne_of_lt ((intervalFourierKernel_totalVariation_le_one K _ _ _ ξ w).trans_lt
        ENNReal.one_lt_top))]
    exact ENNReal.ofReal_le_ofReal (hsteps s w)
  have hr := ENNReal.toReal_mono (by simp) (interval_natural_block_iteration K hJ hcomp hcov ξ hT hstep
    (Nat.floor x) σ τ hστ hk v)
  simp [ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le] at hr
  have he := decay_power_exponential hq hT (τ - σ) 1
  simp only [mul_one] at he
  exact hr.trans ((decay_floor_power hq hq1).trans_eq he)

/-- The derivative of the literal error-function integral. -/
theorem hasDerivAt_intervalErf (x : ℝ) :
    HasDerivAt intervalErf ((2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2)) x := by
  have hc : Continuous (fun t => Real.exp (-t ^ 2)) := by fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _

/-- Strict increase of the literal error function. -/
theorem strictMono_intervalErf : StrictMono intervalErf := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_intervalErf x).deriv]
  positivity

/-- Fixed positive-time heat barriers are increasing with spatial distance. -/
theorem intervalHeat_mono_distance {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    Monotone (intervalHeat lam θ) := fun x y hxy => strictMono_intervalErf.monotone
    ((div_le_div_iff_of_pos_right (mul_pos (by norm_num)
      (Real.sqrt_pos.2 (mul_pos hlam hθ)))).mpr hxy)

/-- Coordinates of the closure of an interval satisfy the closed endpoint bounds. -/
theorem interval_coordinate_closure {a c : ℝ} {v : Vec 1}
    (hv : v ∈ closure (oneDimensionalAxisBox a c)) : a ≤ v 0 ∧ v 0 ≤ c := by
  have hsub : oneDimensionalAxisBox a c ⊆ {w | a ≤ w 0 ∧ w 0 ≤ c} := by
    intro w hw
    have hh := mem_oneDimensionalAxisBox_iff.mp hw
    exact ⟨hh.1.le, hh.2.le⟩
  exact closure_minimal hsub ((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) continuous_const)) hv

/-- Nonnegativity of the error function on the nonnegative half-line. -/
theorem intervalErf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ intervalErf x := by
  simpa using strictMono_intervalErf.monotone hx

/-- The error function is smooth, with the source C-infinity order. -/
theorem contDiff_intervalErf : ContDiff ℝ (⊤ : ℕ∞) intervalErf := by
  apply contDiff_infty_iff_deriv.2
  refine ⟨fun x => (hasDerivAt_intervalErf x).differentiableAt, ?_⟩
  have heq : deriv intervalErf =
      fun x => (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) := by
    funext x
    exact (hasDerivAt_intervalErf x).deriv
  rw [heq]
  fun_prop

/-- The heat barrier is jointly smooth wherever its time parameter is positive. -/
theorem contDiffAt_intervalHeat {lam : ℝ} (hlam : 0 < lam)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => intervalHeat lam q.1 q.2) p := contDiff_intervalErf.contDiffAt.comp p
    (contDiffAt_snd.div (contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).sqrt (mul_pos hlam hp).ne'))
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (mul_pos hlam hp)).ne'))

/-- A smooth supersolution dominates the supplied scalar terminal solution on an interval. -/
theorem interval_terminal_comparison {a c lam Lam σ τ : ℝ}
    (hac : a < c) (hστ : σ < τ) (hlam : 0 < lam)
    (B : CoefficientField 1) (hB : IsSectionTwoCoefficient lam Lam B)
    (F : BoundedBorel (Vec 1)) (V U : TimeVelocity 1 → ℝ)
    (hV : IsClassicalScalarTerminalSolution (oneDimensionalAxisBox a c)
      stationary (zIndependentCoefficient B) τ F V)
    (hUc : ContinuousOn U (scalarParabolicClosedCylinder σ τ
      (oneDimensionalAxisBox a c)))
    (hUj : ∀ p ∈ scalarParabolicOpenCylinder σ τ (oneDimensionalAxisBox a c),
      ContDiffAt ℝ 2 U p)
    (hUs : ∀ p ∈ scalarParabolicOpenCylinder σ τ (oneDimensionalAxisBox a c),
      scalarParabolicOperator B 0 U p ≤ 0)
    (hterm : ∀ v ∈ closure (oneDimensionalAxisBox a c), F v ≤ U (τ, v))
    (hlat : ∀ p ∈ scalarParabolicLateralFace σ τ (oneDimensionalAxisBox a c),
      0 ≤ U p) :
    ∀ v ∈ closure (oneDimensionalAxisBox a c), V (σ, v) ≤ U (σ, v) := by
  let J := oneDimensionalAxisBox a c
  let W : KineticPoint 1 → ℝ := fun p => V (p.time, p.position) - U (p.time, p.position)
  let r := ![σ, τ]
  have hopen : IsOpen (scalarPastOpenCylinder J stationary τ) := by
    have he : scalarPastOpenCylinder J stationary τ = Iio τ ×ˢ J := by
      ext p
      simp
    rw [he]
    exact isOpen_Iio.prod (isOpen_of_isAdmissibleEvolutionDomain (interval_admissible hac))
  have hVj : ∀ p ∈ scalarParabolicOpenCylinder σ τ J, ContDiffAt ℝ 2 V p := by
    intro p hp
    have hm : p ∈ scalarPastOpenCylinder J stationary τ :=
      ⟨hp.1.2, by simpa using hp.2⟩
    exact ((hV.2.2.1 p hm).contDiffAt (hopen.mem_nhds hm)).of_le (by norm_num)
  have hmax : ∀ p ∈ maximumClosedTube J stationary σ τ, W p ≤ 0 := by
    apply movingDomain_maximumPrinciple (B := zIndependentCoefficient B)
       (Or.inr ⟨rfl, a, c, hac, rfl⟩) 0 r ((Fin.strictMono_iff_lt_succ).mpr (by
    intro i
    have hi := Fin.eq_zero i
    subst i
    exact hστ))
    · exact continuous_const.continuousOn
    · exact (hV.2.1.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun p
          hp => ⟨hp.1.2, hp.2⟩)).sub (hUc.comp (continuous_time.prodMk continuous_position).continuousOn
        (fun p
          hp =>
          ⟨hp.1, by simpa using hp.2⟩))
    · exact Or.inl (fun p _ z => rfl)
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      exact ⟨(hv.differentiableAt (by norm_num)).comp p.time (by fun_prop) |>.sub
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop)),
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id)).sub
          (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id)),
        differentiableAt_const (V (p.time, p.position) - U (p.time, p.position))⟩
    · intro i p hp
      exact (posDef_of_loewner_lower hlam (hB.2.2.2.2.1 p.time p.position)).posSemidef
    · intro i p hp
      have hi := Fin.eq_zero i
      subst i
      have hm : (p.time, p.position) ∈ scalarParabolicOpenCylinder σ τ J :=
        ⟨hp.1, by simpa only [movingDomain_stationary] using hp.2⟩
      have hv := hVj _ hm
      have hu := hUj _ hm
      rw [lifted_operator B (fun _ => 0) (fun q => V q - U q) p,
        scalar_difference_operator B V U (p.time, p.position)
        ((hv.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        ((hu.differentiableAt (by norm_num)).comp p.time (by fun_prop))
        (hv.comp p.position (contDiffAt_const.prodMk contDiffAt_id))
        (hu.comp p.position (contDiffAt_const.prodMk contDiffAt_id))]
      have hsol := hV.2.2.2.1 (p.time, p.position)
        ⟨hp.1.2, hp.2⟩
      change scalarParabolicOperator B 0 V (p.time, p.position) = 0 at hsol
      rw [hsol, zero_sub]
      exact neg_nonneg.mpr (hUs _ hm)
    · intro p hp hpt
      change V (p.time, p.position) - U (p.time, p.position) ≤ 0
      rw [hV.2.2.2.2.1 (p.time, p.position)
        ⟨hpt, by simpa using hp.2⟩]
      apply sub_nonpos.mpr
      rw [hpt]
      exact hterm _ (by simpa using hp.2)
    · intro p hp hfront
      change V (p.time, p.position) - U (p.time, p.position) ≤ 0
      rw [hV.2.2.2.2.2 (p.time, p.position) ⟨hp.1.2, hfront⟩, zero_sub]
      exact neg_nonpos.mpr (hlat _ ⟨hp.1, by
        simpa using hfront⟩)
  intro v hv
  exact sub_nonpos.mp (hmax ⟨σ, v, 0⟩ ⟨⟨le_rfl, hστ.le⟩, by
    simpa using hv⟩)

/-- Joint regularity of the regularized endpoint barrier. -/
theorem contDiffAt_endpointHeat {lam τ ε s e : ℝ} (hlam : 0 < lam)
    (p : TimeVelocity 1) (hp : 0 < τ - p.1 + ε) :
    ContDiffAt ℝ (⊤ : ℕ∞) (endpointHeat lam τ ε s e) p := (contDiffAt_intervalHeat hlam (τ - p.1 + ε, s * (p.2 0 - e)) hp).comp p
    (f := fun q : TimeVelocity 1 => (τ - q.1 + ε, s * (q.2 0 - e))) (((contDiffAt_const.sub contDiffAt_fst).add contDiffAt_const).prodMk
      (contDiffAt_const.mul
        (((contDiff_apply ℝ ℝ 0).contDiffAt.comp p contDiffAt_snd).sub
          contDiffAt_const)))

/-- Spatial derivative of the heat barrier. -/
theorem hasDerivAt_intervalHeat_space (lam θ : ℝ)
    (x : ℝ) :
    HasDerivAt (intervalHeat lam θ)
      ((2 / Real.sqrt Real.pi) * Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2) /
        (2 * Real.sqrt (lam * θ))) x := by
  unfold intervalHeat
  simpa only [Function.comp_def, id_eq, mul_one_div] using
    (hasDerivAt_intervalErf (x / (2 * Real.sqrt (lam * θ)))).comp x
      ((hasDerivAt_id x).div_const (2 * Real.sqrt (lam * θ)))

/-- Spatial derivative written as an equality of functions. -/
theorem deriv_intervalHeat_space (lam θ : ℝ) :
    deriv (intervalHeat lam θ) = fun x =>
      (2 / Real.sqrt Real.pi) * Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2) /
        (2 * Real.sqrt (lam * θ)) := by
  funext x
  exact (hasDerivAt_intervalHeat_space lam θ x).deriv

/-- Second spatial derivative of the barrier. -/
theorem deriv2_intervalHeat_space {lam θ : ℝ} (x : ℝ):
    deriv (deriv (intervalHeat lam θ)) x =
      -(2 * x * (2 / Real.sqrt Real.pi) *
        Real.exp (-(x / (2 * Real.sqrt (lam * θ))) ^ 2)) /
        (2 * Real.sqrt (lam * θ)) ^ 3 := by
  rw [deriv_intervalHeat_space lam θ]
  have h := ((((hasDerivAt_id x).div_const (2 * Real.sqrt (lam * θ))).pow 2).neg.exp
    |>.const_mul (2 / Real.sqrt Real.pi)).div_const (2 * Real.sqrt (lam * θ))
  dsimp at h
  rw [h.deriv]
  ring

end KineticAleksandrovChallenge
