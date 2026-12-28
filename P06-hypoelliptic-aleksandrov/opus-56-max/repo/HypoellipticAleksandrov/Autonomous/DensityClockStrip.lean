module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Order.Compact
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import HypoellipticAleksandrov.Evolution.MeasurableMeasureFamilyOfSmoothTests
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Maximum.ComparisonForwardOperatorConst

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped CompactlySupported ENNReal Topology ProbabilityTheory MatrixOrder Classical NNReal

namespace KineticAleksandrovChallenge

/-- Regard a union pole as a pole in its unique interval component. -/
def finiteUnionComponentPole (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (e : FiniteUnionPole H T) : StripPole (H.component (finiteUnionPoleIndex H T e)) T :=
  ⟨e.1, e.2.1, H.mem_componentIndex _ e.2.2⟩

/-- The union Green measure is the actual Green measure of the pole's unique component. -/
def finiteUnionGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ) (e : FiniteUnionPole H T): Measure Point :=
  stripGreen A (H.component (finiteUnionPoleIndex H T e)) T
    (finiteUnionComponentPole H T e)

/-- Every componentwise union Green measure is finite, including at infinite time. -/
instance finiteUnionGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ) (e : FiniteUnionPole H T): IsFiniteMeasure (finiteUnionGreen A H T e) := by
  unfold finiteUnionGreen
  infer_instance

/-- The finite-horizon union exit measure uses the same unique component. -/
def finiteUnionExit {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (e : FiniteUnionPole H T): Measure Point :=
  stripExit A (H.component (finiteUnionPoleIndex H T e)) T
    (finiteUnionComponentPole H T e)

/-- Every finite-horizon componentwise union exit measure has mass one. -/
instance finiteUnionExit_isProbabilityMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (e : FiniteUnionPole H T):
    IsProbabilityMeasure (finiteUnionExit A H T e) := by
  unfold finiteUnionExit
  infer_instance

/-- Internal exits for a pair of single intervals in physical coordinates. -/
def nestedIntervalInternalExit (H1 H2 : Interval) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧
    (p.velocity 0 = H1.lo ∨ p.velocity 0 = H1.hi) ∧ p.velocity 0 ∈ H2.carrier}

/-- The larger-interval restart measure is the subtype pullback of the actual restricted exit. -/
def nestedIntervalRestartPoles {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 T): Measure (StripPole H2 T) :=
  ((stripExit A H1 T e).restrict
    (nestedIntervalInternalExit H1 H2 sMinus T)).comap Subtype.val

/-- The actual restart pole measure is finite. -/
instance nestedIntervalRestartPoles_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 T):
    IsFiniteMeasure (nestedIntervalRestartPoles A H1 H2 sMinus T e) := by
  unfold nestedIntervalRestartPoles
  infer_instance

/-- The internal restart boundary uses strict physical time and the larger open velocity set. -/
def finiteUnionInternalExit (H1 H2 : FiniteIntervalUnion) (sMinus T : ℝ) : Set Point :=
  {p | sMinus < p.time ∧ p.time < T ∧
    p.velocity 0 ∈ frontier H1.carrier ∩ H2.carrier}

def infinitePoleQuery (H : Interval) (q : StripPole H ⊤ × ElapsedTime ⊤) :
    EvolutionQuery (intervalDomain H) (fun _ => 0) :=
  ⟨(q.1.1.time, (q.1.1.time + q.2.1, (q.1.1.velocity, q.1.1.position))),
    le_add_of_nonneg_right q.2.2.1.le, (stripPoleState H ⊤ q.1).2⟩

/-- Set evaluations of the infinite-horizon measure are Borel in the actual valid pole. -/
theorem stripGreenOfKernel_infinite_measurable_apply (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (E : Set Point)
    (hE : MeasurableSet E) :
    Measurable (fun e => stripGreenOfKernel H K ⊤ e E) := by
  have measurable_infinitePoleQuery : Measurable (infinitePoleQuery H) := by
    have ht : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.time) :=
      (continuous_time.measurable.comp measurable_subtype_coe).comp measurable_fst
    have hv : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.velocity) :=
      (continuous_velocity.measurable.comp measurable_subtype_coe).comp measurable_fst
    have hx : Measurable (fun q : StripPole H ⊤ × ElapsedTime ⊤ => q.1.1.position) :=
      (continuous_position.measurable.comp measurable_subtype_coe).comp measurable_fst
    apply Measurable.subtype_mk
    fun_prop
  let κ := K.master.comap (infinitePoleQuery H) (measurable_infinitePoleQuery)
  have : ProbabilityTheory.IsFiniteKernel κ := by infer_instance
  have ht : Measurable (fun q : (StripPole H ⊤ × ElapsedTime ⊤) × EvolutionAmbientState 1 =>
      q.1.1.1.time + q.1.2.1) :=
    ((continuous_time.measurable.comp measurable_subtype_coe).comp measurable_fst.fst).add
      (measurable_subtype_coe.comp measurable_fst.snd)
  have hp :=
    (KineticPoint.measurable_equivProd_symm 1).comp
      (ht.prodMk (measurable_snd.snd.prodMk measurable_snd.fst))
  have hi : Measurable (fun e : StripPole H ⊤ =>
      ∫⁻ τ, ∫⁻ w, E.indicator 1 (elapsedPhysicalPoint e.1.time (τ, w))
        ∂κ (e, τ) ∂elapsedVolume ⊤) := (((measurable_one.indicator hE).comp hp).lintegral_kernel_prod_right' ).lintegral_prod_right
  have he : (fun e => stripGreenOfKernel H K ⊤ e E) =
      fun e => ∫⁻ τ, ∫⁻ w, E.indicator 1 (elapsedPhysicalPoint e.1.time (τ, w))
        ∂κ (e, τ) ∂elapsedVolume ⊤ := by
    funext e
    rw [← lintegral_indicator_one hE]
    exact stripGreenOfKernel_spec H K ⊤ e _ (measurable_one.indicator hE)
  grind

/-- Every admitted terminal horizon gives Borel pole dependence, without invalid query branches. -/
theorem stripGreenOfKernel_measurable_apply (H : Interval)
    (K : MovingFiberKernel (intervalDomain H) (fun _ => 0)) (T : WithTop ℝ)
    (E : Set Point) (hE : MeasurableSet E) :
    Measurable (fun e => stripGreenOfKernel H K T e E) := by
  cases T with
  | top => exact stripGreenOfKernel_infinite_measurable_apply H K E hE
  | coe t =>
    have hm : Measurable (stripPoleInfinite H t) := measurable_subtype_coe.subtype_mk
    have hEt : MeasurableSet (E ∩ {p : Point | p.time < t}) :=
      hE.inter (isOpen_Iio.preimage continuous_time).measurableSet
    have hi := (stripGreenOfKernel_infinite_measurable_apply H K _ hEt).comp hm
    have he : (fun e => stripGreenOfKernel H K t e E) =
        fun e => stripGreenOfKernel H K ⊤ (stripPoleInfinite H t e)
          (E ∩ {p | p.time < t}) := by
      funext e
      rw [stripGreenOfKernel_horizonRestriction, Measure.restrict_apply hE]
    rw [he]
    exact hi

/-- The unique autonomous killed family has the source-required Borel pole dependence. -/
theorem stripGreen_measurable_apply {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : WithTop ℝ) (E : Set Point) (hE : MeasurableSet E):
    Measurable (fun e => stripGreen A H T e E) :=
  stripGreenOfKernel_measurable_apply H _ T E hE

/-- Every component is contained in the velocity union. -/
theorem FiniteIntervalUnion.component_subset (H : FiniteIntervalUnion) (i : Fin H.count) :
    (H.component i).carrier ⊆ H.carrier := subset_iUnion (fun j => (H.component j).carrier) i

/-- Include a certified component pole into the union without changing physical coordinates. -/
def componentPoleInclusion (H : FiniteIntervalUnion) (i : Fin H.count)
    (T : WithTop ℝ) (e : StripPole (H.component i) T) : FiniteUnionPole H T :=
  ⟨e.1, e.2.1, H.component_subset i e.2.2⟩

/-- A single interval is a finite union with one component. -/
def Interval.toFiniteUnion (H : Interval) : FiniteIntervalUnion where
  count := 1
  component := fun _ => H
  disjoint := fun _i _j h => False.elim (h (Subsingleton.elim _ _))

/-- Any certified component gives the same selected index; there is no choice dependence. -/
theorem FiniteIntervalUnion.componentIndex_eq (H : FiniteIntervalUnion)
    {v : ℝ} (hv : v ∈ H.carrier) (i : Fin H.count) (hi : v ∈ (H.component i).carrier) :
    H.componentIndex v hv = i := by
  obtain ⟨j, hj, hu⟩ := H.existsUnique_component hv
  exact (hu _ (H.mem_componentIndex v hv)).trans (hu i hi).symm

/-- Component inclusion followed by selection recovers the original component. -/
theorem finiteUnionPoleIndex_inclusion (H : FiniteIntervalUnion) (i : Fin H.count)
    (T : WithTop ℝ) (e : StripPole (H.component i) T) :
    finiteUnionPoleIndex H T (componentPoleInclusion H i T e) = i :=
  H.componentIndex_eq _ i e.2.2

/-- Green measures do not depend on a component representation once membership is certified. -/
theorem finiteUnionGreen_component {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (i : Fin H.count) (T : WithTop ℝ) (e : StripPole (H.component i) T):
    finiteUnionGreen A H T (componentPoleInclusion H i T e) =
      stripGreen A (H.component i) T e := by
  unfold finiteUnionGreen
  congr 1
  · rw [finiteUnionPoleIndex_inclusion]
  · exact (Subtype.heq_iff_coe_eq
      (fun p => by rw [finiteUnionPoleIndex_inclusion])).2 rfl

/-- The velocity interval of the forward cylinder. -/
def capacityCylinderInterval (Z0 : Point) (R : ℝ) (hR : 0 < R) : Interval :=
  ⟨Z0.velocity 0 - R, Z0.velocity 0 + R, by linarith⟩

/-- Every forward-cylinder point is an interior pole of its velocity strip. -/
def capacityCylinderPole (Z0 P : Point) (R : ℝ) (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z0 R hR) :
    StripPole (capacityCylinderInterval Z0 R hR) (↑(Z0.time + R ^ 2) : WithTop ℝ) := by
  refine ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, ?_⟩
  have hn := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hP.2.2.1
  have hc := (abs_apply_le_vecEuclideanNorm (P.velocity - Z0.velocity) 0).trans_lt hn
  simp only [Pi.sub_apply] at hc
  obtain ⟨hl, hu⟩ := abs_lt.mp hc
  change Z0.velocity 0 - R < P.velocity 0 ∧ P.velocity 0 < Z0.velocity 0 + R
  constructor <;> linarith

/-- A finite union's mass constant depends only on its interval lengths and ellipticity. -/
def finiteUnionGreenMassBound (lam : ℝ) (H : FiniteIntervalUnion) : ℝ≥0∞ :=
  ∑ i , ENNReal.ofReal (((H.component i).hi - (H.component i).lo) ^ 2 /
    (2 * lam))

/-- The larger Green mixture of internal restart poles is the actual measurable measure bind. -/
def nestedIntervalRestartGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 T): Measure Point :=
  (nestedIntervalRestartPoles A H1 H2 sMinus T e).bind
    (stripGreen A H2 T)

/-- Every union Green pole satisfies the uniform finite mass bound. -/
theorem finiteUnionGreen_mass_le {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (H : FiniteIntervalUnion) (T : ℝ) (e : FiniteUnionPole H T) :
    finiteUnionGreen A H T e univ ≤ finiteUnionGreenMassBound lam H := by
  let I := H.component (finiteUnionPoleIndex H T e)
  have hlam := A.hlam
  have hv := (finiteUnionComponentPole H T e).2.2
  change I.lo < e.1.velocity 0 ∧ e.1.velocity 0 < I.hi at hv
  have hp : (e.1.velocity 0 - I.lo) * (I.hi - e.1.velocity 0) ≤ (I.hi - I.lo) ^ 2 := by nlinarith
  exact (stripGreen_quadratic_mass A I T (finiteUnionComponentPole H T e)).trans
    ((ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right (by positivity)).mpr hp)).trans
      (Finset.single_le_sum (f := fun j => ENNReal.ofReal
        (((H.component j).hi - (H.component j).lo) ^ 2 / (2 * lam))) (fun _ _ => zero_le)
        (Finset.mem_univ (finiteUnionPoleIndex H T e))))

/-- Uniform interval geometry makes the actual restart Green mixture finite. -/
instance nestedIntervalRestartGreen_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H1 H2 : Interval) (sMinus T : ℝ) (e : StripPole H1 T):
    IsFiniteMeasure (nestedIntervalRestartGreen A H1 H2 sMinus T e) := by
  have hlam := A.hlam
  have hLam := A.hLam
  let τ := nestedIntervalRestartPoles A H1 H2 sMinus T e
  let C := finiteUnionGreenMassBound lam H2.toFiniteUnion
  have hb (ep : StripPole H2 T) :
      stripGreen A H2 T ep univ ≤ C := by
    let i : Fin H2.toFiniteUnion.count := ⟨0, by change 0 < 1; omega⟩
    exact (congrArg (fun ρ => ρ univ) (finiteUnionGreen_component A H2.toFiniteUnion i T ep)) ▸
      finiteUnionGreen_mass_le A H2.toFiniteUnion T _
  constructor
  change τ.bind (stripGreen A H2 T) univ < ⊤
  rw [Measure.bind_apply MeasurableSet.univ]
  · apply (lintegral_mono hb).trans_lt
    rw [lintegral_const]
    -- The geometric finite-union mass constant is finite.
    exact ENNReal.mul_lt_top
      (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)))
      (measure_lt_top τ univ)
  · exact (Measure.measurable_measure.mpr (fun B hB =>
      stripGreen_measurable_apply A H2 T B hB)).aemeasurable

/-- Clock data; the radius restriction is exactly that of `l:clock`. -/
structure Clock where
  vbar : ℝ
  r : ℝ
  nonzero : vbar ≠ 0
  positive : 0 < r
  radius : r ≤ (2 / 3 : ℝ) * |vbar|

/-- Closed core velocity interval. -/
def Clock.core (c : Clock) : Set ℝ :=
  Set.Icc (c.vbar - c.r / 4) (c.vbar + c.r / 4)

/-- Open active velocity interval. -/
def Clock.active (c : Clock) : Set ℝ :=
  Set.Ioo (c.vbar - 3 * c.r / 4) (c.vbar + 3 * c.r / 4)

/-- A fixed genuine smooth cutoff with the required normalized radii. -/
def clockCutoff : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 7 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The physical active interval on the existing interval carrier. -/
def Clock.activeInterval (c : Clock) : Interval :=
  ⟨c.vbar - 3 * c.r / 4, c.vbar + 3 * c.r / 4, by linarith [c.positive]⟩

/-- The physical initial pole in the all-time active strip. -/
def densityClockPole (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    StripPole c.activeInterval ⊤ := ⟨e, WithTop.coe_lt_top _, he⟩

/-- Initial entrance, including the initial point exactly when it is already in the interval. -/
def visitInitial (P : Point) (I : Interval) (Sin : Set Point)
    (exitWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then Measure.dirac P
  else (exitWaiting P).restrict Sin

/-- Entrance measures, with index zero denoting the source's first visit. -/
def visitGamma (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) : ℕ → Measure Point
  | 0 => visitInitial P I Sin exitWaiting
  | n + 1 => (exitWaiting ∘ₘ ((exitActive ∘ₘ
      visitGamma P I Sin Sout exitActive exitWaiting n).restrict Sout)).restrict Sin

/-- Every entrance is finite when both consumed exit kernels are finite. -/
instance visitGamma_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (n : ℕ) :
    IsFiniteMeasure (visitGamma P I Sin Sout exitActive exitWaiting n) := by
  induction n with
  | zero =>
    dsimp only [visitGamma, visitInitial]
    split <;> infer_instance
  | succ n ih =>
    dsimp only [visitGamma]
    infer_instance

/-- Exit from the active domain onto the internal outgoing face. -/
def visitBeta (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point) (n : ℕ) : Measure Point :=
  (exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict Sout

/-- Every active outgoing measure is finite. -/
instance visitBeta_isFiniteMeasure (P : Point) (I : Interval) (Sin Sout : Set Point)
    (exitActive exitWaiting : Kernel Point Point)
    [IsFiniteKernel exitActive] [IsFiniteKernel exitWaiting] (n : ℕ) :
    IsFiniteMeasure (visitBeta P I Sin Sout exitActive exitWaiting n) := by
  dsimp only [visitBeta]
  infer_instance

/-- The unique physical exit family is a Borel measure family. -/
theorem stripExitOfRealization_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H) (hE : IsStripEvolution A H E) (T : ℝ):
    Measurable (fun e : StripPole H (T : WithTop ℝ) =>
      stripExitOfRealization A H E hE T e) := by
  let Ω := stripExitOfRealization A H E hE T
  let ν (e : StripPole H T) :=
    (Ω e).map reconstructionPhysicalHomeomorph.symm
  have hν : ∀ e, IsFiniteMeasure (ν e) := fun e => by infer_instance
  let (e : StripPole H T) := hν e
  have hm (e : StripPole H T) : ν e univ ≤ 1 := by
    rw [Measure.map_apply reconstructionPhysicalHomeomorph.symm.continuous.measurable
      MeasurableSet.univ, preimage_univ]
    -- The physical exit measure has mass at most one.
    show stripExitOfRealization A H E hE T e univ ≤ 1
    unfold stripExitOfRealization
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ]
    exact (stripExitMeasureOnBoundary_spec A H E hE T e).1
  have htest (f : C_c(EvolutionVec 1, ℝ)) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
      Measurable (fun e => ∫ x, f x ∂ν e) := by
    let F : exitProbeSubmodule := ⟨f, hf, f.hasCompactSupport⟩
    have heq : (fun e => ∫ x, f x ∂ν e) = fun e => exitProbeValue A H E T e F := by
      funext e
      rw [integral_map reconstructionPhysicalHomeomorph.symm.continuous.measurable.aemeasurable
        (show AEStronglyMeasurable (fun x => f x) _ from
          f.continuous.measurable.aestronglyMeasurable)]
      exact stripExitOfRealization_probe_integral A H E hE T e F
    rw [heq]
    -- The unique homogeneous value of any fixed smooth exit probe depends measurably on its pole.
    -- Fixed bounded Borel sources have Borel Green potentials as functions of the pole.
    have reconstruction_green_potential_measurable : Measurable (fun e : StripPole H (T : WithTop ℝ) => stripPotentialOfKernel H E.2 T (exitProbeOperatorDatum A F) e) := by
      have hΓ :=
        Measure.measurable_measure.mpr (stripGreenOfKernel_measurable_apply H E.2 T)
      have heq : (stripPotentialOfKernel H E.2 T (exitProbeOperatorDatum A F)) =
          fun e => (∫⁻ p, ENNReal.ofReal ((exitProbeOperatorDatum A F) p) ∂stripGreenOfKernel H E.2 T e).toReal -
            (∫⁻ p, ENNReal.ofReal (-(exitProbeOperatorDatum A F) p) ∂stripGreenOfKernel H E.2 T e).toReal := by
        funext e
        exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
          (stripGreen_integrable_boundedBorel H E.2 T e (exitProbeOperatorDatum A F))
      rw [heq]
      exact ((Measure.measurable_lintegral (exitProbeOperatorDatum A F).measurable.ennreal_ofReal).comp hΓ).ennreal_toReal.sub ((Measure.measurable_lintegral (exitProbeOperatorDatum A F).measurable.neg.ennreal_ofReal).comp hΓ).ennreal_toReal
    exact ((exitProbePhysical_continuous_compact F).1.measurable.comp measurable_subtype_coe).add
        (reconstruction_green_potential_measurable)
  have hh := (Measure.measurable_map reconstructionPhysicalHomeomorph
    reconstructionPhysicalHomeomorph.continuous.measurable).comp (measurable_measure_family_of_smooth_tests ν hm htest)
  have heq : (fun e => (ν e).map reconstructionPhysicalHomeomorph) = Ω := by
    funext e
    rw [Measure.map_map reconstructionPhysicalHomeomorph.continuous.measurable
      reconstructionPhysicalHomeomorph.symm.continuous.measurable]
    simp
  change Measurable (fun e => (ν e).map reconstructionPhysicalHomeomorph) at hh
  grind

/-- The canonical family has Borel dependence on its valid pole. -/
theorem stripExit_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (T : ℝ):
    Measurable (stripExit A H T) :=
  stripExitOfRealization_measurable A H _
    (stripEvolution_spec A H) T

/-- A measurable family on each certified component is measurable on the physical union. -/
theorem finiteUnion_component_family_measurable
    (H : FiniteIntervalUnion) (T : WithTop ℝ)
    (f : ∀ i , StripPole (H.component i) T → Measure Point)
    (hf : ∀ i, Measurable (f i)) :
    Measurable (fun e =>
      f (finiteUnionPoleIndex H T e) (finiteUnionComponentPole H T e)) := by
  classical
  apply Measure.measurable_measure.mpr
  intro B hB
  let D (i : Fin H.count) : Set (FiniteUnionPole H T) :=
    {e | e.1.velocity 0 ∈ (H.component i).carrier}
  have hD (i : Fin H.count) : MeasurableSet (D i) :=
    isOpen_Ioo.measurableSet.preimage
      (((continuous_apply 0).comp continuous_velocity).measurable.comp measurable_subtype_coe)
  let g (i : Fin H.count) (e : FiniteUnionPole H T) :=
    if h : e ∈ D i then f i ⟨e.1, e.2.1, h⟩ B else 0
  have hg (i : Fin H.count) : Measurable (g i) := by
    have hp : Measurable (fun e : D i => (⟨e.1.1, e.1.2.1, e.2⟩ :
        StripPole (H.component i) T)) :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    exact Measurable.dite
      (((Measure.measurable_measure.mp (hf i)) B hB).comp hp) measurable_const (hD i)
  have heq (e : FiniteUnionPole H T) :
      f (finiteUnionPoleIndex H T e) (finiteUnionComponentPole H T e) B =
        ∑ i , g i e := by
    symm
    rw [Finset.sum_eq_single (finiteUnionPoleIndex H T e)]
    · dsimp only [g]
      have hmem : e ∈ D (finiteUnionPoleIndex H T e) := H.mem_componentIndex _ e.2.2
      rw [dite_eq_left hmem]
      rfl
    · intro j _ hji
      dsimp only [g]
      rw [dite_eq_right]
      intro hj
      exact hji (H.componentIndex_eq e.2.2 j hj).symm
    simp
  have hm : Measurable (fun e => ∑ i : Fin H.count, g i e) :=
    Finset.measurable_sum _ (fun i _ => hg i)
  grind

/-- The actual finite-horizon exit family of a finite union has Borel pole dependence. -/
theorem finiteUnionExit_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ):
    Measurable (finiteUnionExit A H T) := by
  exact finiteUnion_component_family_measurable H T
    (fun i => stripExit A (H.component i) T)
    (fun i => stripExit_measurable A (H.component i) T)

/-- The union is open in the physical scalar velocity coordinate. -/
theorem FiniteIntervalUnion.isOpen_carrier (H : FiniteIntervalUnion) : IsOpen H.carrier :=
  isOpen_iUnion (fun _ => isOpen_Ioo)

/-- Extend a Borel measure family by zero outside its measurable physical pole carrier. -/
def visitExtendKernel (D : Set Point) (hD : MeasurableSet D)
    (f : D → Measure Point) (hf : Measurable f) : Kernel Point Point where
  toFun := fun p => if hp : p ∈ D then f ⟨p, hp⟩ else 0
  measurable' := Measurable.dite hf measurable_const hD

/-- The actual Green family of a finite union has Borel pole dependence. -/
theorem finiteUnionGreen_measurable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : WithTop ℝ):
    Measurable (finiteUnionGreen A H T) := by
  exact finiteUnion_component_family_measurable H T
    (fun i => stripGreen A (H.component i) T)
    (fun i => Measure.measurable_measure.mpr
      (stripGreen_measurable_apply A (H.component i) T))

/-- The position clock of `e:clock`. -/
def Clock.map (c : Clock) (e p : Point) : Point :=
  ⟨(p.position 0 - e.position 0) / (c.vbar * c.r ^ 2),
    fun _ => (p.position 0 - e.position 0 - c.vbar * (p.time - e.time)) / c.r ^ 3,
    fun _ => (p.velocity 0 - c.vbar) / c.r⟩

/-- Pull back the first marginal along the literal finite-horizon occupation queries. -/
def intervalOccupationKernel {a c : ℝ} (σ T : ℝ) (K : MovingFiberKernel (oneDimensionalAxisBox a c) stationary) :
    ProbabilityTheory.Kernel ((oneDimensionalAxisBox a c) × ElapsedTime (ENNReal.ofReal T))
      (Vec 1) :=
  K.firstMarginal.comap (fun q => movingQuery σ (σ + q.2.1) (le_add_of_nonneg_right q.2.2.1.le)
    q.1.1 0
    (by simp)) (by
    apply Measurable.subtype_mk
    fun_prop)

/-- The pulled-back velocity kernel is finite. -/
instance intervalOccupationKernel_finite {a c : ℝ} (σ T : ℝ) (K : MovingFiberKernel (oneDimensionalAxisBox a c)
  stationary) :
    ProbabilityTheory.IsFiniteKernel (intervalOccupationKernel σ T K) := by
  unfold intervalOccupationKernel MovingFiberKernel.firstMarginal
  infer_instance

/-- Normalized active velocity interval. -/
def normalizedActive : Set ℝ := Set.Ioo (-3 / 4) (3 / 4)

/-- Active velocity membership is exactly normalized active velocity membership. -/
theorem Clock.mem_active_iff (c : Clock) (v : ℝ) :
    v ∈ c.active ↔ (v - c.vbar) / c.r ∈ normalizedActive := by
  simp [Clock.active, normalizedActive]
  rw [lt_div_iff₀ c.positive, div_lt_iff₀ c.positive]
  grind

/-- The fixed normalized active interval, with the source's exact endpoints. -/
def clockNormalizedInterval : Interval := ⟨-3 / 4, 3 / 4, by norm_num⟩

/-- The starting state for the normalized killed evolution has normalized transported coordinate
  zero. -/
def clockInitialState (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    EvolutionState (intervalDomain clockNormalizedInterval) (fun _ => 0) 0 :=
  ⟨((fun _ => (e.velocity 0 - c.vbar) / c.r), fun _ => 0), by
    refine ⟨?_, mem_univ _⟩
    rw [mem_movingDomain_iff, sub_zero, intervalDomain, mem_oneDimensionalAxisBox_iff]
    exact (c.mem_active_iff (e.velocity 0)).mp he⟩

/-- The normalized autonomous diffusion, independent of the old time coordinate `z`. -/
def Clock.diffusion (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point) (s y : ℝ) : ℝ :=
  |c.vbar| * a (e.position 0 + c.vbar * c.r ^ 2 * s) (c.vbar + c.r * y) /
    |c.vbar + c.r * y|

/-- The normalized transport drift from `e:clock-coefficients`. -/
def Clock.drift (c : Clock) (y : ℝ) : ℝ := |c.vbar| * y / |c.vbar + c.r * y|

/-- The normalized forward operator in clock field order `(sigma,z,y)`. -/
def Clock.normalizedOperator (c : Clock) (a : ℝ → ℝ → ℝ) (e : Point)
    (h : Point → ℝ) (q : Point) : ℝ :=
  kineticTimeDerivative h q +
    c.diffusion a e q.time (q.velocity 0) * kineticVelocityHessian h q 0 0 +
      c.drift (q.velocity 0) * kineticPositionGradient h q 0

/-- The exact convex diffusion extension from the source proof. -/
def Clock.extendedDiffusion (c : Clock) (lam : ℝ) (a : ℝ → ℝ → ℝ)
    (e : Point) (s y : ℝ) : ℝ :=
  clockCutoff y * c.diffusion a e s y + (1 - clockCutoff y) * lam

/-- The global normalized diffusion on the coefficient carrier. -/
def Clock.extendedCoefficient (c : Clock) (lam : ℝ) (a : ℝ → ℝ → ℝ) (e : Point) :
    CoefficientField 1 := fun s y _ _ => c.extendedDiffusion lam a e s (y 0)

/-- The exact convex derivative to be integrated for the transport extension. -/
def Clock.extendedDriftDerivative (c : Clock) (y : ℝ) : ℝ :=
  clockCutoff y * (c.vbar ^ 2 / (c.vbar + c.r * y) ^ 2) + 1 - clockCutoff y

/-- The exact integral transport extension, normalized to vanish at zero. -/
def Clock.extendedDrift (c : Clock) (y : ℝ) : ℝ :=
  ∫ t in 0..y, c.extendedDriftDerivative t

/-- The global normalized drift on the native vector carrier. -/
def Clock.extendedVectorDrift (c : Clock) : Vec 1 → Vec 1 :=
  fun y _ => c.extendedDrift (y 0)

/-- Realization of the literal globally extended normalized coefficient and drift. -/
def IsClockEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
    (E : StripEvolution clockNormalizedInterval) : Prop :=
  RealizesTerminalEvolution (intervalDomain clockNormalizedInterval) (fun _ => 0)
    (intervalDomain_measurable clockNormalizedInterval)
    (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift E.1 E.2

/-- Uniform denominator bounds in the entire cutoff region. -/
theorem Clock.normalized_abs_bounds (c : Clock) {y : ℝ} (hy : |y| < 1) :
    |c.vbar| / 3 ≤ |c.vbar + c.r * y| ∧
      |c.vbar + c.r * y| ≤ 5 * |c.vbar| / 3 := by
  have hmul : |c.r * y| ≤ c.r := by
    rw [abs_mul, abs_of_pos c.positive]
    exact mul_le_of_le_one_right c.positive.le hy.le
  have hl := abs_sub_abs_le_abs_sub c.vbar (c.vbar + c.r * y)
  have heq : |c.vbar - (c.vbar + c.r * y)| = |c.r * y| := by
    simp
  rw [heq] at hl
  constructor <;> linarith only [hmul, (abs_add_le c.vbar (c.r * y)), hl, c.radius]

/-- The denominator cannot vanish on the cutoff region. -/
theorem Clock.normalized_ne_zero (c : Clock) {y : ℝ} (hy : |y| < 1) :
    c.vbar + c.r * y ≠ 0 := by
  have hb := (c.normalized_abs_bounds hy).1
  have hp := abs_pos.mpr c.nonzero
  grind

/-- Away from the cutoff region it vanishes on a neighborhood, not just at one point. -/
theorem clockCutoff_eventually_zero {y : ℝ} (hy : ¬ |y| < 1) :
    ∀ᶠ t in 𝓝 y, clockCutoff t = 0 := by
  have hh : (7 / 8) < |y| := by linarith
  filter_upwards [((isOpen_lt continuous_const continuous_abs).mem_nhds hh)] with t ht
  apply clockCutoff.zero_of_le_dist
  simpa [sub_zero, clockCutoff] using ht.le

/-- The extended drift derivative is globally smooth. -/
theorem Clock.extendedDriftDerivative_smooth (c : Clock) :
    ContDiff ℝ (⊤ : ℕ∞) c.extendedDriftDerivative := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : |y| < 1
  · exact ((clockCutoff.contDiffAt.mul (contDiffAt_const.div
        ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).pow 2)
        (pow_ne_zero _ (c.normalized_ne_zero hy)))).add contDiffAt_const).sub clockCutoff.contDiffAt
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [clockCutoff_eventually_zero hy] with t ht
    simp [Clock.extendedDriftDerivative, ht, zero_add]

/-- The integrated extension has exactly the constructed derivative at every point. -/
theorem Clock.hasDerivAt_extendedDrift (c : Clock) (y : ℝ) :
    HasDerivAt c.extendedDrift (c.extendedDriftDerivative y) y := by
  have hc := c.extendedDriftDerivative_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The transport extension is globally C-infinity, not merely continuously differentiable. -/
theorem Clock.extendedDrift_smooth (c : Clock) :
    ContDiff ℝ (⊤ : ℕ∞) c.extendedDrift := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (c.hasDerivAt_extendedDrift y).differentiableAt, ?_⟩
  rw [funext (fun y => (c.hasDerivAt_extendedDrift y).deriv)]
  exact c.extendedDriftDerivative_smooth

/-- The centre and cutoff-region velocity have the same strict sign. -/
theorem Clock.normalized_sign (c : Clock) {y : ℝ} (hy : |y| < 1) :
    (0 < c.vbar → 0 < c.vbar + c.r * y) ∧
      (c.vbar < 0 → c.vbar + c.r * y < 0) := by
  have hmul : |c.r * y| ≤ c.r := by
    rw [abs_mul, abs_of_pos c.positive]
    exact mul_le_of_le_one_right c.positive.le hy.le
  constructor
  · intro hv
    have hr := c.radius
    grind
  · intro hv
    have hr := c.radius
    grind

/-- The exact derivative formula of the clock drift on the cutoff region. -/
theorem Clock.hasDerivAt_drift (c : Clock) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt c.drift (c.vbar ^ 2 / (c.vbar + c.r * y) ^ 2) y := by
  have hne := c.normalized_ne_zero hy
  have hs := c.normalized_sign hy
  have ha : HasDerivAt (fun t => c.vbar + c.r * t) c.r y := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id y).const_mul c.r).const_add c.vbar
  have hn : HasDerivAt (fun t => |c.vbar| * t) |c.vbar| y := by
    simpa only [mul_one] using! (hasDerivAt_id y).const_mul |c.vbar|
  rcases lt_or_gt_of_ne c.nonzero with hv | hv
  · have hden := (hasDerivAt_abs_neg (hs.2 hv)).comp y ha
    have hd := hn.div hden (abs_ne_zero.mpr hne)
    convert! hd using 1
    grind
  · have hden := (hasDerivAt_abs_pos (hs.1 hv)).comp y ha
    convert! (hn.div hden (abs_ne_zero.mpr hne)) using 1
    grind

/-- The universal derivative bounds used in case (I). -/
theorem Clock.drift_deriv_bounds (c : Clock) {y : ℝ} (hy : |y| < 1) :
    (9 / 25) ≤ deriv c.drift y ∧ deriv c.drift y ≤ 9 := by
  rw [(c.hasDerivAt_drift hy).deriv]
  have hb := c.normalized_abs_bounds hy
  have hp := sq_pos_of_ne_zero (c.normalized_ne_zero hy)
  have h1 :=
    pow_le_pow_left₀ (abs_pos.mpr (c.normalized_ne_zero hy)).le hb.2 2
  have h2 :=
    pow_le_pow_left₀ (by positivity) hb.1 2
  simp [div_pow, mul_pow] at h1 h2
  constructor
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ hp]
    linarith

/-- The convex extension of the derivative retains the universal source bounds. -/
theorem Clock.extendedDriftDerivative_bounds (c : Clock) (y : ℝ) :
    (9 / 25) ≤ c.extendedDriftDerivative y ∧ c.extendedDriftDerivative y ≤ 9 := by
  by_cases hy : |y| < 1
  · have hb := c.drift_deriv_bounds hy
    rw [(c.hasDerivAt_drift hy).deriv] at hb
    have ht0 : 0 ≤ clockCutoff y := clockCutoff.nonneg
    have ht1 : clockCutoff y ≤ 1 := clockCutoff.le_one
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr hb.1)
    have h2 := mul_nonneg ht0 (sub_nonneg.mpr hb.2)
    simp [Clock.extendedDriftDerivative]
    grind
  · have ht : clockCutoff y = 0 := by
      apply clockCutoff.zero_of_le_dist
      simpa [clockCutoff] using by linarith
    simp [Clock.extendedDriftDerivative, ht]
    norm_num

/-- The derivative of the extension has the universal bounds everywhere. -/
theorem Clock.extendedDrift_deriv_bounds (c : Clock) (y : ℝ) :
    (9 / 25) ≤ deriv c.extendedDrift y ∧ deriv c.extendedDrift y ≤ 9 := by
  rw [(c.hasDerivAt_extendedDrift y).deriv]
  exact c.extendedDriftDerivative_bounds y

theorem euclideanNorm_one (y : Vec 1) : vecEuclideanNorm y = |y 0| := by
  simp [vecEuclideanNorm, vecNormSq, vecDot, ← pow_two, Real.sqrt_sq_eq_abs]

theorem lifted_fderiv (c : Clock) (y w : Vec 1) :
    fderiv ℝ c.extendedVectorDrift y w =
      fun _ => deriv c.extendedDrift (y 0) * w 0 := by
  have hd := (c.hasDerivAt_extendedDrift (y 0)).hasFDerivAt.comp y
    (ContinuousLinearMap.proj 0 : Vec 1 →L[ℝ] ℝ).hasFDerivAt
  have hd' : HasFDerivAt c.extendedVectorDrift
      (ContinuousLinearMap.pi fun _ : Fin 1 =>
        (ContinuousLinearMap.toSpanSingleton ℝ (c.extendedDriftDerivative (y 0))).comp
          (ContinuousLinearMap.proj (0 : Fin 1) : Vec 1 →L[ℝ] ℝ)) y :=
    hasFDerivAt_pi.mpr (fun _ => hd)
  rw [hd'.fderiv, (c.hasDerivAt_extendedDrift (y 0)).deriv]
  ext i
  simp
  ring

/-- Pointwise scalar ellipticity is exactly full-matrix Loewner ellipticity in dimension one. -/
theorem autonomousCoefficient_bounds {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    HasEverywhereLoewnerBounds lam Lam (autonomousCoefficient A.a) := by
  intro t x v
  simp [scalar_smul_identity]
  have heq : autonomousCoefficient A.a t x v =
      Matrix.diagonal (fun _ : Fin 1 => A.a (x 0) (v 0)) :=
    (scalar_diagonal _).symm
  rw [← scalar_diagonal lam, ← scalar_diagonal Lam, heq]
  exact ⟨scalar_matrix_le (A.bounds (x 0) (v 0)).1,
    scalar_matrix_le (A.bounds (x 0) (v 0)).2⟩

/-- Smoothness of the raw diffusion on the source cutoff region. -/
theorem Clock.diffusion_contDiffAt {lam Lam : ℝ} (c : Clock)
    (A : SmoothAutonomous lam Lam) (e : Point) (q : ℝ × ℝ)
    (hq : c.vbar + c.r * q.2 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (c.diffusion A.a e)) q := (contDiffAt_const.mul (A.smooth.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))).contDiffAt).div
    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).abs hq)
    (abs_ne_zero.mpr hq)

/-- The diffusion extension is genuinely smooth, including outside the raw denominator region. -/
theorem Clock.extendedDiffusion_smooth {lam Lam : ℝ} (c : Clock)
    (A : SmoothAutonomous lam Lam) (e : Point) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (c.extendedDiffusion lam A.a e)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hy : |q.2| < 1
  · exact ((clockCutoff.contDiffAt.comp q contDiffAt_snd).mul
      (c.diffusion_contDiffAt A e q (c.normalized_ne_zero hy))).add
      ((contDiffAt_const.sub (clockCutoff.contDiffAt.comp q contDiffAt_snd)).mul
        contDiffAt_const)
  · apply (contDiffAt_const (c := lam)).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.continuousAt.tendsto.eventually (clockCutoff_eventually_zero hy))] with p hp
    simp [Function.uncurry, Clock.extendedDiffusion, hp, one_mul]

/-- The normalized diffusion obeys the source bounds on `|y| < 1`. -/
theorem Clock.diffusion_bounds {lam Lam : ℝ} (c : Clock) (A : SmoothAutonomous lam Lam) (e : Point) (s y : ℝ) (hy : |y| < 1):
    3 * lam / 5 ≤ c.diffusion A.a e s y ∧ c.diffusion A.a e s y ≤ 3 * Lam := by
  have hlam := A.hlam
  have hLam := A.hLam
  have hd := abs_pos.mpr (c.normalized_ne_zero hy)
  have hb := c.normalized_abs_bounds hy
  have ha := A.bounds (e.position 0 + c.vbar * c.r ^ 2 * s) (c.vbar + c.r * y)
  change 3 * lam / 5 ≤ _ / _ ∧ _ / _ ≤ 3 * Lam
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith
  · rw [div_le_iff₀ hd]
    nlinarith

/-- The global diffusion bounds depend only on the original ellipticity constants. -/
theorem Clock.extendedDiffusion_bounds {lam Lam : ℝ} (c : Clock) (A : SmoothAutonomous lam Lam) (e : Point) (s y : ℝ):
    3 * lam / 5 ≤ c.extendedDiffusion lam A.a e s y ∧
      c.extendedDiffusion lam A.a e s y ≤ 3 * Lam := by
  have hlam := A.hlam
  have hLam := A.hLam
  by_cases hy : |y| < 1
  · have hb := c.diffusion_bounds A e s y hy
    have ht0 : 0 ≤ clockCutoff y := clockCutoff.nonneg
    have ht1 : clockCutoff y ≤ 1 := clockCutoff.le_one
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr hb.1)
    have h2 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by
      linarith : 3 * lam / 5 ≤ lam))
    have h3 := mul_nonneg ht0 (sub_nonneg.mpr hb.2)
    have h4 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by
      linarith : lam ≤ 3 * Lam))
    simp [Clock.extendedDiffusion]
    grind
  · have ht : clockCutoff y = 0 := by
      apply clockCutoff.zero_of_le_dist
      simpa [clockCutoff] using by linarith
    simp [Clock.extendedDiffusion, ht]
    grind

/-- The global normalized coefficient satisfies the Section Two coefficient conditions. -/
theorem Clock.extendedCoefficient_sectionTwo {lam Lam : ℝ} (c : Clock) (A : SmoothAutonomous lam Lam) (e : Point):
    IsSectionTwoCoefficient (3 * lam / 5) (3 * Lam) (c.extendedCoefficient lam A.a e) := by
  have hlam := A.hlam
  have hLam := A.hLam
  let E : SmoothAutonomous (3 * lam / 5) (3 * Lam) :=
    ⟨by have := A.hlam; positivity, c.extendedDiffusion lam A.a e, c.extendedDiffusion_smooth A e,
      c.extendedDiffusion_bounds A e⟩
  refine ⟨by positivity, by linarith, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact E.smooth.comp (contDiff_fst.prodMk
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.fst))
  · tauto
  · intro s y
    exact (autonomousCoefficient_bounds E 0 (fun _ => s) y).1
  · intro s y
    exact (autonomousCoefficient_bounds E 0 (fun _ => s) y).2

/-- The literal global clock extensions have case-I structural constants independent of
centre, scale, starting point, and coefficient derivatives. -/
theorem Clock.extended_sourceSetting {lam Lam : ℝ} (c : Clock) (A : SmoothAutonomous lam Lam) (e : Point):
    SourceSetting (3 * lam / 5) (3 * Lam) (9 / 25) 9
      (oneDimensionalAxisBox (-3 / 4) (3 / 4))
      (c.extendedCoefficient lam A.a e) c.extendedVectorDrift := by
  -- The lifted drift is smooth in the native one-dimensional carrier.
  have extendedVectorDrift_smooth : IsSmoothDrift c.extendedVectorDrift := by
    apply contDiff_pi.mpr
    intro i
    exact c.extendedDrift_smooth.comp (contDiff_apply ℝ ℝ 0)
  -- Scalar derivative bounds give the exact Euclidean transport bounds of Section Two.
  refine ⟨c.extendedCoefficient_sectionTwo A e,
    extendedVectorDrift_smooth, by norm_num, by norm_num,
    (by
        constructor
        · have hl : LipschitzWith (9 : NNReal) c.extendedDrift :=
            lipschitzWith_of_nnnorm_deriv_le
              (fun y => (c.hasDerivAt_extendedDrift y).differentiableAt) (fun y => by
                change |deriv c.extendedDrift y| ≤ 9
                have hb := c.extendedDrift_deriv_bounds y
                grind)
          intro y y'
          rw [euclideanNorm_one, euclideanNorm_one]
          exact hl.norm_sub_le (y 0) (y' 0)
        · intro y w hw
          rw [euclideanNorm_one] at hw
          rw [lifted_fderiv]
          simp [vecDot]
          have heq : w 0 * (deriv c.extendedDrift (y 0) * w 0) =
              deriv c.extendedDrift (y 0) := by
            grind
          rw [heq]
          exact (c.extendedDrift_deriv_bounds (y 0)).1), Or.inr ?_⟩
  grind

/-- Existence and uniqueness precede the canonical normalized family. -/
theorem existsUnique_clockEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point):
    ∃! E , IsClockEvolution A c e E := by
  have hlam := A.hlam
  have hLam := A.hLam
  -- The normalized clock setting produces an actual killed evolution through the
  -- full-coefficient existence theorem.
  obtain ⟨E, hE⟩ : ∃ E , IsClockEvolution A c e E := by
    have hs := c.extended_sourceSetting A e
    obtain ⟨hBs, hBsym, hBell⟩ := sectionTwoCoefficient_fullBounds (3 * lam / 5) (3 * Lam)
      (c.extendedCoefficient lam A.a e) hs.1
    obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
      exists_terminalEvolution ⟨by omega, by positivity, by linarith, by norm_num, by norm_num, intervalDomain_admissible clockNormalizedInterval, zeroCurve_piecewiseC1 1, hBs, hBsym, hBell, hs.2.1, hs.2.2.2.2.1.1, hs.2.2.2.2.1.2⟩
    exact ⟨(S, K), hc, hi, he, hcomp⟩
  -- The normalized realization is unique among all genuine realizing pairs.
  exact ⟨E, hE, fun E' hE' => by
      obtain ⟨hS, hK⟩ := terminalEvolution_unique (intervalDomain clockNormalizedInterval)
        (fun _ => 0) (intervalDomain_admissible clockNormalizedInterval)
        (zIndependentCoefficient (c.extendedCoefficient lam A.a e)) c.extendedVectorDrift
        E'.1 E.1 E'.2 E.2 hE' hE
      grind⟩

/-- The actual normalized clock evolution, selected only from its proved unique characterization. -/
def clockEvolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point):
    StripEvolution clockNormalizedInterval :=
  (existsUnique_clockEvolution A c e).exists.choose

/-- The normalized Green carrier measure is obtained from the actual, uniquely realized
  evolution. -/
def clockNativeGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    Measure (GreenCarrier 1) :=
  greenMeasure (clockEvolution A c e).2 0 ⊤ (by simp)
    (Measure.dirac (clockInitialState c e he))

/-- The normalized physical Green measure uses the established elapsed-to-physical coordinate
  map. -/
def clockGreen {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active):
    Measure Point :=
  (clockNativeGreen A c e he).map (elapsedPhysicalPoint 0)

/-- The physical all-time strip on which the clock density is estimated. -/
def densityClockStrip (c : Clock) (e : Point) : Set Point :=
  {z | e.time < z.time ∧ z.velocity 0 ∈ c.active}

end KineticAleksandrovChallenge
