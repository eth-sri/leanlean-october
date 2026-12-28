module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Autonomous.VisitQuadraticSecond
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import HypoellipticAleksandrov.Autonomous.EnlargedActiveGreenMixtureLeAllTime
public import HypoellipticAleksandrov.Decay.Kphysical
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.MeasureTheory.Measure.WithDensityFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import HypoellipticAleksandrov.Autonomous.ClockMapVelocityLine
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal Classical MatrixOrder NNReal

namespace KineticAleksandrovChallenge

/-- The forward operator of the velocity quadratic equals minus twice the coefficient. -/
theorem visitQuadratic_operator (c : Clock) (a : ℝ → ℝ → ℝ) (p : Point) :
    forwardScalarOperator a (fun q => visitQuadratic c (q.velocity 0)) p =
      -2 * a (p.position 0) (p.velocity 0) := by
  rw [capacity_velocity_operator, visitQuadratic_second]
  ring

/-- Bounded smooth physical tests obey the Green identity on actual finite unions. -/
theorem visitUnion_identity_bounded_smooth {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (e : FiniteUnionPole H T) (phi : Point → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) (phi ∘ (KineticPoint.equivProd 1).symm)) (hb : ∃ M , ∀ p, p.velocity 0 ∈ H.carrier →
      |phi p| ≤ M ∧ |forwardScalarOperator A.a phi p| ≤ M):
    phi e.1 = (∫ p, phi p ∂finiteUnionExit A H T e) -
      ∫ p, forwardScalarOperator A.a phi p ∂finiteUnionGreen A H T e := by
  apply strip_identity_bounded_smooth A
    (H.component (finiteUnionPoleIndex H T e)) T (finiteUnionComponentPole H T e) phi hphi
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun p hp => hM p (H.component_subset _ hp)⟩

/-- The genuine active-component quadratic identity, before any visit summation. -/
theorem visitQuadratic_active_identity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (e : FiniteUnionPole (visitActiveUnion c J) T):
    visitQuadratic c (e.1.velocity 0) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂finiteUnionExit A (visitActiveUnion c J) T e) -
      ∫ p, -2 * A.a (p.position 0) (p.velocity 0)
        ∂finiteUnionGreen A (visitActiveUnion c J) T e := by
  have hlam := A.hlam
  have hLam := A.hLam
  -- The source quadratic is uniformly bounded together with its operator on the active union.
  simpa [visitQuadratic_operator] using
    visitUnion_identity_bounded_smooth A (visitActiveUnion c J) T e
      (fun q => visitQuadratic c (q.velocity 0)) ((visitQuadratic_smooth c).comp
      ((contDiff_apply ℝ ℝ 0).comp contDiff_snd.snd))
      (by
          refine ⟨max (9 * c.r ^ 2 / 16) (2 * Lam), ?_⟩
          intro p hp
          constructor
          · rw [abs_of_nonneg (visitQuadratic_nonneg c (subset_closure ((visitActiveUnion_carrier c J).le hp).1))]
            exact (visitQuadratic_le c _).trans (le_max_left _ _)
          · rw [visitQuadratic_operator]
            have ha := A.bounds (p.position 0) (p.velocity 0)
            grind)

/-- One ellipticity constant bounds the genuine full visit count in every bounded outer strip. -/
theorem exists_visitCount_mass_constant {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C , 0 < C ∧
      ∀
        (A : SmoothAutonomous lam Lam) c J s T (_hT : s < T)
        P (_hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier),
        Measure.sum (enlargedVisitEntrance A c J s T P) univ ≤
          ENNReal.ofReal (C * (1 + ((J.hi - J.lo) / 2) / c.r)) := by
  obtain ⟨C, hC, hc⟩ := exists_visit_mass_arithmetic_constant hlam hLam
  refine ⟨C, hC, ?_⟩
  intro A c J s T hT P hP
  apply visit_sum_mass_le_of_partial_mass_le
  intro N
  have hw := sub_pos.mpr J.ordered
  have hr := c.positive
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) (by positivity)).mpr
  -- The actual finite entrance count satisfies the quadratic source estimate.
  exact hc ((J.hi - J.lo) / 2) c.r _ (by positivity) c.positive
    (by
        rw [visit_partial_real_mass _ N univ MeasurableSet.univ]
        -- Summing actual entrance estimates gives the finite quadratic counting inequality.
        have visitQuadratic_partial_mass_bound : let mu := enlargedVisitEntrance A c J s T P
            let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
            let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
            let B := visitBoundary s T (visitActiveInterval c) J
            5 * c.r ^ 2 / 16 * (∑ n ∈ Finset.range N, (mu n univ).toReal) ≤
              9 * c.r ^ 2 / 16 *
                (∑ n ∈ Finset.range N, (((E ∘ₘ mu n).restrict Bᶜ) univ).toReal) +
              2 * Lam * (∑ n ∈ Finset.range N, ((G ∘ₘ mu n) univ).toReal) := by
          -- The genuine per-entrance count inequality follows from the actual quadratic Green identity.
          simpa [Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_le_sum
            (fun n _ => (by
                let mu := enlargedVisitEntrance A c J s T P n
                let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
                let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
                let B := visitBoundary s T (visitActiveInterval c) J
                have hiE := visitQuadratic_integrable_activeExitMixture A c J T mu
                have hi := integral_mono_ae
                  (hiE.restrict (s := Bᶜ))
                  (integrable_const (9 * c.r ^ 2 / 16))
                  (Filter.Eventually.of_forall (fun p => visitQuadratic_le c (p.velocity 0)))
                have hx : (∫ p, visitQuadratic c (p.velocity 0) ∂(E ∘ₘ mu).restrict Bᶜ) ≤
                    9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal := by
                  simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using hi
                have hz : (∫ p, visitQuadratic c (p.velocity 0) ∂(E ∘ₘ mu).restrict B) = 0 :=
                  visitQuadratic_outgoing_integral_zero A c J s T P n
                have hs := integral_add_compl (measurableSet_visitBoundary s T (visitActiveInterval c) J) hiE
                rw [hz, zero_add] at hs
                -- Every actual entrance satisfies the integrated quadratic identity on its active domain.
                have visitQuadratic_entrance_green_identity : (∫ p, visitQuadratic c (p.velocity 0)
                      ∂enlargedVisitEntrance A c J s T P n) =
                      (∫ p, visitQuadratic c (p.velocity 0)
                        ∂(enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ
                          enlargedVisitEntrance A c J s T P n)) +
                      ∫ p, 2 * A.a (p.position 0) (p.velocity 0)
                        ∂(enlargedVisitGreenKernel A (visitActiveUnion c J) T ∘ₘ
                          enlargedVisitEntrance A c J s T P n) := by
                  classical
                  let mu := enlargedVisitEntrance A c J s T P n
                  let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
                  let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
                  let f := fun p : Point => visitQuadratic c (p.velocity 0)
                  let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
                  have hE :=
                    visitQuadratic_integrable_activeExitMixture A c J T mu
                  have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable A _
                  have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
                    rw [Measure.comp_eq_comp_const_apply] at hE
                    simpa using hE.integral_comp
                  have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
                    rw [Measure.comp_eq_comp_const_apply] at hG
                    simpa using hG.integral_comp
                  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) + ∫ q, g q ∂G p := by
                    filter_upwards [enlargedEntrance_ae_activePole A c J s T P hP n]
                      with p ⟨_, hp⟩
                    let ep := enlargedVisitPole (visitActiveUnion c J) T ⟨p, hp⟩
                    have he : E p = finiteUnionExit A (visitActiveUnion c J) T ep := by
                      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
                        finiteUnionExit A (visitActiveUnion c J) T
                          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
                      aesop
                    have hg : G p = finiteUnionGreen A (visitActiveUnion c J) T ep := by
                      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
                        finiteUnionGreen A (visitActiveUnion c J) T
                          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
                      aesop
                    have hh := visitQuadratic_active_identity A c J T ep
                    have hn : (fun q => -2 * A.a (q.position 0) (q.velocity 0)) = -g := by
                      funext q
                      dsimp
                      ring
                    rw [← he, ← hg, hn] at hh
                    change f p = (∫ q, f q ∂E p) - ∫ q, -g q ∂G p at hh
                    rwa [integral_neg, sub_neg_eq_add] at hh
                  rw [integral_congr_ae hp, integral_add hiE hiG]
                  rw [nested_integral_bind mu E E.measurable f hE,
                    nested_integral_bind mu G G.measurable g hG]
                exact (visitQuadratic_entrance_integral_lower A c J s T P n).trans
                  ((visitQuadratic_entrance_green_identity).le.trans
                    (add_le_add (hs.symm.le.trans hx) (visitCoefficient_integral_le A (G ∘ₘ mu)))) : let mu := enlargedVisitEntrance A c J s T P n
                  let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
                  let G := enlargedVisitGreenKernel A (visitActiveUnion c J) T
                  let B := visitBoundary s T (visitActiveInterval c) J
                  5 * c.r ^ 2 / 16 * (mu univ).toReal ≤
                    9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal +
                      2 * Lam * ((G ∘ₘ mu) univ).toReal))
        convert ((visitQuadratic_partial_mass_bound).trans (add_le_add
          (mul_le_mul_of_nonneg_left (visitRetainedExit_partial_real_mass_le_one A c J s T hT P hP N) (by positivity))
          (mul_le_mul_of_nonneg_left (visitActiveGreen_partial_capacity A c J s T hT P hP N) (by linarith)))) using 1 <;> ring)

/-- Every actual enlarged exit occurs strictly after its pole time. -/
theorem enlargedVisitExitKernel_ae_time_gt {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) (p : Point):
    ∀ᵐ q ∂enlargedVisitExitKernel A H T p, p.time < q.time := by
  classical
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit A H T (enlargedVisitPole H T ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have h : ∀ᵐ q ∂finiteUnionExit A H T
        (enlargedVisitPole H T ⟨p, hp⟩), q ∈ finiteUnionExitSet H p.time T := by
      rw [ae_iff]
      exact finiteUnionExit_compl_exit A H p.time T
        (enlargedVisitPole H T ⟨p, hp⟩) le_rfl
    apply h.mono
    intro q hq
    rcases hq with hq | hq
    · exact hq.1 ▸ hp.1
    · exact hq.1
  · simp only [ae_zero, Filter.eventually_bot]

/-- A supported exit mixture stays strictly later than a common lower pole bound. -/
theorem enlargedExitMixture_ae_time_gt_lower {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T L : ℝ) (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, L ≤ p.time):
    ∀ᵐ q ∂(enlargedVisitExitKernel A H T ∘ₘ mu), L < q.time := by
  apply Measure.ae_comp_of_ae_ae
    (isOpen_lt continuous_const continuous_time).measurableSet
  filter_upwards [hmu] with p hp
  exact (enlargedVisitExitKernel_ae_time_gt A H T p).mono
    fun q hq => hp.trans_lt hq

/-- The actual enlarged count is finite for every valid outer-strip initial pole. -/
theorem enlargedVisitStarts_finite_of_outer_pole {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier):
    IsFiniteMeasure (enlargedVisitStarts A c J s T P) := by
  obtain ⟨C, _, hc⟩ := exists_visitCount_mass_constant A.hlam A.hLam
  exact ⟨(hc A c J s T (hP.1.trans_lt hP.2.1) P hP).trans_lt ENNReal.ofReal_lt_top⟩

/-- The core domination statement, including initial poles at the named lower time. -/
theorem coreDominationStatement_holds : CoreDominationStatement := by
  classical
  intro lam Lam hlam hLam A c J s T P hP _hbar _hJ hs
  have := enlargedVisitStarts_finite_of_outer_pole A c J s T P
    ⟨hs, hP⟩
  have hT : s < T := hs.trans_lt hP.1
  have hi := enlargedOuterGreen_core_identity_of_finite_count A c J s T
    hT P ⟨hs, hP⟩
  have hd := enlargedOuterGreen_core_domination_of_finite_count A c J s T
    hT P ⟨hs, hP⟩
  rw [visitOuterGreen_eq_strip A J T P hP] at hi hd
  exact ⟨hi, hd⟩

/-- The source admissible range of the barrier degree `alpha`. -/
def enlargedAdmissibleAlpha (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (alpha : ℝ) : Prop :=
  bellmanAdjointExponent (Lam / lam) - 2 < alpha ∧ alpha < 1

/-- The canonical count with time measured from its starting pole. -/
def visitsFromZero {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point): Measure Point :=
  enlargedVisitStarts A c J P.time (P.time + T) P

/-- A literal bounded outer interval containing both closed velocity intervals. -/
def coreStartOuterInterval (H : Interval) (c : Clock) : Interval where
  lo := min H.lo c.activeInterval.lo - 1
  hi := max H.hi c.activeInterval.hi + 1
  ordered := by
    have hl := min_le_left H.lo c.activeInterval.lo
    have hh := le_max_left H.hi c.activeInterval.hi
    linarith [H.ordered]

/-- The source time bin, with the initial atom grouped into bin zero. -/
def enlargedTimeBin (r s : ℝ) (j : ℕ) : Set ℝ :=
  if j = 0 then Icc s (s + r ^ 2)
  else Ioc (s + j * r ^ 2) (s + (j + 1) * r ^ 2)

/-- A full time-position starting cell, with no velocity restriction. -/
def enlargedStartCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) : Set Point :=
  {p | p.time ∈ enlargedTimeBin c.r s j ∧
    p.position 0 ∈ enlargedPositionCell c.r x k}

/-- The position-resolved visit mass, retaining the source entrance support explicitly. -/
def enlargedPositionVisitMass (nu : Measure Point) (c : Clock) (s x : ℝ)
    (j : ℕ) (k : ℤ) : ℝ :=
  (nu (enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ closure c.entrance})).toReal

/-- The source time count, summed over all positions. -/
def enlargedTimeVisitMass (nu : Measure Point) (c : Clock) (s : ℝ) (j : ℕ) : ℝ :=
  (nu {p | p.time ∈ enlargedTimeBin c.r s j ∧
    p.velocity 0 ∈ closure c.entrance}).toReal

/-- The actual terminal family at time `b`, with the zero-duration initial value included. -/
def enlargedActiveTerminalFamily {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) (p : Point): Measure Point :=
  if p.time = b ∧ p.velocity 0 ∈ (visitActiveUnion c J).carrier then Measure.dirac p
  else (enlargedVisitExitKernel A (visitActiveUnion c J) b p).restrict
    {z | z.time = b}

/-- The first `N` active terminal measures, using actual mixtures against visit starts. -/
def enlargedActiveTerminal {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (N : ℕ) (b : ℝ): Measure Point :=
  ∑ n ∈ Finset.range N,
    (enlargedVisitEntrance A c J s T P n).bind
      (enlargedActiveTerminalFamily A c J b)

/-- Insert the observation time into physical position-velocity coordinates. -/
def enlargedTerminalPoint (b : ℝ) (z : Z) : Point :=
  ⟨b, fun _ => z.1, fun _ => z.2⟩

/-- The source full-space terminal measure in the same physical spacetime coordinates. -/
def enlargedFullSpaceTerminal {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (P : Point) (b : ℝ): Measure Point :=
  (kernelXV (fullSpaceEvolution A) (Real.toNNReal (b - P.time))
    (P.position 0, P.velocity 0)).map (enlargedTerminalPoint b)

/-- Full-space occupation on the elapsed source window, retaining physical spacetime. -/
def enlargedFullSpaceOccupation {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (P : Point) (T : ℝ): Measure Point :=
  ((volume.restrict (Ioc 0 T)) ⊗ₘ
    physicalElapsedKernel (fullSpaceEvolution A)
      (P.position 0, P.velocity 0)).map
        (fun tz => enlargedTerminalPoint (P.time + tz.1) tz.2)

/-- The joint extended density of a finite kernel relative to a sigma-finite reference. -/
def positionKernelDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) (m : Measure Y) [SigmaFinite m] : X → Y → ℝ≥0∞ :=
  fun x y => m.toFinite.rnDeriv m y * k.rnDeriv (Kernel.const X m.toFinite) x y

/-- The actual joint extended density of the all-time active Green kernel. -/
def positionActiveDensity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock): Point → Point → ℝ≥0∞ := by
  letI := density_volume_sigmaFinite
  exact positionKernelDensity (enlargedActiveGreenKernel A c) volume

/-- Integrating the canonical joint density against a physical starting measure. -/
def positionMixtureDensity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point): Point → ℝ≥0∞ :=
  fun z => ∫⁻ e, positionActiveDensity A c e z ∂nu

/-- This chosen kernel density is jointly measurable. -/
theorem measurable_positionKernelDensity {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) (m : Measure Y) [SigmaFinite m] :
    Measurable (fun p : X × Y => positionKernelDensity k m p.1 p.2) :=
  ((Measure.measurable_rnDeriv m.toFinite m).comp measurable_snd).mul
    (Kernel.measurable_rnDeriv k (Kernel.const X m.toFinite))

/-- The active density is jointly measurable in the physical starting and observed points. -/
theorem measurable_positionActiveDensity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock):
    Measurable (fun p : Point × Point =>
      positionActiveDensity A c p.1 p.2) := by
  have := density_volume_sigmaFinite
  exact measurable_positionKernelDensity
    (enlargedActiveGreenKernel A c) volume

/-- The actual density of a finite starting mixture is measurable. -/
theorem measurable_positionMixtureDensity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) [SFinite nu]:
    Measurable (positionMixtureDensity A c nu) := (measurable_positionActiveDensity A c).lintegral_prod_left'

/-- Absolute continuity identifies the joint density with each actual kernel measure. -/
theorem withDensity_positionKernelDensity {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (k : Kernel X Y) [IsFiniteKernel k] (m : Measure Y) [SigmaFinite m]
    (x : X) (hx : k x ≪ m) :
    m.withDensity (positionKernelDensity k m x) = k x := by
  let eta := Kernel.const X m.toFinite
  have hxe : k x ≪ eta x := by
    simpa only [eta, Kernel.const_apply] using
      hx.trans (absolutelyContinuous_toFinite m)
  have hk := Kernel.withDensity_rnDeriv_eq (κ := k) (η := eta) hxe
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv k eta)] at hk
  change m.toFinite.withDensity (k.rnDeriv eta x) = k x at hk
  change m.withDensity (m.toFinite.rnDeriv m * k.rnDeriv eta x) = k x
  rw [withDensity_mul m (Measure.measurable_rnDeriv m.toFinite m)
    (Kernel.measurable_rnDeriv_right k eta x),
    Measure.withDensity_rnDeriv_eq m.toFinite m (toFinite_absolutelyContinuous m)]
  exact hk

/-- The jointly measurable density represents the same canonical active kernel. -/
theorem withDensity_positionActiveDensity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point):
    volume.withDensity (positionActiveDensity A c e) =
      enlargedActiveGreenKernel A c e := by
  have := density_volume_sigmaFinite
  -- The pushforward predecessor supplies absolute continuity of every actual active pole.
  exact withDensity_positionKernelDensity
    (enlargedActiveGreenKernel A c) volume e
    (by
        by_cases he : e.velocity 0 ∈ c.active
        · obtain ⟨C, _, hd⟩ := pushforwardStatement_holds lam Lam A.hlam A.hLam (5 / 4) (by norm_num)
          obtain ⟨G, _, _, hG, _, _⟩ := hd A c e he
          rw [enlargedActiveGreenKernel_apply A c e he, hG]
          exact (withDensity_absolutelyContinuous _ _).trans
            Measure.restrict_le_self.absolutelyContinuous
        · change (if hp : e.velocity 0 ∈ c.active then
            stripGreen A c.activeInterval ⊤ (densityClockPole c e hp)
            else 0) ≪ volume
          simp_all)

/-- Fubini identifies the actual Green mixture with its integrated joint density. -/
theorem withDensity_positionMixtureDensity {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) [SFinite nu]:
    volume.withDensity (positionMixtureDensity A c nu) =
      enlargedActiveGreen A c nu := by
  have := density_volume_sigmaFinite
  ext B hB
  change (volume.withDensity (positionMixtureDensity A c nu)) B =
    (nu.bind (enlargedActiveGreenKernel A c)) B
  rw [withDensity_apply _ hB, Measure.bind_apply hB (Kernel.aemeasurable _)]
  unfold positionMixtureDensity
  rw [← lintegral_lintegral_swap
    (f := positionActiveDensity A c)
    (measurable_positionActiveDensity A c).aemeasurable]
  apply lintegral_congr
  intro e
  rw [← withDensity_apply _ hB, withDensity_positionActiveDensity]

/-- The real representative has exactly the original positive density and power integral. -/
theorem position_density_real {X : Type*} [MeasurableSpace X]
    (m mu : Measure X) [IsFiniteMeasure mu] (F : X → ℝ≥0∞) (hF : Measurable F)
    (hd : m.withDensity F = mu) (q : ℝ) :
    Measurable (fun x => (F x).toReal) ∧ (∀ x, 0 ≤ (F x).toReal) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (F x).toReal) ∧
      (∫⁻ x, ‖(F x).toReal‖ₑ ^ q ∂m) = ∫⁻ x, F x ^ q ∂m := by
  -- A finite measure's positive density is finite almost everywhere.
  have hf := by
    have hi : (∫⁻ x, F x ∂m) ≠ ⊤ := by
      have he : (m.withDensity F) univ = ∫⁻ x, F x ∂m := by
        simp
      rw [← he, hd]
      simp
    exact (ae_lt_top hF hi).mono (fun _ h => h.ne)
  refine ⟨hF.ennreal_toReal, fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [← hd]
    apply withDensity_congr_ae
    exact hf.mono (fun _ h => (ENNReal.ofReal_toReal h).symm)
  · apply lintegral_congr_ae
    filter_upwards [hf] with x hx
    simp_all

/-- Positive powers combine with one additional factor, including zero and infinity. -/
theorem position_rpow_sub_one_mul (x : ℝ≥0∞) (q : ℝ) (hq : 1 ≤ q) :
    x ^ (q - 1) * x = x ^ q := by
  calc
    _ = x ^ (q - 1) * x ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
    _ = x ^ ((q - 1) + 1) :=
      (ENNReal.rpow_add_of_nonneg (q - 1) 1 (by linarith) (by norm_num)).symm
    _ = x ^ q := by rw [sub_add_cancel]

/-- Every source position cell is measurable. -/
theorem measurableSet_enlargedPositionCell (r x : ℝ) (k : ℤ) :
    MeasurableSet (enlargedPositionCell r x k) := measurableSet_Ico

/-- Starting cells are measurable in the physical spacetime carrier. -/
theorem measurableSet_enlargedStartCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) :
    MeasurableSet (enlargedStartCell c s x j k) := by
  -- Every source time bin is measurable.
  have measurableSet_enlargedTimeBin : MeasurableSet (enlargedTimeBin c.r s j) := by
    unfold enlargedTimeBin
    split
    · exact measurableSet_Icc
    · exact measurableSet_Ioc
  exact ((measurableSet_enlargedTimeBin).preimage continuous_time.measurable).inter
      ((measurableSet_enlargedPositionCell c.r x k).preimage
        ((continuous_apply 0).comp continuous_position).measurable)

/-- Distinct half-open position cells are disjoint. -/
theorem enlargedPositionCell_disjoint (r x : ℝ) (hr : 0 < r) :
    Pairwise (fun k l => Disjoint (enlargedPositionCell r x k) (enlargedPositionCell r x l)) := by
  intro k l hkl
  wlog hlt : k < l generalizing k l
  · grind
  apply disjoint_left.mpr
  intro y hk hl
  have hc : k + 1 ≤ (l : ℝ) := by exact_mod_cast hlt
  nlinarith only [hk.2, hl.1, hc, (pow_pos hr 3).le]

/-- Each time bin lies between its two literal grid endpoints. -/
theorem enlargedTimeBin_bounds (r s t : ℝ) (j : ℕ)
    (ht : t ∈ enlargedTimeBin r s j) :
    s + j * r ^ 2 ≤ t ∧ t ≤ s + (j + 1) * r ^ 2 := by
  by_cases hj : j = 0
  · aesop
  · have ht' : s + j * r ^ 2 < t ∧
        t ≤ s + (j + 1) * r ^ 2 := by
      simpa [enlargedTimeBin, hj] using ht
    grind

/-- A later noninitial bin excludes its lower time endpoint. -/
theorem enlargedTimeBin_lower_strict (r s t : ℝ) (j : ℕ) (hj : j ≠ 0)
    (ht : t ∈ enlargedTimeBin r s j) : s + j * r ^ 2 < t := by
  have ht' : s + j * r ^ 2 < t ∧
      t ≤ s + (j + 1) * r ^ 2 := by
    simpa [enlargedTimeBin, hj] using ht
  exact ht'.1

/-- Distinct time bins are disjoint, including the initial atom convention. -/
theorem enlargedTimeBin_disjoint (r s : ℝ):
    Pairwise (fun i j => Disjoint (enlargedTimeBin r s i) (enlargedTimeBin r s j)) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · grind
  apply disjoint_left.mpr
  intro t hi hj
  have hc : i + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
  nlinarith only [(enlargedTimeBin_bounds r s t i hi).2, (enlargedTimeBin_lower_strict r s t j (by omega) hj), hc]

/-- The two-index source cells form a pairwise disjoint grid. -/
theorem enlargedStartCell_pairwiseDisjoint (c : Clock) (s x : ℝ) :
    Pairwise (fun a b : ℕ × ℤ =>
      Disjoint (enlargedStartCell c s x a.1 a.2) (enlargedStartCell c s x b.1 b.2)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro p ha hb
  by_cases ht : a.1 = b.1
  · have hk : a.2 ≠ b.2 := by
      grind
    exact disjoint_left.mp (enlargedPositionCell_disjoint c.r x c.positive hk) ha.2 hb.2
  · exact disjoint_left.mp (enlargedTimeBin_disjoint c.r s ht) ha.1 hb.1

/-- The half-open position grid covers every real position. -/
theorem enlargedPositionCell_covers (r x y : ℝ) (hr : 0 < r) :
    ∃ k , y ∈ enlargedPositionCell r x k := by
  let u := (y - x) / r ^ 3
  refine ⟨⌊u⌋, ?_⟩
  have hr3 : 0 < r ^ 3 := pow_pos hr _
  have hl := (le_div_iff₀ hr3).mp (Int.floor_le u)
  have hu := (div_lt_iff₀ hr3).mp (Int.lt_floor_add_one u)
  constructor <;> linarith

/-- The time-position grid covers all starting points on and after its time origin. -/
theorem enlargedStartCell_iUnion (c : Clock) (s x : ℝ) :
    (⋃ a : ℕ × ℤ, enlargedStartCell c s x a.1 a.2) = {p | s ≤ p.time} := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp hp
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg c.r))).trans (enlargedTimeBin_bounds c.r s p.time a.1 ha.1).1
  · intro hp
    -- The source time bins cover precisely the half line from their time origin.
    obtain ⟨j, hj⟩ : ∃ j , p.time ∈ enlargedTimeBin c.r s j := by
      have hr2 := sq_pos_of_pos c.positive
      have hex : ∃ n : ℕ, p.time ≤ s + (n + 1) * c.r ^ 2 := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((p.time - s) / c.r ^ 2)
        refine ⟨n, ?_⟩
        have h := (div_lt_iff₀ hr2).mp hn
        linarith
      let j := Nat.find hex
      have hu : p.time ≤ s + ((j : ℝ) + 1) * c.r ^ 2 := Nat.find_spec hex
      refine ⟨j, ?_⟩
      by_cases hj : j = 0
      · simpa [hj] using ⟨hp, by simp_all⟩
      · have hn := Nat.find_min hex (Nat.pred_lt hj)
        have hc : j.pred + 1 = (j : ℝ) := by exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj)).symm.symm
        have hl : s + j * c.r ^ 2 < p.time := by
          nlinarith
        simpa [enlargedTimeBin, hj] using ⟨hl, hu⟩
    obtain ⟨k, hk⟩ := enlargedPositionCell_covers c.r x (p.position 0) c.positive
    exact mem_iUnion.mpr ⟨(j, k), hj, hk⟩

/-- A positive starting measure after the origin is the sum of its cell restrictions. -/
theorem enlargedStartCell_measure_sum (nu : Measure Point) (c : Clock) (s x : ℝ)
    (hnu : ∀ᵐ e ∂nu, s ≤ e.time) :
    nu = Measure.sum (fun a : ℕ × ℤ => nu.restrict (enlargedStartCell c s x a.1 a.2)) := by
  have he : nu.restrict (⋃ a : ℕ × ℤ, enlargedStartCell c s x a.1 a.2) = nu := by
    rw [enlargedStartCell_iUnion]
    exact Measure.restrict_eq_self_of_ae_mem hnu
  exact he.symm.trans (Measure.restrict_iUnion (enlargedStartCell_pairwiseDisjoint c s x)
    (fun a => measurableSet_enlargedStartCell c s x a.1 a.2))

/-- Power sums of the start-cell masses are controlled by the total mass and a uniform cell bound. -/
theorem enlargedStartCell_power_sum_le (nu : Measure Point) (c : Clock) (s x q : ℝ)
    (hq : 1 ≤ q) (hnu : ∀ᵐ e ∂nu, s ≤ e.time) (M : ℝ≥0∞)
    (hM : ∀ a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ≤ M) :
    (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2) ^ q) ≤ nu univ * M ^ (q - 1) := by
  have hs : (∑' a : ℕ × ℤ, nu (enlargedStartCell c s x a.1 a.2)) = nu univ := by
    have h := congrArg (fun m : Measure Point => m univ)
      (enlargedStartCell_measure_sum nu c s x hnu)
    simpa only [Measure.sum_apply _ MeasurableSet.univ, Measure.restrict_apply_univ] using h.symm
  rw [← hs, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← position_rpow_sub_one_mul _ q hq, mul_comm]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (hM a) (sub_nonneg.mpr hq)) _

/-- The output cell includes precisely the active velocity interval. -/
def enlargedOutputCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) : Set Point :=
  enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ c.active}

/-- The positive extended Lq norm, before converting a finite density to real values. -/
def positionPositiveNorm {X : Type*} [MeasurableSpace X]
    (m : Measure X) (q : ℝ) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ q ∂m) ^ (1 / q)

/-- The elapsed tail used on output bin `i` after source bin `j`. -/
def positionOverlapDelay (i j : ℕ) : ℝ := max (i - j - 1) 0

/-- The literal exponential delay and finite-speed position overlap kernel. -/
def positionOverlapWeight (c₀ : ℝ) (i j : ℕ) (ell k : ℤ) : ℝ≥0∞ :=
  if j ≤ i ∧ |((ell - k : ℤ) : ℝ)| ≤ 5 * (i - j + 1) then
    ENNReal.ofReal (Real.exp (-c₀ * positionOverlapDelay i j)) else 0

/-- A product exponential majorant on the literal two-index lattice. -/
def positionYoungKernel (d : ℝ) (z : ℤ × ℤ) : ℝ :=
  Real.exp (-d * |(z.1 : ℝ)|) * Real.exp (-d * |(z.2 : ℝ)|)

/-- Positive real powers commute with arbitrary indexed suprema in ENNReal. -/
theorem position_rpow_iSup {ι : Sort*} (a : ι → ℝ≥0∞) (q : ℝ) (hq : 0 < q) :
    (⨆ i, a i) ^ q = ⨆ i, a i ^ q :=
  Monotone.map_iSup_of_continuousAt (ENNReal.continuous_rpow_const ).continuousAt
    (fun _ _ h => ENNReal.rpow_le_rpow h hq.le)
    (ENNReal.zero_rpow_of_pos hq)

/-- Countably many positive densities obey Minkowski without an integrability side premise. -/
theorem positionPositiveNorm_tsum {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (m : Measure X) (q : ℝ) (hq : 1 ≤ q) (f : ι → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    positionPositiveNorm m q (fun x => ∑' i, f i x) ≤
      ∑' i, positionPositiveNorm m q (f i) := by
  classical
  have hq0 : 0 < q := by linarith
  have hm (S : Finset ι) :=
    (Finset.measurable_sum S (fun i _ => hf i)).pow_const q
  have hd : Directed (· ≤ ·) (fun S => fun x => (∑ i ∈ S, f i x) ^ q) := by
    intro S T
    refine ⟨S ∪ T, ?_, ?_⟩
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left (fun _ _ _ => zero_le)) hq0.le
    · intro x
      exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right (fun _ _ _ => zero_le)) hq0.le
  have he : positionPositiveNorm m q (fun x => ∑' i, f i x) =
      ⨆ S , positionPositiveNorm m q (fun x => ∑ i ∈ S, f i x) := by
    unfold positionPositiveNorm
    simp_rw [ENNReal.tsum_eq_iSup_sum, position_rpow_iSup _ q hq0]
    rw [lintegral_iSup_directed_of_measurable hm hd,
      position_rpow_iSup _ (1 / q) (one_div_pos.mpr hq0)]
  rw [he]
  -- The extended positive Lq norm satisfies the finite-sum triangle inequality.
  refine iSup_le (fun S => ((by
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, positionPositiveNorm,
          ENNReal.zero_rpow_of_pos (by linarith), lintegral_zero,
          ENNReal.zero_rpow_of_pos (one_div_pos.mpr (by linarith)), le_refl]
      | @insert i S hi ih =>
        simp_rw [Finset.sum_insert hi]
        -- The extended positive Lq norm satisfies the finite triangle inequality.
        exact (ENNReal.lintegral_Lp_add_le (hf i).aemeasurable (Finset.measurable_sum S fun j x => hf j).aemeasurable hq).trans (add_le_add le_rfl ih) : positionPositiveNorm m q (fun x => ∑ i ∈ S, f i x) ≤
          ∑ i ∈ S, positionPositiveNorm m q (f i))).trans ?_)
  exact ENNReal.sum_le_tsum S

/-- The actual positive mixture density decomposes into the same source-cell mixtures. -/
theorem positionMixtureDensity_sum_cells {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) (s x : ℝ) (hnu : ∀ᵐ e ∂nu, s ≤ e.time):
    positionMixtureDensity A c nu =
      fun z => ∑' a : ℕ × ℤ, positionMixtureDensity A c
        (nu.restrict (enlargedStartCell c s x a.1 a.2)) z := by
  calc
    _ = positionMixtureDensity A c
        (Measure.sum (fun a : ℕ × ℤ => nu.restrict
          (enlargedStartCell c s x a.1 a.2))) :=
      congrArg (positionMixtureDensity A c)
        (enlargedStartCell_measure_sum nu c s x hnu)
    _ = _ := by
      funext z
      exact lintegral_sum_measure _ _

/-- Holder bounds the q-power of a finite positive integral by its mass and power integral. -/
theorem position_integral_rpow_le {X : Type*} [MeasurableSpace X]
    (nu : Measure X) (f : X → ℝ≥0∞) (hf : Measurable f) (q : ℝ) (hq : 1 < q) :
    (∫⁻ x, f x ∂nu) ^ q ≤ (nu Set.univ) ^ (q - 1) * ∫⁻ x, f x ^ q ∂nu := by
  have hc : q.HolderConjugate (q / (q - 1)) := Real.holderConjugate_iff.mpr
    ⟨hq, by field_simp; ring⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq nu hc hf.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have he : q / (q / (q - 1)) = q - 1 := by
    field_simp
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    one_mul] at h
  apply (ENNReal.rpow_le_rpow h (by linarith)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
    one_div_mul_cancel (by linarith : q ≠ 0), ENNReal.rpow_one,
    ← ENNReal.rpow_mul, div_mul_eq_mul_div, one_mul, he, mul_comm]

/-- A positive mixture inherits a uniform pole bound, with its total starting mass. -/
theorem positionPositiveNorm_mixture_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (nu : Measure X) [IsFiniteMeasure nu] (m : Measure Y) [SFinite m]
    (F : X → Y → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (q : ℝ) (hq : 1 < q) (K : ℝ≥0∞)
    (hK : ∀ᵐ x ∂nu, positionPositiveNorm m q (F x) ≤ K) :
    positionPositiveNorm m q (fun y => ∫⁻ x, F x y ∂nu) ≤ nu univ * K := by
  have hpow : ∀ᵐ x ∂nu, (∫⁻ y, F x y ^ q ∂m) ≤ K ^ q := by
    filter_upwards [hK] with x hx
    have h := ENNReal.rpow_le_rpow hx (by linarith)
    simpa only [positionPositiveNorm, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by linarith : q ≠ 0), ENNReal.rpow_one] using h
  have hi : (∫⁻ y, (∫⁻ x, F x y ∂nu) ^ q ∂m) ≤ (nu univ * K) ^ q := by
    calc
      _ ≤ ∫⁻ y, (nu univ) ^ (q - 1) * (∫⁻ x, F x y ^ q ∂nu) ∂m := by
        apply lintegral_mono
        intro y
        exact position_integral_rpow_le nu _ (hF.comp (measurable_id.prodMk measurable_const))
          q hq
      _ = (nu univ) ^ (q - 1) * ∫⁻ x, ∫⁻ y, F x y ^ q ∂m ∂nu := by
        have hm : Measurable (fun y => ∫⁻ x, F x y ^ q ∂nu) :=
          (hF.pow_const q).lintegral_prod_left'
        rw [lintegral_const_mul _ hm]
        exact congrArg (fun t => nu univ ^ (q - 1) * t)
          (lintegral_lintegral_swap
             (hF.pow_const q).aemeasurable).symm
      _ ≤ (nu univ) ^ (q - 1) * (nu univ * K ^ q) := by
        gcongr
        simpa [mul_comm] using lintegral_mono_ae hpow
      _ = (nu univ * K) ^ q := by
        rw [← mul_assoc, position_rpow_sub_one_mul _ q hq.le,
          ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
  apply (ENNReal.rpow_le_rpow hi (one_div_nonneg.mpr (by linarith))).trans_eq
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]

end KineticAleksandrovChallenge
