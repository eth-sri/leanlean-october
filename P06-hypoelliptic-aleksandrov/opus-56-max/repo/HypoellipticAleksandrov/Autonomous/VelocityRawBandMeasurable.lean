module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Evolution.SliceHessianCompVecNormSqSub
public import HypoellipticAleksandrov.Evolution.PastGluedFunctionEq
public import HypoellipticAleksandrov.TimeVelocity.IsStripGreen
public import HypoellipticAleksandrov.Autonomous.DensityClockStrip
public import HypoellipticAleksandrov.Decay.Kphysical
public import HypoellipticAleksandrov.Autonomous.FiniteIntervalUnionMemComponentIndex
public import HypoellipticAleksandrov.Decay.Deriv2IntervalHeatSpace
public import HypoellipticAleksandrov.Autonomous.EnlargedIsDensityOn
public import HypoellipticAleksandrov.Autonomous.EnlargedPositionVisitMassEqStartCellMass
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import HypoellipticAleksandrov.Autonomous.DensityLocalNormLe
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Constructions
public import HypoellipticAleksandrov.Autonomous.FiniteUnionPointRestartPolesComponent
public import HypoellipticAleksandrov.Autonomous.EnlargedActiveGreenMixtureLeAllTime
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import HypoellipticAleksandrov.Holder.IsComparable
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Basic.Real.Basic
public import HypoellipticAleksandrov.Autonomous.VisitQuadraticSecond
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Analysis.SpecificLimits.Basic
public import HypoellipticAleksandrov.Evolution.KineticAffineScalingPointPointInv
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Evolution.AdmissibleOfLocalised
public import HypoellipticAleksandrov.Occupation.ElapsedQuery
public import HypoellipticAleksandrov.Reconstruction.BoundedSourceTestSupport
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import HypoellipticAleksandrov.Decay.RetentionProfile
public import HypoellipticAleksandrov.Autonomous.StripExitEarlyFaceOfRealization

@[expose] public section
noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal MatrixOrder Topology Classical BigOperators CompactlySupported ProbabilityTheory

namespace KineticAleksandrovChallenge

/-- Cell masses in the source position-visits theorem are the actual starting masses. -/
theorem enlargedVisit_power_sum_eq (nu : Measure Point) [IsFiniteMeasure nu]
    (c : Clock) (s q : ℝ) (hq : 0 < q)
    (hnu : ∀ᵐ p ∂nu, p.velocity 0 ∈ closure c.entrance) :
    (∑' a : ℕ × ℤ, nu (enlargedStartCell c s 0 a.1 a.2) ^ q) =
      ∑' j , ∑' k , ENNReal.ofReal (enlargedPositionVisitMass nu c s 0 j k ^ q) := by
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro j
  apply tsum_congr
  intro k
  rw [enlargedPositionVisitMass_eq_startCellMass nu c s 0 j k hnu]
  unfold enlargedStartCellMass
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Position visits: the q-independent counts and the q-dependent power-sum estimate. -/
def PositionVisitsStatement : Prop :=
  ∀
    lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam) alpha,
    enlargedAdmissibleAlpha lam Lam hlam hLam alpha →
    (∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
      J T P,
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance →
      ∀ j ,
        enlargedTimeVisitMass (visitsFromZero A c J T P) c P.time j ≤
          C * (1 + j) ^ (-1 / 2 : ℝ) ∧
        ∀ k ,
          enlargedPositionVisitMass (visitsFromZero A c J T P) c P.time 0 j k ≤
            C * (1 + j) ^ (-(2 - alpha) / 2)) ∧
    (∀ q , (1 < q ∧ q < 3 / 2) →
      ∃ C , 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c
        J R T P,
        0 < R → 0 < T → T ≤ R ^ 2 → |c.vbar| = 2 * c.r →
        closure c.active ⊆ J.carrier →
        P.velocity 0 ∈ closure c.entrance →
        (∑' j , ∑' k , ENNReal.ofReal
          (enlargedPositionVisitMass (visitsFromZero A c J T P)
            c P.time 0 j k ^ q)) ≤
          ENNReal.ofReal (C * (1 + R / c.r) ^ (1 - (2 - alpha) * (q - 1))))

/-- The literal position-velocity box of the source. -/
def box (A0 r Y : ℝ) : Set Z := {z | |z.1-Y| ≤ A0*r^3 ∧ |z.2| ≤ A0*r}

/-- The canonical counting measure has the same time and entrance support as its pieces. -/
theorem enlargedVisitStarts_ae_support {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T):
    ∀ᵐ p ∂enlargedVisitStarts A c J s T P,
      s ≤ p.time ∧ p.time < T ∧ p.velocity 0 ∈ closure c.entrance :=
  Measure.ae_sum_iff.mpr (enlargedVisitEntrance_ae_support A c J s T P hs hT)

/-- The preliminary comparison constant is chosen before the coefficient and solution. -/
def SmoothAutonomousP6Statement (lam Lam : ℝ) : Prop :=
  ∃ C_A : ℝ, 0 < C_A ∧ ∀ (A : SmoothAutonomous lam Lam)
    (O : Set Point) (_hO : IsOpen O) (u : Point → ℝ),
    IsKineticC112On u O →
    (∀ᵐ p ∂volume.restrict O, autonomousScalarOperator A.a u p = 0) →
    IsAdmissibleSolution (autonomousCoefficient A.a) O 6 C_A u

/-- An explicit ellipticity-only constant for the enlarged-strip visit count. -/
def enlargedVisitMassConstant (lam Lam : ℝ) : ℝ :=
  9 / 5 + 16 / 5 * (128 * Lam / lam * Real.sqrt (2 * Lam))

/-- The closed entrance interval lies strictly inside the active interval. -/
theorem enlarged_closedEntrance_subset_active (c : Clock) :
    closure c.entrance ⊆ c.active := by
  intro v hv
  rw [Clock.entrance, closure_Ioo (by linarith [c.positive])] at hv
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- At the horizon, the actual terminal mixture is precisely the restricted exit mixture. -/
theorem enlargedActiveTerminal_bind_eq_restrict {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (mu : Measure Point) (ht : ∀ᵐ p ∂mu, p.time < T):
    mu.bind (enlargedActiveTerminalFamily A c J T) =
      (enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ mu).restrict
        {q | q.time = T} := by
  classical
  let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
  let S : Set Point := {q | q.time = T}
  have hS : MeasurableSet S := (isClosed_eq continuous_time continuous_const).measurableSet
  have he : enlargedActiveTerminalFamily A c J T =ᵐ[mu]
      fun p => (E p).restrict S := by
    filter_upwards [ht] with p hp
    unfold enlargedActiveTerminalFamily
    grind
  rw [Measure.bind_congr_right he]
  ext B hB
  rw [Measure.bind_apply hB (Measure.measurable_of_measurable_coe _ fun B hB => by
      simp_rw [Measure.restrict_apply hB]
      exact E.measurable_coe (hB.inter hS)).aemeasurable, Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hS) E.aemeasurable]
  simp_all

/-- Terminal mixtures at the observation horizon are finite for each finite entrance. -/
theorem enlarged_terminalPiece_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T) (n : ℕ):
    IsFiniteMeasure ((enlargedVisitEntrance A c J s T P n).bind
      (enlargedActiveTerminalFamily A c J T)) := by
  rw [enlargedActiveTerminal_bind_eq_restrict A c J T _
    ((enlargedVisitEntrance_ae_support A c J s T P hs hT n).mono
      fun _ hp => hp.2.1)]
  infer_instance

/-- Literal finite-piece active domination in the source open physical observation strip. -/
theorem enlarged_piece_domination {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ):
    let gamma := enlargedVisitEntrance A c J s T P
    let GA := enlargedVisitGreenKernel A (visitActiveUnion c J) T
    let EA := enlargedVisitExitKernel A (visitActiveUnion c J) T
    let GO := enlargedVisitGreenKernel A J.toFiniteUnion T
    let outer := finiteUnionExitSet J.toFiniteUnion s T
    (∑ n ∈ Finset.range N, ((EA ∘ₘ gamma n).restrict outer)) univ ≤ 1 ∧
      (∑ n ∈ Finset.range N, GA ∘ₘ gamma n) ≤
        (GO P).restrict {p | p.velocity 0 ∈ c.active} := by
  classical
  let gamma := enlargedVisitEntrance A c J s T P
  let GA := enlargedVisitGreenKernel A (visitActiveUnion c J) T
  let GW := enlargedVisitGreenKernel A (visitWaitingUnion c J) T
  let GO := enlargedVisitGreenKernel A J.toFiniteUnion T
  let EA := enlargedVisitExitKernel A (visitActiveUnion c J) T
  let EW := enlargedVisitExitKernel A (visitWaitingUnion c J) T
  let EO := enlargedVisitExitKernel A J.toFiniteUnion T
  let beta := enlargedVisitOutgoing A c J s T P
  let outer := finiteUnionExitSet J.toFiniteUnion s T
  have hT := hP.1.trans_lt hP.2.1
  have hGle : (∑ n ∈ Finset.range N, GA ∘ₘ gamma n) ≤ GO P := by
    rw [enlargedAlternating_green A c J s T hT P hP N]
    calc
      _ ≤ ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) :=
        Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (Measure.zero_le _))
      _ ≤ _ := (le_add_of_nonneg_left (Measure.zero_le _)).trans
        (le_add_of_nonneg_right (Measure.zero_le _))
  have hEle : (∑ n ∈ Finset.range N, (EA ∘ₘ gamma n).restrict outer) ≤ EO P := by
    -- The actual exit kernels satisfy the source's finite alternating identity.
    have enlargedAlternating_exit : let EA := enlargedVisitExitKernel A (visitActiveUnion c J) T
        let EW := enlargedVisitExitKernel A (visitWaitingUnion c J) T
        let EO := enlargedVisitExitKernel A J.toFiniteUnion T
        let gamma := enlargedVisitEntrance A c J s T P
        let beta := enlargedVisitOutgoing A c J s T P
        let outer := finiteUnionExitSet J.toFiniteUnion s T
        EO P = visitInitialExit P (visitEntranceInterval c) outer EW +
          ∑ n ∈ Finset.range N,
            ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) +
              EO ∘ₘ gamma N := by
      apply alternating_exit_of_nested_splitting
      · exact (enlargedInitial_nested A c J s T hT P hP).2
      · intro n
        exact (enlargedEntrance_nested A c J s T hT P hP n).2
      · intro n
        exact (enlargedOutgoing_nested A c J s T hT P n).2
    rw [enlargedAlternating_exit]
    calc
      _ ≤ ∑ n ∈ Finset.range N,
          ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) :=
        Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (Measure.zero_le _))
      _ ≤ _ := (le_add_of_nonneg_left (Measure.zero_le _)).trans
        (le_add_of_nonneg_right (Measure.zero_le _))
  have hmass : EO P univ = 1 := by
    have hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion T :=
      ⟨hP.2.1, by simpa [Interval.toFiniteUnion_carrier] using hP.2.2⟩
    change (if h : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then
      finiteUnionExit A J.toFiniteUnion T
        (enlargedVisitPole _ T ⟨P, h⟩) else 0) univ = 1
    simp_all
  refine ⟨(hEle univ).trans_eq hmass, ?_⟩
  have hs : ∀ᵐ p ∂(∑ n ∈ Finset.range N, GA ∘ₘ gamma n), p.velocity 0 ∈ c.active := by
    apply ae_finsetSum_measure_iff.mpr
    intro n _
    -- Actual active Green mixtures are supported in the open active velocity interval.
    classical
    apply Measure.ae_comp_of_ae_ae
      (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
    apply Filter.Eventually.of_forall
    intro p
    change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
      finiteUnionGreen A (visitActiveUnion c J) T
        (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
    split
    · rename_i hp
      exact (visitUnionGreen_ae_velocity A (visitActiveUnion c J) T
        (enlargedVisitPole _ T ⟨p, hp⟩)).mono fun q hq =>
          ((visitActiveUnion_carrier c J).le hq).1
    · simp
  have hrestrict := Measure.restrict_mono (subset_refl {p | p.velocity 0 ∈ c.active})
    hGle
  have hr : (∑ n ∈ Finset.range N, GA ∘ₘ gamma n).restrict
      {p | p.velocity 0 ∈ c.active} = ∑ n ∈ Finset.range N, GA ∘ₘ gamma n :=
    Measure.restrict_eq_self_of_ae_mem hs
  rwa [hr] at hrestrict

/-- The canonical pair realizes precisely the autonomous operator on the whole space. -/
theorem fullSpaceEvolution_spec {lam Lam : ℝ} (A : SmoothAutonomous lam Lam):
    IsFullSpaceEvolution A (fullSpaceEvolution A) :=
  (existsUnique_fullSpaceEvolution A).exists.choose_spec

/-- Every stationary velocity interval is contained in the full velocity domain. -/
theorem strip_subset_fullspace (H : Interval) (t : ℝ) :
    movingDomain (intervalDomain H) (fun _ => 0) t ⊆
      movingDomain autonomousWholeDomain (fun _ => 0) t := by
  change _ ⊆ movingDomain (wholeSpace 1) (fun _ => 0) t
  rw [movingDomain_wholeSpace]
  exact subset_univ _

/-- The full-space occupation has the literal iterated physical kernel action. -/
theorem enlargedFullSpaceOccupation_lintegral {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (P : Point) (T : ℝ) (F : Point → ℝ≥0∞) (hF : Measurable F):
    (∫⁻ p, F p ∂enlargedFullSpaceOccupation A P T) =
      ∫⁻ t in Ioc 0 T, ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
        ∂kernelXV (fullSpaceEvolution A) (Real.toNNReal t)
          (P.position 0, P.velocity 0) := by
  have hm : Measurable (fun tz : ℝ × Z => enlargedTerminalPoint (P.time + tz.1) tz.2) := by
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add measurable_fst).prodMk
        ((measurable_pi_iff.mpr (fun _ => measurable_fst.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_snd))))
  unfold enlargedFullSpaceOccupation
  rw [lintegral_map hF hm]
  exact Measure.lintegral_compProd (hF.comp hm)

/-- Full-space state membership has no spatial restriction. -/
theorem autonomous_stateSet (t : ℝ) :
    evolutionStateSet autonomousWholeDomain (fun _ => 0) t = univ := by
  change movingDomain (wholeSpace 1) (fun _ => 0) t ×ˢ univ = univ
  rw [movingDomain_wholeSpace, univ_prod_univ]

/-- An ordered query after translating both times by the same amount. -/
def autonomousQueryShift (h : ℝ)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) :
    EvolutionQuery autonomousWholeDomain (fun _ => 0) :=
  ⟨(q.1.1 + h, q.1.2.1 + h, q.1.2.2),
    by linarith [q.2.1], by rw [autonomous_stateSet]; trivial⟩

/-- Translate time while keeping physical position and velocity fixed. -/
def autonomousTimeShift (h : ℝ) (p : KineticPoint 1) : KineticPoint 1 :=
  ⟨p.time + h, p.position, p.velocity⟩

/-- The forward autonomous operator commutes with time translation. -/
theorem autonomous_operator_timeShift (a : ℝ → ℝ → ℝ) (h : ℝ)
    (u : KineticPoint 1 → ℝ) (p : KineticPoint 1) :
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1)
      (fun q => u (autonomousTimeShift h q)) p =
    transportedForwardOperator (evolutionCoefficient a) (identityDrift 1) u
      (autonomousTimeShift h p) := by
  rw [transportedForwardOperator_apply]
  have ht : kineticTimeDerivative (fun q => u (autonomousTimeShift h q)) p =
      kineticTimeDerivative u (autonomousTimeShift h p) :=
    deriv_comp_add_const (fun r => u ⟨r, p.position, p.velocity⟩) h p.time
  rw [ht]
  rfl

/-- Time translation leaves the entire full-space terminal measure unchanged. -/
theorem fullspace_kernel_timeShift {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (E : FullSpaceEvolution) (hE : IsFullSpaceEvolution A E) (h : ℝ)
    (q : EvolutionQuery autonomousWholeDomain (fun _ => 0)) :
    E.2.master (autonomousQueryShift h q) = E.2.master q := by
  have : IsFiniteMeasure (E.2.master q) :=
    ⟨(E.2.mass_le_one q).trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (E.2.master (autonomousQueryShift h q)) :=
    ⟨(E.2.mass_le_one _).trans_lt ENNReal.one_lt_top⟩
  apply measure_eq_of_smooth_integral_eq isOpen_univ (by simp) (by simp)
  intro φ hφ hφc _hφU hφr
  let F := smoothTestDatum φ hφ hφr
  have hF (τ : ℝ) :
      IsSmoothCompactTerminalDatum autonomousWholeDomain (fun _ => 0) τ F :=
    ⟨hφ, hφc, by rw [autonomous_stateSet]; exact subset_univ _⟩
  obtain ⟨u, hu, hru, _⟩ := hE.1 (q.1.2.1 + h) F (hF _)
  obtain ⟨v, hv, hrv, hvuniq⟩ := hE.1 q.1.2.1 F (hF _)
  have hp : (⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩ : KineticPoint 1) ∈
      evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) q.1.2.1 :=
    ⟨q.2.1, subset_closure q.2.2.1⟩
  -- Time translation carries an actual full-space terminal solution to an actual solution.
  have fullspace_classical_timeShift : IsClassicalTerminalSolution autonomousWholeDomain (fun _ => 0)
        (evolutionCoefficient (A.a)) (identityDrift 1) q.1.2.1 F
        (fun p => u (autonomousTimeShift h p)) := by
    have hd (t : ℝ) : movingDomain autonomousWholeDomain (fun _ => 0) t = univ :=
      movingDomain_wholeSpace 1 t
    have hclosed (p : KineticPoint 1)
        (hp : p ∈ evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) q.1.2.1) :
        autonomousTimeShift h p ∈
          evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) (q.1.2.1 + h) :=
      ⟨by change p.time + h ≤ q.1.2.1 + h; linarith [hp.1], by simp_all⟩
    obtain ⟨⟨C, hC0, hC⟩, hc, hs, hop, ht, _⟩ := hu
    -- The time translation is continuous.
    refine ⟨⟨C, hC0, fun p hp => hC _ (hclosed p hp)⟩,
      hc.comp (KineticPoint.continuous_mk (continuous_time.add continuous_const)
            continuous_position continuous_velocity).continuousOn hclosed, ?_, ?_, ?_, ?_⟩
    · exact hs.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
        (fun q hq => ⟨by linarith [hq.1], by grind⟩)
    · intro p hp
      rw [autonomous_operator_timeShift]
      exact hop _ ⟨by change p.time + h < q.1.2.1 + h; linarith [hp.1], by grind⟩
    · intro p hp
      exact ht _ ⟨congrArg (fun r => r + h) hp.1,
        by simp_all⟩
    · intro p hp
      have hf := hp.2
      simp_all
  have heq := hvuniq _ (fullspace_classical_timeShift) hp
  let p : EvolutionState autonomousWholeDomain (fun _ => 0) q.1.1 :=
    ⟨q.1.2.2, q.2.2⟩
  let ph : EvolutionState autonomousWholeDomain (fun _ => 0) (q.1.1 + h) :=
    ⟨q.1.2.2, by rw [autonomous_stateSet]; trivial⟩
  have hrep (σ τ : ℝ) (hστ : σ ≤ τ)
      (s : EvolutionState autonomousWholeDomain (fun _ => 0) σ) :=
    (hE.2.1 σ τ hστ s (terminalStateDatum F)).trans
      (integral_master_eq_fiber E.2 autonomousWholeDomain_measurable
        σ τ hστ s F F.measurable).symm
  exact ((hru (q.1.1 + h) (autonomousQueryShift h q).2.1 ph).trans
    (hrep _ _ _ ph)).symm.trans (heq.trans ((hrv q.1.1 q.2.1 p).trans (hrep _ _ _ p)))

/-- Reinserting physical time is a measurable coordinate map. -/
theorem enlargedTerminalPoint_measurable (b : ℝ) : Measurable (enlargedTerminalPoint b) := (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk ((measurable_pi_iff.mpr (fun _ => measurable_fst)).prodMk
      (measurable_pi_iff.mpr (fun _ => measurable_snd))))

/-- Time autonomy identifies an absolute native query with the scalar elapsed kernel. -/
theorem enlargedFullSpace_native_elapsed_lintegral {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (P : Point) (t : ℝ) (ht : 0 ≤ t) (F : Point → ℝ≥0∞) (hF : Measurable F):
    (∫⁻ w, F ⟨P.time + t, w.2, w.1⟩
      ∂(fullSpaceEvolution A).2.master
        (wholeSpaceQuery P.time (P.time + t) (by linarith) P.velocity P.position)) =
      ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
        ∂kernelXV (fullSpaceEvolution A) (Real.toNNReal t)
          (P.position 0, P.velocity 0) := by
  let E := fullSpaceEvolution A
  let q := wholeSpaceQuery P.time (P.time + t) (by linarith) P.velocity P.position
  have hq : autonomousQueryShift (-P.time) q =
      wholeQuery (Real.toNNReal t) (P.position 0, P.velocity 0) := by
    apply Subtype.ext
    dsimp [autonomousQueryShift, q, wholeQuery, wholeSpaceQuery]
    rw [max_eq_left ht]
    have hx : (fun _ => P.position 0) = P.position := by
      funext i
      exact congrArg P.position (Subsingleton.elim 0 i)
    have hv : (fun _ => P.velocity 0) = P.velocity := by
      funext i
      exact congrArg P.velocity (Subsingleton.elim 0 i)
    grind
  have hk := fullspace_kernel_timeShift A E
    (fullSpaceEvolution_spec A) (-P.time) q
  rw [hq] at hk
  change (∫⁻ w, F ⟨P.time + t, w.2, w.1⟩ ∂E.2.master q) =
    ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
      ∂(E.2.master (wholeQuery (Real.toNNReal t) (P.position 0, P.velocity 0))).map nativeToXV
  change _ = ∫⁻ z, (F ∘ enlargedTerminalPoint (P.time + t)) z ∂_
  rw [lintegral_map
    (hF.comp (enlargedTerminalPoint_measurable (P.time + t))) nativeToXV_measurable
      , hk]
  apply lintegral_congr
  intro w
  congr 1
  apply KineticPoint.ext
  · rfl
  · funext i
    exact congrArg w.2 (Subsingleton.elim i 0)
  · funext i
    exact congrArg w.1 (Subsingleton.elim i 0)

/-- Every killed strip occupation is dominated by the full-space physical occupation. -/
theorem enlarged_stripGreen_le_fullspace {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (P : Point) (T : ℝ) (hT : 0 < T) (hv : P.velocity 0 ∈ H.carrier):
    stripGreen A H (P.time + T)
      ⟨P, WithTop.coe_lt_coe.mpr (by linarith), hv⟩ ≤
      enlargedFullSpaceOccupation A P T := by
  let e : StripPole H ((P.time + T : ℝ) : WithTop ℝ) :=
    ⟨P, WithTop.coe_lt_coe.mpr (by linarith), hv⟩
  let E := fullSpaceEvolution A
  apply Measure.le_iff.mpr
  intro B hB
  let F : Point → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ p, F p ∂stripGreen A H (P.time + T) e) ≤
    ∫⁻ p, F p ∂enlargedFullSpaceOccupation A P T
  -- The canonical autonomous measure has the literal killed-kernel integration formula.
  have stripGreen_lintegral : (∫⁻ p, F p ∂stripGreen A H (P.time + T) e) =
        ∫⁻ τ, ∫⁻ w, F (elapsedPhysicalPoint e.1.time (τ, w))
          ∂(stripEvolution A H).2.master
            (elapsedQuery e.1.time (stripPoleState H (P.time + T) e) τ)
          ∂elapsedVolume (stripHorizon (P.time + T) e.1.time) := stripGreenOfKernel_spec H _ (P.time + T) e F hF
  -- Full-space occupation can equally be integrated over the literal elapsed-time subtype.
  have enlargedFullSpaceOccupation_elapsed_lintegral : (∫⁻ p, F p ∂enlargedFullSpaceOccupation A P T) =
        ∫⁻ t ,
          ∫⁻ z, F (enlargedTerminalPoint (P.time + t.1) z)
            ∂kernelXV (fullSpaceEvolution A) (Real.toNNReal t.1)
              (P.position 0, P.velocity 0) ∂elapsedVolume (ENNReal.ofReal T) := by
    let E := fullSpaceEvolution A
    let f := fun t => ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
      ∂kernelXV E (Real.toNNReal t) (P.position 0, P.velocity 0)
    have hm : Measurable (fun tz : ℝ × Z => F (enlargedTerminalPoint (P.time + tz.1) tz.2)) := by
      apply hF.comp
      exact (KineticPoint.measurable_equivProd_symm 1).comp
        ((measurable_const.add measurable_fst).prodMk
          ((measurable_pi_iff.mpr (fun _ => measurable_fst.comp measurable_snd)).prodMk
            (measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_snd))))
    have hf : Measurable f := hm.lintegral_kernel_prod_right'
      (κ := physicalElapsedKernel E (P.position 0, P.velocity 0))
    have he : {t | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal T} = Ioo 0 T := by
      aesop
    have hmap : (elapsedVolume (ENNReal.ofReal T)).map Subtype.val = volume.restrict (Ioo 0 T) := (map_comap_subtype_coe (measurableSet_elapsedTime (ENNReal.ofReal T)) volume).trans
        (congrArg (volume.restrict) he)
    rw [enlargedFullSpaceOccupation_lintegral A P T F hF]
    rw [← lintegral_map hf measurable_subtype_coe, hmap]
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc ).symm]
  rw [stripGreen_lintegral,
    enlargedFullSpaceOccupation_elapsed_lintegral]
  have hh : stripHorizon (P.time + T : ℝ) P.time = ENNReal.ofReal T := by
    simp [stripHorizon]
  let K := (stripEvolution A H).2
  let p := stripPoleState H (P.time + T) e
  change (∫⁻ t, ∫⁻ w, F (elapsedPhysicalPoint P.time (t, w))
    ∂K.master (elapsedQuery P.time p t)
    ∂elapsedVolume (stripHorizon (P.time + T : ℝ) P.time)) ≤
      ∫⁻ t ,
        ∫⁻ z, F (enlargedTerminalPoint (P.time + t.1) z)
          ∂kernelXV E (Real.toNNReal t.1) (P.position 0, P.velocity 0)
          ∂elapsedVolume (ENNReal.ofReal T)
  rw [hh]
  apply lintegral_mono
  intro t
  -- Every supplied strip realization is measure dominated by the supplied full-space one.
  have hi := lintegral_mono' ((domainMonotone_of_realizes (evolutionCoefficient A.a) (identityDrift 1) E.2
        (by
            obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, hmono, -⟩ :=
              exists_terminalEvolution (A.evolutionData autonomousWholeDomain_admissible)
            have hpair := fullSpaceEvolution_unique A E (S, K) (fullSpaceEvolution_spec A) ⟨hc, hi, he, hcomp⟩
            grind)
        (intervalDomain H) (fun _ => 0) (intervalDomain_admissible H)
        (zeroCurve_piecewiseC1 1) (strip_subset_fullspace H) (stripEvolution A H).1 (stripEvolution A H).2 (stripEvolution_spec A H)) (elapsedQuery P.time (stripPoleState H (P.time + T) e) t)) (f := fun w => F ⟨P.time + t.1, w.2, w.1⟩) le_rfl
  have hq : largeQueryOfSmall (strip_subset_fullspace H)
      (elapsedQuery P.time (stripPoleState H (P.time + T) e) t) =
      wholeSpaceQuery P.time (P.time + t.1) (by linarith [t.2.1]) P.velocity P.position := rfl
  rw [hq] at hi
  exact hi.trans_eq (enlargedFullSpace_native_elapsed_lintegral A P t.1 t.2.1.le F hF)

/-- Every finite enlarged active sum is dominated by the actual full-space occupation. -/
theorem enlarged_active_occupation_le_fullspace {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (hT : 0 < T) (P : Point) (hv : P.velocity 0 ∈ J.carrier) (N : ℕ):
    (∑ n ∈ Finset.range N,
      enlargedActivePiece A c J P.time (P.time + T) P n) ≤
        enlargedFullSpaceOccupation A P T := by
  classical
  have h := (enlarged_piece_domination A c J P.time (P.time + T) P ⟨le_rfl, by linarith, hv⟩ N).2
  apply (h.trans Measure.restrict_le_self).trans
  have hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion (P.time + T) :=
    ⟨by linarith, by simpa [Interval.toFiniteUnion_carrier] using hv⟩
  change (if h : P ∈ enlargedVisitPoleSet J.toFiniteUnion (P.time + T) then
    finiteUnionGreen A J.toFiniteUnion (P.time + T)
      (enlargedVisitPole _ _ ⟨P, h⟩) else 0) ≤ _
  rw [dite_eq_left hp]
  exact enlarged_stripGreen_le_fullspace A _ P T hT
    (finiteUnionComponentPole J.toFiniteUnion (P.time + T)
      (enlargedVisitPole _ _ ⟨P, hp⟩)).2.2

/-- The sum of active terminal masses at the recursion horizon is at most one. -/
theorem enlarged_active_terminal_mass_le_one {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (hJ : closure c.active ⊆ J.carrier) (N : ℕ):
    enlargedActiveTerminal A c J s T P N T univ ≤ 1 := by
  let gamma := enlargedVisitEntrance A c J s T P
  let E := enlargedVisitExitKernel A (visitActiveUnion c J) T
  let outer := finiteUnionExitSet J.toFiniteUnion s T
  have hpiece (n : ℕ) :
      (gamma n).bind (enlargedActiveTerminalFamily A c J T) ≤
        (E ∘ₘ gamma n).restrict outer := by
    rw [enlargedActiveTerminal_bind_eq_restrict A c J T (gamma n)
      ((enlargedVisitEntrance_ae_support A c J s T P hP.1 hP.2.1 n).mono
        fun _ hp => hp.2.1)]
    apply Measure.restrict_mono_ae
    filter_upwards [visitActiveExitMixture_ae_velocity A c J T (gamma n)]
      with q hq
    intro ht
    apply Or.inl
    refine ⟨ht, ?_⟩
    rw [Interval.toFiniteUnion_carrier]
    exact subset_closure (hJ hq)
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun n _ => hpiece n)
  exact (hsum univ).trans
    (enlarged_piece_domination A c J s T P hP N).1

/-- Each actual active occupation is finite, although its unrestricted kernel is not uniform. -/
instance enlargedActivePiece_isFiniteMeasure {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ) :
    IsFiniteMeasure (enlargedActivePiece A c J s T P n) := by
  unfold enlargedActivePiece
  infer_instance

/-- An outer interval containing the closed active interval does not clip its component. -/
theorem enlarged_activeUnion_eq (c : Clock) (J : Interval)
    (hJ : closure c.active ⊆ J.carrier) :
    visitActiveUnion c J = c.activeInterval.toFiniteUnion := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    linarith [c.positive]
  have hl : J.lo < c.vbar - 3 * c.r / 4 := by
    apply (hJ ?_).1
    rw [Clock.active, closure_Ioo ho.ne]
    grind
  have hu : c.vbar + 3 * c.r / 4 < J.hi := by
    apply (hJ ?_).2
    rw [Clock.active, closure_Ioo ho.ne]
    grind
  unfold visitActiveUnion
  rw [max_eq_left hl.le, min_eq_left hu.le]
  unfold visitIntervalUnion
  aesop

/-- Away from terminal time, actual active exits carry zero quadratic value. -/
theorem enlargedActiveExit_ae_quadratic_zero_or_terminal {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point):
    ∀ᵐ q ∂(enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ mu),
      q.time = T ∨ visitQuadratic c (q.velocity 0) = 0 := by
  classical
  have hm : MeasurableSet {q : Point | q.time = T ∨
      visitQuadratic c (q.velocity 0) = 0} :=
    (isClosed_eq continuous_time continuous_const).measurableSet.union
      (isClosed_eq ((visitQuadratic_smooth c).continuous.comp
        ((continuous_apply 0).comp continuous_velocity)) continuous_const).measurableSet
  apply Measure.ae_comp_of_ae_ae hm
  apply Filter.Eventually.of_forall
  intro p
  rw [enlarged_activeUnion_eq c J hJ]
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion T then
    finiteUnionExit A c.activeInterval.toFiniteUnion T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have hb : ∀ᵐ q ∂finiteUnionExit A c.activeInterval.toFiniteUnion T
        (enlargedVisitPole _ T ⟨p, hp⟩), q ∈ stripClosedExit c.activeInterval T := by
      rw [ae_iff]
      exact stripExitOfRealization_compl_closedExit A c.activeInterval
        (stripEvolution A c.activeInterval)
        (stripEvolution_spec A c.activeInterval) T
        (finiteUnionComponentPole _ T (enlargedVisitPole _ T ⟨p, hp⟩))
    apply hb.mono
    intro q hq
    rcases hq with hq | hq
    · exact Or.inl hq.1
    · right
      rcases hq.2 with hv | hv
      · exact hv ▸ (visitQuadratic_endpoints c).1
      · exact hv ▸ (visitQuadratic_endpoints c).2
  · simp

/-- The exact quadratic count inequality for the canonical finite active pieces. -/
theorem enlargedQuadratic_partial_mass_bound {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (hs : s ≤ P.time) (hT : P.time < T) (hJ : closure c.active ⊆ J.carrier) (N : ℕ):
    5 * c.r ^ 2 / 16 *
      (∑ n ∈ Finset.range N,
        (enlargedVisitEntrance A c J s T P n univ).toReal) ≤
    9 * c.r ^ 2 / 16 *
      (∑ n ∈ Finset.range N,
        (((enlargedVisitEntrance A c J s T P n).bind
          (enlargedActiveTerminalFamily A c J T)) univ).toReal) +
    2 * Lam *
      (∑ n ∈ Finset.range N,
        (enlargedActivePiece A c J s T P n univ).toReal) := by
  have h := Finset.sum_le_sum (s := Finset.range N) (fun n _ => by
    -- Entrance support gives an integrable quadratic with its exact source lower bound.
    have enlargedQuadratic_entrance_lower_integral : 5 * c.r ^ 2 / 16 *
          (enlargedVisitEntrance A c J s T P n univ).toReal ≤
          ∫ p, visitQuadratic c (p.velocity 0)
            ∂enlargedVisitEntrance A c J s T P n := by
      have hm := enlargedVisitEntrance_ae_support A c J s T P hs hT n
      have hi : Integrable (fun p => visitQuadratic c (p.velocity 0))
          (enlargedVisitEntrance A c J s T P n) := by
        apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
          (((visitQuadratic_smooth c).continuous.comp
            ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
        filter_upwards [hm] with p hp
        change ‖visitQuadratic c (p.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
        rw [Real.norm_eq_abs, abs_of_nonneg
          ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
            (visitQuadratic_entrance_lower c hp.2.2))]
        exact visitQuadratic_le c _
      simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16)) hi
        (hm.mono fun _ hp => visitQuadratic_entrance_lower c hp.2.2)
    -- The terminal contribution has the quadratic maximum times its actual terminal mass.
    have enlargedQuadratic_exit_integral_le_terminal_mass : (∫ q, visitQuadratic c (q.velocity 0)
          ∂(enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ
            enlargedVisitEntrance A c J s T P n)) ≤
        9 * c.r ^ 2 / 16 *
          (((enlargedVisitEntrance A c J s T P n).bind
            (enlargedActiveTerminalFamily A c J T)) univ).toReal := by
      let mu := enlargedVisitEntrance A c J s T P n
      have ht := (enlargedVisitEntrance_ae_support A c J s T P hs hT n).mono
        fun _ hp => hp.2.1
      have :=
        enlarged_terminalPiece_isFiniteMeasure A c J s T P hs hT n
      have hi := (visitQuadratic_integrable_activeExitMixture A c J T mu).restrict
        (s := {q | q.time = T})
      rw [← enlargedActiveTerminal_bind_eq_restrict A c J T mu ht] at hi
      -- The integrated quadratic exit value is exactly its terminal-slice value.
      have enlargedQuadratic_exit_integral_eq_terminal : (∫ q, visitQuadratic c (q.velocity 0)
            ∂(enlargedVisitExitKernel A (visitActiveUnion c J) T ∘ₘ mu)) =
          ∫ q, visitQuadratic c (q.velocity 0)
            ∂mu.bind (enlargedActiveTerminalFamily A c J T) := by
        rw [enlargedActiveTerminal_bind_eq_restrict A c J T mu ht]
        symm
        rw [← integral_indicator (isClosed_eq continuous_time continuous_const).measurableSet]
        apply integral_congr_ae
        filter_upwards [enlargedActiveExit_ae_quadratic_zero_or_terminal A c J T hJ mu] with q hq
        rcases hq with hq | hq
        · simp_all
        simp_all
      rw [enlargedQuadratic_exit_integral_eq_terminal]
      simpa [Measure.real, mul_comm] using integral_mono_ae hi (integrable_const (9 * c.r ^ 2 / 16))
        (Filter.Eventually.of_forall fun q => visitQuadratic_le c (q.velocity 0))
    -- Every actual entrance satisfies the integrated quadratic identity on its active domain.
    have enlargedQuadratic_entrance_green_identity : (∫ p, visitQuadratic c (p.velocity 0)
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
      have : IsFiniteMeasure (G ∘ₘ mu) :=
        enlargedActivePiece_isFiniteMeasure A c J s T P n
      have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable A _
      have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
        rw [Measure.comp_eq_comp_const_apply] at hE
        simpa using hE.integral_comp
      have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
        rw [Measure.comp_eq_comp_const_apply] at hG
        simpa using hG.integral_comp
      have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) + ∫ q, g q ∂G p := by
        -- The enlarged active-pole carrier includes almost every actual entrance.
        have enlargedVisitEntrance_ae_activePole : ∀ᵐ p ∂enlargedVisitEntrance A c J s T P n,
              p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T := by
          apply (enlargedVisitEntrance_ae_support A c J s T P hs hT n).mono
          intro p hp
          refine ⟨hp.2.1, ?_⟩
          rw [visitActiveUnion_carrier]
          have hv := enlarged_closedEntrance_subset_active c hp.2.2
          exact ⟨hv, hJ (subset_closure hv)⟩
        filter_upwards [enlargedVisitEntrance_ae_activePole]
          with p hp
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
    exact (enlargedQuadratic_entrance_lower_integral).trans
        ((enlargedQuadratic_entrance_green_identity).le.trans
            (add_le_add (enlargedQuadratic_exit_integral_le_terminal_mass)
                (visitCoefficient_integral_le A
                  (enlargedActivePiece A c J s T P n)))))
  simpa [Finset.mul_sum, Finset.sum_add_distrib] using h

/-- Regularized absolute value with squared regularization parameter. -/
def velocityConvexProfile (R v : ℝ) : ℝ := Real.sqrt (R + v ^ 2)

/-- Time-dependent regularized absolute value in physical coordinates. -/
def velocityHeatProfile (R Lam T : ℝ) (p : Point) : ℝ :=
  velocityConvexProfile (R + 2 * Lam * (T - p.time)) (p.velocity 0)

/-- Velocity band in raw evolution spacetime coordinates. -/
def velocityRawBand (r : ℝ) : Set (ℝ × EvolutionAmbientState 1) :=
  {q | |q.2.1 0| ≤ 3 * r}

/-- Inner regularity transfers a uniform bound on smooth compact unit tests to mass. -/
theorem measure_mass_le_of_smooth_unit_tests {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SigmaCompactSpace E]
    (mu : Measure E) [IsFiniteMeasure mu] {U : Set E} (hU : IsOpen U)
    (hs : mu.restrict U = mu) (C : ℝ)
    (h : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      tsupport f ⊆ U → (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∫ x, f x ∂mu ≤ C) :
    mu univ ≤ ENNReal.ofReal C := by
  have he : mu univ = mu U := by
    conv_lhs => rw [← hs]
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [he, hU.measure_eq_iSup_isCompact mu]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f, hfs, hfc, hfU, hf01, hfK⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK hU hKU
  have hi : Integrable f mu := hfs.continuous.integrable_of_hasCompactSupport hfc
  calc
    mu K = ∫⁻ x, K.indicator 1 x ∂mu := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂mu := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · simp [indicator_of_mem hx, hfK x hx]
      · simp [indicator_of_notMem hx]
    _ = ENNReal.ofReal (∫ x, f x ∂mu) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun x => (hf01 x).1))).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (h f hfs hfc hfU hf01)

/-- The raw elapsed-coordinate map is measurable. -/
theorem velocityElapsedRaw_measurable (T : ℝ) :
    Measurable (velocityElapsedRaw (T := T)) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- Every raw occupation point lies strictly before the terminal time. -/
theorem velocityGreenRaw_restrict_past (E : FullSpaceEvolution) (T : ℝ)
    (hT : 0 < T) (z : Z) :
    (velocityGreenRaw E T hT z).restrict {q | q.1 < T} = velocityGreenRaw E T hT z := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (velocityElapsedRaw_measurable T).aemeasurable
    (measurableSet_lt measurable_fst measurable_const)).2
  exact Eventually.of_forall fun q => (ENNReal.ofReal_lt_ofReal_iff hT).mp q.1.2.2

/-- Positive forcing density supplied by the convex velocity profile. -/
def velocityOccupationDensity (r v : ℝ) : ℝ :=
  r ^ 2 / Real.sqrt (r ^ 2 + v ^ 2) ^ 3

/-- The convex forcing density is smooth. -/
theorem velocityOccupationDensity_contDiff {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (velocityOccupationDensity r) := by
  apply contDiff_const.div
    (((contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun v => ne_of_gt (by positivity))).pow 3)
  intro v
  positivity

/-- The forcing density is nonnegative everywhere. -/
theorem velocityOccupationDensity_nonneg (r v : ℝ) : 0 ≤ velocityOccupationDensity r v := by
  unfold velocityOccupationDensity
  positivity

/-- The raw velocity band is measurable. -/
theorem velocityRawBand_measurable (r : ℝ) : MeasurableSet (velocityRawBand r) := by
  apply measurableSet_le
  · exact continuous_abs.measurable.comp ((measurable_pi_apply 0).comp measurable_snd.fst)
  · exact measurable_const

end KineticAleksandrovChallenge
