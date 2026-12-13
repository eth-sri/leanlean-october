module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisits
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.IntegratedVelocitySource
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionNested
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripSourceIdentity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open ProbabilityTheory HypoellipticAleksandrov Parabolic SectionTwo TheoremA Evolution
open scoped Classical
open MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The source time bin, with the initial atom grouped into bin zero. -/
def enlargedTimeBin (r s : ℝ) (j : ℕ) : Set ℝ :=
  if j = 0 then Icc s (s + r ^ 2)
  else Ioc (s + (j : ℝ) * r ^ 2) (s + ((j : ℝ) + 1) * r ^ 2)

/-- A position cell of width `r³`, on a grid with origin `x`. -/
def enlargedPositionCell (r x : ℝ) (k : ℤ) : Set ℝ :=
  Ico (x + (k : ℝ) * r ^ 3) (x + ((k : ℝ) + 1) * r ^ 3)

/-- A full time-position starting cell, with no velocity restriction. -/
def enlargedStartCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) : Set Point :=
  {p | p.time ∈ enlargedTimeBin c.r s j ∧
    p.position 0 ∈ enlargedPositionCell c.r x k}

section
variable (nu : Measure Point) (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ)
include nu c s x j k

/-- The real starting mass in a time-position cell. -/
def enlargedStartCellMass : ℝ := (nu (enlargedStartCell c s x j k)).toReal

/-- The position-resolved visit mass, retaining the source entrance support explicitly. -/
def enlargedPositionVisitMass : ℝ :=
  (nu (enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ closure c.entrance})).toReal

end

/-- The source time count, summed over all positions. -/
def enlargedTimeVisitMass (nu : Measure Point) (c : Clock) (s : ℝ) (j : ℕ) : ℝ :=
  (nu {p | p.time ∈ enlargedTimeBin c.r s j ∧
    p.velocity 0 ∈ closure c.entrance}).toReal

/-- The output cell includes precisely the active velocity interval. -/
def enlargedOutputCell (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) : Set Point :=
  enlargedStartCell c s x j k ∩ {p | p.velocity 0 ∈ c.active}

/-- Every source time bin is measurable. -/
theorem measurableSet_enlargedTimeBin (r s : ℝ) (j : ℕ) :
    MeasurableSet (enlargedTimeBin r s j) := by
  unfold enlargedTimeBin
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

/-- Every source position cell is measurable. -/
theorem measurableSet_enlargedPositionCell (r x : ℝ) (k : ℤ) :
    MeasurableSet (enlargedPositionCell r x k) := measurableSet_Ico

section
variable (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ)

/-- Starting cells are measurable in the physical spacetime carrier. -/
theorem measurableSet_enlargedStartCell :
    MeasurableSet (enlargedStartCell c s x j k) :=
  ((measurableSet_enlargedTimeBin c.r s j).preimage continuous_time.measurable).inter
    ((measurableSet_enlargedPositionCell c.r x k).preimage
      ((continuous_apply 0).comp continuous_position).measurable)

/-- Output cells are measurable in physical spacetime. -/
theorem measurableSet_enlargedOutputCell :
    MeasurableSet (enlargedOutputCell c s x j k) :=
  (measurableSet_enlargedStartCell c s x j k).inter
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

end

/-- Entrance-supported measures have the same cell masses with or without that restriction. -/
theorem enlargedPositionVisitMass_eq_startCellMass (nu : Measure Point) (c : Clock)
    (s x : ℝ) (j : ℕ) (k : ℤ)
    (hnu : ∀ᵐ p ∂nu, p.velocity 0 ∈ closure c.entrance) :
    enlargedPositionVisitMass nu c s x j k = enlargedStartCellMass nu c s x j k := by
  have heq : nu.restrict {p | p.velocity 0 ∈ closure c.entrance} = nu :=
    Measure.restrict_eq_self_of_ae_mem hnu
  unfold enlargedPositionVisitMass enlargedStartCellMass
  rw [← Measure.restrict_apply (measurableSet_enlargedStartCell c s x j k), heq]

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
include hH hLE hlam hLam A

/-- The physical Green kernel before a finite horizon, including initial poles. -/
def enlargedVisitGreenKernel (H : FiniteIntervalUnion) (T : ℝ) :
    Kernel Point Point :=
  visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => finiteUnionGreen hH hLE hlam hLam A H T (enlargedVisitPole H T p))
    ((finiteUnionGreen_measurable hH hLE hlam hLam A H T).comp
      (measurable_enlargedVisitPole H T))

/-- The occupation measure of active piece number `n+1`. -/
def enlargedActivePiece (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ
    enlargedVisitEntrance hH hLE hlam hLam A c J s T P n

/-- The actual terminal family at time `b`, with the zero-duration initial value included. -/
def enlargedActiveTerminalFamily (c : Clock) (J : Interval) (b : ℝ)
    (p : Point) : Measure Point :=
  if p.time = b ∧ p.velocity 0 ∈ (visitActiveUnion c J).carrier then Measure.dirac p
  else (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b p).restrict
    {z | z.time = b}

/-- The first `N` active terminal measures, using actual mixtures against visit starts. -/
def enlargedActiveTerminal (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (N : ℕ) (b : ℝ) : Measure Point :=
  ∑ n ∈ Finset.range N,
    (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).bind
      (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b)

end

/-- Insert the observation time into physical position-velocity coordinates. -/
def enlargedTerminalPoint (b : ℝ) (z : Z) : Point :=
  ⟨b, fun _ => z.1, fun _ => z.2⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (P : Point)
include hH hLE hlam hLam A P

/-- The source full-space terminal measure in the same physical spacetime coordinates. -/
def enlargedFullSpaceTerminal (b : ℝ) : Measure Point :=
  (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (Real.toNNReal (b - P.time))
    (P.position 0, P.velocity 0)).map (enlargedTerminalPoint b)

/-- Full-space occupation on the elapsed source window, retaining physical spacetime. -/
def enlargedFullSpaceOccupation (T : ℝ) : Measure Point :=
  ((volume.restrict (Ioc 0 T)) ⊗ₘ
    physicalElapsedKernel (fullSpaceEvolution hH hLE hlam hLam A)
      (P.position 0, P.velocity 0)).map
        (fun tz => enlargedTerminalPoint (P.time + tz.1) tz.2)

end

section
variable (H : FiniteIntervalUnion) (T : ℝ)

/-- Mapping the union poles back recovers the entire supported physical source. -/
theorem enlargedUnionPoleMeasure_map (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    (visitUnionPoleMeasure H T mu).map Subtype.val = mu := by
  apply visitPoleMeasure_map_comap _ (measurableSet_finiteUnionPole H T)
  exact hmu.mono fun p hp => ⟨WithTop.coe_lt_coe.mpr hp.1, hp.2⟩

/-- Any actual union-pole family has the same mixture as its physical zero extension. -/
theorem enlargedExtendKernel_comp_unionPole
    (f : FiniteUnionPole H (T : WithTop ℝ) → Measure Point) (hf : Measurable f)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
      (fun p => f (enlargedVisitPole H T p)) (hf.comp (measurable_enlargedVisitPole H T))
      ∘ₘ mu = (visitUnionPoleMeasure H T mu).bind f := by
  classical
  let nu := visitUnionPoleMeasure H T mu
  let k := visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => f (enlargedVisitPole H T p)) (hf.comp (measurable_enlargedVisitPole H T))
  have hm := enlargedUnionPoleMeasure_map H T mu hmu
  have hb := nested_bind_map nu Subtype.val measurable_subtype_coe k k.measurable
  change mu.bind k = nu.bind f
  rw [← hm]
  apply hb.trans
  apply Measure.bind_congr_right
  apply Filter.Eventually.of_forall
  intro e
  have hp : e.1 ∈ enlargedVisitPoleSet H T :=
    ⟨WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩
  have hi : enlargedVisitPole H T ⟨e.1, hp⟩ = e := Subtype.ext rfl
  change (if ht : e.1 ∈ enlargedVisitPoleSet H T then
    f (enlargedVisitPole H T ⟨e.1, ht⟩) else 0) = f e
  rw [dite_eq_left hp, hi]

/-- The actual physical Green composition is exactly the nested theorem's Green mixture. -/
theorem enlargedGreenKernel_comp_poles (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    enlargedVisitGreenKernel hH hLE hlam hLam A H T ∘ₘ mu =
      finiteUnionGreenMixture hH hLE hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  enlargedExtendKernel_comp_unionPole H T _ (finiteUnionGreen_measurable hH hLE hlam hLam A H T)
    mu hmu

/-- The actual physical exit composition is exactly the nested theorem's exit mixture. -/
theorem enlargedExitKernel_comp_poles (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T) :
    enlargedVisitExitKernel hH hLE hlam hLam A H T ∘ₘ mu =
      finiteUnionExitMixture hH hLE hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  enlargedExtendKernel_comp_unionPole H T _ (finiteUnionExit_measurable hH hLE hlam hLam A H T)
    mu hmu

end

section
variable (H1 H2 : FiniteIntervalUnion) (hsub : H1.carrier ⊆ H2.carrier) (T : ℝ) (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H1 T)
include hmu

/-- Including source poles into the larger union retains exactly their physical measure. -/
theorem enlargedUnionPoleMeasure_nested_map :
    ((visitUnionPoleMeasure H1 T mu).map
      (finiteUnionNestedPoleInclusion H1 H2 hsub T)).map Subtype.val = mu := by
  rw [Measure.map_map measurable_subtype_coe
    (measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T)]
  exact enlargedUnionPoleMeasure_map H1 T mu hmu

/-- Mapping smaller source poles into the larger domain is exactly the larger pole pullback. -/
theorem enlargedUnionPoleMeasure_nested_eq :
    (visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T) =
      visitUnionPoleMeasure H2 T mu := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H2 T)).map_injective
  have hlarge : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H2 T :=
    hmu.mono (fun p hp => ⟨hp.1, hsub hp.2⟩)
  exact (enlargedUnionPoleMeasure_nested_map H1 H2 hsub T mu hmu).trans
    (enlargedUnionPoleMeasure_map H2 T mu hlarge).symm

end

/-- Every actual enlarged exit occurs strictly after its pole time. -/
theorem enlargedVisitExitKernel_ae_time_gt (H : FiniteIntervalUnion) (T : ℝ) (p : Point) :
    ∀ᵐ q ∂enlargedVisitExitKernel hH hLE hlam hLam A H T p, p.time < q.time := by
  classical
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have h : ∀ᵐ q ∂finiteUnionExit hH hLE hlam hLam A H T
        (enlargedVisitPole H T ⟨p, hp⟩), q ∈ finiteUnionExitSet H p.time T := by
      rw [ae_iff]
      exact finiteUnionExit_compl_exit hH hLE hlam hLam A H p.time T
        (enlargedVisitPole H T ⟨p, hp⟩) le_rfl
    apply h.mono
    intro q hq
    rcases hq with hq | hq
    · exact hq.1 ▸ hp.1
    · exact hq.1
  · simp only [ae_zero, Filter.eventually_bot]

/-- A lower-time bound on a physical source survives its subtype pullback. -/
theorem enlargedUnionPoleMeasure_ae_time_ge (H : FiniteIntervalUnion) (s T : ℝ)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H T)
    (htime : ∀ᵐ p ∂mu, s ≤ p.time) :
    ∀ᵐ e ∂visitUnionPoleMeasure H T mu, s ≤ e.1.time := by
  have ht : ∀ᵐ p ∂(visitUnionPoleMeasure H T mu).map Subtype.val, s ≤ p.time := by
    rwa [enlargedUnionPoleMeasure_map H T mu hmu]
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H T)).ae_map_iff).mp ht

/-- Actual physical Green and exit kernels satisfy the nested-strip decomposition. -/
theorem enlargedUnion_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (hT : s < T)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H1 T)
    (htime : ∀ᵐ p ∂mu, s ≤ p.time) :
    let rho := (enlargedVisitExitKernel hH hLE hlam hLam A H1 T ∘ₘ mu).restrict
      (finiteUnionInternalExit H1 H2 s T)
    enlargedVisitGreenKernel hH hLE hlam hLam A H2 T ∘ₘ mu =
      enlargedVisitGreenKernel hH hLE hlam hLam A H1 T ∘ₘ mu +
        enlargedVisitGreenKernel hH hLE hlam hLam A H2 T ∘ₘ rho ∧
    enlargedVisitExitKernel hH hLE hlam hLam A H2 T ∘ₘ mu =
      (enlargedVisitExitKernel hH hLE hlam hLam A H1 T ∘ₘ mu).restrict
        (finiteUnionExitSet H2 s T) +
        enlargedVisitExitKernel hH hLE hlam hLam A H2 T ∘ₘ rho := by
  let nu := visitUnionPoleMeasure H1 T mu
  let rho := (enlargedVisitExitKernel hH hLE hlam hLam A H1 T ∘ₘ mu).restrict
    (finiteUnionInternalExit H1 H2 s T)
  have hlarge : ∀ᵐ p ∂mu, p ∈ enlargedVisitPoleSet H2 T :=
    hmu.mono (fun p hp => ⟨hp.1, hsub hp.2⟩)
  have hrestart : finiteUnionRestartMeasure hH hLE hlam hLam A H1 H2 s T nu = rho := by
    unfold finiteUnionRestartMeasure rho nu
    rw [enlargedExitKernel_comp_poles hH hLE hlam hLam A H1 T mu hmu]
  have hrho : ∀ᵐ p ∂rho, p ∈ enlargedVisitPoleSet H2 T := by
    rw [← hrestart]
    exact (finiteUnionRestartMeasure_ae_valid hH hLE hlam hLam A H1 H2 s T nu).mono
      (fun p hp => ⟨hp.2.1, hp.2.2⟩)
  have htau : finiteUnionRestartPoleMeasure hH hLE hlam hLam A H1 H2 s T nu =
      visitUnionPoleMeasure H2 T rho := by
    unfold finiteUnionRestartPoleMeasure visitUnionPoleMeasure
    rw [hrestart]
  have h := enlarged_strip_nested hH hLE hlam hLam A H1 H2 hsub s T hT nu
    (enlargedUnionPoleMeasure_ae_time_ge H1 s T mu hmu htime)
  dsimp only at h
  change _ ∧ _
  rw [enlargedUnionPoleMeasure_nested_eq H1 H2 hsub T mu hmu, htau] at h
  rw [← enlargedGreenKernel_comp_poles hH hLE hlam hLam A H2 T mu hlarge,
    ← enlargedGreenKernel_comp_poles hH hLE hlam hLam A H1 T mu hmu,
    ← enlargedGreenKernel_comp_poles hH hLE hlam hLam A H2 T rho hrho,
    ← enlargedExitKernel_comp_poles hH hLE hlam hLam A H2 T mu hlarge,
    ← enlargedExitKernel_comp_poles hH hLE hlam hLam A H1 T mu hmu,
    ← enlargedExitKernel_comp_poles hH hLE hlam hLam A H2 T rho hrho] at h
  exact h

/-- A stopped potential vanishes on every strictly later exit from a pole at or after `b`. -/
theorem enlarged_exit_stopped_integral_zero (H : FiniteIntervalUnion) (T b : ℝ)
    (u : Point → ℝ) (p : Point) (hp : b ≤ p.time) :
    (∫ q, enlargedStoppedPotential b u q
      ∂enlargedVisitExitKernel hH hLE hlam hLam A H T p) = 0 := by
  apply integral_eq_zero_of_ae
  exact (enlargedVisitExitKernel_ae_time_gt hH hLE hlam hLam A H T p).mono
    fun q hq => ite_eq_right (not_le_of_gt (hp.trans_lt hq))

/-- The true enlarged exit kernel is sub-Markov for a stopped homogeneous potential. -/
theorem enlarged_exit_stopped_integral_le (H : FiniteIntervalUnion) (b T : ℝ) (hBT : b ≤ T)
    (u : Point → ℝ) (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p) (p : Point) :
    (∫ q, enlargedStoppedPotential b u q
      ∂enlargedVisitExitKernel hH hLE hlam hLam A H T p) ≤
        enlargedStoppedPotential b u p := by
  by_cases hp : p ∈ enlargedVisitPoleSet H T
  · by_cases hb : p.time < b
    · let e := enlargedVisitPole H T ⟨p, hp⟩
      let I := H.component (finiteUnionPoleIndex H T e)
      let ep : StripPole I ⊤ := ⟨p, WithTop.coe_lt_top _,
        (finiteUnionComponentPole H T e).2.2⟩
      have hi := enlarged_stripExit_stopped_potential_le hH hLE hlam hLam A I ep b T
        hb hBT u hphi hc M hM hbound hop hn
      change (∫ q, enlargedStoppedPotential b u q ∂
        (if ht : p ∈ enlargedVisitPoleSet H T then _ else 0)) ≤ _
      rw [dite_eq_left hp]
      change (∫ q, enlargedStoppedPotential b u q ∂stripExit hH hLE hlam hLam A I T _) ≤ _
      rw [show enlargedStoppedPotential b u p = u p from ite_eq_left hb.le]
      exact hi
    · rw [enlarged_exit_stopped_integral_zero hH hLE hlam hLam A H T b u p (le_of_not_gt hb)]
      unfold enlargedStoppedPotential
      split
      · exact hn p ‹p.time ≤ b›
      · exact le_rfl
  · change (∫ q, enlargedStoppedPotential b u q ∂
      (if ht : p ∈ enlargedVisitPoleSet H T then _ else 0)) ≤ _
    rw [dite_eq_right hp, integral_zero_measure]
    unfold enlargedStoppedPotential
    split
    · exact hn p ‹p.time ≤ b›
    · exact le_rfl

/-- Active outgoing pieces of the canonical enlarged alternating recursion. -/
def enlargedVisitOutgoing
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) : Measure Point :=
  visitBeta P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T)
    (enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T) n

/-- Every individual outgoing piece is finite. -/
instance enlargedVisitOutgoing_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (enlargedVisitOutgoing hH hLE hlam hLam A c J s T P n) := by
  unfold enlargedVisitOutgoing
  infer_instance

section
variable (P : Point) (c : Clock) (J : Interval) (s T : ℝ) (exitActive exitWaiting : Kernel Point Point)

/-- Incoming restriction puts every later entrance strictly inside the active spacetime strip. -/
theorem enlargedGamma_ae_activePole
    (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    ∀ᵐ p ∂visitGamma P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J)
      (visitBoundary s T (visitActiveInterval c) J) exitActive exitWaiting n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T := by
  cases n with
  | zero =>
    change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J) exitWaiting,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T
    unfold visitInitial
    split
    · rename_i hi
      apply (ae_dirac_iff ((isClosed_le continuous_const continuous_time).measurableSet.inter
        (measurableSet_enlargedVisitPoleSet _ T))).mpr
      refine ⟨hP.1, hP.2.1, ?_⟩
      rw [visitActiveUnion_carrier]
      exact ⟨visitClosedEntrance_subset_active c hi, hP.2.2⟩
    · exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => let h := visitIncomingFace_subset_activePole c J s T hp;
          ⟨h.1.le, h.2⟩)
  | succ n =>
    exact (ae_restrict_mem
      (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
      (fun _ hp => let h := visitIncomingFace_subset_activePole c J s T hp;
          ⟨h.1.le, h.2⟩)

/-- Every active outgoing measure is supported strictly inside the waiting spacetime strip. -/
theorem enlargedBeta_ae_waitingPole (n : ℕ) :
    ∀ᵐ p ∂visitBeta P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J)
      (visitBoundary s T (visitActiveInterval c) J) exitActive exitWaiting n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T :=
  (ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
    (fun _ hp => let h := visitOutgoingFace_subset_waitingPole c J s T hp;
      ⟨h.1.le, h.2⟩)

end

section
variable (c : Clock) (J : Interval) (s T : ℝ) (P : Point)

/-- The actual entrance family satisfies the corrected nested theorem's source support. -/
theorem enlargedEntrance_ae_activePole
    (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    ∀ᵐ p ∂enlargedVisitEntrance hH hLE hlam hLam A c J s T P n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T :=
  enlargedGamma_ae_activePole P c J s T _ _ hP n

/-- The actual outgoing family satisfies the corrected nested theorem's source support. -/
theorem enlargedOutgoing_ae_waitingPole
    (n : ℕ) :
    ∀ᵐ p ∂enlargedVisitOutgoing hH hLE hlam hLam A c J s T P n,
      s ≤ p.time ∧ p ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T :=
  enlargedBeta_ae_waitingPole P c J s T _ _ n

end

section
variable (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point)
include hT

/-- Every actual active visit has the genuine outer Green and exit splitting. -/
theorem enlargedEntrance_nested (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P n
    let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P n
    enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ gamma =
      enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ gamma +
        enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ beta ∧
    enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ gamma =
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ gamma).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ beta := by
  have hsub : (visitActiveUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
    exact inter_subset_right
  have h := enlargedUnion_nested hH hLE hlam hLam A (visitActiveUnion c J) J.toFiniteUnion
    hsub s T hT (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n)
    ((enlargedEntrance_ae_activePole hH hLE hlam hLam A c J s T P hP n).mono
      (fun _ hp => hp.2))
    ((enlargedEntrance_ae_activePole hH hLE hlam hLam A c J s T P hP n).mono
      (fun _ hp => hp.1))
  simpa only [visitActive_internalExit, enlargedVisitOutgoing, visitBeta,
    enlargedVisitEntrance] using h

/-- Every actual waiting visit has the genuine outer Green and exit splitting. -/
theorem enlargedOutgoing_nested (n : ℕ) :
    let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P n
    let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P (n + 1)
    enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ beta =
      enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T ∘ₘ beta +
        enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ gamma ∧
    enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ beta =
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T ∘ₘ beta).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ gamma := by
  have hsub : (visitWaitingUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
    exact sdiff_subset
  have h := enlargedUnion_nested hH hLE hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
    hsub s T hT (enlargedVisitOutgoing hH hLE hlam hLam A c J s T P n)
    ((enlargedOutgoing_ae_waitingPole hH hLE hlam hLam A c J s T P n).mono
      (fun _ hp => hp.2))
    ((enlargedOutgoing_ae_waitingPole hH hLE hlam hLam A c J s T P n).mono
      (fun _ hp => hp.1))
  simpa only [visitWaiting_internalExit, enlargedVisitEntrance, visitGamma,
    enlargedVisitOutgoing, visitBeta] using h

/-- The actual initial visit satisfies both outer Green and exit decompositions. -/
theorem enlargedInitial_nested (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P 0
    let GW := enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
    let EW := enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
    enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T P =
      visitInitialGreen P (visitEntranceInterval c) GW +
        enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ gamma ∧
    enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T P =
      visitInitialExit P (visitEntranceInterval c) (finiteUnionExitSet J.toFiniteUnion s T) EW +
        enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T ∘ₘ gamma := by
  classical
  dsimp only
  by_cases hi : P.velocity 0 ∈ closure (visitEntranceInterval c).carrier
  · simp only [enlargedVisitEntrance, visitGamma, visitInitial, visitInitialGreen,
      visitInitialExit, ite_eq_left hi, visitKernel_comp_dirac, zero_add, and_self]
  · have hsub : (visitWaitingUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
      rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
      exact sdiff_subset
    have hpw : P ∈ enlargedVisitPoleSet (visitWaitingUnion c J) T := by
      refine ⟨hP.2.1, ?_⟩
      rw [visitWaitingUnion_carrier]
      exact ⟨hP.2.2, hi⟩
    have hmu :=
      (ae_dirac_iff (measurableSet_enlargedVisitPoleSet _ T)).mpr hpw
    have h := enlargedUnion_nested hH hLE hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
      hsub s T hT (Measure.dirac P) hmu
      ((ae_dirac_iff (isClosed_le continuous_const continuous_time).measurableSet).mpr hP.1)
    simpa only [visitWaiting_internalExit, visitKernel_comp_dirac, enlargedVisitEntrance,
      visitGamma, visitInitial, visitInitialGreen, visitInitialExit, ite_eq_right hi] using h

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
