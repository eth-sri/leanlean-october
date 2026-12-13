module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitsStatement
public import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Constructions

/-! # Internal faces lie strictly inside the next alternating velocity domain -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set

section
variable (c : Clock)

/-- The closed entrance interval is strictly inside the open active interval. -/
theorem visitClosedEntrance_subset_active : closure c.entrance ⊆ c.active := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne]
  intro v hv
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- The active endpoints lie outside the closed entrance interval. -/
theorem visitActiveFrontier_disjoint_closedEntrance :
    Disjoint (frontier c.active) (closure c.entrance) := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by linarith [c.positive]
  have hi : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.active, frontier_Ioo ho, Clock.entrance, closure_Ioo hi.ne]
  apply Set.disjoint_left.mpr
  intro v hv hw
  rcases hv with hv | hv
  · linarith [hw.1, c.positive]
  · have he : v = c.vbar + 3 * c.r / 4 := hv
    linarith [hw.2, c.positive]

/-- Every incoming internal face point is an interior active-domain pole. -/
theorem visitIncomingFace_subset_activePole J s T :
    visitBoundary s T (visitEntranceInterval c) J ⊆
      visitPoleSet (visitActiveUnion c J) s T := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [visitActiveUnion_carrier]
  refine ⟨visitClosedEntrance_subset_active c ?_, hp.2.2.2⟩
  exact frontier_subset_closure hp.2.2.1

/-- Every outgoing internal face point is an interior waiting-domain pole. -/
theorem visitOutgoingFace_subset_waitingPole J s T :
    visitBoundary s T (visitActiveInterval c) J ⊆
      visitPoleSet (visitWaitingUnion c J) s T := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [visitWaitingUnion_carrier]
  refine ⟨hp.2.2.2, ?_⟩
  intro hv
  exact Set.disjoint_left.mp (visitActiveFrontier_disjoint_closedEntrance c) hp.2.2.1 hv

end

open MeasureTheory HypoellipticAleksandrov

/-! # The nested-strip internal exits are exactly the alternating visit faces -/

/-- Clipping the active interval by the outer interval leaves the same internal exit face. -/
theorem visitActive_internalExit c J s T :
    finiteUnionInternalExit (visitActiveUnion c J) J.toFiniteUnion s T =
      visitBoundary s T (visitActiveInterval c) J := by
  unfold finiteUnionInternalExit visitBoundary
  rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier,
    frontier_inter_open_inter (show IsOpen J.carrier from isOpen_Ioo)]
  rfl

/-- The closed entrance interval has exactly the frontier of its open interior. -/
theorem visitClosedEntrance_frontier (c : Clock) :
    frontier (closure c.entrance) = frontier c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne, frontier_Icc ho.le, frontier_Ioo ho]

/-- The possibly disconnected waiting union has precisely the incoming internal face. -/
theorem visitWaiting_internalExit c J s T :
    finiteUnionInternalExit (visitWaitingUnion c J) J.toFiniteUnion s T =
      visitBoundary s T (visitEntranceInterval c) J := by
  unfold finiteUnionInternalExit visitBoundary
  rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
  have he : J.carrier \ closure c.entrance = (closure c.entrance)ᶜ ∩ J.carrier := by
    ext v
    exact and_comm
  rw [he, frontier_inter_open_inter (show IsOpen J.carrier from isOpen_Ioo), frontier_compl,
    visitClosedEntrance_frontier]
  rfl

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory
open scoped Classical

/-! # Actual entrance and outgoing measures satisfy the strict source-pole support -/

/-- The actual entrance family satisfies the corrected nested theorem's source support. -/
theorem visitEntrancePiece_ae_activePole
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T P
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) n :
    ∀ᵐ p ∂visitEntrancePiece hlam hLam A c J s T P n,
      p ∈ visitPoleSet (visitActiveUnion c J) s T :=
  by
    cases n with
    | zero =>
      change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
        (visitBoundary s T (visitEntranceInterval c) J) (visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T),
        p ∈ visitPoleSet (visitActiveUnion c J) s T
      unfold visitInitial
      split
      · rename_i hi
        apply (ae_dirac_iff (measurableSet_visitPoleSet _ s T)).mpr
        refine ⟨hP.1, hP.2.1, ?_⟩
        rw [visitActiveUnion_carrier]
        exact ⟨visitClosedEntrance_subset_active c hi, hP.2.2⟩
      · exact (ae_restrict_mem
          (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (visitIncomingFace_subset_activePole c J s T)
    | succ n =>
      exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (visitIncomingFace_subset_activePole c J s T)

open HypoellipticAleksandrov

/-! # The quadratic lower bound integrated over actual entrance pieces -/

/-- Every entrance, including the possible initial atom, lies in the closed entrance interval. -/
theorem visitGamma_ae_closedEntrance P c J s T
    exitActive exitWaiting n :
    ∀ᵐ p ∂visitGamma P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J)
      (visitBoundary s T (visitActiveInterval c) J) exitActive exitWaiting n,
      p.velocity 0 ∈ closure c.entrance := by
  cases n with
  | zero =>
    change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J) exitWaiting,
      p.velocity 0 ∈ closure c.entrance
    unfold visitInitial
    split
    · rename_i hi
      exact (ae_dirac_iff (isClosed_closure.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)).mpr hi
    · exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => frontier_subset_closure hp.2.2.1)
  | succ n =>
    exact (ae_restrict_mem
      (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => frontier_subset_closure hp.2.2.1)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open MeasureTheory

/-! # Positive measure telescoping for a finite number of visits -/

/-- Finite telescoping retains the genuine continuation measure after the last visit. -/
theorem alternating_measure_telescope total initial
    (charge remainder : ℕ → Measure Point)
    (hzero : total = initial + remainder 0)
    (hstep : ∀ n, remainder n = charge n + remainder (n + 1)) N :
    total = initial + ∑ n ∈ Finset.range N, charge n + remainder N := by
  induction N with
  | zero => simpa using hzero
  | succ N ih =>
    calc
      total = initial + ∑ n ∈ Finset.range N, charge n + remainder N := ih
      _ = initial + ∑ n ∈ Finset.range (N + 1), charge n + remainder (N + 1) := by
        rw [hstep, Finset.sum_range_succ]
        ac_rfl

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory
open scoped Classical

/-! # Alternating Green decomposition conditional on the pending AU-06 splits

AU-06 must provide Borel physical Green/exit kernels for the active domain, the
possibly disconnected waiting domain, and the outer strip, extended by zero off
valid poles. It must prove the initial waiting split and the two nested-domain
identities below for the actual entrance and outgoing measures. Those analytic
identities are explicit premises of this distinctly named conditional theorem.
-/

/-- Occupation before the first entrance; zero if the initial point is already inside. -/
def visitInitialGreen (P : Point) (I : Interval)
    (greenWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then 0 else greenWaiting P

/-- The finite alternating identity under the exact three consumed AU-06 Green splits.
Index `N` in the remainder is the source's entrance number `N + 1`. -/
theorem alternating_green_of_nested_splitting
    P I Sin Sout
    (exitActive exitWaiting greenActive greenWaiting greenOuter : Kernel Point Point)
    (hinitial : greenOuter P = visitInitialGreen P I greenWaiting +
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting 0)
    (hactive : ∀ n,
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n =
        greenActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n +
          greenOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n)
    (hwaiting : ∀ n,
      greenOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n =
        greenWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n +
          greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting (n + 1))
    N :
    greenOuter P = visitInitialGreen P I greenWaiting +
      ∑ n ∈ Finset.range N,
        (greenActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n +
          greenWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n) +
      greenOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting N := by
  apply alternating_measure_telescope _ _ _ _ hinitial
  intro n
  rw [hactive, hwaiting]
  ac_rfl

/-! # Alternating exit decomposition conditional on the pending AU-06 splits

The consumed kernels have the same physical domains as in `AlternatingGreen`.
AU-06 must supply the three literal nested exit identities used as premises.
Only the exits on the outer face contribute to the partial sum; internal exits
continue through the next entrance measure. No claim of analytic closure is made.
-/

/-- Exit onto the outer face before the first entrance, with zero for an initial visit. -/
def visitInitialExit (P : Point) (I : Interval) (outer : Set Point)
    (exitWaiting : Kernel Point Point) : Measure Point :=
  if P.velocity 0 ∈ closure I.carrier then 0 else (exitWaiting P).restrict outer

/-- The finite alternating exit identity under the exact consumed AU-06 exit splits. -/
theorem alternating_exit_of_nested_splitting
    P I Sin Sout outer
    (exitActive exitWaiting exitOuter : Kernel Point Point)
    (hinitial : exitOuter P = visitInitialExit P I outer exitWaiting +
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting 0)
    (hactive : ∀ n,
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n =
        (exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict outer +
          exitOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n)
    (hwaiting : ∀ n,
      exitOuter ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n =
        (exitWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n).restrict outer +
          exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting (n + 1))
    N :
    exitOuter P = visitInitialExit P I outer exitWaiting +
      ∑ n ∈ Finset.range N,
        ((exitActive ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting n).restrict outer +
          (exitWaiting ∘ₘ visitBeta P I Sin Sout exitActive exitWaiting n).restrict outer) +
      exitOuter ∘ₘ visitGamma P I Sin Sout exitActive exitWaiting N := by
  apply alternating_measure_telescope _ _ _ _ hinitial
  intro n
  rw [hactive, hwaiting]
  ac_rfl

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

/-! # The literal nested finite-union Green and exit decomposition for finite sources -/

open ProbabilityTheory

/-! # Physical nested-strip identities for the actual visit kernels -/

/-- Actual physical Green and exit kernels satisfy the nested-strip decomposition. -/
theorem visitUnion_nested
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (hT : s < T)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H1 s T) :
    let rho := (visitUnionExitKernel hlam hLam A H1 s T ∘ₘ mu).restrict
      (finiteUnionInternalExit H1 H2 s T)
    visitUnionGreenKernel hlam hLam A H2 s T ∘ₘ mu =
      visitUnionGreenKernel hlam hLam A H1 s T ∘ₘ mu +
        visitUnionGreenKernel hlam hLam A H2 s T ∘ₘ rho ∧
    visitUnionExitKernel hlam hLam A H2 s T ∘ₘ mu =
      (visitUnionExitKernel hlam hLam A H1 s T ∘ₘ mu).restrict
        (finiteUnionExitSet H2 s T) +
        visitUnionExitKernel hlam hLam A H2 s T ∘ₘ rho := by
  let nu := visitUnionPoleMeasure H1 T mu
  let rho := (visitUnionExitKernel hlam hLam A H1 s T ∘ₘ mu).restrict
    (finiteUnionInternalExit H1 H2 s T)
  have hlarge : ∀ᵐ p ∂mu, p ∈ visitPoleSet H2 s T :=
    hmu.mono (fun p hp => ⟨hp.1, hp.2.1, hsub hp.2.2⟩)
  have hrestart : finiteUnionRestartMeasure hlam hLam A H1 H2 s T nu = rho := by
    unfold finiteUnionRestartMeasure rho nu
    rw [visitUnionExitKernel_comp_poles hlam hLam A H1 s T mu hmu]
  have hrho := finiteUnionRestartMeasure_ae_valid hlam hLam A H1 H2 s T nu
  rw [hrestart] at hrho
  have htau : finiteUnionRestartPoleMeasure hlam hLam A H1 H2 s T nu =
      visitUnionPoleMeasure H2 T rho := by
    unfold finiteUnionRestartPoleMeasure visitUnionPoleMeasure
    rw [hrestart]
  have h :
    let nu2 := nu.map (finiteUnionNestedPoleInclusion H1 H2 hsub T)
    let tau := finiteUnionRestartPoleMeasure hlam hLam A H1 H2 s T nu
    finiteUnionGreenMixture hlam hLam A H2 T nu2 =
      finiteUnionGreenMixture hlam hLam A H1 T nu +
        finiteUnionGreenMixture hlam hLam A H2 T tau ∧
    finiteUnionExitMixture hlam hLam A H2 T nu2 =
      (finiteUnionExitMixture hlam hLam A H1 T nu).restrict
        (finiteUnionExitSet H2 s T) +
        finiteUnionExitMixture hlam hLam A H2 T tau := by
    let inc := finiteUnionNestedPoleInclusion H1 H2 hsub T
    let k := finiteUnionPointRestartPoles hlam hLam A H1 H2 s T
    have hinc := measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T
    have hk := finiteUnionPointRestartPoles_measurable
      hlam hLam A H1 H2 s T
    have hG2 := finiteUnionGreen_measurable hlam hLam A H2 T
    have hO1 := finiteUnionExit_measurable hlam hLam A H1 T
    have hO2 := finiteUnionExit_measurable hlam hLam A H2 T
    have hτ := finiteUnionRestartPoleMeasure_disintegration
      hlam hLam A H1 H2 s T nu
    have hpoint : ∀ᵐ e ∂nu,
        finiteUnionGreen hlam hLam A H2 T (inc e) =
          finiteUnionGreen hlam hLam A H1 T e +
            (k e).bind (finiteUnionGreen hlam hLam A H2 T) ∧
        finiteUnionExit hlam hLam A H2 T (inc e) =
          (finiteUnionExit hlam hLam A H1 T e).restrict
            (finiteUnionExitSet H2 s T) +
              (k e).bind (finiteUnionExit hlam hLam A H2 T) := by
      filter_upwards [visitUnionPoleMeasure_ae_time_gt H1 s T mu hmu] with e he
      exact strip_nested_union_point hlam hLam A H1 H2 hsub s T e he
    constructor
    · exact (nested_bind_map nu inc hinc _ hG2).trans ((Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.1))).trans ((nested_bind_add nu _ _
        (finiteUnionGreen_measurable hlam hLam A H1 T) ((Measure.measurable_bind' hG2).comp hk)).trans
        (congrArg₂ (· + ·) rfl ((Measure.bind_bind hk.aemeasurable hG2.aemeasurable
          (m := nu)).symm.trans
          (congrArg (·.bind (finiteUnionGreen hlam hLam A H2 T)) hτ).symm))))
    · exact (nested_bind_map nu inc hinc _ hO2).trans ((Measure.bind_congr_right (hpoint.mono (fun _ hp => hp.2))).trans ((nested_bind_add nu _ _
        (nested_measurable_family_restrict _ hO1 _ (measurableSet_finiteUnionExitSet H2 s T))
        ((Measure.measurable_bind' hO2).comp hk)).trans
        (congrArg₂ (· + ·) (nested_bind_restrict nu _ hO1 (finiteUnionExitSet H2 s T)
          (measurableSet_finiteUnionExitSet H2 s T)).symm ((Measure.bind_bind hk.aemeasurable hO2.aemeasurable (m := nu)).symm.trans
          (congrArg (·.bind (finiteUnionExit hlam hLam A H2 T)) hτ).symm))))
  dsimp only at h
  rw [show (visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T) = visitUnionPoleMeasure H2 T mu from by
      apply (MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H2 T)).map_injective
      exact (show ((visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T)).map Subtype.val = mu from by
          rw [Measure.map_map measurable_subtype_coe
            (measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T)]
          exact visitUnionPoleMeasure_map H1 s T mu hmu).trans
        (visitUnionPoleMeasure_map H2 s T mu (hmu.mono (fun p hp => ⟨hp.1, hp.2.1, hsub hp.2.2⟩))).symm, htau] at h
  rw [← visitUnionGreenKernel_comp_poles hlam hLam A H2 s T mu hlarge,
    ← visitUnionGreenKernel_comp_poles hlam hLam A H1 s T mu hmu,
    ← visitUnionGreenKernel_comp_poles hlam hLam A H2 s T rho hrho,
    ← visitUnionExitKernel_comp_poles hlam hLam A H2 s T mu hlarge,
    ← visitUnionExitKernel_comp_poles hlam hLam A H1 s T mu hmu,
    ← visitUnionExitKernel_comp_poles hlam hLam A H2 s T rho hrho] at h
  exact h

/-! # Unconditional active and waiting steps of the physical visit recursion -/

/-- Every actual active visit has the genuine outer Green and exit splitting. -/
theorem visitEntrance_nested
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) n :
    let gamma := visitEntrancePiece hlam hLam A c J s T P n
    let beta := visitOutgoingPiece hlam hLam A c J s T P n
    visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T ∘ₘ gamma =
      visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ gamma +
        visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T ∘ₘ beta ∧
    visitUnionExitKernel hlam hLam A J.toFiniteUnion s T ∘ₘ gamma =
      (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ gamma).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        visitUnionExitKernel hlam hLam A J.toFiniteUnion s T ∘ₘ beta := by
  have h := visitUnion_nested hlam hLam A (visitActiveUnion c J) J.toFiniteUnion
    (by
      rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
      exact inter_subset_right) s T hT (visitEntrancePiece hlam hLam A c J s T P n)
    (visitEntrancePiece_ae_activePole hlam hLam A c J s T P hP n)
  simpa [visitActive_internalExit, visitOutgoingPiece, visitBeta, visitEntrancePiece] using h

/-- Every actual waiting visit has the genuine outer Green and exit splitting. -/
theorem visitOutgoing_nested
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P n :
    let beta := visitOutgoingPiece hlam hLam A c J s T P n
    let gamma := visitEntrancePiece hlam hLam A c J s T P (n + 1)
    visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T ∘ₘ beta =
      visitUnionGreenKernel hlam hLam A (visitWaitingUnion c J) s T ∘ₘ beta +
        visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T ∘ₘ gamma ∧
    visitUnionExitKernel hlam hLam A J.toFiniteUnion s T ∘ₘ beta =
      (visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T ∘ₘ beta).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        visitUnionExitKernel hlam hLam A J.toFiniteUnion s T ∘ₘ gamma := by
  have h := visitUnion_nested hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
    (by
      rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
      exact sdiff_subset) s T hT (visitOutgoingPiece hlam hLam A c J s T P n)
    ((ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
      (visitOutgoingFace_subset_waitingPole c J s T))
  simpa [visitWaiting_internalExit, visitEntrancePiece, visitGamma, visitOutgoingPiece, visitBeta] using h

/-! # The initial waiting split for the actual physical visit recursion -/

/-- Composing any physical kernel with a point mass evaluates that kernel. -/
theorem visitKernel_comp_dirac (k : Kernel Point Point) P :
    k ∘ₘ Measure.dirac P = k P := Measure.dirac_bind k.measurable P

/-- The actual initial visit satisfies both outer Green and exit decompositions. -/
theorem visitInitial_nested
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    let gamma := visitEntrancePiece hlam hLam A c J s T P 0
    let GW := visitUnionGreenKernel hlam hLam A (visitWaitingUnion c J) s T
    let EW := visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T
    visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T P =
      visitInitialGreen P (visitEntranceInterval c) GW +
        visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T ∘ₘ gamma ∧
    visitUnionExitKernel hlam hLam A J.toFiniteUnion s T P =
      visitInitialExit P (visitEntranceInterval c) (finiteUnionExitSet J.toFiniteUnion s T) EW +
        visitUnionExitKernel hlam hLam A J.toFiniteUnion s T ∘ₘ gamma := by
  classical
  by_cases hi : P.velocity 0 ∈ closure (visitEntranceInterval c).carrier
  · simp only [visitEntrancePiece, visitGamma, visitInitial, visitInitialGreen,
      visitInitialExit, ite_eq_left hi, visitKernel_comp_dirac, zero_add, and_self]
  · have h := visitUnion_nested hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
      (by
        rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
        exact sdiff_subset) s T hT (Measure.dirac P) ((ae_dirac_iff (measurableSet_visitPoleSet _ s T)).mpr (by
        refine ⟨hP.1, hP.2.1, ?_⟩
        rw [visitWaitingUnion_carrier]
        exact ⟨hP.2.2, hi⟩))
    simpa [visitWaiting_internalExit, visitKernel_comp_dirac, visitEntrancePiece, visitGamma,
      visitInitial, visitInitialGreen, visitInitialExit, ite_eq_right hi] using h

/-! # Unconditional finite alternating Green and exit identities -/

/-- The actual Green kernels satisfy the source's finite alternating identity. -/
theorem visitAlternating_green
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N :
    let GA := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
    let GW := visitUnionGreenKernel hlam hLam A (visitWaitingUnion c J) s T
    let GO := visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T
    let gamma := visitEntrancePiece hlam hLam A c J s T P
    let beta := visitOutgoingPiece hlam hLam A c J s T P
    GO P = visitInitialGreen P (visitEntranceInterval c) GW +
      ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N := by
  apply alternating_green_of_nested_splitting
  · exact (visitInitial_nested hlam hLam A c J s T hT P hP).1
  · intro n
    exact (visitEntrance_nested hlam hLam A c J s T hT P hP n).1
  · intro n
    exact (visitOutgoing_nested hlam hLam A c J s T hT P n).1

/-! # Positive partial bounds from the actual alternating identities -/

/-- Positive terms of a finite alternating identity are bounded by the original measure. -/
theorem visit_positive_partial_le mu initial remainder
    (active waiting : ℕ → Measure Point) N
    (h : mu = initial + ∑ n ∈ Finset.range N, (active n + waiting n) + remainder) :
    ∑ n ∈ Finset.range N, active n ≤ mu := by
  intro B
  rw [h]
  simp
  calc
    _ ≤ ∑ n ∈ Finset.range N, (active n B + waiting n B) :=
      Finset.sum_le_sum (fun n _ => le_add_of_nonneg_right zero_le)
    _ ≤ initial B + ∑ n ∈ Finset.range N, (active n B + waiting n B) :=
      le_add_of_nonneg_left zero_le
    _ ≤ _ := le_add_of_nonneg_right zero_le

/-- The actual active Green occupations in any finite visit sum are dominated by the outer Green. -/
theorem visitActiveGreen_partial_le
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T) (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N :
    ∑ n ∈ Finset.range N,
      visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hlam hLam A c J s T P n ≤
          visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T P :=
  visit_positive_partial_le _ _ _ _ _ N
    (visitAlternating_green hlam hLam A c J s T hT P hP N)

/-- Finite sums of finite measures evaluate in real mass by summing their real masses. -/
theorem visit_partial_real_mass (mu : ℕ → Measure Point) [∀ n, IsFiniteMeasure (mu n)]
    N B (_hB : MeasurableSet B) :
    ((∑ n ∈ Finset.range N, mu n) B).toReal = ∑ n ∈ Finset.range N, (mu n B).toReal := by
  rw [Measure.finsetSum_apply]
  exact ENNReal.toReal_sum (fun n _ => measure_ne_top (mu n) B)

/-! # Actual supported exit mixtures split into outer exits and internal visit faces -/

/-- The retained active exit term of the counting proof is exactly the actual outer exit term. -/
theorem visitActiveExitKernel_retained_eq_outer
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) c J s T (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet (visitActiveUnion c J) s T) :
    let O := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu
    O.restrict (visitBoundary s T (visitActiveInterval c) J)ᶜ =
      O.restrict (finiteUnionExitSet J.toFiniteUnion s T) := by
  rw [← visitActive_internalExit]
  let H1 := visitActiveUnion c J
  have hsub : H1.carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
    exact inter_subset_right
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ p ∂(visitUnionExitKernel hlam hLam A H1 s T ∘ₘ mu), p ∈ finiteUnionExitSet H1 s T from by
      rw [ae_iff, visitUnionExitKernel_comp_poles hlam hLam A H1 s T mu hmu]
      exact finiteUnionExitMixture_compl_exit hlam hLam A H1 s T _
        (visitUnionPoleMeasure_ae_time_gt H1 s T mu hmu)]
    with p hp
  apply propext
  constructor
  · intro hn
    have hh := (congrArg (p ∈ ·)
      (show finiteUnionExitSet H1 s T = (finiteUnionExitSet H1 s T ∩ finiteUnionExitSet J.toFiniteUnion s T) ∪ finiteUnionInternalExit H1 J.toFiniteUnion s T from by
          ext p
          constructor
          · intro hp
            rcases hp with hp | hp
            · exact Or.inl ⟨Or.inl hp, Or.inl ⟨hp.1, closure_mono hsub hp.2⟩⟩
            · by_cases hv : p.velocity 0 ∈ J.toFiniteUnion.carrier
              · exact Or.inr ⟨hp.1, hp.2.1, hp.2.2, hv⟩
              · refine Or.inl ⟨Or.inr hp, Or.inr ⟨hp.1, hp.2.1, ?_⟩⟩
                rw [frontier, J.toFiniteUnion.isOpen_carrier.interior_eq]
                exact ⟨closure_mono hsub (frontier_subset_closure hp.2.2), hv⟩
          · rintro (hp | hp)
            · exact hp.1
            · exact finiteUnionInternalExit_subset_exit H1 J.toFiniteUnion s T hp)).mp hp
    rcases hh with hh | hh
    · exact hh.2
    · exact False.elim (hn hh)
  · intro ho hi
    exact Set.disjoint_left.mp (by
        apply Set.disjoint_left.mpr
        intro p hp hs
        rcases hp with hp | hp
        · exact (ne_of_lt hs.2.1) hp.1
        · exact Set.disjoint_left.mp
            (disjoint_frontier_iff_isOpen.mpr J.toFiniteUnion.isOpen_carrier) hp.2.2 hs.2.2.2) ho hi

/-! # The actual retained exit terms have total partial mass at most one -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The real masses of all retained active exits in a finite visit sum add to at most one. -/
theorem visitRetainedExit_partial_real_mass_le_one c J s T (hT : s < T)
    P (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N :
    ∑ n ∈ Finset.range N,
      (((visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hlam hLam A c J s T P n).restrict
          (visitBoundary s T (visitActiveInterval c) J)ᶜ) univ).toReal ≤ 1 := by
  have hr := ENNReal.toReal_mono (by simp)
    (((show ∑ n ∈ Finset.range N, (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ visitEntrancePiece hlam hLam A c J s T P n).restrict (finiteUnionExitSet J.toFiniteUnion s T) ≤ visitUnionExitKernel hlam hLam A J.toFiniteUnion s T P from visit_positive_partial_le _ _ _ _ _ N
        (by
          apply alternating_exit_of_nested_splitting
          · exact (visitInitial_nested hlam hLam A c J s T hT P hP).2
          · intro n
            exact (visitEntrance_nested hlam hLam A c J s T hT P hP n).2
          · intro n
            exact (visitOutgoing_nested hlam hLam A c J s T hT P n).2)) univ).trans
      (show visitUnionExitKernel hlam hLam A J.toFiniteUnion s T P univ ≤ 1 from by
          classical
          change (if hp : P ∈ visitPoleSet J.toFiniteUnion s T then
            finiteUnionExit hlam hLam A J.toFiniteUnion T
              (visitPoleInclusion J.toFiniteUnion s T ⟨P, hp⟩) else 0) univ ≤ 1
          split
          · simp
          · exact zero_le))
  rw [ENNReal.toReal_one, visit_partial_real_mass _ N univ MeasurableSet.univ] at hr
  convert hr using 1
  apply Finset.sum_congr rfl
  intro n _
  rw [visitActiveExitKernel_retained_eq_outer hlam hLam A c J s T _
    (visitEntrancePiece_ae_activePole hlam hLam A c J s T P hP n)]

/-- On an interior physical pole, the single-interval union kernel is the original strip Green. -/
theorem visitOuterGreen_eq_strip J s T P
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    visitUnionGreenKernel hlam hLam A J.toFiniteUnion s T P =
      stripGreen hlam hLam A J T
        ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩ := by
  classical
  change (if ht : P ∈ visitPoleSet J.toFiniteUnion s T then
    finiteUnionGreen hlam hLam A J.toFiniteUnion T
      (visitPoleInclusion _ s T ⟨P, ht⟩) else 0) = _
  rw [dite_eq_left ⟨hP.1, hP.2.1, by simpa [Interval.toFiniteUnion_carrier] using hP.2.2⟩]
  rfl

end

/-! # Actual waiting-domain occupation gives no mass to core velocities -/

/-- The core lies in the closed entrance interval. -/
theorem visitCore_subset_closedEntrance (c : Clock) : c.core ⊆ closure c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne]
  intro v hv
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- The actual waiting union is disjoint from the core. -/
theorem visitWaiting_disjoint_core c J :
    Disjoint (visitWaitingUnion c J).carrier c.core := by
  rw [visitWaitingUnion_carrier]
  exact Set.disjoint_left.mpr fun v hv hc => hv.2 (visitCore_subset_closedEntrance c hc)

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Actual componentwise Green measures are supported in the union's velocity carrier. -/
theorem visitUnionGreen_ae_velocity H (T : ℝ)
    p :
    ∀ᵐ q ∂finiteUnionGreen hlam hLam A H T p, q.velocity 0 ∈ H.carrier :=
      (stripGreenOfKernel_ae_mem_stripPast
        (H.component (finiteUnionPoleIndex H T p)) _ T (finiteUnionComponentPole H T p)).mono
          (fun _ hq => H.component_subset _ hq.2)

/-- Every actual waiting Green kernel gives zero occupation to the core. -/
theorem visitWaitingGreenKernel_core_zero c J s T p :
    visitUnionGreenKernel hlam hLam A (visitWaitingUnion c J) s T p
      {q | q.velocity 0 ∈ c.core} = 0 := by
  classical
  change (if hp : p ∈ visitPoleSet (visitWaitingUnion c J) s T then
    finiteUnionGreen hlam hLam A (visitWaitingUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0) {q | q.velocity 0 ∈ c.core} = 0
  split
  · rename_i hp
    have hz := ae_iff.mp (visitUnionGreen_ae_velocity hlam hLam A (visitWaitingUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩))
    apply le_antisymm _ zero_le
    apply (measure_mono (show {q : Point | q.velocity 0 ∈ c.core} ⊆
        {q | q.velocity 0 ∉ (visitWaitingUnion c J).carrier} from
      fun _ hc hv => Set.disjoint_left.mp (visitWaiting_disjoint_core c J) hv hc)).trans_eq hz
  · rfl

end

/-! # The capacity bound for the actual sum of active visit occupations -/

/-- Actual active Green mixtures are supported in the open active velocity interval. -/
theorem visitActiveGreenMixture_ae_active
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T
    (mu : Measure Point) :
    ∀ᵐ q ∂(visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu),
      q.velocity 0 ∈ c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ visitPoleSet (visitActiveUnion c J) s T then
    finiteUnionGreen hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)).mono fun q hq =>
        ((visitActiveUnion_carrier c J).le hq).1
  · simp

open scoped ENNReal

/-! # Passing uniform finite partial counting bounds to the full counting measure -/

/-- A uniform mass bound on finite partial sums bounds the full positive measure sum. -/
theorem visit_sum_mass_le_of_partial_mass_le {X} [MeasurableSpace X]
    (mu : ℕ → Measure X) C
    (hC : ∀ N, (∑ n ∈ Finset.range N, mu n) univ ≤ C) :
    Measure.sum mu univ ≤ C := by
  rw [Measure.sum_apply _ MeasurableSet.univ]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  simpa using hC N

/-! # The quadratic vanishes on every outgoing internal face -/

/-- Every outgoing visit is concentrated on the zero set of the physical quadratic. -/
theorem visitQuadratic_ae_zero_outgoing
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T
    P n :
    ∀ᵐ p ∂visitOutgoingPiece hlam hLam A c J s T P n,
      visitQuadratic c (p.velocity 0) = 0 := by
  apply (ae_restrict_mem
    (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
  intro p hp
  suffices hv : p.velocity 0 ∈ frontier c.active by
    have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
      nlinarith [c.positive]
    rw [Clock.active, frontier_Ioo ho] at hv
    rcases hv with hv | hv
    · exact hv ▸ (visitQuadratic_endpoints c).1
    · exact hv ▸ (visitQuadratic_endpoints c).2
  exact hp.2.2.1

/-- The outgoing contribution to the summed quadratic identity is exactly zero. -/
theorem visitQuadratic_outgoing_integral_zero
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T
    P n :
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂visitOutgoingPiece hlam hLam A c J s T P n) = 0 := by
  rw [integral_congr_ae (visitQuadratic_ae_zero_outgoing hlam hLam A c J s T P n)]
  simp

/-! # Closed velocity support and quadratic integrability for actual active exit mixtures -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Actual union exits remain in the closure of the physical union velocity carrier. -/
theorem visitUnionExit_ae_velocity H T
    p :
    ∀ᵐ q ∂finiteUnionExit hlam hLam A H T p,
      q.velocity 0 ∈ closure H.carrier := by
  let I := H.component (finiteUnionPoleIndex H T p)
  filter_upwards [stripExitOfRealization_ae_closed_future hlam hLam A I
    (stripEvolution hlam hLam A I)
    (stripEvolution_spec hlam hLam A I) T (finiteUnionComponentPole H T p)] with q hq
  apply closure_mono (H.component_subset (finiteUnionPoleIndex H T p))
  change q.velocity 0 ∈ closure I.carrier
  simpa [Interval.carrier, closure_Ioo I.ordered.ne] using hq.2.2

/-- Every active exit kernel is concentrated on the closed active interval. -/
theorem visitActiveExitKernel_ae_velocity c J s T p :
    ∀ᵐ q ∂visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T p,
      q.velocity 0 ∈ closure c.active := by
  classical
  change ∀ᵐ q ∂(if hp : p ∈ visitPoleSet (visitActiveUnion c J) s T then
    finiteUnionExit hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    apply (visitUnionExit_ae_velocity hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)).mono
    intro q hq
    apply closure_mono _ hq
    rw [visitActiveUnion_carrier]
    exact inter_subset_left
  · simp

/-- Integrating the active exit family preserves its closed physical velocity support. -/
theorem visitActiveExitMixture_ae_velocity c J s T
    (mu : Measure Point) :
    ∀ᵐ q ∂(visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  exact Filter.Eventually.of_forall
    (visitActiveExitKernel_ae_velocity hlam hLam A c J s T)

/-- The source quadratic is integrable against each finite actual active exit mixture. -/
theorem visitQuadratic_integrable_activeExitMixture c J s T
    (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    ((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
  filter_upwards [visitActiveExitMixture_ae_velocity hlam hLam A c J s T mu] with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

end

/-! # The genuine quadratic Green identity integrated over each actual entrance -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (J : Interval) (s T : ℝ) (P : Point)
  (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier)
include hP

/-- Every actual entrance satisfies the integrated quadratic identity on its active domain. -/
theorem visitQuadratic_entrance_green_identity n :
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂visitEntrancePiece hlam hLam A c J s T P n) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂(visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ
          visitEntrancePiece hlam hLam A c J s T P n)) +
      ∫ p, 2 * A.a (p.position 0) (p.velocity 0)
        ∂(visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ
          visitEntrancePiece hlam hLam A c J s T P n) := by
  classical
  let mu := visitEntrancePiece hlam hLam A c J s T P n
  let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
  let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
  let f := fun p : Point => visitQuadratic c (p.velocity 0)
  let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
  have hE :=
    visitQuadratic_integrable_activeExitMixture hlam hLam A c J s T mu
  have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable hlam A _
  have hiE : Integrable (∫ q, f q ∂E ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hE
    exact hE.integral_comp
  have hiG : Integrable (∫ q, g q ∂G ·) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    exact hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) + ∫ q, g q ∂G p := by
    filter_upwards [visitEntrancePiece_ae_activePole hlam hLam A c J s T P hP n]
      with p hp
    let ep := visitPoleInclusion (visitActiveUnion c J) s T ⟨p, hp⟩
    have he : E p = finiteUnionExit hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then
        finiteUnionExit hlam hLam A (visitActiveUnion c J) T
          (visitPoleInclusion _ s T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left]
    have hg : G p = finiteUnionGreen hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then
        finiteUnionGreen hlam hLam A (visitActiveUnion c J) T
          (visitPoleInclusion _ s T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left]
    have hh := visitQuadratic_active_identity hlam hLam A c J T ep
    have hn : (fun q : Point => -2 * A.a (q.position 0) (q.velocity 0)) = -g := by
      funext q
      dsimp [g]
      ring
    rw [← he, ← hg, hn] at hh
    change f p = (∫ q, f q ∂E p) - ∫ q, -g q ∂G p at hh
    rw [integral_neg, sub_neg_eq_add] at hh
    exact hh
  rw [integral_congr_ae hp, integral_add hiE hiG]
  rw [nested_integral_bind mu E E.measurable f hE,
    nested_integral_bind mu G G.measurable g hG]

/-- The genuine per-entrance count inequality follows from the actual quadratic Green identity. -/
theorem visitQuadratic_entrance_mass_bound n :
    let mu := visitEntrancePiece hlam hLam A c J s T P n
    let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
    let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    5 * c.r ^ 2 / 16 * (mu univ).toReal ≤
      9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal +
        2 * Lam * ((G ∘ₘ mu) univ).toReal := by
  let mu := visitEntrancePiece hlam hLam A c J s T P n
  let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
  let B := visitBoundary s T (visitActiveInterval c) J
  have hiE := visitQuadratic_integrable_activeExitMixture hlam hLam A c J s T mu
  have hz : (∫ p, visitQuadratic c (p.velocity 0) ∂(E ∘ₘ mu).restrict B) = 0 :=
    visitQuadratic_outgoing_integral_zero hlam hLam A c J s T P n
  have hs := integral_add_compl (measurableSet_visitBoundary s T (visitActiveInterval c) J) hiE
  rw [hz, zero_add] at hs
  have visitQuadratic_entrance_integral_lower :
    5 * c.r ^ 2 / 16 * (visitEntrancePiece hlam hLam A c J s T P n univ).toReal ≤
    ∫ p, visitQuadratic c (p.velocity 0)
      ∂visitEntrancePiece hlam hLam A c J s T P n := by
    have hb := integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16))
      (show Integrable (fun p => visitQuadratic c (p.velocity 0)) (visitEntrancePiece hlam hLam A c J s T P n) from by
          apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
            ((visitQuadratic_smooth c).continuous.comp ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
          filter_upwards [visitGamma_ae_closedEntrance P c J s T
            (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T)
            (visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T) n] with p hp
          rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact visitQuadratic_le c _
          · exact (by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
              (visitQuadratic_entrance_lower c hp)) (by
      filter_upwards [visitGamma_ae_closedEntrance P c J s T
        (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T)
        (visitUnionExitKernel hlam hLam A (visitWaitingUnion c J) s T) n] with p hp
      exact visitQuadratic_entrance_lower c hp)
    simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using hb
  refine (visitQuadratic_entrance_integral_lower).trans
    ((visitQuadratic_entrance_green_identity hlam hLam A c J s T P hP n).le.trans
      (add_le_add (hs.symm.le.trans ?_) (visitCoefficient_integral_le hlam A (visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu))))
  simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using integral_mono_ae
    (hiE.restrict)
    (integrable_const (9 * c.r ^ 2 / 16))
    (Filter.Eventually.of_forall (fun p => visitQuadratic_le c (p.velocity 0)))

end

/-! # The numerical consequence of the source's quadratic visit estimate -/

/-! # Finiteness and uniform mass bounds for the actual entrance counting measure -/

section
variable {lam Lam : ℝ}

/-- The actual finite entrance count satisfies the quadratic source estimate. -/
theorem visitCount_partial_quadratic_bound hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) N :
    5 / 16 * c.r ^ 2 *
      ((∑ n ∈ Finset.range N, visitEntrancePiece hlam hLam A c J s T P n) univ).toReal ≤
        9 / 16 * c.r ^ 2 + 6 * Lam / lam * ((J.hi - J.lo) / 2) * c.r := by
  have h :
    let mu := visitEntrancePiece hlam hLam A c J s T P
    let E := visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T
    let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    5 * c.r ^ 2 / 16 * (∑ n ∈ Finset.range N, (mu n univ).toReal) ≤
      9 * c.r ^ 2 / 16 *
        (∑ n ∈ Finset.range N, (((E ∘ₘ mu n).restrict Bᶜ) univ).toReal) +
      2 * Lam * (∑ n ∈ Finset.range N, ((G ∘ₘ mu n) univ).toReal) := by
    simpa only [Finset.mul_sum, Finset.sum_add_distrib] using (Finset.sum_le_sum (s := Finset.range N)
      (fun n _ => visitQuadratic_entrance_mass_bound hlam hLam A c J s T P hP n))
  have hg :
    ∑ n ∈ Finset.range N,
    ((visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ
      visitEntrancePiece hlam hLam A c J s T P n) univ).toReal ≤
        (J.hi - J.lo) / lam * (3 * c.r / 2) := by
    let gm := fun n => visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ
      visitEntrancePiece hlam hLam A c J s T P n
    let U : Set Point := {p | p.velocity 0 ∈ c.active}
    have heq : ∀ n, gm n univ = gm n U := by
      intro n
      have hh := congrArg (· univ) (Measure.restrict_eq_self_of_ae_mem
        (visitActiveGreenMixture_ae_active hlam hLam A c J s T
          (visitEntrancePiece hlam hLam A c J s T P n)))
      change (gm n).restrict U univ = _ at hh
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hh
      exact hh.symm
    have hm := visitActiveGreen_partial_le hlam hLam A c J s T hT P hP N U
    rw [visitOuterGreen_eq_strip hlam hLam A J s T P hP] at hm
    have hc := strip_capacity hlam hLam A J T
      ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩ (visitActiveInterval c)
    have hw : (visitActiveInterval c).hi - (visitActiveInterval c).lo = 3 * c.r / 2 := by
      dsimp [visitActiveInterval]
      ring
    rw [hw] at hc
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans hc)
    rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (sub_pos.mpr J.ordered).le hlam.le)
      (div_nonneg (mul_nonneg (by norm_num) c.positive.le) (by norm_num))), visit_partial_real_mass _ N U
      (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)] at hb
    convert hb using 1
    grind
  have hh := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (visitRetainedExit_partial_real_mass_le_one hlam hLam A c J s T hT P hP N) (by positivity))
    (mul_le_mul_of_nonneg_left hg (by linarith)))
  rw [visit_partial_real_mass _ N univ MeasurableSet.univ]
  convert hh using 1 <;> ring

/-- One ellipticity constant bounds the genuine full visit count in every bounded outer strip. -/
theorem exists_visitCount_mass_constant
    hlam hLam :
    ∃ C, 0 < C ∧
      ∀ (A : SmoothAutonomous lam Lam) c J s T (_hT : s < T)
        P (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier),
        Measure.sum (visitEntrancePiece hlam hLam A c J s T P) univ ≤
          ENNReal.ofReal (C * (1 + ((J.hi - J.lo) / 2) / c.r)) := by
  obtain ⟨C, hC, hc⟩ :
    ∃ C, 0 < C ∧ ∀ R r M, 0 < R → 0 < r →
    5 / 16 * r ^ 2 * M ≤ 9 / 16 * r ^ 2 + 6 * Lam / lam * R * r →
    M ≤ C * (1 + R / r) := by
    let K := 96 * Lam / (5 * lam)
    have hK : 0 < K := div_pos (mul_pos (by norm_num) (hlam.trans_le hLam)) (by positivity)
    refine ⟨9 / 5 + K, by linarith, ?_⟩
    intro R r M hR hr h
    have hb : M ≤ 9 / 5 + 96 * Lam / (5 * lam) * (R / r) := by
      have hp : 0 < 5 / 16 * r ^ 2 := by positivity
      have he : 5 / 16 * r ^ 2 * (9 / 5 + 96 * Lam / (5 * lam) * (R / r)) =
          9 / 16 * r ^ 2 + 6 * Lam / lam * R * r := by
        field_simp
        ring
      nlinarith
    nlinarith only [hb, div_pos hR hr, hK]
  refine ⟨C, hC, ?_⟩
  intro A c J s T hT P hP
  apply visit_sum_mass_le_of_partial_mass_le
  intro N
  have hw := sub_pos.mpr J.ordered
  have hr := c.positive
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) (by positivity)).mpr
  exact hc ((J.hi - J.lo) / 2) c.r _ (by linarith [J.ordered]) c.positive
    (visitCount_partial_quadratic_bound hlam hLam A c J s T hT P hP N)

/-- The actual full entrance count is finite, without assuming its finiteness in the proof. -/
theorem visitCount_isFiniteMeasure hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T (hT : s < T)
    P (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    IsFiniteMeasure (Measure.sum (visitEntrancePiece hlam hLam A c J s T P)) := by
  obtain ⟨C, _, hc⟩ := exists_visitCount_mass_constant hlam hLam
  exact ⟨(hc A c J s T hT P hP).trans_lt ENNReal.ofReal_lt_top⟩

end

/-! # The source's cylinder entrance count and its uniform radius dependence -/

/-- A forward-cylinder start has the literal strict physical pole support used by visits. -/
theorem visitCylinderStart_mem (Z0 : Point) R hR (P : Point)
    (hP : P ∈ forwardCylinder Z0 R hR) :
    Z0.time < P.time ∧ P.time < Z0.time + R ^ 2 ∧
      P.velocity 0 ∈ (capacityCylinderInterval Z0 R hR).carrier :=
  ⟨hP.1, hP.2.1, (capacityCylinderPole Z0 P R hR hP).2.2⟩

/-- The actual cylinder counting measure is finite. -/
theorem visitStartsQ_isFiniteMeasure
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c Z0 R hR
    P hP :
    IsFiniteMeasure (visitStartsQ hlam hLam A c Z0 R hR P hP) :=
  visitCount_isFiniteMeasure hlam hLam A c (capacityCylinderInterval Z0 R hR)
    Z0.time (Z0.time + R ^ 2) (by nlinarith [sq_pos_of_pos hR]) P
      (visitCylinderStart_mem Z0 R hR P hP)

/-- One ellipticity constant bounds every actual cylinder count by `C * (1 + R / r)`. -/
theorem exists_visitStartsQ_mass_constant {lam Lam}
    hlam hLam :
    ∃ C, 0 < C ∧
      ∀ (A : SmoothAutonomous lam Lam) c Z0 R hR
        P hP,
        visitStartsQ hlam hLam A c Z0 R hR P hP univ ≤
          ENNReal.ofReal (C * (1 + R / c.r)) := by
  obtain ⟨C, hC, hc⟩ := exists_visitCount_mass_constant hlam hLam
  refine ⟨C, hC, ?_⟩
  intro A c Z0 R hR P hP
  have h := hc A c (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2)
    (by nlinarith [sq_pos_of_pos hR]) P (visitCylinderStart_mem Z0 R hR P hP)
  have hw : ((capacityCylinderInterval Z0 R hR).hi -
      (capacityCylinderInterval Z0 R hR).lo) / 2 = R := by
    dsimp [capacityCylinderInterval]
    ring
  simpa [hw, visitStartsQ] using h

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
