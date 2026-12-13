module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripCoordinates
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Finset
open scoped Classical
open MeasureTheory ProbabilityTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)

/-- An actual supported physical exit mixture lies on its prescribed finite-union exit set. -/
theorem visitUnionExitKernel_comp_ae_exit
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    ∀ᵐ p ∂(visitUnionExitKernel hH hLE hlam hLam A H s T ∘ₘ mu),
      p ∈ finiteUnionExitSet H s T := by
  rw [ae_iff, visitUnionExitKernel_comp_poles hH hLE hlam hLam A H s T mu hmu]
  exact finiteUnionExitMixture_compl_exit hH hLE hlam hLam A H s T _
    (visitUnionPoleMeasure_ae_time_gt H s T mu hmu)

/-- Retaining everything except internal restarts is precisely restriction to actual outer exits. -/
theorem visitUnionExitKernel_retained_eq_outer
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H1 s T) :
    let O := visitUnionExitKernel hH hLE hlam hLam A H1 s T ∘ₘ mu
    O.restrict (finiteUnionInternalExit H1 H2 s T)ᶜ =
      O.restrict (finiteUnionExitSet H2 s T) := by
  apply Measure.restrict_congr_set
  filter_upwards [visitUnionExitKernel_comp_ae_exit hH hLE hlam hLam A H1 s T mu hmu]
    with p hp
  apply propext
  constructor
  · intro hn
    have hh := (congrArg (fun S : Set Point => p ∈ S)
      (finiteUnionExitSet_nested_split H1 H2 hsub s T)).mp hp
    rcases hh with hh | hh
    · exact hh.2
    · exact False.elim (hn hh)
  · intro ho hi
    exact disjoint_left.mp (finiteUnionExitSet_disjoint_internal H1 H2 s T) ho hi

/-- The retained active exit term of the counting proof is exactly the actual outer exit term. -/
theorem visitActiveExitKernel_retained_eq_outer
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet (visitActiveUnion c J) s T) :
    let O := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu
    O.restrict (visitBoundary s T (visitActiveInterval c) J)ᶜ =
      O.restrict (finiteUnionExitSet J.toFiniteUnion s T) := by
  rw [← visitActive_internalExit c J s T]
  have hsub : (visitActiveUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
    exact inter_subset_right
  exact visitUnionExitKernel_retained_eq_outer hH hLE hlam hLam A _ _ hsub s T mu hmu

section
variable (P : Point)

/-- Incoming restriction puts every later entrance strictly inside the active spacetime strip. -/
theorem visitGamma_ae_activePole (c : Clock) (J : Interval) (s T : ℝ)
    (exitActive exitWaiting : Kernel Point Point)
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    ∀ᵐ p ∂visitGamma P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J)
      (visitBoundary s T (visitActiveInterval c) J) exitActive exitWaiting n,
      p ∈ visitPoleSet (visitActiveUnion c J) s T := by
  cases n with
  | zero =>
    change ∀ᵐ p ∂visitInitial P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J) exitWaiting,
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

/-- Every active outgoing measure is supported strictly inside the waiting spacetime strip. -/
theorem visitBeta_ae_waitingPole (c : Clock) (J : Interval) (s T : ℝ)
    (exitActive exitWaiting : Kernel Point Point) (n : ℕ) :
    ∀ᵐ p ∂visitBeta P (visitEntranceInterval c)
      (visitBoundary s T (visitEntranceInterval c) J)
      (visitBoundary s T (visitActiveInterval c) J) exitActive exitWaiting n,
      p ∈ visitPoleSet (visitWaitingUnion c J) s T :=
  (ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
    (visitOutgoingFace_subset_waitingPole c J s T)

/-- The actual entrance family satisfies the corrected nested theorem's source support. -/
theorem visitEntrancePiece_ae_activePole
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    ∀ᵐ p ∂visitEntrancePiece hH hLE hlam hLam A c J s T P n,
      p ∈ visitPoleSet (visitActiveUnion c J) s T :=
  visitGamma_ae_activePole P c J s T _ _ hP n

/-- The actual outgoing family satisfies the corrected nested theorem's source support. -/
theorem visitOutgoingPiece_ae_waitingPole
    (n : ℕ) :
    ∀ᵐ p ∂visitOutgoingPiece hH hLE hlam hLam A c J s T P n,
      p ∈ visitPoleSet (visitWaitingUnion c J) s T :=
  visitBeta_ae_waitingPole P c J s T _ _ n

/-- Every entrance, including the possible initial atom, lies in the closed entrance interval. -/
theorem visitGamma_ae_closedEntrance (c : Clock) (J : Interval) (s T : ℝ)
    (exitActive exitWaiting : Kernel Point Point) (n : ℕ) :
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

/-- The physical quadratic is integrable against every actual finite entrance piece. -/
theorem visitQuadratic_integrable_entrance (n : ℕ) :
    Integrable (fun p => visitQuadratic c (p.velocity 0))
      (visitEntrancePiece hH hLE hlam hLam A c J s T P n) := by
  have hc : Continuous (fun p : Point => visitQuadratic c (p.velocity 0)) :=
    (visitQuadratic_smooth c).continuous.comp ((continuous_apply 0).comp continuous_velocity)
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16)) hc.measurable.aestronglyMeasurable
  filter_upwards [visitGamma_ae_closedEntrance P c J s T
    (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T)
    (visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T) n] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact visitQuadratic_le c _
  · exact (by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
      (visitQuadratic_entrance_lower c hp)

/-- The exact five-sixteenths lower bound survives integration, with the initial atom included. -/
theorem visitQuadratic_entrance_integral_lower (n : ℕ) :
    5 * c.r ^ 2 / 16 * (visitEntrancePiece hH hLE hlam hLam A c J s T P n univ).toReal ≤
      ∫ p, visitQuadratic c (p.velocity 0)
        ∂visitEntrancePiece hH hLE hlam hLam A c J s T P n := by
  have hi := visitQuadratic_integrable_entrance hH hLE hlam hLam A c J s T P n
  have hb := integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16)) hi (by
    filter_upwards [visitGamma_ae_closedEntrance P c J s T
      (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T)
      (visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T) n] with p hp
    exact visitQuadratic_entrance_lower c hp)
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using hb

end

/-- Actual union exits remain in the closure of the physical union velocity carrier. -/
theorem visitUnionExit_ae_velocity
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ)
    (p : FiniteUnionPole H (T : WithTop ℝ)) :
    ∀ᵐ q ∂finiteUnionExit hH hLE hlam hLam A H T p,
      q.velocity 0 ∈ closure H.carrier := by
  let I := H.component (finiteUnionPoleIndex H T p)
  filter_upwards [stripExitOfRealization_ae_closed_future hH hlam hLam A I
    (stripEvolution hH hLE hlam hLam A I)
    (stripEvolution_spec hH hLE hlam hLam A I) T (finiteUnionComponentPole H T p)] with q hq
  apply closure_mono (H.component_subset (finiteUnionPoleIndex H T p))
  change q.velocity 0 ∈ closure I.carrier
  simpa only [Interval.carrier, closure_Ioo I.ordered.ne] using hq.2.2

/-- Every active exit kernel is concentrated on the closed active interval. -/
theorem visitActiveExitKernel_ae_velocity (p : Point) :
    ∀ᵐ q ∂visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T p,
      q.velocity 0 ∈ closure c.active := by
  classical
  change ∀ᵐ q ∂(if hp : p ∈ visitPoleSet (visitActiveUnion c J) s T then
    finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    apply (visitUnionExit_ae_velocity hH hLE hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)).mono
    intro q hq
    apply closure_mono _ hq
    rw [visitActiveUnion_carrier]
    exact inter_subset_left
  · simp

/-- Integrating the active exit family preserves its closed physical velocity support. -/
theorem visitActiveExitMixture_ae_velocity
    (mu : Measure Point) :
    ∀ᵐ q ∂(visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  exact Filter.Eventually.of_forall
    (visitActiveExitKernel_ae_velocity hH hLE hlam hLam A c J s T)

/-- The source quadratic is integrable against each finite actual active exit mixture. -/
theorem visitQuadratic_integrable_activeExitMixture
    (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    (((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
  filter_upwards [visitActiveExitMixture_ae_velocity hH hLE hlam hLam A c J s T mu] with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

/-- The source quadratic vanishes on both physical active endpoints. -/
theorem visitQuadratic_frontier_zero (c : Clock) {v : ℝ} (hv : v ∈ frontier c.active) :
    visitQuadratic c v = 0 := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    nlinarith [c.positive]
  rw [Clock.active, frontier_Ioo ho] at hv
  rcases hv with hv | hv
  · exact hv ▸ (visitQuadratic_endpoints c).1
  · exact hv ▸ (visitQuadratic_endpoints c).2

section
variable (P : Point) (n : ℕ)

/-- Every outgoing visit is concentrated on the zero set of the physical quadratic. -/
theorem visitQuadratic_ae_zero_outgoing :
    ∀ᵐ p ∂visitOutgoingPiece hH hLE hlam hLam A c J s T P n,
      visitQuadratic c (p.velocity 0) = 0 := by
  apply (ae_restrict_mem
    (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
  intro p hp
  apply visitQuadratic_frontier_zero c
  exact hp.2.2.1

/-- The outgoing contribution to the summed quadratic identity is exactly zero. -/
theorem visitQuadratic_outgoing_integral_zero :
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂visitOutgoingPiece hH hLE hlam hLam A c J s T P n) = 0 := by
  rw [integral_congr_ae (visitQuadratic_ae_zero_outgoing hH hLE hlam hLam A c J s T P n)]
  exact integral_zero _ _

end

/-- Every actual entrance satisfies the integrated quadratic identity on its active domain. -/
theorem visitQuadratic_entrance_green_identity (P : Point)
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂visitEntrancePiece hH hLE hlam hLam A c J s T P n) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂(visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
          visitEntrancePiece hH hLE hlam hLam A c J s T P n)) +
      ∫ p, 2 * A.a (p.position 0) (p.velocity 0)
        ∂(visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
          visitEntrancePiece hH hLE hlam hLam A c J s T P n) := by
  classical
  let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
  let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let f := fun p : Point => visitQuadratic c (p.velocity 0)
  let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
  have hE : Integrable f (E ∘ₘ mu) :=
    visitQuadratic_integrable_activeExitMixture hH hLE hlam hLam A c J s T mu
  have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable hlam A _
  have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hE
    simpa only [Kernel.const_apply] using hE.integral_comp
  have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    simpa only [Kernel.const_apply] using hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) + ∫ q, g q ∂G p := by
    filter_upwards [visitEntrancePiece_ae_activePole hH hLE hlam hLam A c J s T P hP n]
      with p hp
    let ep := visitPoleInclusion (visitActiveUnion c J) s T ⟨p, hp⟩
    have he : E p = finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then
        finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T
          (visitPoleInclusion _ s T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left hp]
    have hg : G p = finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ visitPoleSet (visitActiveUnion c J) s T then
        finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T
          (visitPoleInclusion _ s T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left hp]
    have hh := visitQuadratic_active_identity hH hLE hlam hLam A c J T ep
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
theorem visitQuadratic_entrance_mass_bound
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point)
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
    let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    5 * c.r ^ 2 / 16 * (mu univ).toReal ≤
      9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal +
        2 * Lam * ((G ∘ₘ mu) univ).toReal := by
  dsimp only
  let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
  let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let B := visitBoundary s T (visitActiveInterval c) J
  have hiE := visitQuadratic_integrable_activeExitMixture hH hLE hlam hLam A c J s T mu
  have hi := integral_mono_ae
    (hiE.restrict (s := Bᶜ))
    (integrable_const (9 * c.r ^ 2 / 16))
    (Filter.Eventually.of_forall (fun p => visitQuadratic_le c (p.velocity 0)))
  have hx : (∫ p, visitQuadratic c (p.velocity 0) ∂(E ∘ₘ mu).restrict Bᶜ) ≤
      9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal := by
    simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using hi
  have hz : (∫ p, visitQuadratic c (p.velocity 0) ∂(E ∘ₘ mu).restrict B) = 0 :=
    visitQuadratic_outgoing_integral_zero hH hLE hlam hLam A c J s T P n
  have hs := integral_add_compl (measurableSet_visitBoundary s T (visitActiveInterval c) J) hiE
  rw [hz, zero_add] at hs
  have hxfull := hs.symm.le.trans hx
  exact (visitQuadratic_entrance_integral_lower hH hLE hlam hLam A c J s T P n).trans
    ((visitQuadratic_entrance_green_identity hH hLE hlam hLam A c J s T P hP n).le.trans
      (add_le_add hxfull (visitCoefficient_integral_le hlam A (G ∘ₘ mu))))

/-- Summing actual entrance estimates gives the finite quadratic counting inequality. -/
theorem visitQuadratic_partial_mass_bound
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point)
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P
    let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    5 * c.r ^ 2 / 16 * (∑ n ∈ range N, (mu n univ).toReal) ≤
      9 * c.r ^ 2 / 16 *
        (∑ n ∈ range N, (((E ∘ₘ mu n).restrict Bᶜ) univ).toReal) +
      2 * Lam * (∑ n ∈ range N, ((G ∘ₘ mu n) univ).toReal) := by
  have h := sum_le_sum (s := range N)
    (fun n _ => visitQuadratic_entrance_mass_bound hH hLE hlam hLam A c J s T P hP n)
  dsimp only at h ⊢
  simpa only [mul_sum, sum_add_distrib] using h

/-- Every actual active visit has the genuine outer Green and exit splitting. -/
theorem visitEntrance_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    let gamma := visitEntrancePiece hH hLE hlam hLam A c J s T P n
    let beta := visitOutgoingPiece hH hLE hlam hLam A c J s T P n
    visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ gamma =
      visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ gamma +
        visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ beta ∧
    visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ gamma =
      (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ gamma).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ beta := by
  have hsub : (visitActiveUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier]
    exact inter_subset_right
  have h := visitUnion_nested hH hLE hlam hLam A (visitActiveUnion c J) J.toFiniteUnion
    hsub s T hT (visitEntrancePiece hH hLE hlam hLam A c J s T P n)
    (visitEntrancePiece_ae_activePole hH hLE hlam hLam A c J s T P hP n)
  simpa only [visitActive_internalExit, visitOutgoingPiece, visitBeta,
    visitEntrancePiece] using h

/-- Every actual waiting visit has the genuine outer Green and exit splitting. -/
theorem visitOutgoing_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (n : ℕ) :
    let beta := visitOutgoingPiece hH hLE hlam hLam A c J s T P n
    let gamma := visitEntrancePiece hH hLE hlam hLam A c J s T P (n + 1)
    visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ beta =
      visitUnionGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T ∘ₘ beta +
        visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ gamma ∧
    visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ beta =
      (visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T ∘ₘ beta).restrict
        (finiteUnionExitSet J.toFiniteUnion s T) +
        visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ gamma := by
  have hsub : (visitWaitingUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
    rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
    exact sdiff_subset
  have h := visitUnion_nested hH hLE hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
    hsub s T hT (visitOutgoingPiece hH hLE hlam hLam A c J s T P n)
    (visitOutgoingPiece_ae_waitingPole hH hLE hlam hLam A c J s T P n)
  simpa only [visitWaiting_internalExit, visitEntrancePiece, visitGamma,
    visitOutgoingPiece, visitBeta] using h

/-- Composing any physical kernel with a point mass evaluates that kernel. -/
theorem visitKernel_comp_dirac (k : Kernel Point Point) (P : Point) :
    k ∘ₘ Measure.dirac P = k P := Measure.dirac_bind k.measurable P

/-- The actual initial visit satisfies both outer Green and exit decompositions. -/
theorem visitInitial_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    let gamma := visitEntrancePiece hH hLE hlam hLam A c J s T P 0
    let GW := visitUnionGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T
    let EW := visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T
    visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T P =
      visitInitialGreen P (visitEntranceInterval c) GW +
        visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ gamma ∧
    visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T P =
      visitInitialExit P (visitEntranceInterval c) (finiteUnionExitSet J.toFiniteUnion s T) EW +
        visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T ∘ₘ gamma := by
  classical
  dsimp only
  by_cases hi : P.velocity 0 ∈ closure (visitEntranceInterval c).carrier
  · simp only [visitEntrancePiece, visitGamma, visitInitial, visitInitialGreen,
      visitInitialExit, ite_eq_left hi, visitKernel_comp_dirac, zero_add, and_self]
  · have hsub : (visitWaitingUnion c J).carrier ⊆ J.toFiniteUnion.carrier := by
      rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
      exact sdiff_subset
    have hpw : P ∈ visitPoleSet (visitWaitingUnion c J) s T := by
      refine ⟨hP.1, hP.2.1, ?_⟩
      rw [visitWaitingUnion_carrier]
      exact ⟨hP.2.2, hi⟩
    have hmu :=
      (ae_dirac_iff (measurableSet_visitPoleSet _ s T)).mpr hpw
    have h := visitUnion_nested hH hLE hlam hLam A (visitWaitingUnion c J) J.toFiniteUnion
      hsub s T hT (Measure.dirac P) hmu
    simpa only [visitWaiting_internalExit, visitKernel_comp_dirac, visitEntrancePiece,
      visitGamma, visitInitial, visitInitialGreen, visitInitialExit, ite_eq_right hi] using h

/-- The actual Green kernels satisfy the source's finite alternating identity. -/
theorem visitAlternating_green
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    let GA := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let GW := visitUnionGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T
    let GO := visitUnionGreenKernel hH hLE hlam hLam A J.toFiniteUnion s T
    let gamma := visitEntrancePiece hH hLE hlam hLam A c J s T P
    let beta := visitOutgoingPiece hH hLE hlam hLam A c J s T P
    GO P = visitInitialGreen P (visitEntranceInterval c) GW +
      ∑ n ∈ range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N := by
  apply alternating_green_of_nested_splitting
  · exact (visitInitial_nested hH hLE hlam hLam A c J s T hT P hP).1
  · intro n
    exact (visitEntrance_nested hH hLE hlam hLam A c J s T hT P hP n).1
  · intro n
    exact (visitOutgoing_nested hH hLE hlam hLam A c J s T hT P n).1

/-- The actual exit kernels satisfy the source's finite alternating identity. -/
theorem visitAlternating_exit
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    let EA := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let EW := visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T
    let EO := visitUnionExitKernel hH hLE hlam hLam A J.toFiniteUnion s T
    let gamma := visitEntrancePiece hH hLE hlam hLam A c J s T P
    let beta := visitOutgoingPiece hH hLE hlam hLam A c J s T P
    let outer := finiteUnionExitSet J.toFiniteUnion s T
    EO P = visitInitialExit P (visitEntranceInterval c) outer EW +
      ∑ n ∈ range N,
        ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) +
          EO ∘ₘ gamma N := by
  apply alternating_exit_of_nested_splitting
  · exact (visitInitial_nested hH hLE hlam hLam A c J s T hT P hP).2
  · intro n
    exact (visitEntrance_nested hH hLE hlam hLam A c J s T hT P hP n).2
  · intro n
    exact (visitOutgoing_nested hH hLE hlam hLam A c J s T hT P n).2

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
