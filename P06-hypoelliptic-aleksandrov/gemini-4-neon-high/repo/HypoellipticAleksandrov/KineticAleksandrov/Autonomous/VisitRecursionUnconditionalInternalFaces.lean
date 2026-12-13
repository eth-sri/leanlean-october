module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.FiniteUnionDomainsBorel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRepresentation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.TerminalMomentBoundsKernel
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyTimeShift
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
import Mathlib.Topology.Instances.ENNReal.Lemmas
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
import Mathlib.Tactic
import Mathlib.Topology.Constructions

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

section
open MeasureTheory ProbabilityTheory HypoellipticAleksandrov
open scoped Classical
section
variable (H : FiniteIntervalUnion) (s T : ℝ)
include H s T

/-- The actual open spacetime carrier of an alternating visit. -/
def visitPoleSet : Set Point :=
  {p | s < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The visit pole carrier is measurable in physical coordinates. -/
theorem measurableSet_visitPoleSet :
    MeasurableSet (visitPoleSet H s T) := by
  unfold visitPoleSet
  exact (isOpen_lt continuous_const continuous_time).measurableSet.inter
    ((isOpen_lt continuous_time continuous_const).measurableSet.inter
      (H.isOpen_carrier.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable))

/-- A visit pole is a union pole; its strict lower-time condition is kept in the source type. -/
def visitPoleInclusion
    (p : visitPoleSet H s T) : FiniteUnionPole H (T : WithTop ℝ) :=
  ⟨p.1, WithTop.coe_lt_coe.mpr p.2.2.1, p.2.2.2⟩

/-- The physical inclusion preserves measurability. -/
theorem measurable_visitPoleInclusion :
    Measurable (visitPoleInclusion H s T) := measurable_subtype_coe.subtype_mk

end

/-- Extend a Borel measure family by zero outside its measurable physical pole carrier. -/
def visitExtendKernel (D : Set Point) (hD : MeasurableSet D)
    (f : D → Measure Point) (hf : Measurable f) : Kernel Point Point where
  toFun := fun p => if hp : p ∈ D then f ⟨p, hp⟩ else 0
  measurable' := Measurable.dite hf measurable_const hD

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ)
include hH hLE hlam hLam A H s T

/-- Actual finite-union Green kernel, with zero extension beyond the open visit carrier. -/
def visitUnionGreenKernel :
    Kernel Point Point :=
  visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
    (fun p => finiteUnionGreen hH hLE hlam hLam A H T (visitPoleInclusion H s T p))
    ((finiteUnionGreen_measurable hH hLE hlam hLam A H T).comp
      (measurable_visitPoleInclusion H s T))

/-- Actual finite-union exit kernel, with zero extension beyond the open visit carrier. -/
def visitUnionExitKernel :
    Kernel Point Point :=
  visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
    (fun p => finiteUnionExit hH hLE hlam hLam A H T (visitPoleInclusion H s T p))
    ((finiteUnionExit_measurable hH hLE hlam hLam A H T).comp
      (measurable_visitPoleInclusion H s T))

end

/-- Uniform finiteness of the actual zero-extended exit kernel. -/
instance visitUnionExitKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) :
    IsFiniteKernel (visitUnionExitKernel hH hLE hlam hLam A H s T) := by
  refine ⟨1, by simp only [ENNReal.one_lt_top], ?_⟩
  intro p
  change (if hp : p ∈ visitPoleSet H s T then
    finiteUnionExit hH hLE hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩) else 0) univ ≤ 1
  split
  · simp only [measure_univ, le_refl]
  · exact zero_le

/-- The actual union Green measure has the same finite-time mass bound as its component. -/
theorem visitUnionGreen_mass_le (H : FiniteIntervalUnion) (T : ℝ)
    (p : FiniteUnionPole H (T : WithTop ℝ)) :
    finiteUnionGreen hH hLE hlam hLam A H T p univ ≤ ENNReal.ofReal (T - p.1.time) :=
  stripGreen_finite_time_mass hH hLE hlam hLam A _ T (finiteUnionComponentPole H T p)

/-- Every physical Green-kernel mass is bounded by the common strip time length. -/
theorem visitUnionGreenKernel_mass_le (H : FiniteIntervalUnion) (s T : ℝ) (p : Point) :
    visitUnionGreenKernel hH hLE hlam hLam A H s T p univ ≤
      ENNReal.ofReal (T - s) := by
  change (if hp : p ∈ visitPoleSet H s T then
    finiteUnionGreen hH hLE hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩) else 0) univ ≤ ENNReal.ofReal (T - s)
  split
  · rename_i hp
    apply (visitUnionGreen_mass_le hH hLE hlam hLam A H T
      (visitPoleInclusion H s T ⟨p, hp⟩)).trans
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_sub_left hp.1.le T
  · exact zero_le

/-- The strict physical lower time gives a uniform finite bound on the Green kernel. -/
instance visitUnionGreenKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ) :
    IsFiniteKernel (visitUnionGreenKernel hH hLE hlam hLam A H s T) :=
  ⟨ENNReal.ofReal (T - s), ENNReal.ofReal_lt_top,
    visitUnionGreenKernel_mass_le hH hLE hlam hLam A H s T⟩
end

section
open MeasureTheory ProbabilityTheory HypoellipticAleksandrov Filter
open scoped Topology
section
variable (H : FiniteIntervalUnion) (s T : ℝ)

/-- The actual physical Green mixture is bounded by time length times starting mass. -/
theorem visitUnionGreenKernel_comp_mass_le (mu : Measure Point) :
    (visitUnionGreenKernel hH hLE hlam hLam A H s T ∘ₘ mu) univ ≤
      ENNReal.ofReal (T - s) * mu univ := by
  rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
  calc
    _ ≤ ∫⁻ _p, ENNReal.ofReal (T - s) ∂mu :=
      lintegral_mono (visitUnionGreenKernel_mass_le hH hLE hlam hLam A H s T)
    _ = _ := lintegral_const _

/-- A finite counting measure makes the actual outer Green continuation masses vanish. -/
theorem visit_green_mixture_remainder_tendsto_zero
    (mu : ℕ → Measure Point) [IsFiniteMeasure (Measure.sum mu)] :
    Tendsto (fun n => (visitUnionGreenKernel hH hLE hlam hLam A H s T ∘ₘ mu n) univ)
      atTop (𝓝 0) := by
  have hz := visit_measure_mass_tendsto_zero mu
  have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (T - s)) hz
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun _ => zero_le) (fun n => visitUnionGreenKernel_comp_mass_le
      hH hLE hlam hLam A H s T (mu n))
end

end

section
open MeasureTheory ProbabilityTheory
open scoped Classical
/-- Pulling a supported physical measure to its pole subtype and mapping it back loses no mass. -/
theorem visitPoleMeasure_map_comap (D : Set Point) (hD : MeasurableSet D)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ D) :
    (mu.comap (Subtype.val : D → Point)).map Subtype.val = mu := by
  rw [map_comap_subtype_coe hD, Measure.restrict_eq_self_of_ae_mem hmu]
end

section
open MeasureTheory HypoellipticAleksandrov ProbabilityTheory
/-- Pull back an actual physical source to the existing finite-union pole subtype. -/
def visitUnionPoleMeasure (H : FiniteIntervalUnion) (T : ℝ) (mu : Measure Point) :
    Measure (FiniteUnionPole H (T : WithTop ℝ)) := mu.comap Subtype.val

/-- Pullback to physical poles preserves finite source mass. -/
instance visitUnionPoleMeasure_isFiniteMeasure (H : FiniteIntervalUnion) (T : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu] : IsFiniteMeasure (visitUnionPoleMeasure H T mu) := by
  unfold visitUnionPoleMeasure
  infer_instance

section
variable (H : FiniteIntervalUnion) (s T : ℝ)

/-- Mapping the union poles back recovers the entire supported physical source. -/
theorem visitUnionPoleMeasure_map (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    (visitUnionPoleMeasure H T mu).map Subtype.val = mu := by
  apply visitPoleMeasure_map_comap _ (measurableSet_finiteUnionPole H T)
  exact hmu.mono fun p hp => ⟨WithTop.coe_lt_coe.mpr hp.2.1, hp.2.2⟩

/-- The lifted actual source has the strict lower-time support of the corrected nested theorem. -/
theorem visitUnionPoleMeasure_ae_time_gt
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    ∀ᵐ e ∂visitUnionPoleMeasure H T mu, s < e.1.time := by
  have ht := hmu.mono (fun p hp => hp.1)
  rw [← visitUnionPoleMeasure_map H s T mu hmu] at ht
  exact ((MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H T)).ae_map_iff).mp ht

/-- Any actual union-pole family has the same mixture as its strict physical zero extension. -/
theorem visitExtendKernel_comp_unionPole
    (f : FiniteUnionPole H (T : WithTop ℝ) → Measure Point) (hf : Measurable f)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
      (fun p => f (visitPoleInclusion H s T p)) (hf.comp (measurable_visitPoleInclusion H s T))
      ∘ₘ mu = (visitUnionPoleMeasure H T mu).bind f := by
  classical
  let nu := visitUnionPoleMeasure H T mu
  let k := visitExtendKernel (visitPoleSet H s T) (measurableSet_visitPoleSet H s T)
    (fun p => f (visitPoleInclusion H s T p)) (hf.comp (measurable_visitPoleInclusion H s T))
  have hm := visitUnionPoleMeasure_map H s T mu hmu
  have hb := nested_bind_map nu Subtype.val measurable_subtype_coe k k.measurable
  change mu.bind k = nu.bind f
  rw [← hm]
  apply hb.trans
  apply Measure.bind_congr_right
  filter_upwards [visitUnionPoleMeasure_ae_time_gt H s T mu hmu] with e he
  have hp : e.1 ∈ visitPoleSet H s T :=
    ⟨he, WithTop.coe_lt_coe.mp e.2.1, e.2.2⟩
  have hi : visitPoleInclusion H s T ⟨e.1, hp⟩ = e := Subtype.ext rfl
  change (if ht : e.1 ∈ visitPoleSet H s T then
    f (visitPoleInclusion H s T ⟨e.1, ht⟩) else 0) = f e
  rw [dite_eq_left hp, hi]

/-- The actual physical Green composition is exactly the nested theorem's Green mixture. -/
theorem visitUnionGreenKernel_comp_poles (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    visitUnionGreenKernel hH hLE hlam hLam A H s T ∘ₘ mu =
      finiteUnionGreenMixture hH hLE hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  visitExtendKernel_comp_unionPole H s T _ (finiteUnionGreen_measurable hH hLE hlam hLam A H T)
    mu hmu

/-- The actual physical exit composition is exactly the nested theorem's exit mixture. -/
theorem visitUnionExitKernel_comp_poles (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H s T) :
    visitUnionExitKernel hH hLE hlam hLam A H s T ∘ₘ mu =
      finiteUnionExitMixture hH hLE hlam hLam A H T (visitUnionPoleMeasure H T mu) :=
  visitExtendKernel_comp_unionPole H s T _ (finiteUnionExit_measurable hH hLE hlam hLam A H T)
    mu hmu

end

section
variable (H1 H2 : FiniteIntervalUnion) (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H1 s T)
include hmu

/-- Including source poles into the larger union retains exactly their physical measure. -/
theorem visitUnionPoleMeasure_nested_map :
    ((visitUnionPoleMeasure H1 T mu).map
      (finiteUnionNestedPoleInclusion H1 H2 hsub T)).map Subtype.val = mu := by
  rw [Measure.map_map measurable_subtype_coe
    (measurable_finiteUnionNestedPoleInclusion H1 H2 hsub T)]
  exact visitUnionPoleMeasure_map H1 s T mu hmu

/-- Mapping smaller source poles into the larger domain is exactly the larger pole pullback. -/
theorem visitUnionPoleMeasure_nested_eq :
    (visitUnionPoleMeasure H1 T mu).map (finiteUnionNestedPoleInclusion H1 H2 hsub T) =
      visitUnionPoleMeasure H2 T mu := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_finiteUnionPole H2 T)).map_injective
  have hlarge : ∀ᵐ p ∂mu, p ∈ visitPoleSet H2 s T :=
    hmu.mono (fun p hp => ⟨hp.1, hp.2.1, hsub hp.2.2⟩)
  exact (visitUnionPoleMeasure_nested_map H1 H2 hsub s T mu hmu).trans
    (visitUnionPoleMeasure_map H2 s T mu hlarge).symm

end

/-- Actual physical Green and exit kernels satisfy the nested-strip decomposition. -/
theorem visitUnion_nested
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H1 H2 : FiniteIntervalUnion)
    (hsub : H1.carrier ⊆ H2.carrier) (s T : ℝ) (hT : s < T)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p ∈ visitPoleSet H1 s T) :
    let rho := (visitUnionExitKernel hH hLE hlam hLam A H1 s T ∘ₘ mu).restrict
      (finiteUnionInternalExit H1 H2 s T)
    visitUnionGreenKernel hH hLE hlam hLam A H2 s T ∘ₘ mu =
      visitUnionGreenKernel hH hLE hlam hLam A H1 s T ∘ₘ mu +
        visitUnionGreenKernel hH hLE hlam hLam A H2 s T ∘ₘ rho ∧
    visitUnionExitKernel hH hLE hlam hLam A H2 s T ∘ₘ mu =
      (visitUnionExitKernel hH hLE hlam hLam A H1 s T ∘ₘ mu).restrict
        (finiteUnionExitSet H2 s T) +
        visitUnionExitKernel hH hLE hlam hLam A H2 s T ∘ₘ rho := by
  let nu := visitUnionPoleMeasure H1 T mu
  let rho := (visitUnionExitKernel hH hLE hlam hLam A H1 s T ∘ₘ mu).restrict
    (finiteUnionInternalExit H1 H2 s T)
  have hlarge : ∀ᵐ p ∂mu, p ∈ visitPoleSet H2 s T :=
    hmu.mono (fun p hp => ⟨hp.1, hp.2.1, hsub hp.2.2⟩)
  have hrestart : finiteUnionRestartMeasure hH hLE hlam hLam A H1 H2 s T nu = rho := by
    unfold finiteUnionRestartMeasure rho nu
    rw [visitUnionExitKernel_comp_poles hH hLE hlam hLam A H1 s T mu hmu]
  have hrho : ∀ᵐ p ∂rho, p ∈ visitPoleSet H2 s T := by
    rw [← hrestart]
    exact finiteUnionRestartMeasure_ae_valid hH hLE hlam hLam A H1 H2 s T nu
  have htau : finiteUnionRestartPoleMeasure hH hLE hlam hLam A H1 H2 s T nu =
      visitUnionPoleMeasure H2 T rho := by
    unfold finiteUnionRestartPoleMeasure visitUnionPoleMeasure
    rw [hrestart]
  have h := strip_nested hH hLE hlam hLam A H1 H2 hsub s T hT nu
    (visitUnionPoleMeasure_ae_time_gt H1 s T mu hmu)
  dsimp only at h
  change _ ∧ _
  rw [visitUnionPoleMeasure_nested_eq H1 H2 hsub s T mu hmu, htau] at h
  rw [← visitUnionGreenKernel_comp_poles hH hLE hlam hLam A H2 s T mu hlarge,
    ← visitUnionGreenKernel_comp_poles hH hLE hlam hLam A H1 s T mu hmu,
    ← visitUnionGreenKernel_comp_poles hH hLE hlam hLam A H2 s T rho hrho,
    ← visitUnionExitKernel_comp_poles hH hLE hlam hLam A H2 s T mu hlarge,
    ← visitUnionExitKernel_comp_poles hH hLE hlam hLam A H1 s T mu hmu,
    ← visitUnionExitKernel_comp_poles hH hLE hlam hLam A H2 s T rho hrho] at h
  exact h
end

section
open MeasureTheory HypoellipticAleksandrov
/-- The clock entrance interval in the existing scalar interval API. -/
def visitEntranceInterval (c : Clock) : Interval :=
  ⟨c.vbar - c.r / 2, c.vbar + c.r / 2, by linarith [c.positive]⟩

/-- The clock active interval in the existing scalar interval API. -/
def visitActiveInterval (c : Clock) : Interval :=
  ⟨c.vbar - 3 * c.r / 4, c.vbar + 3 * c.r / 4, by linarith [c.positive]⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point) (n : ℕ)
include hH hLE hlam hLam A c J s T P n

/-- Actual entrance measure number `n+1`, with the source's clipped active and waiting domains. -/
def visitEntrancePiece : Measure Point :=
  visitGamma P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T)
    (visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T) n

/-- Actual outgoing measure after entrance number `n+1`. -/
def visitOutgoingPiece : Measure Point :=
  visitBeta P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T)
    (visitUnionExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T) n

end

/-- Every actual entrance piece is finite before taking the infinite counting sum. -/
instance visitEntrancePiece_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (visitEntrancePiece hH hLE hlam hLam A c J s T P n) := by
  unfold visitEntrancePiece
  infer_instance

/-- Every actual active outgoing piece is finite. -/
instance visitOutgoingPiece_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (visitOutgoingPiece hH hLE hlam hLam A c J s T P n) := by
  unfold visitOutgoingPiece
  infer_instance

/-- The cylinder's actual counting measure includes the possible initial atom once. -/
def visitStartsQ
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (Z0 : Point) (R : ℝ) (hR : 0 < R)
    (P : Point) (_hP : P ∈ forwardCylinder Z0 R hR) : Measure Point :=
  Measure.sum (visitEntrancePiece hH hLE hlam hLam A c
    (capacityCylinderInterval Z0 R hR) Z0.time (Z0.time + R ^ 2) P)
end

section
open MeasureTheory HypoellipticAleksandrov ProbabilityTheory
section
variable (c : Clock)

/-- Physical points in the active velocity interval are valid all-time strip poles. -/
def coreAllTimePole (p : {p : Point | p.velocity 0 ∈ c.active}) :
    StripPole (visitActiveInterval c) ⊤ := ⟨p.1, WithTop.coe_lt_top _, p.2⟩

/-- The all-time pole inclusion keeps Borel physical coordinates. -/
theorem measurable_coreAllTimePole : Measurable (coreAllTimePole c) :=
  measurable_subtype_coe.subtype_mk

/-- The physical active velocity carrier is measurable. -/
theorem measurableSet_coreAllTimePole :
    MeasurableSet {p : Point | p.velocity 0 ∈ c.active} :=
  isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable

end

/-- The actual all-time strip Green kernel, extended by zero off valid active velocities. -/
def coreAllTimeGreenKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) : Kernel Point Point :=
  visitExtendKernel {p : Point | p.velocity 0 ∈ c.active} (measurableSet_coreAllTimePole c)
    (fun p => stripGreen hH hLE hlam hLam A (visitActiveInterval c) ⊤ (coreAllTimePole c p))
    ((Measure.measurable_measure.mpr
      (stripGreen_measurable_apply hH hLE hlam hLam A (visitActiveInterval c) ⊤)).comp
        (measurable_coreAllTimePole c))

/-- Its physical occupation mass has the exact quadratic upper bound independent of pole time. -/
theorem coreAllTimeGreenKernel_mass_le (c : Clock) (p : Point) :
    coreAllTimeGreenKernel hH hLE hlam hLam A c p univ ≤
      ENNReal.ofReal (9 * c.r ^ 2 / (32 * lam)) := by
  classical
  change (if hp : p.velocity 0 ∈ c.active then
    stripGreen hH hLE hlam hLam A (visitActiveInterval c) ⊤ (coreAllTimePole c ⟨p, hp⟩)
      else 0) univ ≤ _
  split
  · rename_i hp
    apply (stripGreen_quadratic_mass hH hLE hlam hLam A (visitActiveInterval c) ⊤
      (coreAllTimePole c ⟨p, hp⟩)).trans
    apply ENNReal.ofReal_le_ofReal
    change visitQuadratic c (p.velocity 0) / (2 * lam) ≤ 9 * c.r ^ 2 / (32 * lam)
    calc
      _ ≤ (9 * c.r ^ 2 / 16) / (2 * lam) :=
        div_le_div_of_nonneg_right (visitQuadratic_le c _) (by positivity)
      _ = _ := by field_simp; ring
  · exact zero_le

/-- The actual all-time active-strip kernel is uniformly finite. -/
instance coreAllTimeGreenKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) :
    IsFiniteKernel (coreAllTimeGreenKernel hH hLE hlam hLam A c) :=
  ⟨ENNReal.ofReal (9 * c.r ^ 2 / (32 * lam)), ENNReal.ofReal_lt_top,
    coreAllTimeGreenKernel_mass_le hH hLE hlam hLam A c⟩

/-- The actual physical all-time Green measure started from a physical counting measure. -/
def coreAllTimeGreenMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) : Measure Point :=
  coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ nu

/-- Finite starting mass gives a finite actual all-time active Green mixture. -/
instance coreAllTimeGreenMeasure_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) [IsFiniteMeasure nu] :
    IsFiniteMeasure (coreAllTimeGreenMeasure hH hLE hlam hLam A c nu) := by
  unfold coreAllTimeGreenMeasure
  infer_instance

/-- The core lies in the closed entrance interval. -/
theorem visitCore_subset_closedEntrance (c : Clock) : c.core ⊆ closure c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne]
  intro v hv
  change c.vbar - c.r / 2 ≤ v ∧ v ≤ c.vbar + c.r / 2
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- The actual waiting union is disjoint from the core. -/
theorem visitWaiting_disjoint_core (c : Clock) (J : Interval) :
    Disjoint (visitWaitingUnion c J).carrier c.core := by
  rw [visitWaitingUnion_carrier]
  exact disjoint_left.mpr fun v hv hc => hv.2 (visitCore_subset_closedEntrance c hc)

/-- Actual componentwise Green measures are supported in the union's velocity carrier. -/
theorem visitUnionGreen_ae_velocity (H : FiniteIntervalUnion) (T : ℝ)
    (p : FiniteUnionPole H (T : WithTop ℝ)) :
    ∀ᵐ q ∂finiteUnionGreen hH hLE hlam hLam A H T p, q.velocity 0 ∈ H.carrier := by
  exact (stripGreenOfKernel_ae_mem_stripPast
    (H.component (finiteUnionPoleIndex H T p)) _ T (finiteUnionComponentPole H T p)).mono
      (fun _ hq => H.component_subset _ hq.2)

section
variable (c : Clock) (J : Interval) (s T : ℝ)

/-- Every actual waiting Green kernel gives zero occupation to the core. -/
theorem visitWaitingGreenKernel_core_zero (p : Point) :
    visitUnionGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T p
      {q | q.velocity 0 ∈ c.core} = 0 := by
  classical
  change (if hp : p ∈ visitPoleSet (visitWaitingUnion c J) s T then
    finiteUnionGreen hH hLE hlam hLam A (visitWaitingUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0) {q | q.velocity 0 ∈ c.core} = 0
  split
  · rename_i hp
    have hae := visitUnionGreen_ae_velocity hH hLE hlam hLam A (visitWaitingUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)
    have hz := ae_iff.mp hae
    apply le_antisymm _ zero_le
    apply (measure_mono (show {q : Point | q.velocity 0 ∈ c.core} ⊆
        {q | q.velocity 0 ∉ (visitWaitingUnion c J).carrier} from
      fun _ hc hv => disjoint_left.mp (visitWaiting_disjoint_core c J) hv hc)).trans_eq hz
  · rfl

/-- Integrating any starting measure against the actual waiting kernel still avoids the core. -/
theorem visitWaitingGreenMixture_core_zero (mu : Measure Point) :
    (visitUnionGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) s T ∘ₘ mu)
      {q | q.velocity 0 ∈ c.core} = 0 := by
  have hC : MeasurableSet {q : Point | q.velocity 0 ∈ c.core} :=
    isClosed_Icc.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable
  rw [Measure.bind_apply hC (Kernel.aemeasurable _)]
  simp only [visitWaitingGreenKernel_core_zero, lintegral_zero]
end

end

section
variable (c : Clock)

/-- The closed entrance interval is strictly inside the open active interval. -/
theorem visitClosedEntrance_subset_active : closure c.entrance ⊆ c.active := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne]
  intro v hv
  change c.vbar - 3 * c.r / 4 < v ∧ v < c.vbar + 3 * c.r / 4
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- The active endpoints lie outside the closed entrance interval. -/
theorem visitActiveFrontier_disjoint_closedEntrance :
    Disjoint (frontier c.active) (closure c.entrance) := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by linarith [c.positive]
  have hi : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.active, frontier_Ioo ho, Clock.entrance, closure_Ioo hi.ne]
  apply disjoint_left.mpr
  intro v hv hw
  rcases hv with hv | hv
  · have he : v = c.vbar - 3 * c.r / 4 := hv
    linarith [hw.1, c.positive]
  · have he : v = c.vbar + 3 * c.r / 4 := hv
    linarith [hw.2, c.positive]

/-- Every incoming internal face point is an interior active-domain pole. -/
theorem visitIncomingFace_subset_activePole (J : Interval) (s T : ℝ) :
    visitBoundary s T (visitEntranceInterval c) J ⊆
      visitPoleSet (visitActiveUnion c J) s T := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [visitActiveUnion_carrier]
  refine ⟨visitClosedEntrance_subset_active c ?_, hp.2.2.2⟩
  exact frontier_subset_closure hp.2.2.1

/-- Every outgoing internal face point is an interior waiting-domain pole. -/
theorem visitOutgoingFace_subset_waitingPole (J : Interval) (s T : ℝ) :
    visitBoundary s T (visitActiveInterval c) J ⊆
      visitPoleSet (visitWaitingUnion c J) s T := by
  intro p hp
  refine ⟨hp.1, hp.2.1, ?_⟩
  rw [visitWaitingUnion_carrier]
  refine ⟨hp.2.2.2, ?_⟩
  intro hv
  exact disjoint_left.mp (visitActiveFrontier_disjoint_closedEntrance c) hp.2.2.1 hv

end

section
open MeasureTheory HypoellipticAleksandrov
section
variable (c : Clock)

/-- Clipping the active interval by the outer interval leaves the same internal exit face. -/
theorem visitActive_internalExit (J : Interval) (s T : ℝ) :
    finiteUnionInternalExit (visitActiveUnion c J) J.toFiniteUnion s T =
      visitBoundary s T (visitActiveInterval c) J := by
  unfold finiteUnionInternalExit visitBoundary
  rw [visitActiveUnion_carrier, Interval.toFiniteUnion_carrier,
    frontier_inter_open_inter (show IsOpen J.carrier from isOpen_Ioo)]
  rfl

/-- The closed entrance interval has exactly the frontier of its open interior. -/
theorem visitClosedEntrance_frontier :
    frontier (closure c.entrance) = frontier c.entrance := by
  have ho : c.vbar - c.r / 2 < c.vbar + c.r / 2 := by linarith [c.positive]
  rw [Clock.entrance, closure_Ioo ho.ne, frontier_Icc ho.le, frontier_Ioo ho]

/-- The possibly disconnected waiting union has precisely the incoming internal face. -/
theorem visitWaiting_internalExit (J : Interval) (s T : ℝ) :
    finiteUnionInternalExit (visitWaitingUnion c J) J.toFiniteUnion s T =
      visitBoundary s T (visitEntranceInterval c) J := by
  unfold finiteUnionInternalExit visitBoundary
  rw [visitWaitingUnion_carrier, Interval.toFiniteUnion_carrier]
  have he : J.carrier \ closure c.entrance = (closure c.entrance)ᶜ ∩ J.carrier := by
    ext v
    simp
    exact and_comm
  rw [he, frontier_inter_open_inter (show IsOpen J.carrier from isOpen_Ioo), frontier_compl,
    visitClosedEntrance_frontier]
  rfl
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
