module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartIntegrals
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripSourceIdentity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionInitial
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open MeasureTheory Set

section
open HypoellipticAleksandrov ProbabilityTheory
open scoped Classical
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

/-- The concrete terminal family, including its zero-duration atom, is measurable. -/
theorem positionStartTerminalFamily_measurable (b : ℝ) :
    Measurable (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b) := by
  let E := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b
  have hS : MeasurableSet {q : Point | q.time = b} :=
    (isClosed_eq continuous_time continuous_const).measurableSet
  have hm : Measurable (fun p => (E p).restrict {q | q.time = b}) :=
    Measure.measurable_of_measurable_coe _ fun B hB => by
      simp_rw [Measure.restrict_apply hB]
      exact E.measurable_coe (hB.inter hS)
  exact Measure.measurable_dirac.ite
    (hS.inter ((visitActiveUnion c J).isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)) hm

/-- The position cutoff preserves the exact zero internal-exit contribution. -/
theorem positionStartQuadratic_exit_integral_eq_terminal (Y T : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point)
    (ht : ∀ᵐ p ∂mu, p.time < T) :
    (∫ q, positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
      ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu)) =
    ∫ q, positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
      ∂mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T) := by
  rw [enlargedActiveTerminal_bind_eq_restrict hH hLE hlam hLam A c J T mu ht]
  symm
  rw [← integral_indicator (isClosed_eq continuous_time continuous_const).measurableSet]
  apply integral_congr_ae
  filter_upwards [enlargedActiveExit_ae_quadratic_zero_or_terminal
    hH hLE hlam hLam A c J T hJ mu] with q hq
  rcases hq with hq | hq
  · simp only [Set.indicator, mem_ofPred_eq, hq, ite_true]
  · by_cases htq : q.time = T
    · simp only [Set.indicator, mem_ofPred_eq, htq, ite_true]
    · simp only [Set.indicator, mem_ofPred_eq, htq, ite_false, hq, mul_zero]

/-- Before a finite observation time, the concrete terminal family obeys the Green identity. -/
theorem positionStartQuadratic_terminal_identity (Y b : ℝ)
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (p : Point) (hv : p.velocity 0 ∈ c.active) (ht : p.time < b) :
    let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    f p = (∫ q, f q ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) -
      ∫ q, forwardScalarOperator A.a f q
        ∂enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p := by
  dsimp only
  have hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b := by
    refine ⟨ht, ?_⟩
    rw [visitActiveUnion_carrier]
    exact ⟨hv, hJ (subset_closure hv)⟩
  let e := enlargedVisitPole (visitActiveUnion c J) b ⟨p, hp⟩
  have hi := positionStartQuadratic_active_identity hH hLE hlam hLam A c J Y b hc e
  have hE : enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
      finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) b e := by
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _ else 0) = _
    rw [dite_eq_left hp]
  have hG : enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
      finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) b e := by
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _ else 0) = _
    rw [dite_eq_left hp]
  have he := positionStartQuadratic_exit_integral_eq_terminal
    hH hLE hlam hLam A c J Y b hJ (Measure.dirac p)
      ((ae_dirac_iff (isOpen_lt continuous_time continuous_const).measurableSet).mpr ht)
  rw [visitKernel_comp_dirac,
    Measure.dirac_bind (positionStartTerminalFamily_measurable
      hH hLE hlam hLam A c J b)] at he
  rw [hE] at he
  dsimp only at hi
  rw [← hG, he] at hi
  exact hi

/-- Clipping the genuine all-time active occupation at `b` gives its finite Green kernel. -/
theorem positionStartGreen_eq_restrict (b : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (p : Point)
    (hv : p.velocity 0 ∈ c.active) (ht : p.time < b) :
    enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
      (stripGreen hH hLE hlam hLam A c.activeInterval ⊤
        (densityClockPole c p hv)).restrict {q | q.time < b} := by
  rw [enlarged_activeUnion_eq c J hJ]
  have hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b := by
    refine ⟨ht, ?_⟩
    rw [Interval.toFiniteUnion_carrier]
    exact (densityClockPole c p hv).2.2
  change (if h : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b then _
    else 0) = _
  rw [dite_eq_left hp]
  exact stripGreen_finite_restrict_infinite hH hLE hlam hLam A c.activeInterval
    (densityClockPole c p hv) b ht
end

end

section
open HypoellipticAleksandrov
open scoped Classical
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

/-- The all-time active occupation has no atom on a fixed time slice. -/
theorem positionStartGreen_ae_time_ne (p : Point)
    (hv : p.velocity 0 ∈ c.active) (b : ℝ) :
    ∀ᵐ q ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c p hv), q.time ≠ b := by
  rw [ae_iff]
  simpa only [not_not] using enlarged_stripGreen_time_slice_zero
    hH hLE hlam hLam A c.activeInterval (densityClockPole c p hv) b

/-- The cumulative identity retains a start exactly at `b` as a zero-duration terminal atom. -/
theorem positionStartQuadratic_cumulative_identity (J : Interval) (Y b : ℝ)
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (p : Point) (hv : p.velocity 0 ∈ c.active) :
    let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    ({q : Point | q.time ≤ b}.indicator f) p =
      (∫ q, f q ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) -
      ∫ q in {q : Point | q.time ≤ b}, forwardScalarOperator A.a f q
        ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv) := by
  dsimp only
  let G := stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv)
  have hvJ : p.velocity 0 ∈ (visitActiveUnion c J).carrier := by
    rw [visitActiveUnion_carrier]
    exact ⟨hv, hJ (subset_closure hv)⟩
  by_cases ht : p.time < b
  · rw [indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from ht.le)]
    have hi := positionStartQuadratic_terminal_identity
      hH hLE hlam hLam A c J Y b hc hJ p hv ht
    dsimp only at hi
    rw [positionStartGreen_eq_restrict hH hLE hlam hLam A c J b hJ p hv ht] at hi
    have hs : {q : Point | q.time < b} =ᵐ[G] {q | q.time ≤ b} := by
      filter_upwards [positionStartGreen_ae_time_ne hH hLE hlam hLam A c p hv b] with q hq
      exact propext (lt_iff_le_and_ne.trans (and_iff_left hq))
    rw [Measure.restrict_congr_set hs] at hi
    exact hi
  · have hbp : b ≤ p.time := le_of_not_gt ht
    have hz : G.restrict {q : Point | q.time ≤ b} = 0 := by
      apply Measure.restrict_eq_zero.mpr
      have hn :=
        (stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
          (densityClockPole c p hv)).mono fun q hq => not_le_of_gt (hbp.trans_lt hq.1)
      rw [ae_iff] at hn
      simpa only [not_not] using hn
    change _ = _ - ∫ q, _ ∂G.restrict {q : Point | q.time ≤ b}
    rw [hz, integral_zero_measure, sub_zero]
    by_cases he : p.time = b
    · rw [indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from he.le)]
      unfold enlargedActiveTerminalFamily
      rw [ite_eq_left ⟨he, hvJ⟩, integral_dirac]
    · rw [indicator_of_notMem (show p ∉ {q : Point | q.time ≤ b} from
        fun h => he (le_antisymm h hbp))]
      have hp : p ∉ enlargedVisitPoleSet (visitActiveUnion c J) b := fun h => ht h.1
      have hE : enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
          0 := by
        change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _ else
          (0 : Measure Point)) = 0
        rw [dite_eq_right hp]
      unfold enlargedActiveTerminalFamily
      rw [ite_eq_right (fun h => he h.1), hE, Measure.restrict_zero, integral_zero_measure]
end

end

section
open HypoellipticAleksandrov
/-- Subtracting the cumulative identities gives the exact source slab identity for one pole. -/
theorem positionStartQuadratic_slab_identity
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (Y a b : ℝ)
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (p : Point) (hv : p.velocity 0 ∈ c.active) (hab : a ≤ b) :
    let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    ({q : Point | a < q.time ∧ q.time ≤ b}.indicator f) p =
      (∫ q, f q ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) -
      (∫ q, f q ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J a p) -
      ∫ q in {q : Point | a < q.time ∧ q.time ≤ b}, forwardScalarOperator A.a f q
        ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv) := by
  dsimp only
  let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
    visitQuadratic c (q.velocity 0)
  let G := stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv)
  have hg :=
    positionStartQuadratic_operator_integrable hlam hLam A c Y hc G
      ((stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
        (densityClockPole c p hv)).mono fun _ hq => hq.2)
  have hid := positionStartQuadratic_cumulative_identity
    hH hLE hlam hLam A c J Y b hc hJ p hv
  have hia := positionStartQuadratic_cumulative_identity
    hH hLE hlam hLam A c J Y a hc hJ p hv
  change ({q : Point | q.time ≤ b}.indicator f) p = _ at hid
  change ({q : Point | q.time ≤ a}.indicator f) p = _ at hia
  have hd : {q : Point | a < q.time ∧ q.time ≤ b} =
      {q : Point | q.time ≤ b} \ {q : Point | q.time ≤ a} := by
    ext q
    simp only [mem_ofPred_eq, mem_sdiff, not_le]
    exact and_comm
  have hi : (∫ q in {q : Point | a < q.time ∧ q.time ≤ b},
      forwardScalarOperator A.a f q ∂G) =
      (∫ q in {q : Point | q.time ≤ b}, forwardScalarOperator A.a f q ∂G) -
      ∫ q in {q : Point | q.time ≤ a}, forwardScalarOperator A.a f q ∂G := by
    rw [hd]
    exact setIntegral_sdiff₀
      (isClosed_le continuous_time continuous_const).measurableSet.nullMeasurableSet
      hg.integrableOn (fun _ hq => hq.trans hab)
  rw [hi]
  have he : ({q : Point | a < q.time ∧ q.time ≤ b}.indicator f) p =
      ({q : Point | q.time ≤ b}.indicator f) p -
      ({q : Point | q.time ≤ a}.indicator f) p := by
    by_cases hpa : p.time ≤ a
    · rw [indicator_of_notMem (show p ∉ {q : Point | a < q.time ∧ q.time ≤ b} from
        fun h => (not_lt_of_ge hpa) h.1),
        indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from hpa.trans hab),
        indicator_of_mem (show p ∈ {q : Point | q.time ≤ a} from hpa), sub_self]
    · rw [indicator_of_notMem (show p ∉ {q : Point | q.time ≤ a} from hpa), sub_zero]
      by_cases hpb : p.time ≤ b
      · rw [indicator_of_mem (show p ∈ {q : Point | a < q.time ∧ q.time ≤ b} from
          ⟨lt_of_not_ge hpa, hpb⟩),
          indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from hpb)]
      · rw [indicator_of_notMem (show p ∉ {q : Point | a < q.time ∧ q.time ≤ b} from
          fun h => hpb h.2),
          indicator_of_notMem (show p ∉ {q : Point | q.time ≤ b} from hpb)]
  rw [he, hid, hia]
  ring
end

section
open HypoellipticAleksandrov ProbabilityTheory
open scoped Classical
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ)

/-- The existing terminal family as a measurable kernel, including zero-duration starts. -/
def positionStartTerminalKernel :
    Kernel Point Point :=
  ⟨enlargedActiveTerminalFamily hH hLE hlam hLam A c J b,
    positionStartTerminalFamily_measurable hH hLE hlam hLam A c J b⟩

/-- Every actual active terminal family has mass at most one. -/
theorem positionStartTerminalKernel_mass_le_one (p : Point) :
    positionStartTerminalKernel hH hLE hlam hLam A c J b p univ ≤ 1 := by
  change (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) univ ≤ 1
  unfold enlargedActiveTerminalFamily
  split
  · simp only [Measure.dirac_apply_of_mem (mem_univ p), le_refl]
  · apply (Measure.restrict_le_self univ).trans
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _
      else (0 : Measure Point)) univ ≤ 1
    split
    · simp only [measure_univ, le_refl]
    · exact zero_le

end

/-- The terminal kernel is uniformly finite without a domination hypothesis. -/
instance positionStartTerminalKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    IsFiniteKernel (positionStartTerminalKernel hH hLE hlam hLam A c J b) :=
  ⟨1, ENNReal.one_lt_top,
    positionStartTerminalKernel_mass_le_one hH hLE hlam hLam A c J b⟩

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

/-- Terminal mixtures retain the closed active velocity support. -/
theorem positionStartTerminalMixture_ae_closedActive (J : Interval) (b : ℝ)
    (mu : Measure Point) :
    ∀ᵐ q ∂(positionStartTerminalKernel hH hLE hlam hLam A c J b ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p,
    q.velocity 0 ∈ closure c.active
  unfold enlargedActiveTerminalFamily
  split
  · rename_i hp
    apply (ae_dirac_iff (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)).mpr
    exact subset_closure ((visitActiveUnion_carrier c J).le hp.2).1
  · have hs := enlargedActiveExitMixture_ae_velocity
      hH hLE hlam hLam A c J b (Measure.dirac p)
    rw [visitKernel_comp_dirac] at hs
    exact hs.filter_mono (ae_mono Measure.restrict_le_self)

/-- Finite all-time active mixtures retain open active support. -/
theorem positionStartAllTimeMixture_ae_active (mu : Measure Point) :
    ∀ᵐ q ∂(coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ mu),
      q.velocity 0 ∈ c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p.velocity 0 ∈ c.active then
    stripGreen hH hLE hlam hLam A (visitActiveInterval c) ⊤
      (coreAllTimePole c ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
  split
  · exact (stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A
      (visitActiveInterval c) _).mono fun _ hq => hq.2
  · simp only [ae_zero, Filter.eventually_bot]

/-- Finite active starting measures satisfy the exact position-resolved slab identity. -/
theorem positionStartQuadratic_integrated_slab_identity (J : Interval) (Y a b : ℝ)
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ c.active) (hab : a ≤ b) :
    let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    (∫ p in {q : Point | a < q.time ∧ q.time ≤ b}, f p ∂mu) =
      (∫ q, f q ∂(positionStartTerminalKernel hH hLE hlam hLam A c J b ∘ₘ mu)) -
      (∫ q, f q ∂(positionStartTerminalKernel hH hLE hlam hLam A c J a ∘ₘ mu)) -
      ∫ q in {q : Point | a < q.time ∧ q.time ≤ b}, forwardScalarOperator A.a f q
        ∂(coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ mu) := by
  dsimp only
  let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
    visitQuadratic c (q.velocity 0)
  let g := fun q : Point => forwardScalarOperator A.a f q
  let S := {q : Point | a < q.time ∧ q.time ≤ b}
  let B := positionStartTerminalKernel hH hLE hlam hLam A c J b
  let D := positionStartTerminalKernel hH hLE hlam hLam A c J a
  let G := coreAllTimeGreenKernel hH hLE hlam hLam A c
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hB : Integrable f (B ∘ₘ mu) :=
    positionStartQuadratic_integrable c Y _
      (positionStartTerminalMixture_ae_closedActive hH hLE hlam hLam A c J b mu)
  have hD :=
    positionStartQuadratic_integrable c Y _
      (positionStartTerminalMixture_ae_closedActive hH hLE hlam hLam A c J a mu)
  have hG :=
    positionStartQuadratic_operator_integrable hlam hLam A c Y hc _
      (positionStartAllTimeMixture_ae_active hH hLE hlam hLam A c mu)
  have hGs := hG.indicator hS
  have hiB : Integrable (fun p => ∫ q, f q ∂B p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hB
    simpa only [Kernel.const_apply] using hB.integral_comp
  have hiD : Integrable (fun p => ∫ q, f q ∂D p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hD
    simpa only [Kernel.const_apply] using hD.integral_comp
  have hiG : Integrable (fun p => ∫ q, S.indicator g q ∂G p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hGs
    simpa only [Kernel.const_apply] using hGs.integral_comp
  have hp : S.indicator f =ᵐ[mu] fun p =>
      (∫ q, f q ∂B p) - (∫ q, f q ∂D p) - ∫ q, S.indicator g q ∂G p := by
    filter_upwards [hmu] with p hv
    have hi := positionStartQuadratic_slab_identity
      hH hLE hlam hLam A c J Y a b hc hJ p hv hab
    dsimp only at hi
    have he : G p = stripGreen hH hLE hlam hLam A c.activeInterval ⊤
        (densityClockPole c p hv) := by
      change (if h : p.velocity 0 ∈ c.active then _ else (0 : Measure Point)) = _
      rw [dite_eq_left hv]
      rfl
    rw [integral_indicator hS, he]
    exact hi
  change (∫ p in S, f p ∂mu) =
    (∫ q, f q ∂B ∘ₘ mu) - (∫ q, f q ∂D ∘ₘ mu) - ∫ q in S, g q ∂G ∘ₘ mu
  rw [← integral_indicator hS, integral_congr_ae hp]
  have he : (∫ p, (∫ q, f q ∂B p) - (∫ q, f q ∂D p) -
      (∫ q, S.indicator g q ∂G p) ∂mu) =
      (∫ p, (∫ q, f q ∂B p) - (∫ q, f q ∂D p) ∂mu) -
        ∫ p, ∫ q, S.indicator g q ∂G p ∂mu := integral_sub (hiB.sub hiD) hiG
  have hd : (∫ p, (∫ q, f q ∂B p) - (∫ q, f q ∂D p) ∂mu) =
      (∫ p, ∫ q, f q ∂B p ∂mu) - ∫ p, ∫ q, f q ∂D p ∂mu := integral_sub hiB hiD
  rw [he, hd,
    ← nested_integral_bind mu B B.measurable f hB,
    ← nested_integral_bind mu D D.measurable f hD,
    ← nested_integral_bind mu G G.measurable (S.indicator g) hGs,
    integral_indicator hS]
end

end

section
variable (mu : Measure Point) (S : Set Point)

/-- The source nonnegative density predicate, on an explicitly specified reference set. -/
def enlargedIsDensityOn (G : Point → ℝ) : Prop :=
  Measurable G ∧ (∀ p, 0 ≤ G p) ∧
    mu = (volume.restrict S).withDensity (fun p => ENNReal.ofReal (G p))

/-- The source `D` predicate, including its real norm bound. -/
def enlargedDensityBound (q K : ℝ) : Prop :=
  ∃ G : Point → ℝ, enlargedIsDensityOn mu S G ∧
    MemLp G (ENNReal.ofReal q) (volume.restrict S) ∧
    (eLpNorm G (ENNReal.ofReal q) (volume.restrict S)).toReal ≤ K

end

/-- Exponential all-time density tails for every active starting velocity. -/
def RestartTailStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (q : ℝ),
    (1 < q ∧ q < 3 / 2) →
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (A : SmoothAutonomous lam Lam)
      (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active),
      ∃ G : Point → ℝ,
        enlargedIsDensityOn
          (stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he))
          (densityClockStrip c e) G ∧
        ∀ t : ℝ, 0 ≤ t →
          MemLp G (ENNReal.ofReal q)
            (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active}) ∧
          (eLpNorm G (ENNReal.ofReal q)
            (volume.restrict {p | e.time + t ≤ p.time ∧ p.velocity 0 ∈ c.active})).toReal ≤
            C * Real.exp (-c₀ * t / c.r ^ 2) * c.r ^ (6 / q - 4)

/-- Active pieces exhaust the core and are dominated by their all-time extensions. -/
def CoreDominationStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hP : P.time < T ∧ P.velocity 0 ∈ J.carrier),
    |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → s ≤ P.time →
    let mu := stripGreen hH hLE hlam hLam A J T
      ⟨P, WithTop.coe_lt_coe.mpr hP.1, hP.2⟩
    let nu := enlargedVisitStarts hH hLE hlam hLam A c J s T P
    mu.restrict {p | p.velocity 0 ∈ c.core} =
      Measure.sum (fun n =>
        (enlargedActivePiece hH hLE hlam hLam A c J s T P n).restrict
          {p | p.velocity 0 ∈ c.core}) ∧
      mu.restrict {p | p.velocity 0 ∈ c.core} ≤
        (enlargedActiveGreen hH hLE hlam hLam A c nu).restrict
          {p | p.velocity 0 ∈ c.core}

/-- All clauses of the source entrance lemma on its canonical clipped-cylinder count. -/
def EntranceStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    (∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      (c.core ∩ (capacityCylinderInterval Z₀ R hR).carrier).Nonempty →
      let nu := visitStartsQ hH hLE hlam hLam A c Z₀ R hR P hP
      IsFiniteMeasure nu ∧
      (∀ᵐ p ∂nu, p.velocity 0 ∈ closure c.entrance) ∧
      nu univ ≤ ENNReal.ofReal (C * (1 + R / c.r)) ∧
      (∀ a : ℝ, nu {p | p.time ∈ Ioc a (a + c.r ^ 2)} ≤ ENNReal.ofReal C) ∧
      (stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
        (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
          {p | p.velocity 0 ∈ c.core} ≤
        (enlargedActiveGreen hH hLE hlam hLam A c nu).restrict
          {p | p.velocity 0 ∈ c.core}) ∧
    (∀ q : ℝ, (1 < q ∧ q < 3 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
        (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
        (hP : P ∈ forwardCylinder Z₀ R hR),
        (c.core ∩ (capacityCylinderInterval Z₀ R hR).carrier).Nonempty →
        enlargedDensityBound
          ((stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
            (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
              {p | p.velocity 0 ∈ c.core})
          (densityObservationStrip Z₀ R hR) q
          (C * c.r ^ (6 / q - 4) * (1 + R / c.r) ^ (1 / q)))

/-- At exponent six fifths the entrance estimate gives the preliminary core norm. -/
theorem preliminary_core_density_of_entrance (hentrance : EntranceStatement)
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (Z₀ : Point) (R : ℝ) (hR : 0 < R) (P : Point)
      (hP : P ∈ forwardCylinder Z₀ R hR),
      (c.core ∩ (capacityCylinderInterval Z₀ R hR).carrier).Nonempty →
      enlargedDensityBound
        ((stripGreen hH hLE hlam hLam A (capacityCylinderInterval Z₀ R hR)
          (Z₀.time + R ^ 2) (capacityCylinderPole Z₀ P R hR hP)).restrict
            {p | p.velocity 0 ∈ c.core})
        (densityObservationStrip Z₀ R hR) (6 / 5)
        (C * c.r * (1 + R / c.r) ^ (5 / 6 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := (hentrance hH hLE lam Lam hlam hLam).2 (6 / 5)
    (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro A c Z₀ R hR P hP hmeet
  simpa only [show (6 / (6 / 5) - 4 : ℝ) = 1 by norm_num,
    show (1 / (6 / 5) : ℝ) = 5 / 6 by norm_num, Real.rpow_one]
    using hc A c Z₀ R hR P hP hmeet

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
