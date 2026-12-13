module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionOccupation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VelocityReturnAction

/-! # Quadratic identities for visits restricted to a time slab

The terminal family retains starts at its observation time. This endpoint is
needed for the right-closed time bins in the source entrance-slab estimate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov

section
variable (c : Clock) (mu : Measure Point) [IsFiniteMeasure mu]
  (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance)
include hmu

/-- Entrance-supported finite measures have an integrable source quadratic. -/
theorem entranceSlabQuadratic_integrable :
    Integrable (fun p => visitQuadratic c (p.velocity 0)) mu := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    ((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  change ‖visitQuadratic c (p.velocity 0)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg
    ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
      (visitQuadratic_entrance_lower c hp))]
  exact visitQuadratic_le c _

end

/-- The point identity includes visits starting exactly at the slab's right endpoint. -/
theorem entranceSlabQuadratic_closed_point_identity
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) c J b
    (hJ : closure c.active ⊆ J.carrier) p
    (ht : p.time ≤ b) (hv : p.velocity 0 ∈ (visitActiveUnion c J).carrier) :
    visitQuadratic c (p.velocity 0) =
      (∫ q, visitQuadratic c (q.velocity 0)
        ∂enlargedActiveTerminalFamily hlam hLam A c J b p) +
      ∫ q, 2 * A.a (q.position 0) (q.velocity 0)
        ∂enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p := by
  classical
  rcases lt_or_eq_of_le ht with hlt | heq
  · classical
    have hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b := ⟨hlt, hv⟩
    let ep := enlargedVisitPole (visitActiveUnion c J) b ⟨p, hp⟩
    have hi := visitQuadratic_active_identity hlam hLam A c J b ep
    have he : enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b p =
        finiteUnionExit hlam hLam A (visitActiveUnion c J) b ep := by
      change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
        finiteUnionExit hlam hLam A (visitActiveUnion c J) b
          (enlargedVisitPole _ b ⟨p, h⟩) else 0) = _
      rw [dite_eq_left]
    have hg : enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p =
        finiteUnionGreen hlam hLam A (visitActiveUnion c J) b ep := by
      change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
        finiteUnionGreen hlam hLam A (visitActiveUnion c J) b
          (enlargedVisitPole _ b ⟨p, h⟩) else 0) = _
      rw [dite_eq_left]
    let E := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b
    have hz := enlargedActiveExit_ae_quadratic_zero_or_terminal
      hlam hLam A c J b hJ (Measure.dirac p)
    rw [Measure.dirac_bind E.measurable p] at hz
    have heq : (∫ q, visitQuadratic c (q.velocity 0) ∂E p) =
        ∫ q, visitQuadratic c (q.velocity 0)
          ∂enlargedActiveTerminalFamily hlam hLam A c J b p := by
      unfold enlargedActiveTerminalFamily
      rw [ite_eq_right ((ne_of_lt hlt) ·.1)]
      rw [← integral_indicator
        (isClosed_eq continuous_time continuous_const).measurableSet]
      apply integral_congr_ae
      filter_upwards [hz] with q hq
      rcases hq with hq | hq
      · simp [hq]
      · by_cases hqb : q.time = b
        · simp [hqb]
        · simp [hqb, hq]
    rw [← he, ← hg] at hi
    rw [heq] at hi
    have hn : (fun q : Point => -2 * A.a (q.position 0) (q.velocity 0)) =
        -(fun q => 2 * A.a (q.position 0) (q.velocity 0)) := by
      funext q
      simp
    rw [hn, integral_neg', sub_neg_eq_add] at hi
    exact hi
  · have hg : enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p =
        0 := dite_eq_right (fun h => (ne_of_lt h.1) heq)
    rw [hg, integral_zero_measure, add_zero,
      show (∫ q, visitQuadratic c (q.velocity 0) ∂enlargedActiveTerminalFamily hlam hLam A c J b p) = visitQuadratic c (p.velocity 0) from by
          unfold enlargedActiveTerminalFamily
          rw [ite_eq_left ⟨heq, hv⟩, integral_dirac]]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
open scoped Classical

/-! # The actual terminal family as a finite kernel

This kernel is definitionally the existing terminal family, including the
zero-duration branch. It introduces no alternative terminal measure.
-/

/-- The guard for the zero-duration branch of the actual terminal family is measurable. -/
theorem entranceSlabTerminal_guard_measurable c J b :
    MeasurableSet {p : Point | p.time = b ∧
      p.velocity 0 ∈ (visitActiveUnion c J).carrier} :=
  (isClosed_eq continuous_time continuous_const).measurableSet.inter
    ((visitActiveUnion c J).isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The existing terminal family, packaged as a measurable finite kernel. -/
def entranceSlabTerminalKernel {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    Kernel Point Point :=
  Kernel.piecewise (entranceSlabTerminal_guard_measurable c J b) Kernel.id
    ((enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b).restrict
      (show MeasurableSet {p : Point | p.time = b} from
        (isClosed_eq continuous_time continuous_const).measurableSet))

/-- Each actual terminal family has a uniform finite mass bound. -/
instance entranceSlabTerminalKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    IsFiniteKernel (entranceSlabTerminalKernel hlam hLam A c J b) := by
  unfold entranceSlabTerminalKernel
  infer_instance

/-- A mixture of actual terminal families is finite for any finite starting measure. -/
instance entranceSlabTerminal_bind_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu] :
    IsFiniteMeasure (mu.bind (enlargedActiveTerminalFamily hlam hLam A c J b)) :=
  inferInstanceAs (IsFiniteMeasure
    (entranceSlabTerminalKernel hlam hLam A c J b ∘ₘ mu))

/-- The source quadratic is integrable on every finite actual terminal mixture. -/
theorem entranceSlabTerminal_quadratic_integrable
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J b
    (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (mu.bind (enlargedActiveTerminalFamily hlam hLam A c J b)) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    ((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable
  have entranceSlabTerminal_ae_velocity :
    ∀ᵐ q ∂mu.bind (enlargedActiveTerminalFamily hlam hLam A c J b),
    q.velocity 0 ∈ closure c.active := by
    change ∀ᵐ q ∂(entranceSlabTerminalKernel hlam hLam A c J b ∘ₘ mu), _
    apply Measure.ae_comp_of_ae_ae
      (isClosed_closure.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)
    apply Filter.Eventually.of_forall
    intro p
    have entranceSlabTerminalKernel_apply :
      entranceSlabTerminalKernel hlam hLam A c J b p =
      enlargedActiveTerminalFamily hlam hLam A c J b p := rfl
    rw [entranceSlabTerminalKernel_apply]
    unfold enlargedActiveTerminalFamily
    split
    · rename_i hp
      apply (ae_dirac_iff (isClosed_closure.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)).mpr
      exact subset_closure ((visitActiveUnion_carrier c J).le hp.2).1
    · have hz := enlargedActiveExitMixture_ae_velocity hlam hLam A c J b
        (Measure.dirac p)
      rw [Measure.dirac_bind
        (enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b).measurable p]
        at hz
      exact hz.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [entranceSlabTerminal_ae_velocity] with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

/-- Outside the open active interval the source quadratic is nonpositive. -/
theorem entranceSlabQuadratic_nonpos c v (hv : v ∉ c.active) :
    visitQuadratic c v ≤ 0 := by
  have hr := c.positive
  rw [visitQuadratic]
  by_cases hl : c.vbar - 3 * c.r / 4 < v
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr
      (le_of_not_gt (hv ⟨hl, ·⟩)))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hl)) (by linarith)

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov

/-! # Integrated quadratic counting for starts in a closed-right time slab -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock) (J : Interval)

/-- A lower time bound makes the clipped active occupation of any finite start measure finite. -/
theorem entranceSlabGreen_isFiniteMeasure a b
    (mu : Measure Point) [IsFiniteMeasure mu] (ha : ∀ᵐ p ∂mu, a ≤ p.time) :
    IsFiniteMeasure
      (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b ∘ₘ mu) := by
  rw [enlargedVisitGreen_comp_eq_clipped hlam hLam A (visitActiveUnion c J) a b mu ha]
  infer_instance

section
variable (a b : ℝ) (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) [IsFiniteMeasure mu]
include hJ

/-- The exact source quadratic bounds starts by their actual terminal and clipped occupation. -/
theorem entranceSlabQuadratic_mass_bound
    (hmu : ∀ᵐ p ∂mu, a ≤ p.time ∧ p.time ≤ b ∧ p.velocity 0 ∈ closure c.entrance) :
    5 * c.r ^ 2 / 16 * (mu univ).toReal ≤
      9 * c.r ^ 2 / 16 *
        (mu.bind (enlargedActiveTerminalFamily hlam hLam A c J b)
          {q | q.velocity 0 ∈ c.active}).toReal +
      2 * Lam *
        ((enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b ∘ₘ mu)
          univ).toReal := by
  have : IsFiniteMeasure
      (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b ∘ₘ mu) :=
    entranceSlabGreen_isFiniteMeasure hlam hLam A c J a b mu
      (hmu.mono fun _ hp => hp.1)
  have hi := by
    have hmu₀ : ∀ᵐ p ∂mu, a ≤ p.time ∧ p.time ≤ b ∧
          p.velocity 0 ∈ (visitActiveUnion c J).carrier := hmu.mono fun _ hp => ⟨hp.1, hp.2.1, by
      rw [visitActiveUnion_carrier]
      have hv := visitClosedEntrance_subset_active c hp.2.2
      exact ⟨hv, hJ (subset_closure hv)⟩⟩
    let K := entranceSlabTerminalKernel hlam hLam A c J b
    let G := enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b
    let f := fun p : Point => visitQuadratic c (p.velocity 0)
    let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
    have : IsFiniteMeasure (G ∘ₘ mu) := entranceSlabGreen_isFiniteMeasure
      hlam hLam A c J a b mu (hmu₀.mono fun _ hp => hp.1)
    have hK : Integrable f (K ∘ₘ mu) :=
      entranceSlabTerminal_quadratic_integrable hlam hLam A c J b mu
    have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable hlam A _
    have hiK : Integrable (fun p => ∫ q, f q ∂K p) mu := by
      rw [Measure.comp_eq_comp_const_apply] at hK
      exact hK.integral_comp
    have hiG : Integrable (∫ q, g q ∂G ·) mu := by
      rw [Measure.comp_eq_comp_const_apply] at hG
      exact hG.integral_comp
    have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂K p) + ∫ q, g q ∂G p := by
      filter_upwards [hmu₀] with p hp
      exact entranceSlabQuadratic_closed_point_identity
        hlam hLam A c J b hJ p hp.2.1 hp.2.2
    change (∫ p, f p ∂mu) = (∫ q, f q ∂K ∘ₘ mu) + ∫ q, g q ∂G ∘ₘ mu
    rw [integral_congr_ae hp, integral_add hiK hiG]
    rw [nested_integral_bind mu K K.measurable f hK,
      nested_integral_bind mu G G.measurable g hG]
  have hm : 5 * c.r ^ 2 / 16 * (mu univ).toReal ≤ ∫ p, visitQuadratic c (p.velocity 0) ∂mu := by
    let hmu₀ := hmu.mono fun _ hp => hp.2.2
    simpa [integral_const, smul_eq_mul, Measure.real, mul_comm] using
      (integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16))
        (entranceSlabQuadratic_integrable c mu hmu₀)
        (hmu₀.mono fun _ hp => visitQuadratic_entrance_lower c hp))
  rw [hi] at hm
  exact hm.trans (add_le_add (show (∫ q, visitQuadratic c (q.velocity 0) ∂(mu.bind (enlargedActiveTerminalFamily hlam hLam A c J b))) ≤ 9 * c.r ^ 2 / 16 * ((mu.bind (enlargedActiveTerminalFamily hlam hLam A c J b)) {q | q.velocity 0 ∈ c.active}).toReal from by
      let B : Set Point := {q | q.velocity 0 ∈ c.active}
      have hB : MeasurableSet B := isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable
      have hm := integral_mono_ae (entranceSlabTerminal_quadratic_integrable hlam hLam A c J b mu) ((integrable_const (9 * c.r ^ 2 / 16)).indicator hB)
        (Filter.Eventually.of_forall fun q => by
          by_cases hq : q ∈ B
          · rw [indicator_of_mem hq]
            exact visitQuadratic_le c _
          · rw [indicator_of_notMem hq]
            exact entranceSlabQuadratic_nonpos c _ hq)
      rw [integral_indicator hB] at hm
      simpa [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply, univ_inter, mul_comm] using hm) (visitCoefficient_integral_le hlam A _))

end

end

/-! # Exact horizon clipping of the active Green kernels -/

/-- Clipping a Green kernel at `b` only removes occupation after `b`. -/
theorem entranceSlab_greenKernel_horizon_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) H b T
    (hBT : b ≤ T) p :
    enlargedVisitGreenKernel hlam hLam A H b p ≤
      (enlargedVisitGreenKernel hlam hLam A H T p).restrict {q | q.time < b} := by
  classical
  by_cases hp : p ∈ enlargedVisitPoleSet H b
  · change (if h : p ∈ enlargedVisitPoleSet H b then
      finiteUnionGreen hlam hLam A H b (enlargedVisitPole H b ⟨p, h⟩) else 0) ≤
      (if h : p ∈ enlargedVisitPoleSet H T then
        finiteUnionGreen hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩)
          else 0).restrict {q | q.time < b}
    rw [dite_eq_left hp, dite_eq_left ⟨hp.1.trans_le hBT, hp.2⟩]
    have entranceSlab_unionGreen_horizon_restrict :
      finiteUnionGreen hlam hLam A H b (enlargedVisitPole H b ⟨p, hp.1, hp.2⟩) =
      (finiteUnionGreen hlam hLam A H T
        (enlargedVisitPole H T ⟨p, hp.1.trans_le hBT, hp.2⟩)).restrict {q | q.time < b} := by
      let ep := enlargedVisitPole H T ⟨p, hp.1.trans_le hBT, hp.2⟩
      let i := finiteUnionPoleIndex H T ep
      let e := stripPoleInfinite (H.component i) T (finiteUnionComponentPole H T ep)
      have he : enlargedVisitPole H b ⟨p, hp.1, hp.2⟩ =
          componentPoleInclusion H i b (stripPoleFinite (H.component i) e b hp.1) :=
        Subtype.ext rfl
      rw [he, finiteUnionGreen_component]
      change _ =
        (stripGreen hlam hLam A (H.component i) T
          (stripPoleFinite (H.component i) e T (hp.1.trans_le hBT))).restrict {q | q.time < b}
      rw [stripGreen_finite_restrict_infinite hlam hLam A (H.component i) e b hp.1,
        stripGreen_finite_restrict_infinite hlam hLam A (H.component i) e T
          (hp.1.trans_le hBT),
        Measure.restrict_restrict (isOpen_lt continuous_time continuous_const).measurableSet,
        inter_eq_left.mpr (show {q : Point | q.time < b} ⊆ {q | q.time < T} from
          fun _ hq => hq.trans_le hBT)]
    exact (entranceSlab_unionGreen_horizon_restrict).le
  · have hz : enlargedVisitGreenKernel hlam hLam A H b p = 0 := dite_eq_right hp
    rw [hz]
    exact Measure.zero_le _

/-! # Localized occupation domination for starts in a time slab -/

/-- Localized active occupation is bounded by the same slab of the actual full occupation. -/
theorem entranceSlab_greenMixture_le_restrict
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) c J a b T
    (hBT : b ≤ T) (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) :
    enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b ∘ₘ
      mu.restrict {p | p.time ∈ Ioc a b} ≤
      (enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu).restrict
        {q | q.time ∈ Ioc a b ∧ q.velocity 0 ∈ c.active} := by
  have hle := Measure.restrict_mono (subset_refl
    {q : Point | q.time ∈ Ioc a b ∧ q.velocity 0 ∈ c.active})
      (show enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b ∘ₘ mu.restrict {p | p.time ∈ Ioc a b} ≤ enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) T ∘ₘ mu from by
          let H := visitActiveUnion c J
          apply Measure.le_iff.mpr
          intro B hB
          rw [Measure.bind_apply hB (enlargedVisitGreenKernel hlam hLam A H b).aemeasurable, Measure.bind_apply hB
            (enlargedVisitGreenKernel hlam hLam A H T).aemeasurable]
          apply lintegral_mono' Measure.restrict_le_self
          intro p
          exact ((entranceSlab_greenKernel_horizon_le hlam hLam A H b T hBT p).trans
            Measure.restrict_le_self) B)
  exact (Measure.restrict_eq_self_of_ae_mem
    (by
      apply Measure.ae_comp_of_ae_ae
        ((measurableSet_Ioc.preimage continuous_time.measurable).inter
          (isOpen_Ioo.measurableSet.preimage
            ((continuous_apply 0).comp continuous_velocity).measurable))
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioc.preimage continuous_time.measurable)] with p hp
      have entranceSlab_greenKernel_ae_support :
        ∀ᵐ q ∂enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p,
        p.time < q.time ∧ q.time < b ∧ q.velocity 0 ∈ c.active := by
        classical
        rw [enlarged_activeUnion_eq c J hJ]
        change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b then
          finiteUnionGreen hlam hLam A c.activeInterval.toFiniteUnion b
            (enlargedVisitPole _ b ⟨p, hp⟩) else 0), _
        split
        · rename_i hp
          let e : StripPole c.activeInterval ⊤ := ⟨p, WithTop.coe_lt_top _, by
            simpa [Interval.toFiniteUnion_carrier] using hp.2⟩
          change ∀ᵐ q ∂stripGreen hlam hLam A c.activeInterval b
            (stripPoleFinite c.activeInterval e b hp.1), _
          rw [stripGreen_finite_restrict_infinite]
          have hf := (stripGreen_infinite_ae_future_carrier
            hlam hLam A c.activeInterval e).filter_mono
              (ae_mono (Measure.restrict_le_self (s := {q | q.time < b})))
          filter_upwards [hf, ae_restrict_mem (isOpen_lt continuous_time continuous_const).measurableSet] with q hq hqt
          exact ⟨hq.1, hqt, hq.2⟩
        · simp
      exact (entranceSlab_greenKernel_ae_support).mono
        fun q hq => ⟨⟨hp.1.trans hq.1, hq.2.1.le⟩, hq.2.2⟩)).symm.le.trans hle

open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-! # Full-space terminal actions in native and physical coordinates -/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # Finiteness and exact time support of the canonical terminal pieces -/

/-- Every finite sum of actual enlarged terminal pieces is finite. -/
instance enlargedActiveTerminal_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (N : ℕ) (b : ℝ) :
    IsFiniteMeasure (enlargedActiveTerminal hlam hLam A c J s T P N b) := by
  change IsFiniteMeasure (∑ n ∈ Finset.range N,
    enlargedTerminalFamilyKernel hlam hLam A c J b ∘ₘ
      enlargedVisitEntrance hlam hLam A c J s T P n)
  infer_instance

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory Parabolic
open SectionTwo TheoremA Evolution

/-! # Full-space domination of the actual enlarged terminal visits -/

/-- At every observation time in the source window, the genuine finite terminal sum is
bounded by the FULL-SPACE terminal measure. Initial-time entrance atoms are retained. -/
theorem enlarged_active_terminal_le_fullspace
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J s T
    P (hs : s ≤ P.time) (hT : P.time < T)
    (hJ : closure c.active ⊆ J.carrier) N b
    (hb : P.time ≤ b) (hBT : b ≤ T) :
    enlargedActiveTerminal hlam hLam A c J s T P N b ≤
      enlargedFullSpaceTerminal hlam hLam A P b := by
  let mu := enlargedActiveTerminal hlam hLam A c J s T P N b
  let nu := enlargedFullSpaceTerminal hlam hLam A P b
  have : IsFiniteMeasure nu := ⟨(enlargedFullSpaceTerminal_mass_le_one
    hlam hLam A P b).trans_lt ENNReal.one_lt_top⟩
  apply enlarged_physical_measure_le
  intro f hf0
  let G : EvolutionAmbientState 1 → ℝ :=
    fun z => f.1 ((evolutionProdCLE 1).symm (b, z.1, z.2))
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := f.2.1.comp
    ((evolutionProdCLE 1).symm.contDiff.comp
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)))
  obtain ⟨C, hC⟩ := f.2.2.exists_bound_of_continuous f.2.1.continuous
  let F : BoundedBorel (EvolutionAmbientState 1) :=
    ⟨G, hG.continuous.measurable, max C 0, le_max_right _ _, fun z => by
      exact (hC ((evolutionProdCLE 1).symm (b, z.1, z.2))).trans (le_max_left _ _)⟩
  obtain ⟨u, hphi, hc, ⟨M, hM, hbound⟩, hop, hn, ht, hr⟩ :
    ∃ u : Point → ℝ, IsKineticC112On u {p | p.time < b} ∧
    ContinuousOn u {p | p.time ≤ b} ∧
    (∃ M, 0 ≤ M ∧ ∀ p, p.time ≤ b → |u p| ≤ M) ∧
    (∀ p, p.time < b → forwardScalarOperator A.a u p = 0) ∧
    (∀ p, p.time ≤ b → 0 ≤ u p) ∧
    (∀ p, p.time = b → u p = F (p.velocity, p.position)) ∧
    (∀ p hp, u p = ∫ z, F z ∂
      (fullSpaceEvolution hlam hLam A).2.master
        (wholeSpaceQuery p.time b hp p.velocity p.position)) := by
    obtain ⟨v, hv, hr⟩ := fullspace_bounded_smooth_solution hlam hLam A
      (fullSpaceEvolution hlam hLam A)
      (fullSpaceEvolution_spec hlam hLam A) b F hG
    have hwhole (t : ℝ) : movingDomain autonomousWholeDomain (fun _ => 0) t = univ :=
      movingDomain_wholeSpace 1 t
    let u := v ∘ sectionTwoPoint
    have hm (p : Point) (hp : p.time ≤ b) : sectionTwoPoint p ∈
        evolutionPastClosedCylinder autonomousWholeDomain (fun _ => 0) b := by
      refine ⟨hp, ?_⟩
      rw [hwhole, closure_univ]
      trivial
    have hrep (p : Point) (hp : p.time ≤ b) : u p = ∫ z, F z ∂
        (fullSpaceEvolution hlam hLam A).2.master
          (wholeSpaceQuery p.time b hp p.velocity p.position) :=
      hr (wholeSpaceQuery p.time b hp p.velocity p.position) rfl
    refine ⟨u, (by
      apply nested_raw_isKineticC112On (isOpen_lt continuous_time continuous_const)
      let g : ℝ × (PDE.Vec 1 × PDE.Vec 1) → ℝ × (PDE.Vec 1 × PDE.Vec 1) :=
        fun q => (q.1, q.2.2, q.2.1)
      have hg : ContDiff ℝ (⊤ : ℕ∞) g := by fun_prop
      refine hv.2.2.1.comp hg.contDiffOn ?_
      rintro q ⟨p, hp, rfl⟩
      refine ⟨hp, ?_⟩
      rw [hwhole]
      trivial), (hv.2.1.comp
      (continuous_sectionTwoPoint 1).continuousOn (fun p hp => hm p hp)), ?_, ?_, ?_, ?_, hrep⟩
    · obtain ⟨M, hM, hb⟩ := hv.1
      exact ⟨M, hM, fun p hp => hb _ (hm p hp)⟩
    · intro p hp
      have ho := hv.2.2.2.1 (sectionTwoPoint p) (by
        refine ⟨hp, ?_⟩
        rw [hwhole]
        trivial)
      have he : v = u ∘ sectionTwoPoint := rfl
      rw [he, reconstruction_scalar_operator_swap, sectionTwoPoint_involutive p] at ho
      exact ho
    · intro p hp
      rw [hrep p hp]
      exact integral_nonneg (fun z => hf0 ⟨b, z.2, z.1⟩)
    · intro p hp
      exact hv.2.2.2.2.1 (sectionTwoPoint p) ⟨hp, by
        rw [hwhole, closure_univ]
        trivial⟩
  have hp : enlargedStoppedPotential b u =ᵐ[mu] exitProbePhysical f := by
    filter_upwards [(by
        apply ae_finsetSum_measure_iff.mpr
        intro n _
        change ∀ᵐ q ∂(enlargedTerminalFamilyKernel hlam hLam A c J b ∘ₘ
          enlargedVisitEntrance hlam hLam A c J s T P n), q.time = b
        apply Measure.ae_comp_of_ae_ae (isClosed_eq continuous_time continuous_const).measurableSet
        exact Filter.Eventually.of_forall fun p =>
          (show ∀ᵐ q ∂enlargedActiveTerminalFamily hlam hLam A c J b p, q.time = b from by
              unfold enlargedActiveTerminalFamily
              split
              · rename_i hp
                exact (ae_dirac_iff (isClosed_eq continuous_time continuous_const).measurableSet).mpr hp.1
              · exact ae_restrict_mem (isClosed_eq continuous_time continuous_const).measurableSet))]
      with p hp
    rw [show enlargedStoppedPotential b u p = u p from ite_eq_left hp.le, ht p hp]
    change _ =
      f.1 ((evolutionProdCLE 1).symm (p.time, p.velocity, p.position))
    rw [hp]
  have hh :
    (∫ q, enlargedStoppedPotential b u q
    ∂enlargedActiveTerminal hlam hLam A c J s T P N b) ≤
      enlargedStoppedPotential b u P := by
    let V := enlargedStoppedPotential b u
    let D : Set Point := {q | q.time < b}
    have hD : MeasurableSet D := (isOpen_lt continuous_time continuous_const).measurableSet
    let Sin := visitBoundary s T (visitEntranceInterval c) J
    let Sout := visitBoundary s T (visitActiveInterval c) J
    have hi : MeasurableSet Sin := measurableSet_visitBoundary s T _ J
    have ho : MeasurableSet Sout := measurableSet_visitBoundary s T _ J
    let EA := enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) T
    let EW := enlargedVisitExitKernel hlam hLam A (visitWaitingUnion c J) T
    let KA := EA.restrict (ho.inter hD)
    let KW := EW.restrict hi
    let KT := enlargedTerminalFamilyKernel hlam hLam A c J b
    let gamma := enlargedVisitEntrance hlam hLam A c J s T P
    let beta := enlargedVisitOutgoing hlam hLam A c J s T P
    let U := fun n => ∫ p, V p ∂gamma n
    let R := fun n => ∫ p, V p ∂(beta n).restrict D
    let W := fun n => ∫ p, V p ∂KT ∘ₘ gamma n
    have hint (mu : Measure Point) [IsFiniteMeasure mu] :=
      enlargedStoppedPotential_integrable b u hc M hM hbound mu
    have hnV (p : Point) : 0 ≤ V p := by
      dsimp [V, enlargedStoppedPotential]
      split
      · exact hn p ‹p.time ≤ b›
      · exact le_rfl
    have hka (n : ℕ) : KA ∘ₘ gamma n = (beta n).restrict D := by
      change (gamma n).bind (fun p => (EA p).restrict (Sout ∩ D)) = _
      rw [← nested_bind_restrict (gamma n) EA EA.measurable _ (ho.inter hD)]
      change _ =
        ((EA ∘ₘ gamma n).restrict Sout).restrict D
      rw [Measure.restrict_restrict hD, inter_comm]
    have hkw (n : ℕ) : KW ∘ₘ beta n = gamma (n + 1) := by
      change (beta n).bind (fun p => (EW p).restrict Sin) = _
      rw [← nested_bind_restrict (beta n) EW EW.measurable Sin hi]
      rfl
    have ha (n : ℕ) := by
      have hp :=
        (enlargedVisitEntrance_ae_support hlam hLam A c J s T P hs hT n).mono
          fun _ hp => visitClosedEntrance_subset_active c hp.2.2
      have hh := enlarged_integral_kernel_pair_le KT KA (gamma n) V V
        (hint _) (hint _) (hint _) (hp.mono fun p hp =>
          enlarged_active_stopped_step hlam hLam A c J b T hBT hJ u hphi hc M hM
            hbound hop hn p hp (Sout ∩ D) (ho.inter hD) inter_subset_right)
      rw [hka n] at hh
      exact hh
    have hw (n : ℕ) := by
      have hh := enlarged_integral_kernel_le KW (beta n) V (D.indicator V)
        (hint _) ((hint _).indicator hD) (Filter.Eventually.of_forall fun p =>
          enlarged_waiting_stopped_step hlam hLam A (visitWaitingUnion c J) b T hBT
            u hphi hc M hM hbound hop hn p Sin hi)
      rw [hkw n, integral_indicator hD] at hh
      exact hh
    have hsum := (enlarged_terminal_values_telescope U R W
      (fun n => integral_nonneg hnV) ha hw N).trans (by
        change (∫ p, V p ∂visitInitial P (visitEntranceInterval c) Sin EW) ≤ V P
        unfold visitInitial
        split
        · simp
        · apply (enlarged_waiting_stopped_step hlam hLam A (visitWaitingUnion c J)
            b T hBT u hphi hc M hM hbound hop hn P Sin hi).trans
          by_cases hp : P ∈ D
          · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]
            exact hnV P)
    change (∫ p, V p ∂∑ n ∈ Finset.range N, KT ∘ₘ gamma n) ≤ V P
    rw [integral_finsetSum_measure (fun n _ => hint (KT ∘ₘ gamma n))]
    exact hsum
  change _ ≤ enlargedStoppedPotential b u P at hh
  rw [integral_congr_ae hp, show enlargedStoppedPotential b u P = u P from ite_eq_left hb,
    hr P hb] at hh
  have he : (∫ z, F z ∂(fullSpaceEvolution hlam hLam A).2.master
      (wholeSpaceQuery P.time b hb P.velocity P.position)) =
      ∫ p, exitProbePhysical f p ∂nu := by
    have hi := by
      let F := exitProbePhysical f
      let E := fullSpaceEvolution hlam hLam A
      let q := wholeSpaceQuery P.time b hb P.velocity P.position
      have hq : autonomousQueryShift (-P.time) q =
          wholeQuery (Real.toNNReal (b - P.time)) (P.position 0, P.velocity 0) := by
        apply Subtype.ext
        dsimp [autonomousQueryShift, q, wholeQuery, wholeSpaceQuery]
        rw [max_eq_left (sub_nonneg.mpr hb)]
        have hx := by
          funext i
          exact congrArg P.position (Subsingleton.elim 0 i)
        have hv := by
          funext i
          exact congrArg P.velocity (Subsingleton.elim 0 i)
        rw [hx, hv]
        congr 1
        ring
      have hk := fullspace_kernel_timeShift A E
        (fullSpaceEvolution_spec hlam hLam A) (-P.time) q
      rw [hq] at hk
      change (∫ w, F ⟨b, w.2, w.1⟩ ∂E.2.master q) =
        ∫ z, F (enlargedTerminalPoint b z)
          ∂(E.2.master (wholeQuery (Real.toNNReal (b - P.time))
            (P.position 0, P.velocity 0))).map nativeToXV
      have hm := integral_map nativeToXV_measurable.aemeasurable
        (((exitProbePhysical_continuous_compact f).1.measurable).comp (measurable_enlargedTerminalPoint b)).aestronglyMeasurable
          (μ := E.2.master (wholeQuery (Real.toNNReal (b - P.time)) (P.position 0, P.velocity 0)))
      change _ = ∫ z, (F ∘ enlargedTerminalPoint b) z ∂_
      rw [hm, hk]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro w
      change F ⟨b, w.2, w.1⟩ = F (enlargedTerminalPoint b (nativeToXV w))
      congr 1
      apply KineticPoint.ext
      · rfl
      · funext i
        exact congrArg w.2 (Subsingleton.elim i 0)
      · funext i
        exact congrArg w.1 (Subsingleton.elim i 0)
    unfold nu enlargedFullSpaceTerminal
    rw [integral_map (measurable_enlargedTerminalPoint b).aemeasurable
      (exitProbePhysical_continuous_compact f).1.measurable.aestronglyMeasurable]
    exact hi
  rw [he] at hh
  exact hh

open scoped ENNReal

/-! # Literal full-space active-band masses in physical time slabs -/

/-- Full-space terminal measures are finite in physical spacetime. -/
instance entranceSlab_fullSpaceTerminal_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (P : Point) (b : ℝ) :
    IsFiniteMeasure (enlargedFullSpaceTerminal hlam hLam A P b) := by
  exact ⟨(enlargedFullSpaceTerminal_mass_le_one hlam hLam A P b).trans_lt
    ENNReal.one_lt_top⟩

/-- Full-space occupation on a finite observation window is a finite physical measure. -/
instance entranceSlab_fullSpaceOccupation_isFiniteMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (P : Point) (T : ℝ) :
    IsFiniteMeasure (enlargedFullSpaceOccupation hlam hLam A P T) := by
  unfold enlargedFullSpaceOccupation
  infer_instance

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
  (c : Clock)

variable (P : Point) (T a b : ℝ) (ha : 0 ≤ a) (hbT : b ≤ T)
include ha hbT

/-- Physical time-slab occupation is exactly the elapsed active-band kernel integral. -/
theorem entranceSlab_fullSpaceOccupation_active :
    enlargedFullSpaceOccupation hlam hLam A P T
      {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active} =
      ∫⁻ t in Ioc a b,
        kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal t)
          (P.position 0, P.velocity 0) {z | z.2 ∈ c.active} := by
  let B : Set Point :=
    {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active}
  let V : Set Z := {z | z.2 ∈ c.active}
  have hB : MeasurableSet B :=
    (measurableSet_Ioc.preimage continuous_time.measurable).inter
      (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)
  have hV : MeasurableSet V := isOpen_Ioo.measurableSet.preimage measurable_snd
  let K := fun t => kernelXV (fullSpaceEvolution hlam hLam A)
    (Real.toNNReal t) (P.position 0, P.velocity 0)
  have hi (t : ℝ) : (∫⁻ z, B.indicator 1
      (enlargedTerminalPoint (P.time + t) z) ∂K t) =
      (Ioc a b).indicator (K · V) t := by
    have ht : P.time + t ∈ Ioc (P.time + a) (P.time + b) ↔ t ∈ Ioc a b := by simp
    by_cases h : t ∈ Ioc a b
    · rw [indicator_of_mem h]
      have he : (fun z => B.indicator (1 : Point → ℝ≥0∞)
          (enlargedTerminalPoint (P.time + t) z)) = V.indicator 1 := by
        funext z
        have hm : enlargedTerminalPoint (P.time + t) z ∈ B ↔ z ∈ V := and_iff_right (ht.mpr h)
        by_cases hz : z ∈ V
        · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz]
          rfl
        · rw [indicator_of_notMem (mt hm.mp hz), indicator_of_notMem hz]
      rw [he, lintegral_indicator_one hV]
    · rw [indicator_of_notMem h]
      have he : (fun z => B.indicator (1 : Point → ℝ≥0∞)
          (enlargedTerminalPoint (P.time + t) z)) = 0 := by
        funext z
        have hm : enlargedTerminalPoint (P.time + t) z ∉ B := by
          intro hp
          exact (mt ht.mp h) hp.1
        rw [indicator_of_notMem hm]
        rfl
      rw [he, lintegral_zero_fun]
  calc
    _ = ∫⁻ q, B.indicator 1 q
        ∂enlargedFullSpaceOccupation hlam hLam A P T :=
      (lintegral_indicator_one hB).symm
    _ = ∫⁻ t in Ioc 0 T, ∫⁻ z, B.indicator 1
        (enlargedTerminalPoint (P.time + t) z) ∂K t :=
      enlargedFullSpaceOccupation_lintegral hlam hLam A P T
        (B.indicator 1) (measurable_const.indicator hB)
    _ = ∫⁻ t in Ioc 0 T, (Ioc a b).indicator (K · V) t :=
      lintegral_congr hi
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (show Ioc a b ⊆ Ioc 0 T from
          fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hbT⟩)]

/-- The real physical slab mass is exactly the source active-velocity action integral. -/
theorem entranceSlab_fullSpaceOccupation_active_real :
    (enlargedFullSpaceOccupation hlam hLam A P T
      {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active}).toReal =
      ∫ t in Ioc a b,
        S hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0) := by
  let E := fullSpaceEvolution hlam hLam A
  let z := (P.position 0, P.velocity 0)
  let B : Set Z := {w | w.2 ∈ c.active}
  have hS : (∫ t in Ioc a b,
      S hlam hLam A t (activeVelocityDatum c) z) = ∫ t in Ioc a b, ((fun t => kernelXV E (Real.toNNReal t) z B) t).toReal := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact activeVelocityDatum_action_eq hlam hLam A c t (ha.trans ht.1.le) z
  exact (congrArg ENNReal.toReal
    (entranceSlab_fullSpaceOccupation_active hlam hLam A c P T a b ha hbT)).trans ((integral_toReal
    ((physicalElapsedKernel E z).measurable_coe (isOpen_Ioo.measurableSet.preimage measurable_snd)).aemeasurable (Filter.Eventually.of_forall
    (fun t => ((measure_mono (subset_univ B)).trans (kernelXV_mass_le_one E (Real.toNNReal t) z)).trans_lt
      ENNReal.one_lt_top))).symm.trans hS.symm)

end

/-! # Active-band terminal bound for starts in a time slab -/

/-! # Ellipticity-only constants in the quadratic slab count -/

/-- The slab constant depends only on the upper ellipticity bound. -/
def entranceSlabConstant (Lam : ℝ) : ℝ := 9 / 5 + 32 * Lam / 5

/-- The source slab constant is strictly positive for positive ellipticity. -/
theorem entranceSlabConstant_pos {lam Lam} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    0 < entranceSlabConstant Lam := by
  have hL := hlam.trans_le hLam
  unfold entranceSlabConstant
  positivity

/-- Dividing the source quadratic inequality gives its radius-normalized slab estimate. -/
theorem entranceSlab_mass_arithmetic {r Lam M p g}
    (hr : 0 < r) (hLam : 0 ≤ Lam) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hM : 5 * r ^ 2 / 16 * M ≤ 9 * r ^ 2 / 16 * p + 2 * Lam * g) :
    M ≤ entranceSlabConstant Lam * (p + r ^ (-2 : ℤ) * g) := by
  have hinv : r ^ (-2 : ℤ) = 1 / r ^ 2 := by simp
  rw [hinv]
  have hd : M ≤ (9 * r ^ 2 / 16 * p + 2 * Lam * g) / (5 * r ^ 2 / 16) :=
    (le_div_iff₀ (by positivity : 0 < 5 * r ^ 2 / 16)).mpr
      (by simpa [mul_comm] using hM)
  have he : (9 * r ^ 2 / 16 * p + 2 * Lam * g) / (5 * r ^ 2 / 16) =
      9 / 5 * p + 32 * Lam / 5 * (1 / r ^ 2 * g) := by
    field_simp
    ring
  rw [he] at hd
  exact hd.trans (by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)))

/-! # The entrance slab estimate for the actual enlarged visit count -/

/-- The source slab estimate charges actual terminal and occupation mass, with no additive term. -/
theorem entranceSlab_mass_le
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J T a b
    (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hJ : closure c.active ⊆ J.carrier) P (hv : P.velocity 0 ∈ J.carrier) :
    visitsFromZero hlam hLam A c J T P
      {p | p.time ∈ Ioc (P.time + a) (P.time + b)} ≤
      ENNReal.ofReal (entranceSlabConstant Lam *
        (S hlam hLam A b (activeVelocityDatum c) (P.position 0, P.velocity 0) +
          c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
            S hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0))) := by
  let gamma := enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P
  let D : Set Point := {p | p.time ∈ Ioc (P.time + a) (P.time + b)}
  let mu := fun n => (gamma n).restrict D
  let f := fun t => S hlam hLam A t (activeVelocityDatum c)
    (P.position 0, P.velocity 0)
  have hp : 0 ≤ f b := by
    dsimp [f]
    rw [activeVelocityDatum_action_eq hlam hLam A c b (ha.trans hab)]
    exact ENNReal.toReal_nonneg
  have hg : 0 ≤ ∫ t in Ioc a b, f t := by
    rw [← entranceSlab_fullSpaceOccupation_active_real hlam hLam A c P T a b ha hbT]
    exact ENNReal.toReal_nonneg
  have hbound (N : ℕ) := by
    have hq :
      let mu := fun n => (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P n).restrict
        {p | p.time ∈ Ioc (P.time + a) (P.time + b)}
      5 * c.r ^ 2 / 16 * (∑ n ∈ Finset.range N, (mu n univ).toReal) ≤
        9 * c.r ^ 2 / 16 * (∑ n ∈ Finset.range N,
          ((mu n).bind (enlargedActiveTerminalFamily hlam hLam A c J (P.time + b))
            {q | q.velocity 0 ∈ c.active}).toReal) +
        2 * Lam * (∑ n ∈ Finset.range N,
          ((enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) (P.time + b) ∘ₘ mu n)
            univ).toReal) := by
      let a₀ := P.time + a
      let b₀ := P.time + b
      let mu := fun n => (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P n).restrict
        {p | p.time ∈ Ioc a₀ b₀}
      have hm n : ∀ᵐ p ∂mu n,
          a₀ ≤ p.time ∧ p.time ≤ b₀ ∧ p.velocity 0 ∈ closure c.entrance := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage continuous_time.measurable), ((enlargedVisitEntrance_ae_support
          hlam hLam A c J P.time (P.time + T) P le_rfl (by linarith) n).mono fun _ hp => hp.2.2).filter_mono
            (ae_mono Measure.restrict_le_self)] with p hp hvel
        exact ⟨hp.1.le, hp.2, hvel⟩
      simpa only [Finset.mul_sum, Finset.sum_add_distrib] using
        Finset.sum_le_sum (s := Finset.range N) (fun n _ =>
          entranceSlabQuadratic_mass_bound hlam hLam A c J a₀ b₀ hJ (mu n) (hm n))
    have ht := by
      let gamma := enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P
      let F := enlargedActiveTerminalFamily hlam hLam A c J (P.time + b)
      let B : Set Point := {q | q.velocity 0 ∈ c.active}
      let tm := fun n => ((gamma n).restrict ({p | p.time ∈ Ioc (P.time + a) (P.time + b)})).bind F
      have hm : (∑ n ∈ Finset.range N, tm n) ≤
          enlargedFullSpaceTerminal hlam hLam A P (P.time + b) := by
        calc
          _ ≤ ∑ n ∈ Finset.range N, (gamma n).bind F :=
            Finset.sum_le_sum fun n _ => by
                apply Measure.le_iff.mpr
                intro B hB
                rw [Measure.bind_apply hB
                  (enlarged_terminal_family_measurable hlam hLam A c J (P.time + b)).aemeasurable,
                  Measure.bind_apply hB
                    (enlarged_terminal_family_measurable hlam hLam A c J (P.time + b)).aemeasurable]
                exact lintegral_mono' Measure.restrict_le_self le_rfl
          _ ≤ _ := enlarged_active_terminal_le_fullspace hlam hLam A c J
            P.time (P.time + T) P le_rfl (by linarith) hJ N (P.time + b)
              (by linarith) (by linarith)
      have hr := ENNReal.toReal_mono
        (measure_ne_top (enlargedFullSpaceTerminal hlam hLam A P (P.time + b)) B)
        (hm B)
      rw [visit_partial_real_mass tm N B (isOpen_Ioo.measurableSet.preimage
        ((continuous_apply 0).comp continuous_velocity).measurable)] at hr
      rw [(show enlargedFullSpaceTerminal hlam hLam A P (P.time + b) {q | q.velocity 0 ∈ c.active} = kernelXV (fullSpaceEvolution hlam hLam A) (Real.toNNReal b) (P.position 0, P.velocity 0) {z | z.2 ∈ c.active} from by
          have hB : MeasurableSet {q : Point | q.velocity 0 ∈ c.active} :=
            isOpen_Ioo.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable
          have he := Measure.map_apply
            (μ := kernelXV (fullSpaceEvolution hlam hLam A)
              (Real.toNNReal (P.time + b - P.time)) (P.position 0, P.velocity 0))
            (measurable_enlargedTerminalPoint (P.time + b)) hB
          have ht : P.time + b - P.time = b := by ring
          rw [ht] at he
          unfold enlargedFullSpaceTerminal
          rw [ht]
          exact he)] at hr
      exact hr.trans_eq (activeVelocityDatum_action_eq hlam hLam A c b (ha.trans hab)
        (P.position 0, P.velocity 0)).symm
    have ho := by
      let gm := fun n => enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J)
        (P.time + b) ∘ₘ
          (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P n).restrict
            {p | p.time ∈ Ioc (P.time + a) (P.time + b)}
      have : ∀ n, IsFiniteMeasure (gm n) := fun n =>
        entranceSlabGreen_isFiniteMeasure hlam hLam A c J (P.time + a) (P.time + b) _
          ((ae_restrict_mem (measurableSet_Ioc.preimage continuous_time.measurable)).mono
            fun _ hp => hp.1.le)
      have entranceSlab_partial_occupation_le_fullspace :
        (∑ n ∈ Finset.range N,
        enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) (P.time + b) ∘ₘ
          (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P n).restrict
            {p | p.time ∈ Ioc (P.time + a) (P.time + b)}) ≤
        (enlargedFullSpaceOccupation hlam hLam A P T).restrict
          {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active} := by
        let S : Set Point :=
          {q | q.time ∈ Ioc (P.time + a) (P.time + b) ∧ q.velocity 0 ∈ c.active}
        let gm := enlargedActivePiece hlam hLam A c J P.time (P.time + T) P
        have he : ∀ N, (∑ n ∈ Finset.range N, (gm n).restrict S) =
            (∑ n ∈ Finset.range N, gm n).restrict S := by
          intro N
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ,
              Measure.restrict_add, ih]
        have hle := Finset.sum_le_sum (s := Finset.range N) (fun n _ =>
          entranceSlab_greenMixture_le_restrict hlam hLam A c J
            (P.time + a) (P.time + b) (P.time + T) (by linarith only [hbT]) hJ
            (enlargedVisitEntrance hlam hLam A c J P.time (P.time + T) P n))
        exact hle.trans ((he N).le.trans (Measure.restrict_mono (subset_refl S)
          (enlarged_active_occupation_le_fullspace hlam hLam A c J T hT P hv N)))
      have hr := ENNReal.toReal_mono (measure_ne_top _ univ) (entranceSlab_partial_occupation_le_fullspace univ)
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
        entranceSlab_fullSpaceOccupation_active_real hlam hLam A c P T a b ha hbT] at hr
      rw [visit_partial_real_mass gm N univ MeasurableSet.univ] at hr
      exact hr
    have hL := (hlam.trans_le hLam).le
    have hr := entranceSlab_mass_arithmetic c.positive hL hp hg
      (hq.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left ho (by positivity))))
    rw [← visit_partial_real_mass mu N univ MeasurableSet.univ] at hr
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) (mul_nonneg (entranceSlabConstant_pos hlam hLam).le
        (add_nonneg hp (mul_nonneg (by positivity) hg)))).mpr hr
  have hm := visit_sum_mass_le_of_partial_mass_le mu _ hbound
  have he : Measure.sum mu = (Measure.sum gamma).restrict D :=
    (Measure.restrict_sum gamma (measurableSet_Ioc.preimage continuous_time.measurable)).symm
  rw [he, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  exact hm

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
