module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ActiveTerminalDominationPotential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Uniform smooth position cutoffs for cells of width r cubed -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory

/-- A translated cutoff with inner radius three quarters of the cell width. -/
def positionStartCutoff (Y r : ℝ) (hr : 0 < r) (X : ℝ) : ℝ :=
  reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity) (X - Y)

/-- The position cutoff is smooth and lies between zero and one. -/
theorem positionStartCutoff_properties Y r hr :
    ContDiff ℝ (⊤ : ℕ∞) (positionStartCutoff Y r hr) ∧
      (∀ X, 0 ≤ positionStartCutoff Y r hr X ∧ positionStartCutoff Y r hr X ≤ 1) :=
  ⟨(reconstructionPositionBump _ _).contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ => ⟨(reconstructionPositionBump _ _).nonneg,
      (reconstructionPositionBump _ _).le_one⟩⟩

/-- It equals one within half a cell width of its centre. -/
theorem positionStartCutoff_eq_one Y r hr {X}
    (ht : |X - Y| ≤ r ^ 3 / 2) : positionStartCutoff Y r hr X = 1 := by
  apply (reconstructionPositionBump _ _).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  change |X - Y| ≤ 3 * r ^ 3 / 4
  apply abs_le.mpr
  constructor <;> linarith [pow_pos hr 3, (abs_le.mp ht).1, (abs_le.mp ht).2]

/-- The closed support stays within the same length-three position interval. -/
theorem positionStartCutoff_tsupport Y r hr :
    tsupport (positionStartCutoff Y r hr) ⊆
      Icc (Y - 3 * r ^ 3 / 2) (Y + 3 * r ^ 3 / 2) := by
  have h := closure_mono (show Function.support (positionStartCutoff Y r hr) ⊆ Ioo (Y - 3 * r ^ 3 / 2) (Y + 3 * r ^ 3 / 2) from by
      intro X ht
      have hb : X - Y ∈
          Function.support (reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity)) := ht
      rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hb
      change |X - Y| < 2 * (3 * r ^ 3 / 4) at hb
      grind)
  rw [closure_Ioo (by linarith [pow_pos hr 3])] at h
  exact h

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

/-! # The position-localized quadratic visit test -/

/-- The position-localized quadratic has exactly the source transport-diffusion operator. -/
theorem positionStartQuadratic_operator c eta
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) a p :
    forwardScalarOperator a (fun q => eta (q.position 0) * visitQuadratic c (q.velocity 0)) p =
      p.velocity 0 * deriv eta (p.position 0) * visitQuadratic c (p.velocity 0) -
        2 * a (p.position 0) (p.velocity 0) * eta (p.position 0) := by
  have hquad v : HasDerivAt (visitQuadratic c) (-2 * (v - c.vbar)) v := by
    have h := ((visitQuadratic_smooth c).differentiable (by norm_num) v).hasDerivAt
    rwa [visitQuadratic_deriv] at h
  have hsecond : deriv (deriv (eta (p.position 0) * visitQuadratic c ·)) (p.velocity 0) =
      eta (p.position 0) * (-2) := by
    rw [funext fun v => ((hquad v).const_mul (eta (p.position 0))).deriv]
    simp
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp only [kineticTimeDerivative, deriv_const,
    ((heta.differentiable (by norm_num) (p.position 0)).hasDerivAt.mul_const _).deriv, zero_add, hsecond]
  ring

/-! # Uniform localized generator bound for the position-start test -/

/-- The source localized quadratic has a uniform generator bound on the active interval. -/
theorem positionStartQuadratic_operator_bound {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) c Y p,
      |c.vbar| = 2 * c.r → p.velocity 0 ∈ c.active →
      |forwardScalarOperator A.a
        (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
          visitQuadratic c (q.velocity 0)) p| ≤
        C * (box 4 c.r Y).indicator (fun _ => 1) (p.position 0, p.velocity 0) := by
  obtain ⟨D, hD, hd⟩ : ∃ D, 0 ≤ D ∧ ∀ Y r hr X, |deriv (positionStartCutoff Y r hr) X| ≤ D / r ^ 3 := by
    obtain ⟨D, hD, hd⟩ := reconstructionUnitBump_properties.2.2.2
    refine ⟨4 * D / 3, by positivity, ?_⟩
    intro Y r hr X
    have hs : ContDiff ℝ (⊤ : ℕ∞)
        (reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity)) :=
      (reconstructionPositionBump _ _).contDiff
    have he : deriv (positionStartCutoff Y r hr) X =
        deriv (reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity))
          (X - Y) := by
      have hf : positionStartCutoff Y r hr = fun x =>
          reconstructionPositionBump (3 * r ^ 3 / 4) (by positivity)
            (x - Y) := rfl
      rw [hf]
      simpa [id_eq, mul_one, Function.comp_def] using
        ((hs.differentiable (by norm_num) (X - Y)).hasDerivAt.comp X
          ((hasDerivAt_id X).sub_const Y)).deriv
    rw [he]
    have hb := reconstructionPositionBump_deriv_bound (3 * r ^ 3 / 4) (by positivity)
      D hd (X - Y)
    convert hb using 1
    field_simp
  refine ⟨2 * Lam + 27 * D / 16, by linarith, ?_⟩
  intro A c Y p hc hv
  have hr := c.positive
  let chi := positionStartCutoff Y c.r c.positive
  have h01 := (positionStartCutoff_properties Y c.r c.positive).2 (p.position 0)
  have hq0 := visitQuadratic_nonneg c (subset_closure hv)
  have hva : |p.velocity 0| ≤ 3 * c.r := by
    have hh := (c.active_abs_bounds hv).2
    linarith
  have ha0 : 0 ≤ A.a (p.position 0) (p.velocity 0) :=
    hlam.le.trans (A.bounds _ _).1
  rw [positionStartQuadratic_operator c chi (positionStartCutoff_properties Y c.r c.positive).1]
  by_cases hp : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
  · rw [indicator_of_mem hp, mul_one]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg ha0,
      abs_of_nonneg h01.1]
    have hfirst := by
      apply mul_le_mul (mul_le_mul hva (hd Y c.r c.positive (p.position 0))
        (abs_nonneg _) (by positivity)) (visitQuadratic_le c (p.velocity 0)) hq0 (by positivity)
    have hsecond := by
      have h := mul_le_mul_of_nonneg_left h01.2 (by positivity :
        0 ≤ 2 * A.a (p.position 0) (p.velocity 0))
      simp only [mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (A.bounds (p.position 0) (p.velocity 0)).2 (by norm_num))
    have he : 3 * c.r * (D / c.r ^ 3) * (9 * c.r ^ 2 / 16) = 27 * D / 16 := by
      field_simp [c.positive.ne']
      ring
    linarith
  · rw [indicator_of_notMem hp, mul_zero]
    have hnot : p.position 0 ∉ tsupport chi := by
      intro hx
      have hh := positionStartCutoff_tsupport Y c.r c.positive hx
      apply hp
      constructor
      · apply abs_le.mpr
        constructor <;> linarith [hh.1, hh.2, pow_pos c.positive 3]
      · linarith [c.positive]
    rw [image_eq_zero_of_notMem_tsupport hnot, deriv_of_notMem_tsupport hnot]
    simp

/-! # The genuine position-localized Green test on each active visit -/

/-- The position-localized quadratic is smooth in the physical product coordinates. -/
theorem positionStartQuadratic_smooth c eta
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => eta (q.position 0) * visitQuadratic c (q.velocity 0)) ∘
        (KineticPoint.equivProd 1).symm) :=
  (heta.comp ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst)).mul
    ((visitQuadratic_smooth c).comp
      ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd))

/-! # Integrability of the position-localized Green test -/

/-- Closed active support bounds the localized test by the exact quadratic maximum. -/
theorem positionStartQuadratic_integrable c Y
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.active) :
    Integrable (fun p => positionStartCutoff Y c.r c.positive (p.position 0) *
      visitQuadratic c (p.velocity 0)) mu := by
  have hc := ((positionStartCutoff_properties Y c.r c.positive).1.continuous.comp
    ((continuous_apply (0 : Fin 1)).comp continuous_position)).mul
    ((visitQuadratic_smooth c).continuous.comp ((continuous_apply (0 : Fin 1)).comp continuous_velocity))
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    hc.measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  change ‖positionStartCutoff Y c.r c.positive (p.position 0) *
    visitQuadratic c (p.velocity 0)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg ((positionStartCutoff_properties Y c.r c.positive).2 _).1,
    abs_of_nonneg (visitQuadratic_nonneg c hp)]
  exact (mul_le_mul_of_nonneg_right
    ((positionStartCutoff_properties Y c.r c.positive).2 _).2
    (visitQuadratic_nonneg c hp)).trans (by
      simpa using visitQuadratic_le c (p.velocity 0))

/-- Finite active occupation makes the exact position-localized operator integrable. -/
theorem positionStartQuadratic_operator_integrable {lam Lam}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
    c Y (hc : |c.vbar| = 2 * c.r)
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ c.active) :
    Integrable (fun p => forwardScalarOperator A.a
      (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
        visitQuadratic c (q.velocity 0)) p) mu := by
  obtain ⟨C, hC, hb⟩ := positionStartQuadratic_operator_bound hlam hLam
  apply Integrable.mono' (integrable_const C)
    (show Continuous (forwardScalarOperator A.a (fun q => positionStartCutoff Y c.r c.positive (q.position 0) * visitQuadratic c (q.velocity 0))) from by
        have he := (positionStartCutoff_properties Y c.r c.positive).1
        have hx := (continuous_apply (0 : Fin 1)).comp continuous_position
        have hv := (continuous_apply (0 : Fin 1)).comp continuous_velocity
        rw [funext (positionStartQuadratic_operator c (positionStartCutoff Y c.r c.positive) he A.a)]
        exact ((hv.mul ((he.continuous_deriv (by norm_num)).comp hx)).mul
          ((visitQuadratic_smooth c).continuous.comp hv)).sub
            ((continuous_const.mul (visitCoefficient_continuous A)).mul (he.continuous.comp hx))).measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  rw [Real.norm_eq_abs]
  apply (hb A c Y p hc hp).trans
  by_cases hbox : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
  · rw [indicator_of_mem hbox, mul_one]
  · rw [indicator_of_notMem hbox, mul_zero]
    exact hC.le

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # The actual localized terminal action of an active piece -/

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- Before a finite observation time, the concrete terminal family obeys the Green identity. -/
theorem positionStartQuadratic_terminal_identity c J Y b
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    p (hv : p.velocity 0 ∈ c.active) (ht : p.time < b) :
    let f := fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    f p = (∫ q, f q ∂enlargedActiveTerminalFamily hlam hLam A c J b p) -
      ∫ q, forwardScalarOperator A.a f q
        ∂enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p := by
  have hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b := by
    refine ⟨ht, ?_⟩
    rw [visitActiveUnion_carrier]
    exact ⟨hv, hJ (subset_closure hv)⟩
  let e := enlargedVisitPole (visitActiveUnion c J) b ⟨p, hp⟩
  have hi :
    let f := fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    f e.1 = (∫ p, f p ∂finiteUnionExit hlam hLam A (visitActiveUnion c J) b e) -
      ∫ p, forwardScalarOperator A.a f p
        ∂finiteUnionGreen hlam hLam A (visitActiveUnion c J) b e := by
    apply visitUnion_identity_bounded_smooth hlam hLam A (visitActiveUnion c J) b e
      (fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
        visitQuadratic c (q.velocity 0))
    · exact positionStartQuadratic_smooth c _
        (positionStartCutoff_properties Y c.r c.positive).1
    · obtain ⟨C, hC, hb⟩ := positionStartQuadratic_operator_bound hlam hLam
      refine ⟨max (9 * c.r ^ 2 / 16) C, ?_⟩
      intro p hp
      have hv := ((visitActiveUnion_carrier c J).le hp).1
      have hchi := (positionStartCutoff_properties Y c.r c.positive).2 (p.position 0)
      have hquad := visitQuadratic_nonneg c (subset_closure hv)
      constructor
      · rw [abs_mul, abs_of_nonneg hchi.1, abs_of_nonneg hquad]
        exact ((mul_le_mul_of_nonneg_right hchi.2 hquad).trans
          (by simpa using visitQuadratic_le c (p.velocity 0))).trans
            (le_max_left _ _)
      · apply (hb A c Y p hc hv).trans
        by_cases hbox : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
        · rw [indicator_of_mem hbox, mul_one]
          exact le_max_right _ _
        · rw [indicator_of_notMem hbox, mul_zero]
          positivity
  have hE : enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b p =
      finiteUnionExit hlam hLam A (visitActiveUnion c J) b e := by
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _ else 0) = _
    rw [dite_eq_left]
  have hG : enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p =
      finiteUnionGreen hlam hLam A (visitActiveUnion c J) b e := by
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _ else 0) = _
    rw [dite_eq_left]
  have he :
    (∫ q, positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
      ∂(enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b ∘ₘ Measure.dirac p)) =
    ∫ q, positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
      ∂(Measure.dirac p).bind (enlargedActiveTerminalFamily hlam hLam A c J b) := by
    rw [enlargedActiveTerminal_bind_eq_restrict hlam hLam A c J b (Measure.dirac p) ((ae_dirac_iff (isOpen_lt continuous_time continuous_const).measurableSet).mpr ht)]
    symm
    rw [← integral_indicator (isClosed_eq continuous_time continuous_const).measurableSet]
    apply integral_congr_ae
    filter_upwards [enlargedActiveExit_ae_quadratic_zero_or_terminal
      hlam hLam A c J b hJ (Measure.dirac p)] with q hq
    rcases hq with hq | hq
    · simp [hq]
    · simp_all
  rw [visitKernel_comp_dirac,
    Measure.dirac_bind (enlarged_terminal_family_measurable
      hlam hLam A c J b)] at he
  rw [hE] at he
  dsimp only at hi
  rw [← hG, he] at hi
  exact hi

/-- Clipping the genuine all-time active occupation at `b` gives its finite Green kernel. -/
theorem positionStartGreen_eq_restrict c J b
    (hJ : closure c.active ⊆ J.carrier) p
    hv (ht : p.time < b) :
    enlargedVisitGreenKernel hlam hLam A (visitActiveUnion c J) b p =
      (stripGreen hlam hLam A c.activeInterval ⊤
        (densityClockPole c p hv)).restrict {q | q.time < b} := by
  rw [enlarged_activeUnion_eq c J hJ]
  have hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b := by
    refine ⟨ht, ?_⟩
    rw [Interval.toFiniteUnion_carrier]
    assumption
  change (if h : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b then _
    else 0) = _
  rw [dite_eq_left hp]
  exact stripGreen_finite_restrict_infinite hlam hLam A c.activeInterval
    (densityClockPole c p hv) b ht

end

/-! # The endpoint-inclusive cumulative localized Green identity -/

/-- The all-time active occupation has no atom on a fixed time slice. -/
theorem positionStartGreen_ae_time_ne
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c p
    hv b :
    ∀ᵐ q ∂stripGreen hlam hLam A c.activeInterval ⊤
      (densityClockPole c p hv), q.time ≠ b := by
  rw [ae_iff]
  simpa using enlarged_stripGreen_time_slice_zero
    hlam hLam A c.activeInterval (densityClockPole c p hv) b

/-- The cumulative identity retains a start exactly at `b` as a zero-duration terminal atom. -/
theorem positionStartQuadratic_cumulative_identity
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J Y b
    (hc : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    p hv :
    let f := fun q => positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
    ({q : Point | q.time ≤ b}.indicator f) p =
      (∫ q, f q ∂enlargedActiveTerminalFamily hlam hLam A c J b p) -
      ∫ q in {q : Point | q.time ≤ b}, forwardScalarOperator A.a f q
        ∂stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv) := by
  dsimp only
  let G := stripGreen hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv)
  have hvJ : p.velocity 0 ∈ (visitActiveUnion c J).carrier := by
    rw [visitActiveUnion_carrier]
    exact ⟨hv, hJ (subset_closure hv)⟩
  by_cases ht : p.time < b
  · rw [indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from ht.le)]
    have hi := positionStartQuadratic_terminal_identity
      hlam hLam A c J Y b hc hJ p hv ht
    dsimp only at hi
    rw [positionStartGreen_eq_restrict hlam hLam A c J b hJ p hv ht] at hi
    have hs : {q : Point | q.time < b} =ᵐ[G] {q | q.time ≤ b} := by
      filter_upwards [positionStartGreen_ae_time_ne hlam hLam A c p hv b] with q hq
      exact propext (lt_iff_le_and_ne.trans (and_iff_left hq))
    rw [Measure.restrict_congr_set hs] at hi
    exact hi
  · have hbp := le_of_not_gt ht
    have hz := by
      apply Measure.restrict_eq_zero.mpr
      have hn :=
        (stripGreen_infinite_ae_future_carrier hlam hLam A c.activeInterval
          (densityClockPole c p hv)).mono fun q hq => not_le_of_gt (hbp.trans_lt hq.1)
      rw [ae_iff] at hn
      simpa using hn
    change _ = _ - ∫ q, _ ∂G.restrict {q : Point | q.time ≤ b}
    rw [hz, integral_zero_measure, sub_zero]
    by_cases he : p.time = b
    · rw [indicator_of_mem (show p ∈ {q : Point | q.time ≤ b} from he.le)]
      unfold enlargedActiveTerminalFamily
      rw [ite_eq_left ⟨he, hvJ⟩, integral_dirac]
    · rw [indicator_of_notMem (show p ∉ {q : Point | q.time ≤ b} from
        fun h => he (le_antisymm h hbp))]
      have hE : enlargedVisitExitKernel hlam hLam A (visitActiveUnion c J) b p =
          0 := by
        change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _ else
          (0 : Measure Point)) = 0
        rw [dite_eq_right (ht ·.1)]
      unfold enlargedActiveTerminalFamily
      rw [ite_eq_right (he ·.1), hE, Measure.restrict_zero, integral_zero_measure]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory

/-! # The actual physical all-time active-strip Green kernel for core domination -/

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

section
variable {lam Lam : ℝ}

/-- The actual all-time strip Green kernel, extended by zero off valid active velocities. -/
def coreAllTimeGreenKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) : Kernel Point Point :=
  visitExtendKernel {p : Point | p.velocity 0 ∈ c.active} (measurableSet_coreAllTimePole c)
    (fun p => stripGreen hlam hLam A (visitActiveInterval c) ⊤ (coreAllTimePole c p))
    ((Measure.measurable_measure.mpr
      (stripGreen_measurable_apply hlam hLam A (visitActiveInterval c) ⊤)).comp
        (measurable_coreAllTimePole c))

/-- Its physical occupation mass has the exact quadratic upper bound independent of pole time. -/
theorem coreAllTimeGreenKernel_mass_le hlam hLam
    (A : SmoothAutonomous lam Lam) c p :
    coreAllTimeGreenKernel hlam hLam A c p univ ≤
      ENNReal.ofReal (9 * c.r ^ 2 / (32 * lam)) := by
  classical
  change (if hp : p.velocity 0 ∈ c.active then
    stripGreen hlam hLam A (visitActiveInterval c) ⊤ (coreAllTimePole c ⟨p, hp⟩)
      else 0) univ ≤ _
  split
  · rename_i hp
    apply (stripGreen_quadratic_mass hlam hLam A (visitActiveInterval c) ⊤
      (coreAllTimePole c ⟨p, hp⟩)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 9 * c.r ^ 2 / 16 / (2 * lam) :=
        div_le_div_of_nonneg_right (visitQuadratic_le c _) (by positivity)
      _ = _ := by field_simp; ring
  · exact zero_le

end

/-- The actual all-time active-strip kernel is uniformly finite. -/
instance coreAllTimeGreenKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) :
    IsFiniteKernel (coreAllTimeGreenKernel hlam hLam A c) :=
  ⟨ENNReal.ofReal (9 * c.r ^ 2 / (32 * lam)), ENNReal.ofReal_lt_top,
    coreAllTimeGreenKernel_mass_le hlam hLam A c⟩

/-- The actual physical all-time Green measure started from a physical counting measure. -/
def coreAllTimeGreenMeasure
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (nu : Measure Point) : Measure Point :=
  coreAllTimeGreenKernel hlam hLam A c ∘ₘ nu

/-! # The literal position-start Green identity on a half-open observation slab -/

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory HypoellipticAleksandrov ProbabilityTheory
open scoped Classical

/-! # Finite terminal kernels for the position-start identity -/

section
variable {lam Lam : ℝ}

/-- The existing terminal family as a measurable kernel, including zero-duration starts. -/
def positionStartTerminalKernel (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    Kernel Point Point :=
  ⟨enlargedActiveTerminalFamily hlam hLam A c J b,
    enlarged_terminal_family_measurable hlam hLam A c J b⟩

/-- Every actual active terminal family has mass at most one. -/
theorem positionStartTerminalKernel_mass_le_one hlam hLam
    (A : SmoothAutonomous lam Lam) c J b p :
    positionStartTerminalKernel hlam hLam A c J b p univ ≤ 1 := by
  change (enlargedActiveTerminalFamily hlam hLam A c J b p) univ ≤ 1
  unfold enlargedActiveTerminalFamily
  split
  · simp
  · apply (Measure.restrict_le_self univ).trans
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then _
      else (0 : Measure Point)) univ ≤ 1
    split
    · simp
    · exact zero_le

end

/-- The terminal kernel is uniformly finite without a domination hypothesis. -/
instance positionStartTerminalKernel_isFiniteKernel
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    IsFiniteKernel (positionStartTerminalKernel hlam hLam A c J b) :=
  ⟨1, ENNReal.one_lt_top,
    positionStartTerminalKernel_mass_le_one hlam hLam A c J b⟩

/-- Terminal mixtures retain the closed active velocity support. -/
theorem positionStartTerminalMixture_ae_closedActive
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c J b
    (mu : Measure Point) :
    ∀ᵐ q ∂(positionStartTerminalKernel hlam hLam A c J b ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂enlargedActiveTerminalFamily hlam hLam A c J b p,
    q.velocity 0 ∈ closure c.active
  unfold enlargedActiveTerminalFamily
  split
  · rename_i hp
    apply (ae_dirac_iff (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)).mpr
    exact subset_closure ((visitActiveUnion_carrier c J).le hp.2).1
  · have hs := enlargedActiveExitMixture_ae_velocity
      hlam hLam A c J b (Measure.dirac p)
    rw [visitKernel_comp_dirac] at hs
    exact hs.filter_mono (ae_mono Measure.restrict_le_self)

/-- Finite all-time active mixtures retain open active support. -/
theorem positionStartAllTimeMixture_ae_active
    {lam Lam} hlam hLam
    (A : SmoothAutonomous lam Lam) c (mu : Measure Point) :
    ∀ᵐ q ∂(coreAllTimeGreenKernel hlam hLam A c ∘ₘ mu),
      q.velocity 0 ∈ c.active := by
  apply Measure.ae_comp_of_ae_ae
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p.velocity 0 ∈ c.active then
    stripGreen hlam hLam A (visitActiveInterval c) ⊤
      (coreAllTimePole c ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
  split
  · exact (stripGreen_infinite_ae_future_carrier hlam hLam A
      (visitActiveInterval c) _).mono fun _ hq => hq.2
  · simp

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
