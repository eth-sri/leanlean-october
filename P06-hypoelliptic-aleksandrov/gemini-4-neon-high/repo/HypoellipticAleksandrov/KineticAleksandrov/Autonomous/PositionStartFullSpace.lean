module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionStartIntegrals
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionVisitSumHorizon
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionCellCountBounds
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisitMassCanonical
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnTime
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionLower
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real
open HypoellipticAleksandrov ProbabilityTheory
open scoped Classical ENNReal
open MeasureTheory Set

section
variable (nu : Measure Point)

/-- The source position-resolved start count on an elapsed half-open time slab. -/
def enlargedPositionSlabMass (c : Clock) (s x a b : ℝ) (k : ℤ) : ℝ :=
  (nu {p | s + a < p.time ∧ p.time ≤ s + b ∧
    p.position 0 ∈ enlargedPositionCell c.r x k ∧
      p.velocity 0 ∈ closure c.entrance}).toReal

/-- A noninitial cell is precisely its slab truncated at the observation horizon. -/
theorem enlargedPositionVisitMass_eq_truncated_slab (c : Clock) (s x T : ℝ) (j : ℕ) (k : ℤ)
    (hj : j ≠ 0) (hs : ∀ᵐ p ∂nu, p.time < s + T) :
    enlargedPositionVisitMass nu c s x j k =
      enlargedPositionSlabMass nu c s x ((j : ℝ) * c.r ^ 2)
        (min (((j : ℝ) + 1) * c.r ^ 2) T) k := by
  unfold enlargedPositionVisitMass enlargedPositionSlabMass
  congr 1
  apply measure_congr
  filter_upwards [hs] with p hp
  apply propext
  simp only [mem_inter_iff, enlargedStartCell, enlargedTimeBin, hj, ite_false,
    mem_ofPred_eq, mem_Ioc]
  have he : s + min (((j : ℝ) + 1) * c.r ^ 2) T =
      min (s + ((j : ℝ) + 1) * c.r ^ 2) (s + T) := (min_add_add_left s _ _).symm
  rw [he, le_min_iff]
  have hple := hp.le
  tauto

/-- Each cell mass is bounded by its time-bin count for any finite measure. -/
theorem enlargedPositionVisitMass_le_timeVisitMass [IsFiniteMeasure nu]
    (c : Clock) (s x : ℝ) (j : ℕ) (k : ℤ) :
    enlargedPositionVisitMass nu c s x j k ≤ enlargedTimeVisitMass nu c s j := by
  apply ENNReal.toReal_mono (measure_ne_top nu _)
  apply measure_mono
  intro p hp
  exact ⟨hp.1.1, hp.2⟩

end

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

/-- Every canonical observed visit count is finite, with an arbitrary positive horizon. -/
theorem visitsFromZero_isFiniteMeasure
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point)
    (hbar : |c.vbar| = 2 * c.r) (hJ : closure c.active ⊆ J.carrier)
    (hT : 0 < T) (hvel : P.velocity 0 ∈ closure c.entrance) :
    IsFiniteMeasure (visitsFromZero hH hLE hlam hLam A c J T P) :=
  enlargedVisitStarts_isFiniteMeasure hH hLE hlam hLam A c J (1 + T) T P
    (by linarith) hT (by nlinarith) hbar hJ hvel

/-- Source position concentration, including the initial atom and the truncated final bin. -/
theorem position_cell_count_of_start_time (alpha : ℝ)
    (ha : enlargedAdmissibleAlpha lam Lam hlam hLam alpha)
    (hp6 : SmoothAutonomousP6Statement lam Lam)
    (hTime : ∃ Ct : ℝ, 0 < Ct ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ j : ℕ,
        enlargedTimeVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time j ≤
          Ct * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ))
    (hStart : ∃ A0 Cs : ℝ, 0 < A0 ∧ 0 < Cs ∧
      ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ (a b : ℝ) (k : ℤ),
      0 ≤ a → a < b → b - a ≤ c.r ^ 2 → b ≤ T →
      enlargedPositionSlabMass (visitsFromZero hH hLE hlam hLam A c J T P)
        c P.time 0 a b k ≤ Cs *
          ((kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal b)
            (P.position 0, P.velocity 0)
              (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal +
           c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
             (kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
               (P.position 0, P.velocity 0)
                 (box A0 c.r (((k : ℝ) + 1 / 2) * c.r ^ 3))).toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance → ∀ (j : ℕ) (k : ℤ),
        enlargedPositionVisitMass (visitsFromZero hH hLE hlam hLam A c J T P)
          c P.time 0 j k ≤ C * (1 + (j : ℝ)) ^ (-(2 - alpha) / 2) := by
  obtain ⟨Ct, hCt, htime⟩ := hTime
  obtain ⟨A0, Cs, hA0, hCs, hstart⟩ := hStart
  obtain ⟨B, hB, hbox⟩ := box_concentration_of_return_time hH hLE lam Lam hlam hLam
    alpha ha.1 ha.2 A0 hA0 (return_time_ambient_of_scalar hH hLE hlam hLam
      (return_time hH hLE lam Lam hlam hLam hp6))
  refine ⟨Ct + 2 * Cs * B, by positivity, ?_⟩
  intro A c J T P hbar hJ hT hvel j k
  let nu := visitsFromZero hH hLE hlam hLam A c J T P
  have : IsFiniteMeasure nu :=
    visitsFromZero_isFiniteMeasure hH hLE hlam hLam A c J T P hbar hJ hT hvel
  have hs :=
    (enlargedVisitStarts_ae_support hH hLE hlam hLam A c J P.time (P.time + T)
      P le_rfl (by linarith)).mono fun _ hp => hp.2.1
  have hdecay : 0 ≤ (1 + (j : ℝ)) ^ (-(2 - alpha) / 2) :=
    rpow_nonneg (by positivity) _
  by_cases hj : j = 0
  · subst j
    have hm := (enlargedPositionVisitMass_le_timeVisitMass nu c P.time 0 0 k).trans
      (htime A c J T P hbar hJ hT hvel 0)
    simp only [Nat.cast_zero, add_zero, one_rpow, mul_one] at hm ⊢
    exact hm.trans (le_add_of_nonneg_right (by positivity))
  · by_cases hlate : T ≤ (j : ℝ) * c.r ^ 2
    · rw [enlargedPositionVisitMass_eq_zero_of_horizon nu c P.time 0 T j k hs hlate]
      exact mul_nonneg (by positivity) hdecay
    · let a := (j : ℝ) * c.r ^ 2
      let b := min (((j : ℝ) + 1) * c.r ^ 2) T
      have hr2 := sq_pos_of_pos c.positive
      have ha0 := mul_nonneg (Nat.cast_nonneg j) hr2.le
      have hab : a < b := lt_min (by dsimp [a]; nlinarith) (lt_of_not_ge hlate)
      have hlen : b - a ≤ c.r ^ 2 := by
        have h := min_le_left (((j : ℝ) + 1) * c.r ^ 2) T
        dsimp only [a, b]
        nlinarith
      let E := fullSpaceEvolution hH hLE hlam hLam A
      let Y := ((k : ℝ) + 1 / 2) * c.r ^ 3
      let f := fun t => (kernelXV E (toNNReal t)
        (P.position 0, P.velocity 0) (box A0 c.r Y)).toReal
      have hz : |P.velocity 0| ≤ 3 * c.r := by
        have h := (c.active_abs_bounds (enlarged_closedEntrance_subset_active c hvel)).2
        rw [hbar] at h
        linarith
      have hf (t : ℝ) (ht : 0 ≤ t) : f t ≤ B * (1 + t / c.r ^ 2) ^ (-gamma alpha / 2) := by
        simpa only [coe_toNNReal t ht] using
          hbox A (P.position 0, P.velocity 0) Y c.r (toNNReal t) c.positive hz
      have hslab := position_concentration_slab_le f B (gamma alpha) c.r b j hB.le
        (by dsimp only [gamma]; linarith [ha.2]) c.positive hab.le hlen
        (position_box_probability_integrable E (P.position 0, P.velocity 0) A0 c.r Y a b) hf
      have hsource := hstart A c J T P hbar hJ hT hvel a b k ha0 hab hlen (min_le_right _ _)
      rw [enlargedPositionVisitMass_eq_truncated_slab nu c P.time 0 T j k hj hs]
      have h := hsource.trans (mul_le_mul_of_nonneg_left hslab hCs.le)
      apply h.trans
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hdecay
      nlinarith

end

/-- The localized start integral dominates the literal cell count with weight `5*r²/16`. -/
theorem positionStartQuadratic_slab_lower (mu : Measure Point) [IsFiniteMeasure mu]
    (c : Clock) (s x a b : ℝ) (k : ℤ)
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance) :
    5 * c.r ^ 2 / 16 * enlargedPositionSlabMass mu c s x a b k ≤
      ∫ p in {q : Point | s + a < q.time ∧ q.time ≤ s + b},
        positionStartCutoff (x + ((k : ℝ) + 1 / 2) * c.r ^ 3) c.r c.positive
          (p.position 0) * visitQuadratic c (p.velocity 0) ∂mu := by
  let Y := x + ((k : ℝ) + 1 / 2) * c.r ^ 3
  let f := fun p : Point => positionStartCutoff Y c.r c.positive (p.position 0) *
    visitQuadratic c (p.velocity 0)
  let S := {q : Point | s + a < q.time ∧ q.time ≤ s + b}
  let B := {p : Point | s + a < p.time ∧ p.time ≤ s + b ∧
    p.position 0 ∈ enlargedPositionCell c.r x k ∧
      p.velocity 0 ∈ closure c.entrance}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hB : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      ((isClosed_le continuous_time continuous_const).measurableSet.inter
        (((measurableSet_enlargedPositionCell c.r x k).preimage
          ((continuous_apply 0).comp continuous_position).measurable).inter
            (isClosed_closure.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable)))
  have hf := positionStartQuadratic_integrable c Y mu
    (hmu.mono fun _ hp => subset_closure (enlarged_closedEntrance_subset_active c hp))
  have hm : (∫ p, B.indicator (fun _ => 5 * c.r ^ 2 / 16) p ∂mu) ≤
      ∫ p, S.indicator f p ∂mu := by
    apply integral_mono_ae ((integrable_const _).indicator hB) (hf.indicator hS)
    filter_upwards [hmu] with p hv
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ S from ⟨hp.1, hp.2.1⟩)]
      exact positionStartQuadratic_start_lower c x k p hp.2.2.1 hp.2.2.2
    · rw [indicator_of_notMem hp]
      by_cases hs : p ∈ S
      · rw [indicator_of_mem hs]
        exact mul_nonneg ((positionStartCutoff_properties Y c.r c.positive).2 _).1
          (visitQuadratic_nonneg c
            (subset_closure (enlarged_closedEntrance_subset_active c hv)))
      · rw [indicator_of_notMem hs]
  rw [integral_indicator hB, integral_const, integral_indicator hS] at hm
  change 5 * c.r ^ 2 / 16 * (mu B).toReal ≤ ∫ p in S, f p ∂mu
  simpa only [smul_eq_mul, mul_comm, Measure.real,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] using hm

/-- The localized test is nonnegative and bounded by its quadratic maximum on the source box. -/
theorem positionStartQuadratic_box_bound (c : Clock) (Y : ℝ) (p : Point)
    (hc : |c.vbar| = 2 * c.r) (hv : p.velocity 0 ∈ closure c.active) :
    0 ≤ positionStartCutoff Y c.r c.positive (p.position 0) *
      visitQuadratic c (p.velocity 0) ∧
    positionStartCutoff Y c.r c.positive (p.position 0) *
      visitQuadratic c (p.velocity 0) ≤
      9 * c.r ^ 2 / 16 * (box 4 c.r Y).indicator (fun _ => (1 : ℝ))
        (p.position 0, p.velocity 0) := by
  have hchi := (positionStartCutoff_properties Y c.r c.positive).2 (p.position 0)
  have hq := visitQuadratic_nonneg c hv
  refine ⟨mul_nonneg hchi.1 hq, ?_⟩
  by_cases hb : (p.position 0, p.velocity 0) ∈ box 4 c.r Y
  · rw [indicator_of_mem hb, mul_one]
    exact (mul_le_mul_of_nonneg_right hchi.2 hq).trans (by
      simpa only [one_mul] using visitQuadratic_le c (p.velocity 0))
  · rw [indicator_of_notMem hb, mul_zero]
    have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
      linarith [c.positive]
    have hvel := hv
    rw [Clock.active, closure_Ioo ho.ne] at hvel
    have hupper := le_abs_self c.vbar
    have hlower := neg_abs_le c.vbar
    rw [hc] at hupper hlower
    have hva : |p.velocity 0| ≤ 4 * c.r := by
      rw [abs_le]
      constructor <;> linarith [hvel.1, hvel.2, c.positive]
    have hnot : p.position 0 ∉ tsupport (positionStartCutoff Y c.r c.positive) := by
      intro hp
      have hs := positionStartCutoff_tsupport Y c.r c.positive hp
      apply hb
      refine ⟨?_, hva⟩
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, pow_pos c.positive 3]
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

/-- A finite terminal mixture has a nonnegative localized value. -/
theorem positionStartQuadratic_terminal_integral_nonneg
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (Y b : ℝ)
    (mu : Measure Point) :
    0 ≤ ∫ q, positionStartCutoff Y c.r c.positive (q.position 0) *
      visitQuadratic c (q.velocity 0)
      ∂(positionStartTerminalKernel hH hLE hlam hLam A c J b ∘ₘ mu) := by
  apply integral_nonneg_of_ae
  exact (positionStartTerminalMixture_ae_closedActive hH hLE hlam hLam A c J b mu).mono
    fun q hq => mul_nonneg ((positionStartCutoff_properties Y c.r c.positive).2 _).1
      (visitQuadratic_nonneg c hq)

section
variable (c : Clock) (Y : ℝ)

/-- Pull the literal phase-space source box back to physical spacetime. -/
def positionStartBox : Set Point :=
  {q | (q.position 0, q.velocity 0) ∈ box 4 c.r Y}

/-- The physical source box is measurable. -/
theorem measurableSet_positionStartBox :
    MeasurableSet (positionStartBox c Y) :=
  (box_measurable 4 c.r Y).preimage
    (((continuous_apply 0).comp continuous_position).measurable.prodMk
      ((continuous_apply 0).comp continuous_velocity).measurable)

end

/-- One uniform generator constant bounds the count in every finite entrance mixture. -/
theorem positionStartQuadratic_slab_mass_bound {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
      (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s x a b : ℝ) (k : ℤ)
      (mu : Measure Point) [IsFiniteMeasure mu],
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → a ≤ b →
      (∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance) →
      let Y := x + ((k : ℝ) + 1 / 2) * c.r ^ 3
      5 * c.r ^ 2 / 16 * enlargedPositionSlabMass mu c s x a b k ≤
        9 * c.r ^ 2 / 16 *
          ((positionStartTerminalKernel hH hLE hlam hLam A c J (s + b) ∘ₘ mu)
            (positionStartBox c Y)).toReal +
        C * ((coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ mu)
          ({q : Point | s + a < q.time ∧ q.time ≤ s + b} ∩ positionStartBox c Y)).toReal := by
  obtain ⟨C, hC, hbound⟩ := positionStartQuadratic_operator_bound hlam hLam
  refine ⟨C, hC, ?_⟩
  intro hH hLE A c J s x a b k mu _ hc hJ hab hmu
  dsimp only
  let Y := x + ((k : ℝ) + 1 / 2) * c.r ^ 3
  let f := fun q : Point => positionStartCutoff Y c.r c.positive (q.position 0) *
    visitQuadratic c (q.velocity 0)
  let g := fun q : Point => forwardScalarOperator A.a f q
  let S := {q : Point | s + a < q.time ∧ q.time ≤ s + b}
  let W := positionStartBox c Y
  let B := positionStartTerminalKernel hH hLE hlam hLam A c J (s + b) ∘ₘ mu
  let D := positionStartTerminalKernel hH hLE hlam hLam A c J (s + a) ∘ₘ mu
  let G := coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ mu
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hW : MeasurableSet W := measurableSet_positionStartBox c Y
  have hactive := hmu.mono fun _ hp => enlarged_closedEntrance_subset_active c hp
  have hfB := positionStartQuadratic_integrable c Y B
    (positionStartTerminalMixture_ae_closedActive hH hLE hlam hLam A c J (s + b) mu)
  have hgG := positionStartQuadratic_operator_integrable
    hlam hLam A c Y hc G (positionStartAllTimeMixture_ae_active hH hLE hlam hLam A c mu)
  have hterm : (∫ q, f q ∂B) ≤ 9 * c.r ^ 2 / 16 * (B W).toReal := by
    have hh : (∫ q, f q ∂B) ≤ ∫ q, W.indicator (fun _ => 9 * c.r ^ 2 / 16) q ∂B := by
      apply integral_mono_ae hfB ((integrable_const _).indicator hW)
      filter_upwards [positionStartTerminalMixture_ae_closedActive
        hH hLE hlam hLam A c J (s + b) mu] with q hq
      have h := (positionStartQuadratic_box_bound c Y q hc hq).2
      change f q ≤ W.indicator (fun _ => 9 * c.r ^ 2 / 16) q
      by_cases hw : q ∈ W
      · rw [indicator_of_mem hw]
        simpa only [indicator_of_mem
          (show (q.position 0, q.velocity 0) ∈ box 4 c.r Y from hw), mul_one] using h
      · rw [indicator_of_notMem hw]
        simpa only [indicator_of_notMem
          (show (q.position 0, q.velocity 0) ∉ box 4 c.r Y from hw), mul_zero] using h
    rw [integral_indicator hW, integral_const] at hh
    simpa only [smul_eq_mul, Measure.real,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm] using hh
  have hop : -(∫ q in S, g q ∂G) ≤ C * (G (S ∩ W)).toReal := by
    have hh : (∫ q in S, -g q ∂G) ≤ ∫ q in S, W.indicator (fun _ => C) q ∂G := by
      apply integral_mono_ae hgG.neg.restrict (((integrable_const C).indicator hW).restrict)
      have ha : ∀ᵐ q ∂G.restrict S, q.velocity 0 ∈ c.active :=
        (positionStartAllTimeMixture_ae_active hH hLE hlam hLam A c mu).filter_mono
          (ae_mono Measure.restrict_le_self)
      filter_upwards [ha] with q hq
      change -g q ≤ W.indicator (fun _ => C) q
      have hb := (neg_le_abs (g q)).trans (hbound A c Y q hc hq)
      by_cases hw : q ∈ W
      · rw [indicator_of_mem hw]
        simpa only [indicator_of_mem
          (show (q.position 0, q.velocity 0) ∈ box 4 c.r Y from hw), mul_one] using hb
      · rw [indicator_of_notMem hw]
        simpa only [indicator_of_notMem
          (show (q.position 0, q.velocity 0) ∉ box 4 c.r Y from hw), mul_zero] using hb
    rw [integral_neg, integral_indicator hW, integral_const] at hh
    simpa only [smul_eq_mul, Measure.real,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply hW, inter_comm, mul_comm] using hh
  have hi := positionStartQuadratic_integrated_slab_identity
    hH hLE hlam hLam A c J Y (s + a) (s + b) hc hJ mu hactive (by linarith only [hab])
  have hlo := positionStartQuadratic_slab_lower mu c s x a b k hmu
  have hn := positionStartQuadratic_terminal_integral_nonneg
    hH hLE hlam hLam A c J Y (s + a) mu
  change (∫ q in S, f q ∂mu) = (∫ q, f q ∂B) - (∫ q, f q ∂D) -
    ∫ q in S, g q ∂G at hi
  change 5 * c.r ^ 2 / 16 * enlargedPositionSlabMass mu c s x a b k ≤
    (∫ q in S, f q ∂mu) at hlo
  change 0 ≤ ∫ q, f q ∂D at hn
  change 5 * c.r ^ 2 / 16 * enlargedPositionSlabMass mu c s x a b k ≤
    9 * c.r ^ 2 / 16 * (B W).toReal + C * (G (S ∩ W)).toReal
  linarith only [hlo, hi, hn, hterm, hop]

/-- Domination of every initial partial sum dominates the complete positive measure sum. -/
theorem positionStart_sum_le_of_partial_le {X : Type*} [MeasurableSpace X]
    (mu : ℕ → Measure X) (nu : Measure X)
    (h : ∀ N : ℕ, (∑ n ∈ Finset.range N, mu n) ≤ nu) : Measure.sum mu ≤ nu := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.sum_apply _ hB]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  simpa using h N B

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)

/-- On a slab ending before the horizon, the genuine all-time active Green is its finite one. -/
theorem positionStartGreen_slab_eq_finite (J : Interval) (a b U : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (p : Point)
    (hv : p.velocity 0 ∈ c.active) (hp : p.time < U) (hb : b ≤ U) :
    (coreAllTimeGreenKernel hH hLE hlam hLam A c p).restrict
      {q : Point | a < q.time ∧ q.time ≤ b} =
    (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) U p).restrict
      {q : Point | a < q.time ∧ q.time ≤ b} := by
  have he : coreAllTimeGreenKernel hH hLE hlam hLam A c p =
      stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c p hv) := by
    change (if h : p.velocity 0 ∈ c.active then _ else (0 : Measure Point)) = _
    rw [dite_eq_left hv]
    rfl
  rw [he, positionStartGreen_eq_restrict hH hLE hlam hLam A c J U hJ p hv hp]
  have hS : MeasurableSet {q : Point | a < q.time ∧ q.time ≤ b} :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  rw [Measure.restrict_restrict hS]
  apply Measure.restrict_congr_set
  filter_upwards [positionStartGreen_ae_time_ne hH hLE hlam hLam A c p hv U] with q hq
  apply propext
  constructor
  · intro h
    exact ⟨h, lt_of_le_of_ne (h.2.trans hb) hq⟩
  · exact fun h => h.1

/-- Restricting actual starting mixtures preserves the finite-horizon slab identity. -/
theorem positionStartGreenMixture_slab_eq_finite (J : Interval) (a b U : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point)
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ c.active ∧ p.time < U) (hb : b ≤ U) :
    (coreAllTimeGreenKernel hH hLE hlam hLam A c ∘ₘ mu).restrict
      {q : Point | a < q.time ∧ q.time ≤ b} =
    (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) U ∘ₘ mu).restrict
      {q : Point | a < q.time ∧ q.time ≤ b} := by
  let S := {q : Point | a < q.time ∧ q.time ≤ b}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hS) (Kernel.aemeasurable _),
    Measure.bind_apply (hB.inter hS) (Kernel.aemeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [hmu] with p hp
  have h := congrArg (fun rho : Measure Point => rho B)
    (positionStartGreen_slab_eq_finite hH hLE hlam hLam A c J a b U hJ p hp.1 hp.2 hb)
  simpa only [Measure.restrict_apply hB] using h

/-- All actual active occupations are dominated by full-space occupation. -/
theorem positionStart_all_occupation_le_fullspace (J : Interval) (T : ℝ) (P : Point)
    (hT : 0 < T) (hv : P.velocity 0 ∈ J.carrier) :
    enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) (P.time + T) ∘ₘ
      enlargedVisitStarts hH hLE hlam hLam A c J P.time (P.time + T) P ≤
        enlargedFullSpaceOccupation hH hLE hlam hLam A P T := by
  let mu := enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P
  change (Measure.sum mu).bind
    (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) (P.time + T)) ≤ _
  rw [Measure.bind_sum _ _ (Kernel.aemeasurable _)]
  apply positionStart_sum_le_of_partial_le
  exact enlarged_active_occupation_le_fullspace hH hLE hlam hLam A c J T hT P hv

/-- Full-space terminal mass in the physical source box is its elapsed box probability. -/
theorem positionStartFullSpaceTerminal_box (P : Point) (Y b : ℝ) :
    enlargedFullSpaceTerminal hH hLE hlam hLam A P (P.time + b) (positionStartBox c Y) =
      kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal b)
        (P.position 0, P.velocity 0) (box 4 c.r Y) := by
  unfold enlargedFullSpaceTerminal
  rw [Measure.map_apply (enlargedTerminalPoint_measurable _)
    (measurableSet_positionStartBox c Y), add_sub_cancel_left]
  rfl

/-- The full-space occupation mass in a physical slab is the source iterated box action. -/
theorem positionStartFullSpaceOccupation_box_slab (P : Point) (Y a b T : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ T) :
    enlargedFullSpaceOccupation hH hLE hlam hLam A P T
      ({q : Point | P.time + a < q.time ∧ q.time ≤ P.time + b} ∩ positionStartBox c Y) =
      ∫⁻ t in Ioc a b, kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
        (P.position 0, P.velocity 0) (box 4 c.r Y) := by
  let S := {q : Point | P.time + a < q.time ∧ q.time ≤ P.time + b}
  let W := positionStartBox c Y
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const continuous_time).measurableSet.inter
      (isClosed_le continuous_time continuous_const).measurableSet
  have hW := measurableSet_positionStartBox c Y
  let F : Point → ℝ≥0∞ := (S ∩ W).indicator 1
  have hF : Measurable F := measurable_one.indicator (hS.inter hW)
  rw [← lintegral_indicator_one (hS.inter hW)]
  change (∫⁻ p, F p ∂enlargedFullSpaceOccupation hH hLE hlam hLam A P T) = _
  rw [enlargedFullSpaceOccupation_lintegral hH hLE hlam hLam A P T F hF]
  have he (t : ℝ) : (∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
      ∂kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
        (P.position 0, P.velocity 0)) =
      (Ioc a b).indicator (fun u => kernelXV (fullSpaceEvolution hH hLE hlam hLam A)
        (toNNReal u) (P.position 0, P.velocity 0) (box 4 c.r Y)) t := by
    by_cases ht : t ∈ Ioc a b
    · rw [indicator_of_mem ht, ← lintegral_indicator_one (box_measurable 4 c.r Y)]
      apply lintegral_congr
      intro z
      have heq : enlargedTerminalPoint (P.time + t) z ∈ S ∩ W ↔ z ∈ box 4 c.r Y := by
        change ((P.time + a < P.time + t ∧ P.time + t ≤ P.time + b) ∧
          z ∈ box 4 c.r Y) ↔ z ∈ box 4 c.r Y
        have hs : P.time + a < P.time + t ∧ P.time + t ≤ P.time + b := by
          constructor <;> linarith only [ht.1, ht.2]
        exact and_iff_right hs
      simp only [F, indicator, heq, Pi.one_apply]
    · rw [indicator_of_notMem ht]
      have hz : (fun z : Z => F (enlargedTerminalPoint (P.time + t) z)) =
          fun _ => (0 : ℝ≥0∞) := by
        funext z
        have hn : enlargedTerminalPoint (P.time + t) z ∉ S ∩ W := by
          intro hz
          apply ht
          have hs : P.time + a < P.time + t ∧ P.time + t ≤ P.time + b := hz.1
          constructor <;> linarith only [hs.1, hs.2]
        exact indicator_of_notMem hn _
      rw [hz, lintegral_zero]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  have hs : Ioc a b ∩ Ioc 0 T = Ioc a b :=
    inter_eq_left.mpr (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans hb⟩)
  rw [hs]

end

/-- The extended slab box action equals the ofReal of the actual integrable real action. -/
theorem positionStartBox_slab_ofReal_integral (E : FullSpaceEvolution) (z : Z)
    (r Y a b : ℝ) :
    ENNReal.ofReal (∫ t in Ioc a b, (kernelXV E (toNNReal t) z (box 4 r Y)).toReal) =
      ∫⁻ t in Ioc a b, kernelXV E (toNNReal t) z (box 4 r Y) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (position_box_probability_integrable E z 4 r Y a b)
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro t
  exact ENNReal.ofReal_toReal ((measure_mono (subset_univ _)).trans_lt
    ((kernelXV_mass_le_one E (toNNReal t) z).trans_lt ENNReal.one_lt_top)).ne

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
