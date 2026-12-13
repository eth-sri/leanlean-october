module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionLower
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripSourceIdentity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionInitial
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Filter
open HypoellipticAleksandrov MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

section
open ProbabilityTheory
/-- On poles after `s`, the enlarged exit kernel agrees with a finite clipped kernel. -/
theorem enlargedVisitExit_comp_eq_clipped
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ)
    (mu : Measure Point) (hs : ∀ᵐ p ∂mu, s ≤ p.time) :
    enlargedVisitExitKernel hH hLE hlam hLam A H T ∘ₘ mu =
      visitUnionExitKernel hH hLE hlam hLam A H (s - 1) T ∘ₘ mu := by
  classical
  apply Measure.comp_congr
  filter_upwards [hs] with p hp
  change (if h : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩) else 0) =
      (if h : p ∈ visitPoleSet H (s - 1) T then
        finiteUnionExit hH hLE hlam hLam A H T
          (visitPoleInclusion H (s - 1) T ⟨p, h⟩) else 0)
  have he : p ∈ enlargedVisitPoleSet H T ↔ p ∈ visitPoleSet H (s - 1) T := by
    change (p.time < T ∧ p.velocity 0 ∈ H.carrier) ↔
      (s - 1 < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier)
    constructor
    · intro h
      exact ⟨by linarith, h⟩
    · exact fun h => h.2
  by_cases h : p ∈ enlargedVisitPoleSet H T
  · rw [dite_eq_left h, dite_eq_left (he.mp h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun hh => h (he.mpr hh))]

section
variable (s T : ℝ) (P : Point)

/-- Lowering the clipped cutoff strictly below the initial pole preserves every entrance. -/
theorem enlargedVisitEntrance_eq_clipped (hs : s ≤ P.time) (hT : P.time < T) (n : ℕ) :
    enlargedVisitEntrance hH hLE hlam hLam A c J s T P n =
      visitEntrancePiece hH hLE hlam hLam A c J (s - 1) T P n := by
  let EA := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let EW := enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
  have he (H : FiniteIntervalUnion) (mu : Measure Point) (hm : ∀ᵐ p ∂mu, s ≤ p.time) :=
    enlargedVisitExit_comp_eq_clipped hH hLE hlam hLam A H s T mu hm
  have hb (I : Interval) (mu : Measure Point) (hm : ∀ᵐ p ∂mu, s < p.time) :
      mu.restrict (visitBoundary s T I J) =
        mu.restrict (visitBoundary (s - 1) T I J) :=
    (enlargedBoundary_restrict_lower_eq I J (s - 1) s T (by linarith) mu hm).symm
  induction n with
  | zero =>
    unfold enlargedVisitEntrance visitEntrancePiece visitGamma visitInitial
    split
    · rfl
    · have hm : ∀ᵐ p ∂Measure.dirac P, s ≤ p.time :=
        (ae_dirac_iff (isClosed_le continuous_const continuous_time).measurableSet).mpr hs
      have hx := he (visitWaitingUnion c J) (Measure.dirac P) hm
      simp only [visitKernel_comp_dirac] at hx
      rw [← hx]
      exact hb _ _ ((enlargedVisitExitKernel_ae_time_gt hH hLE hlam hLam A
        (visitWaitingUnion c J) T P).mono fun _ hp => hs.trans_lt hp)
  | succ n ih =>
    change (EW ∘ₘ ((EA ∘ₘ enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).restrict
      (visitBoundary s T (visitActiveInterval c) J))).restrict
        (visitBoundary s T (visitEntranceInterval c) J) = _
    have hg := (enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.1
    have ha := enlargedExitMixture_ae_time_gt_lower hH hLE hlam hLam A
      (visitActiveUnion c J) T s _ hg
    have hbeta : ∀ᵐ p ∂((EA ∘ₘ enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).restrict
        (visitBoundary s T (visitActiveInterval c) J)), s ≤ p.time :=
      (ae_restrict_mem (measurableSet_visitBoundary s T (visitActiveInterval c) J)).mono
        fun _ hp => hp.1.le
    have hw := enlargedExitMixture_ae_time_gt_lower hH hLE hlam hLam A
      (visitWaitingUnion c J) T s _ hbeta
    rw [hb _ _ hw, he _ _ hbeta, hb _ _ ha, he _ _ hg, ih]
    rfl

/-- The actual enlarged count is finite for every valid outer-strip initial pole. -/
theorem enlargedVisitStarts_finite_of_outer_pole (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) :
    IsFiniteMeasure (enlargedVisitStarts hH hLE hlam hLam A c J s T P) := by
  have he : enlargedVisitStarts hH hLE hlam hLam A c J s T P =
      Measure.sum (visitEntrancePiece hH hLE hlam hLam A c J (s - 1) T P) := by
    unfold enlargedVisitStarts
    congr 1
    funext n
    exact enlargedVisitEntrance_eq_clipped hH hLE hlam hLam A c J s T P hP.1 hP.2.1 n
  rw [he]
  exact visitCount_isFiniteMeasure hH hLE hlam hLam A c J (s - 1) T (by linarith [hP.1])
    P ⟨by linarith [hP.1], hP.2⟩

end

/-- On poles after `s`, the enlarged Green kernel agrees with a finite clipped kernel. -/
theorem enlargedVisitGreen_comp_eq_clipped
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (s T : ℝ)
    (mu : Measure Point) (hs : ∀ᵐ p ∂mu, s ≤ p.time) :
    enlargedVisitGreenKernel hH hLE hlam hLam A H T ∘ₘ mu =
      visitUnionGreenKernel hH hLE hlam hLam A H (s - 1) T ∘ₘ mu := by
  classical
  apply Measure.comp_congr
  filter_upwards [hs] with p hp
  change (if h : p ∈ enlargedVisitPoleSet H T then
    finiteUnionGreen hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩) else 0) =
      (if h : p ∈ visitPoleSet H (s - 1) T then
        finiteUnionGreen hH hLE hlam hLam A H T
          (visitPoleInclusion H (s - 1) T ⟨p, h⟩) else 0)
  have he : p ∈ enlargedVisitPoleSet H T ↔ p ∈ visitPoleSet H (s - 1) T := by
    change (p.time < T ∧ p.velocity 0 ∈ H.carrier) ↔
      (s - 1 < p.time ∧ p.time < T ∧ p.velocity 0 ∈ H.carrier)
    constructor
    · intro h
      exact ⟨by linarith, h⟩
    · exact fun h => h.2
  by_cases h : p ∈ enlargedVisitPoleSet H T
  · rw [dite_eq_left h, dite_eq_left (he.mp h)]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun hh => h (he.mpr hh))]

/-- Each actual active occupation is finite, although its unrestricted kernel is not uniform. -/
theorem enlargedActivePiece_isFiniteMeasure (s T : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T) (n : ℕ) :
    IsFiniteMeasure (enlargedActivePiece hH hLE hlam hLam A c J s T P n) := by
  unfold enlargedActivePiece
  rw [enlargedVisitGreen_comp_eq_clipped hH hLE hlam hLam A (visitActiveUnion c J) s T _
    ((enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
      fun _ hp => hp.1)]
  infer_instance

section
variable (T : ℝ) (mu : Measure Point)

/-- Actual enlarged exit mixtures remain in the closed active interval. -/
theorem enlargedActiveExitMixture_ae_velocity :
    ∀ᵐ q ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
    finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    apply (visitUnionExit_ae_velocity hH hLE hlam hLam A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)).mono
    intro q hq
    apply closure_mono _ hq
    rw [visitActiveUnion_carrier]
    exact inter_subset_left
  · simp only [ae_zero, eventually_bot]

/-- The quadratic is integrable against each finite enlarged active exit mixture. -/
theorem enlargedQuadratic_integrable_exit [IsFiniteMeasure mu] :
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    (((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
  filter_upwards [enlargedActiveExitMixture_ae_velocity hH hLE hlam hLam A c J T mu]
    with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

end

/-- Every actual entrance satisfies the integrated quadratic identity on its active domain. -/
theorem enlargedQuadratic_entrance_green_identity (s T : ℝ) (P : Point)
    (hs : s ≤ P.time) (hT : P.time < T)
    (hJ : closure c.active ⊆ J.carrier) (n : ℕ) :
    (∫ p, visitQuadratic c (p.velocity 0)
      ∂enlargedVisitEntrance hH hLE hlam hLam A c J s T P n) =
      (∫ p, visitQuadratic c (p.velocity 0)
        ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ
          enlargedVisitEntrance hH hLE hlam hLam A c J s T P n)) +
      ∫ p, 2 * A.a (p.position 0) (p.velocity 0)
        ∂(enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ
          enlargedVisitEntrance hH hLE hlam hLam A c J s T P n) := by
  classical
  let mu := enlargedVisitEntrance hH hLE hlam hLam A c J s T P n
  let E := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let G := enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let f := fun p : Point => visitQuadratic c (p.velocity 0)
  let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
  have hE :=
    enlargedQuadratic_integrable_exit hH hLE hlam hLam A c J T mu
  have : IsFiniteMeasure (G ∘ₘ mu) :=
    enlargedActivePiece_isFiniteMeasure hH hLE hlam hLam A c J s T P hs hT n
  have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable hlam A _
  have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hE
    simpa only [Kernel.const_apply] using hE.integral_comp
  have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    simpa only [Kernel.const_apply] using hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) + ∫ q, g q ∂G p := by
    filter_upwards [enlargedVisitEntrance_ae_activePole hH hLE hlam hLam A c J s T P hs hT hJ n]
      with p hp
    let ep := enlargedVisitPole (visitActiveUnion c J) T ⟨p, hp⟩
    have he : E p = finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
        finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T
          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
      rw [dite_eq_left hp]
    have hg : G p = finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T ep := by
      change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
        finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T
          (enlargedVisitPole _ T ⟨p, ht⟩) else 0) = _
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

/-- An outer interval containing the closed active interval does not clip its component. -/
theorem enlarged_activeUnion_eq (c : Clock) (J : Interval)
    (hJ : closure c.active ⊆ J.carrier) :
    visitActiveUnion c J = c.activeInterval.toFiniteUnion := by
  have ho : c.vbar - 3 * c.r / 4 < c.vbar + 3 * c.r / 4 := by
    linarith [c.positive]
  have hl : J.lo < c.vbar - 3 * c.r / 4 := by
    apply (hJ ?_).1
    rw [Clock.active, closure_Ioo ho.ne]
    exact ⟨le_rfl, ho.le⟩
  have hu : c.vbar + 3 * c.r / 4 < J.hi := by
    apply (hJ ?_).2
    rw [Clock.active, closure_Ioo ho.ne]
    exact ⟨ho.le, le_rfl⟩
  unfold visitActiveUnion
  rw [max_eq_left hl.le, min_eq_left hu.le]
  unfold visitIntervalUnion
  rw [dite_eq_left ho]
  rfl

section
variable (T : ℝ)

/-- Away from terminal time, actual active exits carry zero quadratic value. -/
theorem enlargedActiveExit_ae_quadratic_zero_or_terminal
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) :
    ∀ᵐ q ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu),
      q.time = T ∨ visitQuadratic c (q.velocity 0) = 0 := by
  classical
  have hm : MeasurableSet {q : Point | q.time = T ∨
      visitQuadratic c (q.velocity 0) = 0} :=
    (isClosed_eq continuous_time continuous_const).measurableSet.union
      (isClosed_eq ((visitQuadratic_smooth c).continuous.comp
        ((continuous_apply 0).comp continuous_velocity)) continuous_const).measurableSet
  apply Measure.ae_comp_of_ae_ae hm
  apply Eventually.of_forall
  intro p
  rw [enlarged_activeUnion_eq c J hJ]
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion T then
    finiteUnionExit hH hLE hlam hLam A c.activeInterval.toFiniteUnion T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), _
  split
  · rename_i hp
    have hb : ∀ᵐ q ∂finiteUnionExit hH hLE hlam hLam A c.activeInterval.toFiniteUnion T
        (enlargedVisitPole _ T ⟨p, hp⟩), q ∈ stripClosedExit c.activeInterval T := by
      rw [ae_iff]
      exact stripExitOfRealization_compl_closedExit hH hlam hLam A c.activeInterval
        (stripEvolution hH hLE hlam hLam A c.activeInterval)
        (stripEvolution_spec hH hLE hlam hLam A c.activeInterval) T
        (finiteUnionComponentPole _ T (enlargedVisitPole _ T ⟨p, hp⟩))
    apply hb.mono
    intro q hq
    rcases hq with hq | hq
    · exact Or.inl hq.1
    · right
      rcases hq.2 with hv | hv
      · exact hv ▸ (visitQuadratic_endpoints c).1
      · exact hv ▸ (visitQuadratic_endpoints c).2
  · simp only [ae_zero, eventually_bot]

/-- At the horizon, the actual terminal mixture is precisely the restricted exit mixture. -/
theorem enlargedActiveTerminal_bind_eq_restrict
    (mu : Measure Point) (ht : ∀ᵐ p ∂mu, p.time < T) :
    mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T) =
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu).restrict
        {q | q.time = T} := by
  classical
  let E := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let S : Set Point := {q | q.time = T}
  have hS : MeasurableSet S := (isClosed_eq continuous_time continuous_const).measurableSet
  have he : enlargedActiveTerminalFamily hH hLE hlam hLam A c J T =ᵐ[mu]
      fun p => (E p).restrict S := by
    filter_upwards [ht] with p hp
    unfold enlargedActiveTerminalFamily
    rw [ite_eq_right (fun h => (ne_of_lt hp) h.1)]
  rw [Measure.bind_congr_right he]
  have hm : Measurable (fun p => (E p).restrict S) :=
    Measure.measurable_of_measurable_coe _ fun B hB => by
      simp_rw [Measure.restrict_apply hB]
      exact E.measurable_coe (hB.inter hS)
  ext B hB
  rw [Measure.bind_apply hB hm.aemeasurable, Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hS) E.aemeasurable]
  apply lintegral_congr
  intro p
  exact Measure.restrict_apply hB

/-- The integrated quadratic exit value is exactly its terminal-slice value. -/
theorem enlargedQuadratic_exit_integral_eq_terminal
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) [IsFiniteMeasure mu]
    (ht : ∀ᵐ p ∂mu, p.time < T) :
    (∫ q, visitQuadratic c (q.velocity 0)
      ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu)) =
    ∫ q, visitQuadratic c (q.velocity 0)
      ∂mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J T) := by
  rw [enlargedActiveTerminal_bind_eq_restrict hH hLE hlam hLam A c J T mu ht]
  symm
  rw [← integral_indicator (isClosed_eq continuous_time continuous_const).measurableSet]
  apply integral_congr_ae
  filter_upwards [enlargedActiveExit_ae_quadratic_zero_or_terminal
    hH hLE hlam hLam A c J T hJ mu] with q hq
  rcases hq with hq | hq
  · simp only [indicator, mem_ofPred_eq, hq, ite_true]
  · by_cases htq : q.time = T
    · simp only [indicator, mem_ofPred_eq, htq, ite_true]
    · simp only [indicator, mem_ofPred_eq, htq, ite_false, hq]
end

end

section
open ProbabilityTheory
open scoped Classical
/-- Every actual terminal family has mass at most one, including zero-duration poles. -/
theorem enlarged_terminal_family_mass_le_one (b : ℝ) (p : Point) :
    enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p univ ≤ 1 := by
  unfold enlargedActiveTerminalFamily
  split
  · simp only [Measure.dirac_apply_of_mem (mem_univ p), le_refl]
  · apply (Measure.restrict_le_self univ).trans
    change (if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
      finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) b
        (enlargedVisitPole _ _ ⟨p, hp⟩) else 0) univ ≤ 1
    split
    · simp only [measure_univ, le_refl]
    · exact zero_le

/-- Every actual terminal fiber is finite. -/
instance enlarged_terminal_family_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) (p : Point) :
    IsFiniteMeasure (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) :=
  ⟨(enlarged_terminal_family_mass_le_one hH hLE hlam hLam A c J b p).trans_lt
    ENNReal.one_lt_top⟩

/-- At a valid earlier active pole, terminal and earlier restart exits are disjoint submeasures. -/
theorem enlarged_terminal_and_early_exit_le (b T : ℝ)
    (hJ : closure c.active ⊆ J.carrier) (p : Point) (hv : p.velocity 0 ∈ c.active)
    (hb : p.time < b) (hBT : b ≤ T)
    (B : Set Point) (hB : MeasurableSet B) (hsub : B ⊆ {q | q.time < b}) :
    enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p +
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T p).restrict B ≤
        enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b p := by
  let H := c.activeInterval.toFiniteUnion
  have hp : p ∈ enlargedVisitPoleSet H b :=
    ⟨hb, by
      rw [Interval.toFiniteUnion_carrier _]
      exact (densityClockPole c p hv).2.2⟩
  have hpT : p ∈ enlargedVisitPoleSet H T := ⟨hb.trans_le hBT, hp.2⟩
  let ep : StripPole c.activeInterval ⊤ := ⟨p, WithTop.coe_lt_top _, (densityClockPole c p hv).2.2⟩
  unfold enlargedActiveTerminalFamily
  rw [enlarged_activeUnion_eq c J hJ]
  rw [ite_eq_right (fun h => (ne_of_lt hb) h.1)]
  change (if h : p ∈ enlargedVisitPoleSet H b then
    finiteUnionExit hH hLE hlam hLam A H b (enlargedVisitPole H b ⟨p, h⟩)
      else 0).restrict {q | q.time = b} +
    (if h : p ∈ enlargedVisitPoleSet H T then
      finiteUnionExit hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩)
        else 0).restrict B ≤
      (if h : p ∈ enlargedVisitPoleSet H b then
        finiteUnionExit hH hLE hlam hLam A H b (enlargedVisitPole H b ⟨p, h⟩) else 0)
  rw [dite_eq_left hp, dite_eq_left hpT]
  exact enlarged_stripExit_cap_and_early_le hH hLE hlam hLam A c.activeInterval ep b T
    hb hBT B hB hsub

/-- The actual terminal family is measurable even on its zero-duration face. -/
theorem enlarged_terminal_family_measurable (b : ℝ) :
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

/-- Kernel packaging of the already defined actual terminal family. -/
def enlargedTerminalFamilyKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) : Kernel Point Point :=
  ⟨enlargedActiveTerminalFamily hH hLE hlam hLam A c J b,
    enlarged_terminal_family_measurable hH hLE hlam hLam A c J b⟩

/-- The actual terminal kernel is uniformly finite with bound one. -/
instance enlargedTerminalFamilyKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    IsFiniteKernel (enlargedTerminalFamilyKernel hH hLE hlam hLam A c J b) :=
  ⟨1, ENNReal.one_lt_top,
    enlarged_terminal_family_mass_le_one hH hLE hlam hLam A c J b⟩
end

section
open Parabolic SectionTwo TheoremA Evolution
open scoped Classical
section
variable (b T : ℝ) (hBT : b ≤ T) (hJ : closure c.active ⊆ J.carrier) (u : Point → ℝ) (hphi : IsKineticC112On u {p | p.time < b}) (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ p, p.time ≤ b → |u p| ≤ M) (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0) (hn : ∀ p, p.time ≤ b → 0 ≤ u p) (p : Point) (hv : p.velocity 0 ∈ c.active)
include hBT hJ hphi hc hM hbound hop hn hv

/-- Earlier active poles split their potential between the terminal cap and earlier exits. -/
theorem enlarged_active_stopped_step_earlier (hb : p.time < b)
    (B : Set Point) (hB : MeasurableSet B) (hsub : B ⊆ {q | q.time < b}) :
    (∫ q, enlargedStoppedPotential b u q
      ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) +
    (∫ q, enlargedStoppedPotential b u q
      ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T p).restrict B) ≤
        u p := by
  let V := enlargedStoppedPotential b u
  let ep := densityClockPole c p hv
  let E := stripExit hH hLE hlam hLam A c.activeInterval b
    (stripPoleFinite c.activeInterval ep b hb)
  have he : enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b p = E := by
    rw [enlarged_activeUnion_eq c J hJ]
    have hp' : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b :=
      ⟨hb, by rw [Interval.toFiniteUnion_carrier]; exact ep.2.2⟩
    change (if ht : p ∈ enlargedVisitPoleSet c.activeInterval.toFiniteUnion b then
      finiteUnionExit hH hLE hlam hLam A _ b (enlargedVisitPole _ _ ⟨p, ht⟩) else 0) = E
    rw [dite_eq_left hp']
    rfl
  have hs : ∀ᵐ q ∂E, q.time ≤ b :=
    (stripExitOfRealization_ae_closed_future hH hlam hLam A c.activeInterval
      (stripEvolution hH hLE hlam hLam A c.activeInterval)
      (stripEvolution_spec hH hLE hlam hLam A c.activeInterval) b
      (stripPoleFinite c.activeInterval ep b hb)).mono fun _ hq => hq.2.1
  have hiE := enlargedStoppedPotential_integrable b u hc M hM hbound E
  have hnn : 0 ≤ᵐ[E] V := hs.mono fun q hq => by
    change 0 ≤ (if q.time ≤ b then u q else 0)
    rw [ite_eq_left hq]
    exact hn q hq
  have hd := enlarged_terminal_and_early_exit_le hH hLE hlam hLam A c J b T hJ p hv hb
    hBT B hB hsub
  rw [he] at hd
  have hm := integral_mono_measure hd hnn hiE
  have hi1 := enlargedStoppedPotential_integrable b u hc M hM hbound
    (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p)
  have hi2 := enlargedStoppedPotential_integrable b u hc M hM hbound
    ((enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T p).restrict B)
  rw [integral_add_measure hi1 hi2] at hm
  have heq : V =ᵐ[E] u := hs.mono fun _ hq => ite_eq_left hq
  rw [integral_congr_ae heq, enlarged_stripExit_potential_identity hH hLE hlam hLam A
    c.activeInterval ep b hb u hphi hc M hM hbound hop] at hm
  exact hm

/-- An active piece spends its potential on its terminal value and strictly earlier exits. -/
theorem enlarged_active_stopped_step
    (B : Set Point) (hB : MeasurableSet B) (hsub : B ⊆ {q | q.time < b}) :
    (∫ q, enlargedStoppedPotential b u q
      ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) +
    (∫ q, enlargedStoppedPotential b u q
      ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T p).restrict B) ≤
        enlargedStoppedPotential b u p := by
  by_cases hb : p.time < b
  · rw [show enlargedStoppedPotential b u p = u p from ite_eq_left hb.le]
    exact enlarged_active_stopped_step_earlier hH hLE hlam hLam A c J b T hBT hJ u hphi
      hc M hM hbound hop hn p hv hb B hB hsub
  · have hz : (∫ q, enlargedStoppedPotential b u q
        ∂(enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T p).restrict B) =
        0 := by
      apply integral_eq_zero_of_ae
      apply (ae_restrict_of_ae
        (enlargedVisitExitKernel_ae_time_gt hH hLE hlam hLam A (visitActiveUnion c J) T p)).mono
      intro q hq
      exact ite_eq_right (not_le_of_gt ((le_of_not_gt hb).trans_lt hq))
    rw [hz, add_zero]
    by_cases he : p.time = b
    · have hvJ : p.velocity 0 ∈ (visitActiveUnion c J).carrier := by
        rw [visitActiveUnion_carrier]
        exact ⟨hv, hJ (subset_closure hv)⟩
      have hterm : enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p =
          Measure.dirac p := by
        unfold enlargedActiveTerminalFamily
        exact ite_eq_left ⟨he, hvJ⟩
      rw [hterm, integral_dirac]
    · have hp : p ∉ enlargedVisitPoleSet (visitActiveUnion c J) b :=
        fun hp => hb hp.1
      have hterm : enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p = 0 := by
        unfold enlargedActiveTerminalFamily
        rw [ite_eq_right (fun h => he h.1)]
        change (if ht : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
          finiteUnionExit hH hLE hlam hLam A _ b (enlargedVisitPole _ _ ⟨p, ht⟩)
            else 0).restrict {q | q.time = b} = 0
        rw [dite_eq_right hp, Measure.restrict_zero]
      rw [hterm, integral_zero_measure]
      rw [show enlargedStoppedPotential b u p = 0 from
        ite_eq_right (fun h => he (le_antisymm h (le_of_not_gt hb)))]

end

/-- A waiting piece returns only the potential carried by poles strictly before observation. -/
theorem enlarged_waiting_stopped_step
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (b T : ℝ) (hBT : b ≤ T)
    (u : Point → ℝ) (hphi : IsKineticC112On u {p | p.time < b})
    (hc : ContinuousOn u {p | p.time ≤ b}) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p, p.time ≤ b → |u p| ≤ M)
    (hop : ∀ p, p.time < b → forwardScalarOperator A.a u p = 0)
    (hn : ∀ p, p.time ≤ b → 0 ≤ u p)
    (p : Point) (B : Set Point) (_hB : MeasurableSet B) :
    (∫ q, enlargedStoppedPotential b u q
      ∂(enlargedVisitExitKernel hH hLE hlam hLam A H T p).restrict B) ≤
        {q : Point | q.time < b}.indicator (enlargedStoppedPotential b u) p := by
  by_cases hp : p.time < b
  · rw [show {q : Point | q.time < b}.indicator (enlargedStoppedPotential b u) p =
      enlargedStoppedPotential b u p from
      indicator_of_mem (show p ∈ {q : Point | q.time < b} from hp) _]
    have hi := enlargedStoppedPotential_integrable b u hc M hM hbound
      (enlargedVisitExitKernel hH hLE hlam hLam A H T p)
    have hnV : 0 ≤ᵐ[enlargedVisitExitKernel hH hLE hlam hLam A H T p]
        enlargedStoppedPotential b u := Eventually.of_forall fun q => by
      unfold enlargedStoppedPotential
      split
      · exact hn q ‹q.time ≤ b›
      · exact le_rfl
    exact (integral_mono_measure Measure.restrict_le_self hnV hi).trans
      (enlarged_exit_stopped_integral_le hH hLE hlam hLam A H b T hBT u hphi hc M hM
        hbound hop hn p)
  · rw [show {q : Point | q.time < b}.indicator (enlargedStoppedPotential b u) p =
      0 from indicator_of_notMem (show p ∉ {q : Point | q.time < b} from hp) _]
    apply le_of_eq
    apply integral_eq_zero_of_ae
    exact (ae_restrict_of_ae
      (enlargedVisitExitKernel_ae_time_gt hH hLE hlam hLam A H T p)).mono
        fun q hq => ite_eq_right (not_le_of_gt ((le_of_not_gt hp).trans_lt hq))
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
