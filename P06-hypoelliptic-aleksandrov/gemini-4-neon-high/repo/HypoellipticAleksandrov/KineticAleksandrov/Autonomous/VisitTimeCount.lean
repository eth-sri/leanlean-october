module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitTimeCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalIteration
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassSummation
import Mathlib.Tactic
import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ReturnIterationCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open ProbabilityTheory
open HypoellipticAleksandrov MeasureTheory Set

variable (c : Clock) (b : ℝ)

/-- One universal cutoff constant bounds every actual localized quadratic operator. -/
theorem visitTimeQuadratic_uniform_operator_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (c : Clock) (b lam Lam : ℝ) (_hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
      (p : Point), p.velocity 0 ∈ closure c.active →
      |forwardScalarOperator A.a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p| ≤ 9 * D / 16 + 2 * Lam := by
  obtain ⟨D, hD, hd⟩ := visitTimeCutoff_deriv_bound
  refine ⟨D, hD, ?_⟩
  intro c b lam Lam hlam A p hp
  let eta := visitTimeCutoff b c.r c.positive
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hf := visitQuadratic_nonneg c hp
  have ha := A.bounds (p.position 0) (p.velocity 0)
  have han := hlam.le.trans ha.1
  have hfirst : |deriv eta p.time * visitQuadratic c (p.velocity 0)| ≤ 9 * D / 16 := by
    rw [abs_mul, abs_of_nonneg hf]
    have hm := mul_le_mul (hd b c.r c.positive p.time) (visitQuadratic_le c _)
      hf (by positivity : 0 ≤ D / c.r ^ 2)
    have hc : D / c.r ^ 2 * (9 * c.r ^ 2 / 16) = 9 * D / 16 := by
      field_simp [c.positive.ne']
    exact hm.trans_eq hc
  have hsecond : |2 * A.a (p.position 0) (p.velocity 0) * eta p.time| ≤ 2 * Lam := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) han) he.1)]
    exact (mul_le_mul_of_nonneg_left he.2 (mul_nonneg (by norm_num) han)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha.2 (by norm_num : 0 ≤ (2 : ℝ)))
  rw [visitTimeQuadratic_operator c eta (visitTimeCutoff_properties b c.r c.positive).1]
  simpa using
    (abs_sub_le (deriv eta p.time * visitQuadratic c (p.velocity 0)) 0
      (2 * A.a (p.position 0) (p.velocity 0) * eta p.time)).trans
        (by simpa only [sub_zero, zero_sub, abs_neg] using add_le_add hfirst hsecond)

/-- The actual localized quadratic obeys the bounded smooth Green identity. -/
theorem visitTimeQuadratic_active_identity
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b T : ℝ)
    (e : FiniteUnionPole (visitActiveUnion c J) (T : WithTop ℝ)) :
    let f := fun q : Point => visitTimeCutoff b c.r c.positive q.time *
      visitQuadratic c (q.velocity 0)
    f e.1 = (∫ p, f p ∂finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) T e) -
      ∫ p, forwardScalarOperator A.a f p
        ∂finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T e := by
  apply visitUnion_identity_bounded_smooth hH hLE hlam hLam A (visitActiveUnion c J) T e
    (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0))
  · exact visitTimeQuadratic_smooth c _ (visitTimeCutoff_properties b c.r c.positive).1
  · obtain ⟨D, _hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
    refine ⟨max (9 * c.r ^ 2 / 16) (9 * D / 16 + 2 * Lam), ?_⟩
    intro p hp
    have hv :=
      subset_closure ((visitActiveUnion_carrier c J).le hp).1
    have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
    have hf := visitQuadratic_nonneg c hv
    constructor
    · rw [abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf]
      have hm := mul_le_mul_of_nonneg_right he.2 hf
      simp only [one_mul] at hm
      exact (hm.trans (visitQuadratic_le c _)).trans (le_max_left _ _)
    · exact (hd c b lam Lam hlam A p hv).trans (le_max_right _ _)

/-- Closed active velocity support makes the actual localized quadratic integrable. -/
theorem visitTimeQuadratic_integrable_of_active_support
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.active) :
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) mu := by
  have hc : Continuous (fun p : Point => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) :=
    ((visitTimeCutoff_properties b c.r c.positive).1.continuous.comp
    continuous_time).mul ((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity))
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    hc.measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  change ‖visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)‖ ≤ _
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hf := visitQuadratic_nonneg c hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf]
  have hm := mul_le_mul_of_nonneg_right he.2 hf
  simp only [one_mul] at hm
  exact hm.trans (visitQuadratic_le c _)

/-- The exact localized operator is continuous without differentiating the coefficient. -/
theorem visitTimeQuadratic_operator_continuous {lam Lam : ℝ}
    (A : SmoothAutonomous lam Lam) (c : Clock) (b : ℝ) :
    Continuous (fun p : Point => forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time *
        visitQuadratic c (q.velocity 0)) p) := by
  let eta := visitTimeCutoff b c.r c.positive
  have he := (visitTimeCutoff_properties b c.r c.positive).1
  have hf : Continuous (fun p : Point => visitQuadratic c (p.velocity 0)) :=
    (visitQuadratic_smooth c).continuous.comp
    ((continuous_apply 0).comp continuous_velocity)
  have hh : (fun p : Point => forwardScalarOperator A.a
      (fun q => eta q.time * visitQuadratic c (q.velocity 0)) p) =
      fun p => deriv eta p.time * visitQuadratic c (p.velocity 0) -
        2 * A.a (p.position 0) (p.velocity 0) * eta p.time :=
    funext (visitTimeQuadratic_operator c eta he A.a)
  rw [hh]
  exact (((he.continuous_deriv (by norm_num)).comp continuous_time).mul hf).sub
    ((continuous_const.mul (visitCoefficient_continuous A)).mul
      (he.continuous.comp continuous_time))

/-- Closed active support makes the bounded localized operator integrable. -/
theorem visitTimeQuadratic_operator_integrable_of_active_support
    {lam Lam : ℝ} (hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
    (c : Clock) (b : ℝ) (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.active) :
    Integrable (fun p => forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time *
        visitQuadratic c (q.velocity 0)) p) mu := by
  obtain ⟨D, _hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
  apply Integrable.mono' (integrable_const (9 * D / 16 + 2 * Lam))
    (visitTimeQuadratic_operator_continuous A c b).measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  rw [Real.norm_eq_abs]
  exact hd c b lam Lam hlam A p hp

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

/-- The actual active Green mixture has closed active velocity support. -/
theorem visitActiveGreenMixture_ae_closedActive (s T : ℝ)
    (mu : Measure Point) :
    ∀ᵐ q ∂(visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ visitPoleSet (visitActiveUnion c J) s T then
    finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity hH hLE hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)).mono fun q hq =>
        subset_closure ((visitActiveUnion_carrier c J).le hq).1
  · simp

/-- The actual active exit mixture discharges the localized test's support condition. -/
theorem visitTimeQuadratic_integrable_activeExitMixture (s T b : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0))
      (visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu) :=
  visitTimeQuadratic_integrable_of_active_support c b _
    (visitActiveExitMixture_ae_velocity hH hLE hlam hLam A c J s T mu)

/-- The actual active Green mixture discharges the localized operator's support condition. -/
theorem visitTimeQuadratic_operator_integrable_activeGreenMixture (s T b : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu] :
    Integrable (fun p => forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time *
        visitQuadratic c (q.velocity 0)) p)
      (visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu) :=
  visitTimeQuadratic_operator_integrable_of_active_support hlam A c b _
    (visitActiveGreenMixture_ae_closedActive hH hLE hlam hLam A c J s T mu)

/-- The localized quadratic is integrable against every actual entrance measure. -/
theorem visitTimeQuadratic_integrable_entrance (s T b : ℝ)
    (P : Point) (n : ℕ) :
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0))
      (visitEntrancePiece hH hLE hlam hLam A c J s T P n) := by
  apply visitTimeQuadratic_integrable_of_active_support
  exact (visitGamma_ae_closedEntrance P c J s T _ _ n).mono
    (fun p hp => subset_closure (visitClosedEntrance_subset_active c hp))

/-- The localized quadratic also has exactly zero outgoing internal-face integral. -/
theorem visitTimeQuadratic_outgoing_integral_zero (s T b : ℝ)
    (P : Point) (n : ℕ) :
    (∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
      ∂visitOutgoingPiece hH hLE hlam hLam A c J s T P n) = 0 := by
  have hz : (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) =ᵐ[
        visitOutgoingPiece hH hLE hlam hLam A c J s T P n] 0 := by
    filter_upwards [visitQuadratic_ae_zero_outgoing hH hLE hlam hLam A c J s T P n] with p hp
    rw [hp, mul_zero]
    rfl
  rw [integral_congr_ae hz]
  exact integral_zero _ _

/-- Every actual entrance satisfies the genuine integrated short-time quadratic identity. -/
theorem visitTimeQuadratic_entrance_green_identity (s T b : ℝ) (P : Point)
    (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ) :
    let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
    let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let f := fun q : Point => visitTimeCutoff b c.r c.positive q.time *
      visitQuadratic c (q.velocity 0)
    (∫ p, f p ∂mu) = (∫ p, f p ∂E ∘ₘ mu) -
      ∫ p, forwardScalarOperator A.a f p ∂G ∘ₘ mu := by
  classical
  dsimp only
  let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
  let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let f := fun q : Point => visitTimeCutoff b c.r c.positive q.time *
    visitQuadratic c (q.velocity 0)
  let g := fun p => forwardScalarOperator A.a f p
  have hE :=
    visitTimeQuadratic_integrable_activeExitMixture hH hLE hlam hLam A c J s T b mu
  have hG :=
    visitTimeQuadratic_operator_integrable_activeGreenMixture hH hLE hlam hLam A c J s T b mu
  have hiE : Integrable (fun p => ∫ q, f q ∂E p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hE
    simpa only [Kernel.const_apply] using hE.integral_comp
  have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    simpa only [Kernel.const_apply] using hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂E p) - ∫ q, g q ∂G p := by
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
    have hh := visitTimeQuadratic_active_identity hH hLE hlam hLam A c J b T ep
    dsimp only at hh
    rw [← he, ← hg] at hh
    exact hh
  rw [integral_congr_ae hp, integral_sub hiE hiG]
  rw [nested_integral_bind mu E E.measurable f hE,
    nested_integral_bind mu G G.measurable g hG]

end

/-- Both localized test terms vanish outside the closed window of length three r squared. -/
theorem visitTimeQuadratic_zero_off_window (a : ℝ → ℝ → ℝ)
    (p : Point) (ht : p.time ∉ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)) :
    visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0) = 0 ∧
      forwardScalarOperator a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p = 0 := by
  have he : visitTimeCutoff b c.r c.positive p.time = 0 := by
    by_contra hn
    exact ht (visitTimeCutoff_tsupport b c.r c.positive (subset_closure hn))
  have hd : deriv (visitTimeCutoff b c.r c.positive) p.time = 0 := by
    by_contra hn
    exact ht (visitTimeCutoff_deriv_tsupport b c.r c.positive (subset_closure hn))
  constructor
  · rw [he, zero_mul]
  · rw [visitTimeQuadratic_operator c _
      (visitTimeCutoff_properties b c.r c.positive).1, he, hd]
    simp

/-- The localized test counts every actual entrance in the closed interval of length r squared. -/
theorem visitTimeQuadratic_entrance_integral_lower
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ)
    (P : Point) (n : ℕ) :
    5 * c.r ^ 2 / 16 *
      (visitEntrancePiece hH hLE hlam hLam A c J s T P n
        {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal ≤
      ∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
        ∂visitEntrancePiece hH hLE hlam hLam A c J s T P n := by
  let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
  let W := {p : Point | p.time ∈ Icc b (b + c.r ^ 2)}
  have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
  have hi := integral_mono_ae ((integrable_const (5 * c.r ^ 2 / 16)).indicator hW)
    (visitTimeQuadratic_integrable_entrance hH hLE hlam hLam A c J s T b P n) (by
      filter_upwards [visitGamma_ae_closedEntrance P c J s T _ _ n] with p hp
      by_cases ht : p ∈ W
      · rw [indicator_of_mem ht, visitTimeCutoff_eq_one b c.r c.positive ht, one_mul]
        exact visitQuadratic_entrance_lower c hp
      · rw [indicator_of_notMem ht]
        exact mul_nonneg ((visitTimeCutoff_properties b c.r c.positive).2 p.time).1
          ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
            (visitQuadratic_entrance_lower c hp)))
  rw [integral_indicator hW, integral_const] at hi
  simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi

/-- The actual localized Green operator is controlled by occupation only in its short window. -/
theorem visitTimeQuadratic_activeGreen_integral_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
      (c : Clock) (J : Interval) (s T b : ℝ) (mu : Measure Point)
      (_hmuFinite : IsFiniteMeasure mu),
      let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu;
      -(∫ p, forwardScalarOperator A.a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p ∂G) ≤
        (9 * D / 16 + 2 * Lam) *
          (G {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
  refine ⟨D, hD, ?_⟩
  intro hH hLE lam Lam hlam hLam A c J s T b mu hmuFinite
  let := hmuFinite
  dsimp only
  let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu
  let f := fun p : Point => forwardScalarOperator A.a
    (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0)) p
  let W := {p : Point | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}
  have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
  have hi := integral_mono_ae
    (visitTimeQuadratic_operator_integrable_activeGreenMixture
      hH hLE hlam hLam A c J s T b mu).neg
    ((integrable_const (9 * D / 16 + 2 * Lam)).indicator hW) (by
      filter_upwards [visitActiveGreenMixture_ae_closedActive hH hLE hlam hLam A c J s T mu]
        with p hp
      change -f p ≤ W.indicator (fun _ => 9 * D / 16 + 2 * Lam) p
      by_cases ht : p ∈ W
      · rw [indicator_of_mem ht]
        exact (neg_le_abs _).trans (hd c b lam Lam hlam A p hp)
      · have hz : f p = 0 := (visitTimeQuadratic_zero_off_window c b A.a p ht).2
        rw [indicator_of_notMem ht, hz]
        exact neg_zero.le)
  change (∫ p, -f p ∂G) ≤ ∫ p, W.indicator (fun _ => 9 * D / 16 + 2 * Lam) p ∂G at hi
  rw [integral_neg, integral_indicator hW, integral_const] at hi
  change -(∫ p, f p ∂G) ≤ (9 * D / 16 + 2 * Lam) * (G W).toReal
  simpa only [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi

/-- The actual localized quadratic is bounded above by nine-sixteenths r squared everywhere. -/
theorem visitTimeQuadratic_le (p : Point) :
    visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0) ≤
      9 * c.r ^ 2 / 16 := by
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have h := mul_le_mul_of_nonneg_left (visitQuadratic_le c (p.velocity 0)) he.1
  have hh := mul_le_mul_of_nonneg_right he.2 (by positivity : 0 ≤ 9 * c.r ^ 2 / 16)
  simp only [one_mul] at hh
  exact h.trans hh

/-- Removing the zero internal face bounds the localized exit integral by retained exit mass. -/
theorem visitTimeQuadratic_retainedExit_integral_le
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ)
    (P : Point) (n : ℕ) :
    let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
    let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
    let B := visitBoundary s T (visitActiveInterval c) J
    (∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
      ∂E ∘ₘ mu) ≤ 9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal := by
  dsimp only
  let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
  let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
  let B := visitBoundary s T (visitActiveInterval c) J
  let f := fun p : Point => visitTimeCutoff b c.r c.positive p.time *
    visitQuadratic c (p.velocity 0)
  have hiE :=
    visitTimeQuadratic_integrable_activeExitMixture hH hLE hlam hLam A c J s T b mu
  have hi := integral_mono_ae (hiE.restrict (s := Bᶜ))
    (integrable_const (9 * c.r ^ 2 / 16))
    (Filter.Eventually.of_forall (visitTimeQuadratic_le c b))
  have hx : (∫ p, f p ∂(E ∘ₘ mu).restrict Bᶜ) ≤
      9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal := by
    simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using hi
  have hz : (∫ p, f p ∂(E ∘ₘ mu).restrict B) = 0 :=
    visitTimeQuadratic_outgoing_integral_zero hH hLE hlam hLam A c J s T b P n
  have hs := integral_add_compl (measurableSet_visitBoundary s T (visitActiveInterval c) J) hiE
  rw [hz, zero_add] at hs
  exact hs.symm.le.trans hx

/-- The true short-time count inequality holds for each actual entrance, with a universal cutoff. -/
theorem visitTimeQuadratic_entrance_mass_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
      (c : Clock) (J : Interval) (s T b : ℝ) (P : Point)
      (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (n : ℕ),
      let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
      let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
      let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
      let B := visitBoundary s T (visitActiveInterval c) J
      5 * c.r ^ 2 / 16 * (mu {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal ≤
        9 * c.r ^ 2 / 16 * (((E ∘ₘ mu).restrict Bᶜ) univ).toReal +
          (9 * D / 16 + 2 * Lam) *
            ((G ∘ₘ mu) {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_activeGreen_integral_bound
  refine ⟨D, hD, ?_⟩
  intro hH hLE lam Lam hlam hLam A c J s T b P hP n
  dsimp only
  let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P n
  have hx := visitTimeQuadratic_retainedExit_integral_le hH hLE hlam hLam A c J s T b P n
  have hg := hd hH hLE lam Lam hlam hLam A c J s T b mu inferInstance
  have hh := visitTimeQuadratic_entrance_green_identity hH hLE hlam hLam A c J s T b P hP n
  dsimp only at hx hg hh
  have hi := (visitTimeQuadratic_entrance_integral_lower
    hH hLE hlam hLam A c J s T b P n).trans hh.le
  rw [sub_eq_add_neg] at hi
  exact hi.trans (add_le_add hx hg)

/-- The actual short-time counting inequality sums over any finite number of visits. -/
theorem visitTimeQuadratic_partial_mass_bound : ∃ D : ℝ, 0 ≤ D ∧
    ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
      (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)
      (c : Clock) (J : Interval) (s T b : ℝ) (P : Point)
      (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ),
      let mu := visitEntrancePiece hH hLE hlam hLam A c J s T P
      let E := visitUnionExitKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
      let G := visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T
      let B := visitBoundary s T (visitActiveInterval c) J
      5 * c.r ^ 2 / 16 *
        (∑ n ∈ Finset.range N, (mu n {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal) ≤
        9 * c.r ^ 2 / 16 *
          (∑ n ∈ Finset.range N, (((E ∘ₘ mu n).restrict Bᶜ) univ).toReal) +
        (9 * D / 16 + 2 * Lam) *
          (∑ n ∈ Finset.range N,
            ((G ∘ₘ mu n) {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal) := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_entrance_mass_bound
  refine ⟨D, hD, ?_⟩
  intro hH hLE lam Lam hlam hLam A c J s T b P hP N
  have h := Finset.sum_le_sum (s := Finset.range N)
    (fun n _ => hd hH hLE lam Lam hlam hLam A c J s T b P hP n)
  dsimp only at h ⊢
  simpa only [Finset.mul_sum, Finset.sum_add_distrib] using h

/-- Active occupation in the cutoff window has total partial mass at most its time length. -/
theorem visitActiveGreen_partial_time_mass_le
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ) (hT : s < T)
    (P : Point) (hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    ∑ n ∈ Finset.range N,
      ((visitUnionGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) s T ∘ₘ
        visitEntrancePiece hH hLE hlam hLam A c J s T P n)
          {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal ≤ 3 * c.r ^ 2 := by
  let W : Set Point := {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}
  have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
  have hm := visitActiveGreen_partial_le hH hLE hlam hLam A c J s T hT P hP N W
  rw [visitOuterGreen_eq_strip hH hLE hlam hLam A J s T P hP] at hm
  have ht := stripGreen_timeMarginal hH hLE hlam hLam A J T
    ⟨P, WithTop.coe_lt_coe.mpr hP.2.1, hP.2.2⟩
    (Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)) isClosed_Icc.measurableSet
  rw [Real.volume_Icc] at ht
  have hw : b + 2 * c.r ^ 2 - (b - c.r ^ 2) = 3 * c.r ^ 2 := by ring
  rw [hw] at ht
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hm.trans ht)
  rw [ENNReal.toReal_ofReal (by positivity), visit_partial_real_mass _ N W hW] at hh
  exact hh

section
variable {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

/-- The short-time counting constant is uniform in the coefficient, clock, and outer strip. -/
theorem exists_visitTime_partial_constant :
    ∃ C : ℝ, 0 < C ∧
      ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
        (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ) (_hT : s < T)
        (P : Point) (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ),
        (∑ n ∈ Finset.range N,
          (visitEntrancePiece hH hLE hlam hLam A c J s T P n
            {p | p.time ∈ Icc b (b + c.r ^ 2)}).toReal) ≤ C := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_partial_mass_bound
  let M := 9 * D / 16 + 2 * Lam
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  refine ⟨9 / 5 + 48 * M / 5, by positivity, ?_⟩
  intro hH hLE A c J s T b hT P hP N
  have h := hd hH hLE lam Lam hlam hLam A c J s T b P hP N
  have he := visitRetainedExit_partial_real_mass_le_one hH hLE hlam hLam A c J s T hT P hP N
  have hg := visitActiveGreen_partial_time_mass_le hH hLE hlam hLam A c J s T b hT P hP N
  dsimp only at h he hg
  have hh := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_left hg hM))
  have hr : 0 < c.r ^ 2 := pow_pos c.positive _
  change 5 * c.r ^ 2 / 16 * _ ≤ 9 * c.r ^ 2 / 16 * 1 + M * (3 * c.r ^ 2) at hh
  nlinarith

/-- The full genuine visit count in every closed clock-time interval has uniformly bounded mass. -/
theorem exists_visitTime_mass_constant :
    ∃ C : ℝ, 0 < C ∧
      ∀ (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
        (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T b : ℝ) (_hT : s < T)
        (P : Point) (_hP : s < P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier),
        Measure.sum (visitEntrancePiece hH hLE hlam hLam A c J s T P)
          {p | p.time ∈ Icc b (b + c.r ^ 2)} ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := exists_visitTime_partial_constant hlam hLam
  refine ⟨C, hC, ?_⟩
  intro hH hLE A c J s T b hT P hP
  let W : Set Point := {p | p.time ∈ Icc b (b + c.r ^ 2)}
  have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
  rw [Measure.sum_apply _ hW]
  apply ENNReal.tsum_le_of_sum_range_le
  intro N
  rw [← Measure.finsetSum_apply]
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ W) hC.le).mpr
  rw [visit_partial_real_mass _ N W hW]
  exact hc hH hLE A c J s T b hT P hP N

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
