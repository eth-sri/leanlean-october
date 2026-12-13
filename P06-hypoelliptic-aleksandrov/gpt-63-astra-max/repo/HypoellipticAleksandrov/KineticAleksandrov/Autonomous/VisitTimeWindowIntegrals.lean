module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCylinderCount
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Uniform smooth time cutoffs for intervals of length r squared -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open Set MeasureTheory

/-- A translated cutoff with inner radius three quarters of the interval length. -/
def visitTimeCutoff (a r : ℝ) (hr : 0 < r) (t : ℝ) : ℝ :=
  reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity) (t - (a + r ^ 2 / 2))

/-- The time cutoff is smooth and lies between zero and one. -/
theorem visitTimeCutoff_properties a r hr :
    ContDiff ℝ (⊤ : ℕ∞) (visitTimeCutoff a r hr) ∧
      (∀ t, 0 ≤ visitTimeCutoff a r hr t ∧ visitTimeCutoff a r hr t ≤ 1) :=
  ⟨(reconstructionPositionBump _ _).contDiff.comp (contDiff_id.sub contDiff_const),
    fun _ => ⟨(reconstructionPositionBump _ _).nonneg,
      (reconstructionPositionBump _ _).le_one⟩⟩

/-- It equals one on the whole closed interval, including a possible initial atom. -/
theorem visitTimeCutoff_eq_one a r hr {t}
    (ht : t ∈ Icc a (a + r ^ 2)) : visitTimeCutoff a r hr t = 1 := by
  apply (reconstructionPositionBump _ _).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  change |t - (a + r ^ 2 / 2)| ≤ 3 * r ^ 2 / 4
  apply abs_le.mpr
  constructor <;> nlinarith [ht.1, ht.2, sq_nonneg r]

/-- The closed support has the same length-three bounding interval. -/
theorem visitTimeCutoff_tsupport a r hr :
    tsupport (visitTimeCutoff a r hr) ⊆ Icc (a - r ^ 2) (a + 2 * r ^ 2) := by
  have h := closure_mono (show Function.support (visitTimeCutoff a r hr) ⊆ Ioo (a - r ^ 2) (a + 2 * r ^ 2) from by
      intro t ht
      have hb : t - (a + r ^ 2 / 2) ∈
          Function.support (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)) := ht
      rw [ContDiffBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hb
      change _ < 2 * (3 * r ^ 2 / 4) at hb
      grind)
  have ho : a - r ^ 2 < a + 2 * r ^ 2 := by nlinarith [sq_pos_of_pos hr]
  rwa [closure_Ioo ho.ne] at h

/-- The cutoff derivative vanishes outside the same closed time window. -/
theorem visitTimeCutoff_deriv_tsupport a r hr :
    tsupport (deriv (visitTimeCutoff a r hr)) ⊆ Icc (a - r ^ 2) (a + 2 * r ^ 2) :=
  tsupport_deriv_subset.trans (visitTimeCutoff_tsupport a r hr)

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

/-! # The genuine time-localized quadratic visit test -/

/-- The time-localized quadratic has exactly the source transport-diffusion operator. -/
theorem visitTimeQuadratic_operator c eta
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) a p :
    forwardScalarOperator a (fun q => eta q.time * visitQuadratic c (q.velocity 0)) p =
      deriv eta p.time * visitQuadratic c (p.velocity 0) -
        2 * a (p.position 0) (p.velocity 0) * eta p.time := by
  have hquad v : HasDerivAt (visitQuadratic c) (-2 * (v - c.vbar)) v := by
    have h := ((visitQuadratic_smooth c).differentiable (by norm_num) v).hasDerivAt
    rwa [visitQuadratic_deriv] at h
  have hsecond : deriv (deriv (eta p.time * visitQuadratic c ·)) (p.velocity 0) =
      eta p.time * (-2) := by
    rw [funext fun v => ((hquad v).const_mul (eta p.time)).deriv]
    simp
  rw [forwardScalarOperator, kineticPositionGradient_scalar, kineticVelocityHessian_scalar]
  simp only [kineticTimeDerivative,
    ((heta.differentiable (by norm_num) p.time).hasDerivAt.mul_const _).deriv, deriv_const, mul_zero, add_zero, hsecond]
  ring

/-- Raw physical smoothness of the time-localized quadratic. -/
theorem visitTimeQuadratic_smooth c eta
    (heta : ContDiff ℝ (⊤ : ℕ∞) eta) :
    ContDiff ℝ (⊤ : ℕ∞)
      ((fun q : Point => eta q.time * visitQuadratic c (q.velocity 0)) ∘
        (KineticPoint.equivProd 1).symm) :=
  (heta.comp contDiff_fst).mul (capacity_velocity_smooth (visitQuadratic_smooth c))

/-! # Uniform bounds for the actual short-time quadratic operator -/

/-- One universal cutoff constant bounds every actual localized quadratic operator. -/
theorem visitTimeQuadratic_uniform_operator_bound : ∃ D, 0 ≤ D ∧
    ∀ c b lam Lam (_hlam : 0 < lam) (A : SmoothAutonomous lam Lam)
      p, p.velocity 0 ∈ closure c.active →
      |forwardScalarOperator A.a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p| ≤ 9 * D / 16 + 2 * Lam := by
  obtain ⟨D, hD, hd⟩ : ∃ D, 0 ≤ D ∧ ∀ a r hr t, |deriv (visitTimeCutoff a r hr) t| ≤ D / r ^ 2 := by
    obtain ⟨D, hD, hd⟩ := reconstructionUnitBump_properties.2.2.2
    refine ⟨4 * D / 3, by positivity, ?_⟩
    intro a r hr t
    have hs : ContDiff ℝ (⊤ : ℕ∞)
        (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)) :=
      (reconstructionPositionBump _ _).contDiff
    have he : deriv (visitTimeCutoff a r hr) t =
        deriv (reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity))
          (t - (a + r ^ 2 / 2)) := by
      have hf : visitTimeCutoff a r hr = fun x =>
          reconstructionPositionBump (3 * r ^ 2 / 4) (by positivity)
            (x - (a + r ^ 2 / 2)) := rfl
      rw [hf]
      simpa only [id_eq, mul_one, Function.comp_def] using
        ((hs.differentiable (by norm_num) (t - (a + r ^ 2 / 2))).hasDerivAt.comp t
          ((hasDerivAt_id t).sub_const (a + r ^ 2 / 2))).deriv
    rw [he]
    have hb := reconstructionPositionBump_deriv_bound (3 * r ^ 2 / 4) (by positivity)
      D hd (t - (a + r ^ 2 / 2))
    convert hb using 1
    field_simp
  refine ⟨D, hD, ?_⟩
  intro c b lam Lam hlam A p hp
  let eta := visitTimeCutoff b c.r c.positive
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hf := visitQuadratic_nonneg c hp
  have ha := A.bounds (p.position 0) (p.velocity 0)
  have han := hlam.le.trans ha.1
  have hfirst : |deriv eta p.time * visitQuadratic c (p.velocity 0)| ≤ 9 * D / 16 := by
    rw [abs_mul, abs_of_nonneg hf]
    exact (mul_le_mul (hd b c.r c.positive p.time) (visitQuadratic_le c _)
      hf (by positivity : 0 ≤ D / c.r ^ 2)).trans_eq (by
      field_simp [c.positive.ne'])
  have hsecond : |2 * A.a (p.position 0) (p.velocity 0) * eta p.time| ≤ 2 * Lam := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) han) he.1)]
    exact (mul_le_mul_of_nonneg_left he.2 (mul_nonneg (by norm_num) han)).trans
      (by linarith)
  rw [visitTimeQuadratic_operator c eta (visitTimeCutoff_properties b c.r c.positive).1]
  exact (abs_sub_le (deriv eta p.time * visitQuadratic c (p.velocity 0)) 0
      (2 * A.a (p.position 0) (p.velocity 0) * eta p.time)).trans
        (by simpa using add_le_add hfirst hsecond)

/-! # The actual short-time quadratic Green identity on each active component -/

open ProbabilityTheory

/-! # Integrability of the genuine localized test and operator on actual visit measures -/

/-- Closed active velocity support makes the actual localized quadratic integrable. -/
theorem visitTimeQuadratic_integrable_of_active_support c b
    (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.active) :
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) mu := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    (((visitTimeCutoff_properties b c.r c.positive).1.continuous.comp
      continuous_time).mul ((visitQuadratic_smooth c).continuous.comp
        ((continuous_apply 0).comp continuous_velocity))).measurable.aestronglyMeasurable
  filter_upwards [hmu] with p hp
  change ‖visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)‖ ≤ _
  have he := (visitTimeCutoff_properties b c.r c.positive).2 p.time
  have hf := visitQuadratic_nonneg c hp
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf]
  have hm := mul_le_mul_of_nonneg_right he.2 hf
  simp only [one_mul] at hm
  exact hm.trans (visitQuadratic_le c _)

section
variable {lam Lam : ℝ} (hlam : 0 < lam)
include hlam

variable (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

/-- The actual active Green mixture has closed active velocity support. -/
theorem visitActiveGreenMixture_ae_closedActive s T
    (mu : Measure Point) :
    ∀ᵐ q ∂(visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu),
      q.velocity 0 ∈ closure c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ visitPoleSet (visitActiveUnion c J) s T then
    finiteUnionGreen hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩) else 0), q.velocity 0 ∈ closure c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity hlam hLam A (visitActiveUnion c J) T
      (visitPoleInclusion _ s T ⟨p, hp⟩)).mono fun q hq =>
        subset_closure ((visitActiveUnion_carrier c J).le hq).1
  · simp

section
variable (s T b : ℝ) (mu : Measure Point) [IsFiniteMeasure mu]

/-- The actual active exit mixture discharges the localized test's support condition. -/
theorem visitTimeQuadratic_integrable_activeExitMixture :
    Integrable (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0))
      (visitUnionExitKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu) :=
  visitTimeQuadratic_integrable_of_active_support c b _
    (visitActiveExitMixture_ae_velocity hlam hLam A c J s T mu)

/-- The actual active Green mixture discharges the localized operator's support condition. -/
theorem visitTimeQuadratic_operator_integrable_activeGreenMixture :
    Integrable (fun p => forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time *
        visitQuadratic c (q.velocity 0)) p)
      (visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu) :=
  by
    obtain ⟨D, _hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
    apply Integrable.mono' (integrable_const (9 * D / 16 + 2 * Lam))
      (show Continuous (forwardScalarOperator A.a (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0))) from by
          have he := (visitTimeCutoff_properties b c.r c.positive).1
          rw [funext (visitTimeQuadratic_operator c (visitTimeCutoff b c.r c.positive) he A.a)]
          exact (((he.continuous_deriv (by norm_num)).comp continuous_time).mul
            ((visitQuadratic_smooth c).continuous.comp
              ((continuous_apply 0).comp continuous_velocity))).sub
            ((continuous_const.mul (visitCoefficient_continuous A)).mul
              (he.continuous.comp continuous_time))).measurable.aestronglyMeasurable
    filter_upwards [visitActiveGreenMixture_ae_closedActive hlam hLam A c J s T mu] with p hp
    change ‖forwardScalarOperator A.a
      (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0)) p‖ ≤ _
    exact hd c b lam Lam hlam A p hp

end

end

/-! # The actual short-time quadratic identity integrated over entrance measures -/

/-- The localized quadratic also has exactly zero outgoing internal-face integral. -/
theorem visitTimeQuadratic_outgoing_integral_zero
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) c J s T b
    P n :
    (∫ p, visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0)
      ∂visitOutgoingPiece hlam hLam A c J s T P n) = 0 := by
  have hz : (fun p => visitTimeCutoff b c.r c.positive p.time *
      visitQuadratic c (p.velocity 0)) =ᵐ[
        visitOutgoingPiece hlam hLam A c J s T P n] 0 := by
    filter_upwards [visitQuadratic_ae_zero_outgoing hlam hLam A c J s T P n] with p hp
    rw [hp, mul_zero]
    rfl
  rw [integral_congr_ae hz]
  simp

/-! # The localized quadratic and its operator vanish off the same short time window -/

/-! # Entrance counting and operator integration in the actual short time window -/

/-- The actual localized Green operator is controlled by occupation only in its short window. -/
theorem visitTimeQuadratic_activeGreen_integral_bound : ∃ D, 0 ≤ D ∧
    ∀ lam Lam hlam hLam (A : SmoothAutonomous lam Lam)
      c J s T b mu
      (_hmuFinite : IsFiniteMeasure mu),
      let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu;
      -(∫ p, forwardScalarOperator A.a
        (fun q => visitTimeCutoff b c.r c.positive q.time *
          visitQuadratic c (q.velocity 0)) p ∂G) ≤
        (9 * D / 16 + 2 * Lam) *
          (G {p | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}).toReal := by
  obtain ⟨D, hD, hd⟩ := visitTimeQuadratic_uniform_operator_bound
  refine ⟨D, hD, ?_⟩
  intro lam Lam hlam hLam A c J s T b mu hmuFinite
  let := hmuFinite
  let G := visitUnionGreenKernel hlam hLam A (visitActiveUnion c J) s T ∘ₘ mu
  let f := forwardScalarOperator A.a
    (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0))
  let W := {p : Point | p.time ∈ Icc (b - c.r ^ 2) (b + 2 * c.r ^ 2)}
  have hW : MeasurableSet W := isClosed_Icc.measurableSet.preimage continuous_time.measurable
  have hi := integral_mono_ae
    (visitTimeQuadratic_operator_integrable_activeGreenMixture
      hlam hLam A c J s T b mu).neg
    ((integrable_const (9 * D / 16 + 2 * Lam)).indicator hW) (by
      filter_upwards [visitActiveGreenMixture_ae_closedActive hlam hLam A c J s T mu]
        with p hp
      change -f p ≤ W.indicator (fun _ => 9 * D / 16 + 2 * Lam) p
      by_cases ht : p ∈ W
      · rw [indicator_of_mem ht]
        exact (neg_le_abs _).trans (hd c b lam Lam hlam A p hp)
      · have hz : f p = 0 := (show visitTimeCutoff b c.r c.positive p.time * visitQuadratic c (p.velocity 0) = 0 ∧ forwardScalarOperator A.a (fun q => visitTimeCutoff b c.r c.positive q.time * visitQuadratic c (q.velocity 0)) p = 0 from by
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
              simp).2
        rw [indicator_of_notMem ht, hz]
        exact neg_zero.le)
  change (∫ p, -f p ∂G) ≤ _ at hi
  rw [integral_neg, integral_indicator hW, integral_const] at hi
  change _ ≤ (9 * D / 16 + 2 * Lam) * (G W).toReal
  simpa [smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hi

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
