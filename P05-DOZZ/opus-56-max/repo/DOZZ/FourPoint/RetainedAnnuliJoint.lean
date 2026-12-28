module

public import DOZZ.GFFStructure.CirclePotential
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.FieldGaussianCommonScalar
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.GMC.FieldChaosMultiNegativePower
public import DOZZ.GMC.FiniteGaussianProduct
public import DOZZ.GMC.FieldChaosNegativePower
public import DOZZ.GMC.SharpMoments.ReverseJensen
public import DOZZ.Brownian.Lateral.CutoffLaw
public import DOZZ.GMC.Moments.WeightedCutoffSubunit
public import DOZZ.GMC.SharpMoments.BallScaling
public import DOZZ.GMC.SharpMoments.ArbitraryCenter
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.SharpMoments.PaleyZygmund
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.GMC.SharpMoments.LaplaceTail
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.GmcRootedMeasure

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal Real Distributions

namespace DOZZ.Proofs

/-- The truncated logarithmic potential `-log max(ρ, |v|)`. -/
def bpzTruncLog (r : ℝ) (v : ℂ) : ℝ := -Real.log (max (Real.exp (-r)) ‖v‖)

/-- The logarithmic part `Λ_r` of the circle-average covariance. -/
def bpzLam (r : ℝ) (w : ℂ) : ℝ := ∫ a, bpzTruncLog r a ∂circleMeasure w r

/-- The circle average `h_r` of `log |·|₊`. -/
def bpzPin (r : ℝ) (x : ℂ) : ℝ := ∫ a, Real.log (normPlus a) ∂circleMeasure x r

variable {Ω κ : Type*} (r : ℝ) {S : Type*} [MeasurableSpace Ω] (u : ℂ) [Fintype κ] (x : ℂ)
  [MeasurableSpace S] (P : Measure Ω) (v : ℂ) {w : ℂ} (ρ : ℝ) (Φ : Ω → S → ℝ) {a : ℝ}
  (ν : Measure S) {σ : ℝ} (A : Set S) (hA : MeasurableSet A) (hΦ : IsCenteredGaussianField P Φ)
  {f : ℂ → ℝ} {d : ℝ} (γ : ℝ) {b : ℝ} (hw : w ≠ 0) {C : ℝ} (hf : Measurable f)
  (hsep : ρ + σ + d ≤ ‖u - v‖) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)

theorem measurable_bpzTruncLog : Measurable (bpzTruncLog r) := by
  unfold bpzTruncLog
  fun_prop

theorem continuous_bpzTruncLog : Continuous (bpzTruncLog r) := (Real.continuousOn_log.comp_continuous (continuous_const.max continuous_norm)
                                                                   fun v => (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne').neg

include hf in
/-- The circle integral is the average over the parameter interval. -/
theorem bpz_integral_circleMeasure_eq (c : ℂ) :
     ∫ a, f a ∂circleMeasure c r  =
      (2 * π)⁻¹ * ∫ θ in 0..2 * π, f (circleMap c (Real.exp (-r)) θ) := by
  simp [integral_circleMeasure_eq_circleAverage c r hf, Real.circleAverage_def]

/-- The kernel `Λ_r` as an average over the parameter interval. -/
theorem bpzLam_eq_interval :
    bpzLam r w = (2 * π)⁻¹ *
      ∫ θ in 0..2 * π, bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) := by
  rw [bpzLam, bpz_integral_circleMeasure_eq r (measurable_bpzTruncLog r) w]
  rfl

include hf in
/-- Translating the averaging circle translates the argument. -/
theorem bpz_integral_circleMeasure_sub :
     ∫ a, f (a - u) ∂circleMeasure x r  = ∫ a, f a ∂circleMeasure (x - u) r := by
  rw [bpz_integral_circleMeasure_eq  r (by fun_prop) x,
    bpz_integral_circleMeasure_eq (f := f) r hf _]
  congr 2
  funext θ
  congr 1
  simp only [circleMap]
  ring

/-- The kernel `Λ_r` is even. -/
theorem bpzLam_neg (r : ℝ) (w : ℂ) : bpzLam r (-w) = bpzLam r w := by
  rw [bpzLam_eq_interval, bpzLam_eq_interval]
  congr 1
  set g : ℝ → ℝ := fun θ => bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I))
  simp_rw [show ∀ θ : ℝ, bpzTruncLog r (-w + Real.exp (-r) * Complex.exp (θ * Complex.I)) =
      g _ by
      intro θ
      simp only [g, bpzTruncLog]
      congr 3
      rw [← norm_neg]
      congr 1
      rw [show ((θ + π : ℝ) : ℂ) * Complex.I = θ * Complex.I + π * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring]
  rw [intervalIntegral.integral_comp_add_right g π]
  have h := (show Function.Periodic g _ by
      intro θ
      simp only [g]
      congr 2
      rw [show ((θ + 2 * π : ℝ) : ℂ) * Complex.I = θ * Complex.I + 2 * π * Complex.I by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]).intervalIntegral_add_eq π 0
  grind

theorem bpzTruncLog_le : bpzTruncLog r v ≤ r := by
  unfold bpzTruncLog
  have h := Real.log_le_log (Real.exp_pos _) (le_max_left (Real.exp (-r)) ‖v‖)
  grind [Real.log_exp]

/-- The truncated potential is `e^r`-Lipschitz. -/
theorem abs_bpzTruncLog_sub_le {v' : ℂ} :
    |bpzTruncLog r v - bpzTruncLog r v'| ≤ Real.exp r * ‖v - v'‖ := by
  unfold bpzTruncLog
  have hρ : 0 < Real.exp (-r) := Real.exp_pos _
  have h := CirclePotential.abs_log_sub_log_le hρ (le_max_left _ ‖v‖) (le_max_left _ ‖v'‖)
  have hmax : |max (Real.exp (-r)) ‖v‖ - max (Real.exp (-r)) ‖v'‖| ≤ ‖v - v'‖ :=
    by rw [max_comm _ _, max_comm _ ‖v'‖]
       exact (abs_max_sub_max_le_abs ..).trans (abs_norm_sub_norm_le ..)
  rw [show -Real.log _ - -Real.log _ =
    -(Real.log _ - Real.log (max (Real.exp (-r)) ‖v'‖)) by ring,
    abs_neg]
  calc _ ≤ ‖v - v'‖ / Real.exp (-r) := h.trans (by gcongr)
    _ = Real.exp r * ‖v - v'‖ := by
        simp [Real.exp_neg, mul_comm]

/-- The inner circle integral of the equator kernel. -/
theorem bpz_integral_gffKernel_circle {a : ℂ} :
     ∫ b, gffKernel a b ∂circleMeasure u r  =
      bpzTruncLog r (a - u) + Real.log (normPlus a) + bpzPin r u := by
  let _ := circleMeasure_isProbability u r
  have h1 : Integrable (fun b  => -Real.log ‖a - b‖) (circleMeasure u r) := by
    have := integrable_log_norm_sub_circleMeasure u r a
    refine this.neg.congr (Filter.Eventually.of_forall fun b => ?_)
    simp [norm_sub_rev ..]
  have h2 : Integrable (fun _ : ℂ => Real.log (normPlus a)) (circleMeasure u r) :=
    integrable_const _
  have h3 := integrable_log_normPlus_circleMeasure u r
  have h12 : Integrable (fun b : ℂ => _ + Real.log _)
      _ := h1.add h2
  have hsplit : (gffKernel a) =
      fun b => _ + _ := rfl
  rw [hsplit, integral_add h12 h3, integral_add h1 h2, integral_neg,
    integral_log_norm_rev_sub_circleMeasure .., integral_const, probReal_univ, one_smul]
  grind [bpzTruncLog, bpzPin, norm_sub_rev]

/-- Away from the diagonal the kernel is exactly `-log |w|`. -/
theorem bpzLam_eq_neg_log (hw : 2 * Real.exp (-r) ≤ ‖w‖) :
    bpzLam r w = -Real.log ‖w‖ := by
  have hρ : 0 < Real.exp (-r) := Real.exp_pos _
  have hae :  bpzTruncLog r  =ᵐ[circleMeasure w r] fun a => -Real.log ‖a - 0‖ := by
    filter_upwards [ae_mem_sphere_circleMeasure ..] with a ha
    grind [bpzTruncLog, Metric.mem_sphere, dist_eq_norm, norm_sub_norm_le, norm_sub_rev, sub_zero]
  rw [bpzLam, integral_congr_ae hae, integral_neg, integral_log_norm_sub_circleMeasure,
    sub_zero, max_eq_right (by linarith)]

/-- The kernel `Λ_r` is `e^r`-Lipschitz. -/
theorem abs_bpzLam_sub_le (w' : ℂ) :
    |bpzLam r w - bpzLam r w'| ≤ Real.exp r * ‖w - w'‖ := by
  rw [bpzLam_eq_interval, bpzLam_eq_interval, ← mul_sub,
    ← intervalIntegral.integral_sub]
  rotate_left
  · exact ((continuous_bpzTruncLog r).comp (by fun_prop)).intervalIntegrable _ _
  · exact ((continuous_bpzTruncLog r).comp (by fun_prop)).intervalIntegrable _ _
  have hpi : 0 < 2 * π := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  have hb : ∀ θ ∈ Set.uIoc 0 (2 * π),
      ‖bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) -
        bpzTruncLog r (w' + Real.exp (-r) * Complex.exp (θ * Complex.I))‖ ≤
        Real.exp r * ‖w - w'‖ := by
    intro θ _
    rw [Real.norm_eq_abs]
    refine (abs_bpzTruncLog_sub_le ..).trans (le_of_eq ?_)
    simp
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi] at hint
  calc _
      ≤ (2 * π)⁻¹ * (Real.exp r * ‖w - w'‖ * (2 * π)) := by gcongr
    _ = _ := by field_simp

/-- The derivative of the truncated potential off its truncation circle. -/
def bpzTruncLogDeriv (r : ℝ) (v : ℂ) : ℂ →L[ℝ] ℝ :=
  if Real.exp (-r) < ‖v‖ then (-(‖v‖ ^ 2)⁻¹) • innerSL ℝ v else 0

theorem hasFDerivAt_neg_log_norm (hv : v ≠ 0) :
    HasFDerivAt (fun x  => -Real.log ‖x‖) ((-(‖v‖ ^ 2)⁻¹) • innerSL ℝ v) v := by
  have hlog := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.log (by positivity)).const_mul (-(1 / 2))
  rw [show (fun x  => -(1 / 2) * Real.log _) = fun x => -Real.log ‖x‖ by simp] at hlog
  convert hlog using 1
  ext h
  grind [smul_eq_mul]

theorem hasFDerivAt_bpzTruncLog (hv : ‖v‖ ≠ Real.exp (-r)) :
    HasFDerivAt (bpzTruncLog r) (bpzTruncLogDeriv r v) v := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have hev : bpzTruncLog r =ᶠ[𝓝 v] fun _ => -Real.log (Real.exp (-r)) := by
      filter_upwards [ (continuous_norm.tendsto v).eventually (gt_mem_nhds hlt) ] with x hx
      simp [bpzTruncLog, max_eq_left hx.le]
    rw [show bpzTruncLogDeriv .. = 0 by simp [bpzTruncLogDeriv, not_lt.mpr hlt.le]]
    exact (hasFDerivAt_const ..).congr_of_eventuallyEq hev
  · rw [show bpzTruncLogDeriv r v =  -(‖v‖ ^ 2)⁻¹  • innerSL ℝ v by simp [bpzTruncLogDeriv, hgt]]
    exact (hasFDerivAt_neg_log_norm _ (by intro h; rw [h, norm_zero] at hgt; exact absurd hgt (not_lt.mpr (by positivity)))).congr_of_eventuallyEq (by
        filter_upwards [ (continuous_norm.tendsto v).eventually (lt_mem_nhds hgt) ] with x hx
        simp [bpzTruncLog, max_eq_right hx.le])

theorem norm_bpzTruncLogDeriv_le :
    ‖bpzTruncLogDeriv r v‖ ≤ Real.exp r ∧
      (Real.exp (-r) < ‖v‖ → ‖bpzTruncLogDeriv r v‖ ≤ ‖v‖⁻¹) := by
  unfold bpzTruncLogDeriv
  split_ifs with h
  · have hv  := lt_trans (Real.exp_pos _) h
    rw [show ‖ -(‖v‖ ^ 2)⁻¹  • innerSL ℝ v‖ = ‖v‖⁻¹ by
        rw [norm_smul, innerSL_apply_norm, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs,
          abs_of_pos hv]
        field_simp]
    refine ⟨?_, fun _ => le_rfl⟩
    have := (inv_lt_inv₀ hv (Real.exp_pos _)).mpr h
    grind [Real.exp_neg]
  · simp only [norm_zero]
    exact ⟨by positivity, fun _ => le_of_lt (by linarith)⟩

include hw in
/-- The truncation circle is met at countably many parameter values. -/
theorem countable_bpz_truncation_hits :
    {θ : ℝ | ‖w + ρ * Complex.exp (θ * Complex.I)‖ = ρ}.Countable := by
  set S := {θ  | ‖w + ρ * Complex.exp _‖ = ρ} with hS
  have hwn  := norm_pos_iff.mpr hw
  have hkey (θ : ℝ) : ‖w + ρ * Complex.exp (θ * Complex.I)‖ ^ 2 =
      ‖w‖ ^ 2 + ρ ^ 2 + 2 * ρ * ‖w‖ * Real.cos (θ - Complex.arg w) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Real.cos_sub, Complex.cos_arg hw, Complex.sin_arg]
    simp
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rcases S.eq_empty_or_nonempty with h | ⟨θ₀, hθ₀⟩
  · rw [h]; simp
  · have hθ₀'  := hθ₀
    have hρ : ρ ≠ 0 := by
      intro h0
      simp_all
    have hsub : S ⊆ Set.range (fun k : ℤ => θ₀ + 2 * k * π) ∪
        Set.range  fun k : ℤ => 2 * Complex.arg w - θ₀ + 2 * k * π  := by
      intro θ hθ
      have hθ' : _ = ρ := hθ
      have h1 := hkey θ
      have h2 := hkey θ₀
      rw [hθ'] at h1
      rw [hθ₀'] at h2
      have hc : Real.cos (θ₀ - Complex.arg w) = Real.cos (θ - Complex.arg w) := by
        grind
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hc
      · grind
      grind
    exact ((Set.countable_range _).union (Set.countable_range _)).mono hsub

theorem measurable_bpzTruncLogDeriv : Measurable (bpzTruncLogDeriv r) := by
  refine Measurable.ite (by measurability) ?_ measurable_const
  fun_prop

/-- The derivative of `Λ_r` away from the origin. -/
def bpzLamDeriv (r : ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π,
    bpzTruncLogDeriv r (w + Real.exp (-r) * Complex.exp (θ * Complex.I))

theorem continuous_bpz_circle_param :
    Continuous fun θ : ℝ => w + ρ * Complex.exp (θ * Complex.I) :=
  continuous_const.add (by fun_prop)

include hw

theorem hasFDerivAt_bpzLam :
    HasFDerivAt (bpzLam r) (bpzLamDeriv r w) w := by
  set ρ : ℝ := Real.exp (-r) with hρ
  have hfun : bpzLam r = fun x => (2 * π)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * π, bpzTruncLog r (x + ρ * Complex.exp (θ * Complex.I)) := by
    funext x
    exact bpzLam_eq_interval r
  have hnull : ∀ᵐ θ : ℝ ∂volume,
      ‖w + ρ * Complex.exp (θ * Complex.I)‖ ≠ ρ := by
    have h0 : volume _
        = 0 := (countable_bpz_truncation_hits ρ hw).measure_zero _
    refine ae_iff.mpr ?_
    grind
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := 0) (b := 2 * π) (s := Set.univ) (x₀ := w)
    (F := fun x θ => bpzTruncLog r _)
    (F' := fun θ => bpzTruncLogDeriv r _)
    (bound := fun _ => Real.exp r) Filter.univ_mem
    (Filter.Eventually.of_forall fun x =>
      ((continuous_bpzTruncLog r).comp (continuous_bpz_circle_param (w := x) ρ)).aestronglyMeasurable)
    (((continuous_bpzTruncLog r).comp (continuous_bpz_circle_param (w := w) ρ)).intervalIntegrable _ _)
    ((measurable_bpzTruncLogDeriv r).comp
      (continuous_bpz_circle_param (w := w) ρ).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ => by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      rw [Real.dist_eq, Real.coe_nnabs, abs_of_pos (Real.exp_pos r), dist_eq_norm]
      refine (abs_bpzTruncLog_sub_le ..).trans (le_of_eq ?_)
      simp)
    intervalIntegrable_const
    (by
      filter_upwards [hnull] with θ hθ _
      exact (hasFDerivAt_bpzTruncLog r _ hθ).comp w ((hasFDerivAt_id w).add_const _))
  rw [hfun]
  exact hmain.2.const_mul _

theorem norm_bpzLamDeriv_le : ‖bpzLamDeriv r w‖ ≤ 2 / ‖w‖ := by
  set ρ : ℝ := Real.exp (-r) with hρdef
  have hρ : 0 < ρ := Real.exp_pos _
  have hpt (θ : ℝ) : ‖bpzTruncLogDeriv r (w + ρ * Complex.exp (θ * Complex.I))‖ ≤ 2 / ‖w‖ := by
    set v := w + ρ * Complex.exp _
    obtain ⟨hb1, hb2⟩ := norm_bpzTruncLogDeriv_le r v
    have hvw : ‖w‖ - ρ ≤ ‖v‖ := by
      have h1 := norm_sub_norm_le w (-(ρ * Complex.exp (θ * Complex.I)))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h1
      linarith
    by_cases hv : ρ < ‖v‖
    · rcases le_or_gt (2 * ρ) ‖w‖ with h2 | h2
      · refine (hb2 hv).trans ?_
        have hv2 : ‖w‖ / 2 ≤ ‖v‖ := by linarith
        rw [div_eq_mul_inv, ← one_div]
        exact (one_div_le_one_div_of_le (by positivity) hv2).trans_eq (by field_simp)
      · refine hb1.trans ?_
        have : Real.exp r = ρ⁻¹ := by simp [hρdef, Real.exp_neg]
        rw [this, le_div_iff₀ (norm_pos_iff.mpr hw)]
        calc _ ≤ ρ⁻¹ * (2 * ρ) := by gcongr
          _ = 2 := by field_simp
    · have hv' : ¬ Real.exp _ < _ := hv
      have : bpzTruncLogDeriv r v = 0 := by
        simp [bpzTruncLogDeriv, hv']
      rw [this, norm_zero]
      positivity
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) fun θ (_ : θ ∈ Set.uIoc 0 _) => hpt θ
  rw [sub_zero, abs_of_pos (by positivity)] at hint
  unfold bpzLamDeriv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc _ ≤ (2 * π)⁻¹ * (2 / ‖w‖ * (2 * π)) := by gcongr
    _ = _ := by field_simp

omit hw

/-- Away from the diagonal the derivative is that of `-log |w|`. -/
theorem bpzLamDeriv_eq_of_far (hw : 2 * Real.exp (-r) < ‖w‖) :
    bpzLamDeriv r w =  -(‖w‖ ^ 2)⁻¹  • innerSL ℝ w := by
  have hw0 : w ≠ 0 := by
    grind [norm_zero, Real.exp_pos]
  exact (hasFDerivAt_bpzLam r hw0).unique
    ((hasFDerivAt_neg_log_norm _ hw0).congr_of_eventuallyEq (by
      filter_upwards [ (continuous_norm.tendsto w).eventually (lt_mem_nhds hw) ] with x hx
      exact bpzLam_eq_neg_log r hx.le))

/-- The pinning average is within `e^{-r}` of `log |x|₊`. -/
theorem abs_bpzPin_sub_le :
    |bpzPin r x - Real.log (normPlus x)| ≤ Real.exp (-r) := by
  let _ := circleMeasure_isProbability x r
  have hint := integrable_log_normPlus_circleMeasure x r
  have hconst : Integrable (fun _ : ℂ => Real.log (normPlus x)) (circleMeasure x r) :=
    integrable_const _
  rw [show bpzPin r x - Real.log _ =
      ∫ a, (Real.log _ - Real.log _) ∂circleMeasure x r by
      rw [integral_sub hint hconst, integral_const, probReal_univ, one_smul]
      rfl]
  exact (abs_integral_le_integral_abs.trans (by
apply integral_mono_ae (by fun_prop) (integrable_const _)
filter_upwards [ae_mem_sphere_circleMeasure ..] with a ha
rw [Metric.mem_sphere, dist_eq_norm] at ha
exact (CirclePotential.abs_log_normPlus_sub_le ..).trans ha.le)).trans_eq (by simp)

/-- Integration of an affine exponential against one independent standard Gaussian. -/
theorem lintegral_gaussian_exp :
     ∫⁻ z , ENNReal.ofReal (Real.exp (a * z - b)) ∂gaussianReal 0 1  =
      ENNReal.ofReal (Real.exp (a ^ 2 / 2 - b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (by
      simp_rw [sub_eq_add_neg, Real.exp_add]
      exact (integrable_exp_mul_gaussianReal a).mul_const _)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), show (fun z  => Real.exp _) =
      fun z => Real.exp (-b) * Real.exp (a * z) by
      funext z
      rw [← Real.exp_add]
      ring_nf, integral_const_mul, show  ∫ z , Real.exp _ ∂gaussianReal ..  = Real.exp (a ^ 2 / 2) by
      change mgf id _ a = _
      rw [mgf_id_gaussianReal]
      simp, ← Real.exp_add]
  ring_nf

/-- Pointwise product of Wick factors with possibly different scalar loadings. -/
theorem wick_scalar_product (z : ℝ) (c p : κ → ℝ) :
     ∏ k,  ENNReal.ofReal (Real.exp (γ * c k * z - γ ^ 2 * c k ^ 2 / 2))  ^ p k  =
      ENNReal.ofReal (Real.exp
        (γ * (∑ k, p k * c k) * z - γ ^ 2 / 2 * ∑ k, p k * c k ^ 2)) := by
  classical
  simp_rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  calc
    _ =
        ∑ k, ( γ * z  * (p k * c k) -  γ ^ 2 / 2  * (p k * c k ^ 2)) := by
      grind
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

/-- A common independent Gaussian factors a product of arbitrary retained masses. This
identity preserves all cross terms between the scalar loadings. -/
theorem retained_masses_common_scalar_factor [IsProbabilityMeasure P] (F : κ → Ω → ℝ≥0∞) (hF : ∀ k, AEMeasurable (F k) P) (hfin : ∀ k, ∀ᵐ ω ∂P, F k ω ≠ ⊤) {c p : κ → ℝ} :
     ∫⁻ w , ∏ k,
      (ENNReal.ofReal (Real.exp (γ * c k * w.2 - γ ^ 2 * c k ^ 2 / 2)) * F k w.1) ^ p k
      ∂P.prod (gaussianReal 0 1)  =
      ENNReal.ofReal (Real.exp (γ ^ 2 / 2 *
        ((∑ k, p k * c k) ^ 2 - ∑ k, p k * c k ^ 2))) *
          ∫⁻ ω, ∏ k, F k ω ^ p k ∂P := by
  classical
  let A (ω : Ω) := ∏ k, F k ω ^ p k
  let W (z : ℝ) := ENNReal.ofReal (Real.exp
(γ * (∑ k, p k * c k) * z - γ ^ 2 / 2 * ∑ k, p k * c k ^ 2))
  have hA : AEMeasurable A P := by
    fun_prop
  have hW : Measurable W := by fun_prop
  have he : ∀ᵐ w ∂P.prod (gaussianReal 0 1),
       ∏ k, (ENNReal.ofReal (Real.exp (γ * c k * w.2 - γ ^ 2 * c k ^ 2 / 2)) *
        F k w.1) ^ p k  = A w.1 * W w.2 := by
    filter_upwards [ (measurePreserving_fst  ).quasiMeasurePreserving.ae
            (ae_all_iff.mpr hfin) ] with w hw
    simp_rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (hw _)]
    rw [Finset.prod_mul_distrib, wick_scalar_product]
    ring
  rw [lintegral_congr_ae he, lintegral_prod_mul hA hW.aemeasurable, lintegral_gaussian_exp, show (γ *  ∑ k, p k * c k ) ^ 2 / 2 - γ ^ 2 / 2 *  ∑ k, p k * c k ^ 2  =
      γ ^ 2 / 2 * ((∑ k, p k * c k) ^ 2 - ∑ k, p k * c k ^ 2) by ring]
  ring

include hC in
/-- One common Gaussian constant compares products of negative moments. Its factor involves
the square of the sum of all orders, rather than separate squares for independent blocks. -/
theorem retained_fields_multi_negative_compare {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY] {PX : Measure ΩX} {PY : Measure ΩY} {Φ : ΩX → S → ℝ} {Ψ : ΩY → S → ℝ} (hΦ : IsCenteredGaussianField PX Φ) (hΨ : IsCenteredGaussianField PY Ψ) [IsFiniteMeasure ν] (h : κ → S → ℝ≥0) (hh : ∀ k, Measurable (h k)) (hhb : ∀ k, ∃ c , ∀ x, h k x ≤ c) (q : κ → ℝ) (hq : ∀ k, 0 ≤ q k) (hcov : ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤
         ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY  + C) (hdiag : ∀ᵐ x ∂ν, ∫ ω, Φ ω x ^ 2 ∂PX ≤  ∫ ω, Ψ ω x ^ 2 ∂PY  + C) :
     ∫⁻ ω, ∏ k,  fieldChaosMass PX Φ ν (h k) γ ω  ^ (-q k) ∂PX  ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * ((∑ k, q k) ^ 2 + ∑ k, q k))) *
        ∫⁻ ω, ∏ k,  fieldChaosMass PY Ψ ν (h k) γ ω  ^ (-q k) ∂PY := by
  classical
  let c := Real.sqrt C
  let Ψc : ΩY × ℝ → S → ℝ := fun w x => Ψ w.1 x + c * w.2
  have hc : c ^ 2 = C := Real.sq_sqrt hC
  have hcovc x y :
       ∫ w, Ψc w x * Ψc w y ∂PY.prod (gaussianReal 0 1)  =
         ∫ ω, Ψ ω x * Ψ ω y ∂PY  + C := by
    simpa only [gaussianCovariance, hc] using
      gaussianCovariance_field_independent_common_scalar_add  (Φ := Ψ) hΨ c x y
  have hk := kahane_field_multi_negative_power (PX := PX) (Φ := Φ) (Ψ := Ψc) (q := q) hΦ (independent_common_scalar_add_isCenteredGaussianField (P := PY) (Φ := Ψ) hΨ c) ν h hh hhb γ hq (by simp_all) (by
      simp_all [pow_two])
  change  ∫⁻ ω, ∏ k, _ ^ (-q k) ∂PX  ≤
    ∫⁻ w, ∏ k, _ ^ (-q k)
      ∂_ at hk
  have  := (hΨ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  let F : κ → ΩY → ℝ≥0∞ := fun k => fieldChaosMass PY Ψ ν (h k) γ
  have hident w :
       ∏ k,  fieldChaosMass (PY.prod (gaussianReal 0 1)) Ψc ν (h k) γ w  ^ (-q k)  =
        ∏ k, (ENNReal.ofReal (Real.exp (γ * c * w.2 - γ ^ 2 * c ^ 2 / 2)) * F k w.1) ^ (-q k) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [fieldChaosMass_independent_common_scalar_factor (P := PY) (Φ := Ψ) γ ν hΨ _ c w.1 w.2]
    grind
  rw [lintegral_congr  hident , retained_masses_common_scalar_factor PY γ F (fun k =>
                                      (centeredGaussianField_fieldChaosMass_measurable  Ψ hΨ _ (hh k) ..).aemeasurable) fun k =>
                                        show ∀ᵐ ω ∂PY, fieldChaosMass .. ≠ ⊤ by
     by_cases hν : ν = 0
     · simp [hν, fieldChaosMass]
     · have : Nonempty S := by
         obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hν)
         exact ⟨x⟩
       exact centeredGaussianField_fieldChaosMass_ne_top_ae   hΨ ⟨ν, inferInstance⟩ _ (hh k) (hhb k) γ ] at hk
  have hsum :  ∑ k, -q k * c  = -(∑ k, q k) * c := by
    simp [← Finset.sum_mul]
  have hsum2 :  ∑ k, -q k * c ^ 2  = -(∑ k, q k) * C := by
    simp [hc, ← Finset.sum_mul]
  grind

/-- Two independent versions of a field, chosen according to a spatial partition. -/
def independent_piece_field {Ω S : Type*}
    (Φ : Ω → S → ℝ) (A : Set S) (w : Ω × Ω) (x : S) : ℝ :=
  A.indicator (Φ w.1) x + Aᶜ.indicator (Φ w.2) x

include hΦ

/-- The within-piece covariance is unchanged and the cross-piece covariance is zero. -/
theorem independent_piece_field_covariance (x y : S) :
     ∫ w, independent_piece_field Φ A w x * independent_piece_field Φ A w y
      ∂P.prod P  =
       ∫ ω, A.indicator (Φ ω) x * A.indicator (Φ ω) y ∂P  +
         ∫ ω, Aᶜ.indicator (Φ ω) x * Aᶜ.indicator (Φ ω) y ∂P  := by
  have  := (hΦ.2 0 Fin.elim0).1
  exact gaussianCovariance_prod_add (gluedField_memLp_indicator hΦ ..) (gluedField_memLp_indicator hΦ ..) (gluedField_memLp_indicator hΦ Aᶜ x) (gluedField_memLp_indicator hΦ Aᶜ y) (gluedField_integral_indicator hΦ ..) (gluedField_integral_indicator hΦ ..)

/-- Splitting copies across a partition keeps every diagonal variance. -/
theorem independent_piece_field_variance (x : S) :
     ∫ w, independent_piece_field Φ A w x ^ 2 ∂P.prod P  =
      ∫ ω, Φ ω x ^ 2 ∂P := by
  simp only [pow_two]
  rw [independent_piece_field_covariance P Φ A hΦ ..]
  by_cases hx : x ∈ A
  · simp_all
  simp_all

include hC hA ha hb in
/-- A bounded cross-piece covariance gives an upper product bound by independent masses.
The within-piece laws and the common scalar factor appear explicitly. -/
theorem two_retained_blocks_inverse_compare [IsFiniteMeasure ν] (h₀ h₁ : S → ℝ≥0) (hm₀ : Measurable h₀) (hm₁ : Measurable h₁) (hb₀ : ∃ c , ∀ x, h₀ x ≤ c) (hb₁ : ∃ c , ∀ x, h₁ x ≤ c) (hs₀ : ∀ x, x ∉ A → h₀ x = 0) (hs₁ : ∀ x, x ∈ A → h₁ x = 0) (hcross : ∀ᵐ xy ∂ν.prod ν,
      (xy.1 ∈ A ↔ xy.2 ∉ A) →  ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂P  ≤ C) :
     ∫⁻ ω,  fieldChaosMass P Φ ν h₀ γ ω  ^ (-a) *
       fieldChaosMass P Φ ν h₁ γ ω  ^ (-b) ∂P  ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 * C / 2 * ((a + b) ^ 2 + a + b))) *
        (∫⁻ ω,  fieldChaosMass P Φ ν h₀ γ ω  ^ (-a) ∂P) *
           ∫⁻ ω,  fieldChaosMass P Φ ν h₁ γ ω  ^ (-b) ∂P  := by
  classical
  have  := (hΦ.2 0  Fin.elim0 ).1
  let Ψ := independent_piece_field Φ A
  have hk := retained_fields_multi_negative_compare ν γ hC hΦ (show IsCenteredGaussianField (P.prod P) (independent_piece_field Φ A) by
      refine ⟨((hΦ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).indicator (measurable_snd hA)).add ((hΦ.1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).indicator (measurable_snd hA.compl)), ?_⟩
      · intro n x
        have h := isCenteredJointlyGaussian_prod_add (centeredJointlyGaussian_coordinate_mul (hΦ.2 n x) fun i => A.indicator (fun _ => (1 : ℝ)) (x i)) (centeredJointlyGaussian_coordinate_mul (hΦ.2 n x) fun i => Aᶜ.indicator (fun _ => (1 : ℝ)) (x i))
        grind [independent_piece_field, gluedField_indicator_eq_mul]) ![h₀, h₁] (by intro k; fin_cases k <;> assumption) (by simp_all) ![a, b] (by simp_all) (by
      filter_upwards [hcross] with xy hxy
      rw [independent_piece_field_covariance P Φ A hΦ xy.1 xy.2]
      by_cases hx : xy.1 ∈ A <;> by_cases hy : xy.2 ∈ A
      · simp_all
      · simp_all
      · simp_all
      simp_all) (by
      filter_upwards [] with x
      rw [independent_piece_field_variance P Φ A hΦ x]
      linarith)
  simp at hk
  rw [show  ∫⁻ w ,  fieldChaosMass _ Ψ ν h₀ ..  ^ (-a) *
       fieldChaosMass _ Ψ ν h₁ ..  ^ (-b) ∂P.prod P  =
        (∫⁻ ω,  fieldChaosMass P Φ ν h₀ ..  ^ (-a) ∂P) *
           ∫⁻ ω,  fieldChaosMass P Φ ν h₁ ..  ^ (-b) ∂P  by
      dsimp only [Ψ]
      simp_rw [show ∀ (γ : ℝ) (w : Ω × Ω), fieldChaosMass _ _ ν h₀ γ w = fieldChaosMass P Φ ν h₀ γ w.1 by
          intro γ w
          apply lintegral_congr
          intro x
          rw [independent_piece_field_variance P Φ A hΦ x]
          by_cases hx : x ∈ A
          · simp_all [independent_piece_field]
          simp_all,
        show ∀ (γ : ℝ) (w : Ω × Ω), fieldChaosMass _ _ ν h₁ γ w = fieldChaosMass P Φ ν h₁ γ w.2 by
          intro γ w
          apply lintegral_congr
          intro x
          rw [independent_piece_field_variance P Φ A hΦ x]
          by_cases hx : x ∈ A
          · simp_all
          simp_all [independent_piece_field]]
      exact lintegral_prod_mul ((centeredGaussianField_fieldChaosMass_measurable Φ hΦ h₀ hm₀ ..).aemeasurable.pow_const _) ((centeredGaussianField_fieldChaosMass_measurable Φ hΦ h₁ hm₁ ..).aemeasurable.pow_const _)] at hk
  grind [mul_assoc]

omit hΦ

/-- Two convergence-in-measure statements share an almost surely convergent subsequence. -/
theorem two_mass_fatou {f₀ f₁ : ℕ → Ω → ℝ} {g₀ g₁ : Ω → ℝ} {p q : ℝ} (hf₀ : TendstoInMeasure P f₀ atTop g₀) (hf₁ : TendstoInMeasure P f₁ atTop g₁) (hmeas : ∀ n, AEMeasurable
      (fun ω =>  ENNReal.ofReal (f₀ n ω)  ^ p *  ENNReal.ofReal (f₁ n ω)  ^ q) P) (hg₀ : ∀ᵐ ω ∂P, 0 < g₀ ω) (hg₁ : ∀ᵐ ω ∂P, 0 < g₁ ω) {R : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hR : Tendsto R atTop (nhds C)) (hbound : ∀ n,
       ∫⁻ ω,  ENNReal.ofReal (f₀ n ω)  ^ p *  ENNReal.ofReal (f₁ n ω)  ^ q ∂P  ≤ R n) :
     ∫⁻ ω,  ENNReal.ofReal (g₀ ω)  ^ p *  ENNReal.ofReal (g₁ ω)  ^ q ∂P  ≤ C := by
  obtain ⟨s, hs, hsub₀⟩ := hf₀.exists_seq_tendsto_ae
  obtain ⟨t, ht, hsub₁⟩ := (hf₁.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  let ns (n : ℕ) := s (t n)
  exact ((lintegral_congr_ae ((show ∀ᵐ ω ∂P, liminf .. =
  ENNReal.ofReal _  ^ p *  ENNReal.ofReal _  ^ q by
 filter_upwards [hsub₀, hsub₁, hg₀, hg₁] with ω h₀ h₁ hg₀ hg₁
 exact (ENNReal.Tendsto.mul (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
(ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h₀.comp ht.tendsto_atTop))) (Or.inr (ENNReal.rpow_ne_top_of_ne_zero (by positivity) ENNReal.ofReal_ne_top)) (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₁)) (Or.inr (ENNReal.rpow_ne_top_of_ne_zero (by positivity) ENNReal.ofReal_ne_top))).liminf_eq).mono fun _ h => h.symm)).trans_le ((lintegral_liminf_le' fun n => hmeas _).trans (Filter.liminf_le_liminf (Eventually.of_forall fun n => hbound _)))).trans_eq (hR.comp (hs.tendsto_atTop.comp ht.tendsto_atTop)).liminf_eq

include hA in
/-- Indicator weights retain exactly the original restricted field mass. -/
theorem fieldChaosMass_indicator {U : Set S} (hAU : A ⊆ U) (ω : Ω) :
    fieldChaosMass P Φ (ν.restrict U) (A.indicator (fun _ => (1 : ℝ≥0))) γ ω =
      fieldChaosMass P Φ (ν.restrict A) (fun _ => 1) γ ω := by
  unfold fieldChaosMass
  rw [show (fun x => ((A.indicator fun _ => (1 : ℝ≥0)) x : ℝ≥0∞) *
      ENNReal.ofReal _) =
      A.indicator  fun x => ENNReal.ofReal
        (Real.exp (γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))  by
      funext x
      by_cases hx : x ∈ A
      · simp_all
      simp_all, lintegral_indicator hA, Measure.restrict_restrict hA,
    inter_eq_left.mpr hAU]
  simp

include hsep

/-- The separation margin of the centers survives throughout the two open disks. -/
theorem retained_disk_separation {y : ℂ} (hx : x ∈ Metric.ball u ρ) (hy : y ∈ Metric.ball v σ) : d ≤ ‖x - y‖ := by
  have hx' : ‖x - u‖ < ρ := by grind [Metric.mem_ball, dist_eq_norm]
  have hy' : ‖y - v‖ < σ := by grind [Metric.mem_ball, dist_eq_norm]
  have hn := (norm_add_le (u - x + (x - y)) (y - v)).trans
    (add_le_add (norm_add_le ..) le_rfl)
  rw [← show u - v =  u - x  + (x - y) + (y - v) by abel, norm_sub_rev u x] at hn
  linarith

include ha hb

/-- The retained-annulus comparison on the supplied chaos: two separated retained disks
have joint inverse moments bounded by their marginal moments and one geometric Gaussian factor.
The radii may shrink; the separation and chart constants precede them. -/
theorem joint_retained_annuli_inverse_bound {X : Ω → Distr} (hX : IsEquatorGFF P X) (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (L : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (hρ8 : ρ ≤ 1 / 8) (hσ8 : σ ≤ 1 / 8) (hL : 0 ≤ L) (hd : 0 < d) (hu : ‖u‖ + ρ ≤ L) (hv : ‖v‖ + σ ≤ L) :
     ∫⁻ ω,  M ω (Metric.ball u ρ)  ^ (-a) *  M ω (Metric.ball v σ)  ^ (-b) ∂P  ≤
      ENNReal.ofReal (Real.exp (γ ^ 2 *
        max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) / 2 *
          ((a + b) ^ 2 + a + b))) *
        gmcMassMoment P M (Metric.ball u ρ) (-a) *
          gmcMassMoment P M (Metric.ball v σ) (-b) := by
  obtain ⟨Xc, hXc, -⟩ := hM.2
  let A := Metric.ball u ρ
  let B := Metric.ball v σ
  let f₀ : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω A).toReal
  let f₁ : ℕ → Ω → ℝ := fun n ω => (regularizedGMC P Xc γ n ω B).toReal
  let g₀ (ω : Ω) := (M ω A).toReal
  let g₁ (ω : Ω) := (M ω B).toReal
  have hcrit : 0 < 4 / γ ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hγ)
  have hp₀ : -a < _ := lt_of_le_of_lt (neg_nonpos.mpr ha) hcrit
  have hp₁ : -b < _ := lt_of_le_of_lt (neg_nonpos.mpr hb) hcrit
  have hma := gmc_ball_moment_lt_top_any_center (P := P) (X := X) (γ := γ) (M := M) hX hγ hγ2 hM _ u ρ hρ hρ8 hp₀
  let R (n : ℕ) := ENNReal.ofReal (Real.exp (γ ^ 2 *
              max 0 (Real.log (1 / d) + gmcCircleChartRemainder L) / 2 * ((a + b) ^ 2 + a + b)))  * gmcMassMoment P (regularizedGMC P Xc γ n) A (-a) *
                    gmcMassMoment P (regularizedGMC P Xc γ n) B (-b)
  have hmeas n : AEMeasurable
      (fun ω =>  ENNReal.ofReal (f₀ n ω)  ^ (-a) *  ENNReal.ofReal (f₁ n ω)  ^ (-b)) P := by
    have hm₀ := measurable_regularizedGMC_apply_toReal (P := P) (X := X) (Xc := Xc) (A := A) hX hXc Metric.isOpen_ball.measurableSet γ n
    have hm₁ := measurable_regularizedGMC_apply_toReal (P := P) (X := X) (Xc := Xc) (A := B) hX hXc Metric.isOpen_ball.measurableSet γ n
    fun_prop
  have hbound n :
       ∫⁻ ω,  ENNReal.ofReal (f₀ n ω)  ^ (-a) *  ENNReal.ofReal (f₁ n ω)  ^ (-b) ∂P  ≤ R n := by
    have he : (fun ω =>  ENNReal.ofReal (f₀ n ω)  ^ (-a) *  ENNReal.ofReal (f₁ n ω)  ^ (-b)) =ᵐ[P]
        fun ω =>  regularizedGMC P Xc γ n ω A  ^ (-a) *  regularizedGMC P Xc γ n ω B  ^ (-b) := by
      filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hω
      simp [f₀, f₁]
    rw [lintegral_congr_ae he]
    classical
    let A := Metric.ball u ρ
    let B := Metric.ball v σ
    let U := A ∪ B
    have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hU  := hA.union hB
    let ν := gmcReferenceMeasure.restrict U
    have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    let h₀ : ℂ → ℝ≥0 := A.indicator fun _ => 1
    let h₁ : ℂ → ℝ≥0 := B.indicator fun _ => 1
    have hbound (D : Set ℂ) : ∃ c , ∀ x, D.indicator (fun _ => (1 : ℝ≥0)) x ≤ c := by
      refine ⟨1, ?_⟩
      intro x
      by_cases hx : x ∈ D
      · simp_all
      simp_all
    let Φ : Ω → ℂ → ℝ := fun ω x => Xc ω x n
    have hk := two_retained_blocks_inverse_compare   P Φ ν A hA (circleAverage_isCenteredGaussianField    hX hXc n) γ (le_max_left _ _) ha hb h₀ h₁ (measurable_const.indicator hA) (measurable_const.indicator hB) (hbound A) (hbound B) (fun x hx => Set.indicator_of_notMem hx _) (by
        intro x hx
        apply Set.indicator_of_notMem
        intro hxB
        have h := retained_disk_separation  (σ := σ) (d := d) u x v ρ hsep hx hxB
        grind [sub_self, norm_zero]) (by
        rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict _ by rw [Measure.prod_restrict]]
        filter_upwards [ae_restrict_mem (hU.prod hU)] with xy hxy
        intro hdifferent
        have hn (x : ℂ) (hx : x ∈ U) : ‖x‖ ≤ L := by
          grind [Metric.mem_ball, dist_eq_norm, norm_add_le, sub_add_cancel]
        apply (show ∀ (hxy : d ≤ ‖xy.1 - xy.2‖), (∫ ω, Xc ω xy.1 n * Xc ω xy.2 n ∂P) ≤ max .. by
            have hx := (hn xy.1 hxy.1)
            have hy := (hn xy.2 hxy.2)
            intro hxy
            have hmax : d ≤ max _ (Real.exp (-n)) := hxy.trans (le_max_left ..)
            have hsum := add_le_add (Real.log_le_log (one_div_pos.mpr (lt_of_lt_of_le hd hmax)) (one_div_le_one_div_of_le hd hmax)) (le_refl (Real.log 3 + 2 * Real.log (1 + L)))
            exact ((circleField_covariance_le_log (P := P) (X := X) (Xc := Xc) (R := L) hX hXc n xy.1 xy.2 hx hy hL (Nat.cast_nonneg n)).trans (by assumption)).trans
              (le_max_right ..))
        by_cases hx : xy.1 ∈ A
        · exact retained_disk_separation    u xy.1 v ρ hsep hx (hxy.2.resolve_left (hdifferent.mp hx))
        · rw [norm_sub_rev]
          exact retained_disk_separation    u xy.2 v ρ hsep (by_contra fun h => hx (hdifferent.mpr h)) (hxy.1.resolve_left hx))
    have hm0 ω : fieldChaosMass P Φ ν h₀ γ ω =
        regularizedGMC P Xc γ n ω A := by
      grind [fieldChaosMass_indicator, regularizedGMC_apply_eq_fieldChaosMass]
    have hm1 ω : fieldChaosMass P Φ ν h₁ γ ω =
        regularizedGMC P Xc γ n ω B := by
      grind [fieldChaosMass_indicator, regularizedGMC_apply_eq_fieldChaosMass]
    simp_rw [hm0, hm1] at hk
    assumption
  have hfatou := two_mass_fatou      P (regularizedGMC_mass_toReal_tendstoInMeasure       hX hγ hγ2 hM hXc Metric.isOpen_ball.measurableSet (ball_subset_closedBall_norm_add u ρ)) (regularizedGMC_mass_toReal_tendstoInMeasure       hX hγ hγ2 hM hXc Metric.isOpen_ball.measurableSet (ball_subset_closedBall_norm_add v σ)) hmeas (by
      filter_upwards [gmc_ball_mass_pos_ae     hX hγ hγ2 hM u ρ hρ] with ω hω
      let _ := hM.1 ω
      grind [ENNReal.toReal_pos, measure_ne_top]) (by
      filter_upwards [gmc_ball_mass_pos_ae     hX hγ hγ2 hM v σ hσ] with ω hω
      let _ := hM.1 ω
      grind [ENNReal.toReal_pos, measure_ne_top]) (ENNReal.Tendsto.mul
           (ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr hma.ne) (gmc_ball_moment_tendsto      hX hγ hγ2 hM ρ hXc hρ hρ8 hp₀ u) (Or.inr ENNReal.ofReal_ne_top))
           (Or.inr (gmc_ball_moment_lt_top_any_center     hX hγ hγ2 hM _ v σ hσ hσ8 hp₁).ne) (gmc_ball_moment_tendsto      hX hγ hγ2 hM σ hXc hσ hσ8 hp₁ v) (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hma.ne))) hbound
  have he : (fun ω =>  ENNReal.ofReal (g₀ ω)  ^ (-a) *  ENNReal.ofReal (g₁ ω)  ^ (-b)) =
      fun ω =>  M ω A  ^ (-a) *  M ω B  ^ (-b) := by
    funext ω
    let _ := hM.1 ω
    simp [g₀, g₁]
  grind

end DOZZ.Proofs
