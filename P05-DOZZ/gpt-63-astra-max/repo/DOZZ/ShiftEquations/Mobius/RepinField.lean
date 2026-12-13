/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CoulombCutoffLimit
public import Mathlib.RingTheory.Complex

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.Set

/-!
# The affine metric defect of the equator kernel

Under an affine map `u ↦ a * u + b` with `a ≠ 0`, the logarithmic singularity of the equator
kernel `gffKernel` rescales by the constant `‖a‖`, while the two pinning terms `log |·|₊` change
by a bounded continuous function of the base point. This file records the resulting additive
decomposition `gffKernel (a y + b) (a y' + b) = gffKernel y y' + d y + d y'` with the affine
metric defect `d`, the boundedness and continuity of `d`, the vanishing of the unit-circle
average of the kernel, and the fact that affine images of circle measures are circle measures.
-/

/-- The affine metric defect `d(y) = log|a y + b|₊ − log|y|₊ − ½ log|a|`. -/
def affineDefect (a b : ℂ) (y : ℂ) : ℝ :=
  Real.log (normPlus (a * y + b)) - Real.log (normPlus y) - Real.log ‖a‖ / 2

/-- The equator kernel changes by the defect at both points under an affine map. -/
theorem gffKernel_affine (a b : ℂ) (ha : a ≠ 0) {y y' : ℂ} (hyy : y ≠ y') :
    gffKernel (a * y + b) (a * y' + b) =
      gffKernel y y' + affineDefect a b y + affineDefect a b y' := by
  unfold gffKernel affineDefect
  conv_lhs => lhs; lhs; rhs; rhs; rhs; equals a * (y - y') => ring
  rw [norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyy))]
  ring

/-- The affine metric defect is continuous. -/
theorem continuous_affineDefect (a b : ℂ) : Continuous (affineDefect a b) := by
  exact ((continuous_log_normPlus.comp (by fun_prop)).sub continuous_log_normPlus).sub continuous_const

namespace AffineKernel

/-- The pinning weight is at most multiplied by `‖c‖ + ‖d‖ + 1` under `z ↦ c z + d`. -/
theorem normPlus_affine_le (c d z : ℂ) :
    normPlus (c * z + d) ≤ (‖c‖ + ‖d‖ + 1) * normPlus z := by
  have hz1 : 1 ≤ normPlus z := le_max_left _ _
  have hz2 : ‖z‖ ≤ normPlus z := le_max_right _ _
  have hc := norm_nonneg c
  have hd := norm_nonneg d
  refine max_le ?_ ?_
  · nlinarith
  · refine le_trans (norm_add_le _ _) ?_
    simp
    nlinarith

/-- Logarithmic form of `normPlus_affine_le`. -/
theorem log_normPlus_affine_le (c d z : ℂ) :
    Real.log (normPlus (c * z + d)) ≤
      Real.log (‖c‖ + ‖d‖ + 1) + Real.log (normPlus z) := by
  have hz : 0 < normPlus z := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hK : 0 < ‖c‖ + ‖d‖ + 1 := by positivity
  rw [← Real.log_mul hK.ne' hz.ne']
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (normPlus_affine_le c d z)

/-- The logarithmic growth constant of `z ↦ c z + d` is nonnegative. -/
theorem log_affine_const_nonneg (c d : ℂ) : 0 ≤ Real.log (‖c‖ + ‖d‖ + 1) :=
  Real.log_nonneg (by bound)

end AffineKernel

/-- The defect is bounded on the whole plane. -/
theorem exists_abs_affineDefect_le (a b : ℂ) (ha : a ≠ 0) :
    ∃ C : ℝ, ∀ y : ℂ, |affineDefect a b y| ≤ C := by
  refine ⟨Real.log (‖a‖ + ‖b‖ + 1) + Real.log (‖a⁻¹‖ + ‖-(a⁻¹ * b)‖ + 1) +
    |Real.log ‖a‖| / 2, fun y => ?_⟩
  have h1 := AffineKernel.log_normPlus_affine_le a b y
  have h2 := AffineKernel.log_normPlus_affine_le a⁻¹ (-(a⁻¹ * b)) (a * y + b)
  conv at h2 => lhs; rhs; rhs; rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]; ring
  have h3 := AffineKernel.log_affine_const_nonneg a b
  have h4 := AffineKernel.log_affine_const_nonneg a⁻¹ (-(a⁻¹ * b))
  have h5 := neg_abs_le (Real.log ‖a‖)
  have h6 := le_abs_self (Real.log ‖a‖)
  unfold affineDefect
  rw [abs_le]
  constructor <;> linarith

/-- The equator kernel has vanishing average over the unit circle (radius `e^0 = 1`). -/
theorem integral_gffKernel_circleMeasure_unit (y : ℂ) :
    ∫ u, gffKernel y u ∂circleMeasure 0 0 = 0 := by
  rw [integral_gffKernel_circleMeasure, integral_log_normPlus_circleMeasure_origin_eq_max]
  simp [normPlus]

namespace AffineKernel

/-- An affine map sends a circle parametrization to a rotated, rescaled circle parametrization. -/
theorem affine_circleMap (a b y : ℂ) (R θ : ℝ) :
    a * circleMap y R θ + b = circleMap (a * y + b) (‖a‖ * R) (θ + Complex.arg a) := by
  simp only [circleMap]
  push_cast
  rw [add_mul, Complex.exp_add]
  linear_combination (-(R * Complex.exp (θ * Complex.I))) * (Complex.norm_mul_exp_arg_mul_I a)

/-- Rotating the parameter of a `2π`-periodic map preserves the pushforward of arclength. -/
theorem map_restrict_Ioc_add_periodic {β : Type*} [MeasurableSpace β] {g : ℝ → β}
    (hg : Measurable g) (hper : Function.Periodic g (2 * Real.pi)) (φ : ℝ) :
    (volume.restrict (Ioc 0 (2 * Real.pi))).map (fun θ => g (θ + φ)) =
      (volume.restrict (Ioc 0 (2 * Real.pi))).map g := by
  have hT := Real.two_pi_pos
  have hgφ : Measurable (fun θ => g (θ + φ)) := hg.comp (measurable_add_const φ)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hgφ hs, Measure.map_apply hg hs, Measure.restrict_apply (hgφ hs),
    Measure.restrict_apply (hg hs)]
  have : VAddInvariantMeasure (AddSubgroup.zmultiples (2 * Real.pi)) ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  conv_lhs => rhs; equals (· + φ) ⁻¹' (g ⁻¹' s ∩ Ioc φ (φ + 2 * Real.pi)) =>
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Ioc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [measure_preimage_add_right]
  have h := (isAddFundamentalDomain_Ioc hT φ).measure_set_eq
    (isAddFundamentalDomain_Ioc hT 0) (hg hs) (by
      intro k
      ext x
      simp only [mem_preimage, hper.map_vadd_zmultiples])
  grind

end AffineKernel

/-- Affine images of circle measures are circle measures. -/
theorem circleMeasure_map_affine (a b : ℂ) (ha : a ≠ 0) (y : ℂ) (r : ℝ) :
    (circleMeasure y r).map (a * · + b) =
      circleMeasure (a * y + b) (r - Real.log ‖a‖) := by
  have hmeas : Measurable (a * · + b) := by fun_prop
  rw [circleMeasure, circleMeasure, Measure.map_smul _ hmeas.aemeasurable,
    Measure.map_map hmeas (measurable_circleMap _ _)]
  conv_rhs => rhs; lhs; rhs; rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr ha)]
  congr 1
  have hcomp : (a * · + b) ∘ circleMap y (Real.exp (-r)) =
      fun θ => circleMap (a * y + b) (‖a‖ * Real.exp (-r)) (θ + Complex.arg a) := by
    funext θ
    exact AffineKernel.affine_circleMap a b y _ θ
  exact hcomp ▸ AffineKernel.map_restrict_Ioc_add_periodic (measurable_circleMap _ _)
    (periodic_circleMap _ _) _

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Metric _root_.Set Topology

/-!
# The potential of the repinning circle

For an affine map `ψ(y) = a y + b`, the field `X ∘ ψ` is repinned by its average `L` over the image
`ψ(S¹)` of the unit circle, the circle of center `b` and radius `|a|`. The covariance of the field
at `x` with `L` is the circle potential
`c(x) = ∫ G(x, u) dσ_{b,|a|}(u)`.
Through `ψ` it is the affine defect plus its unit-circle average: `c(ψ y) = d(y) + κ`, and the
variance of `L` is `2κ`. The potential is Lipschitz and bounded, so its circle averages converge to
it uniformly as the circles shrink.
-/

/-- The potential `c(x) = ∫ G(x,u) dσ_{b,|a|}(u)` of the repinning circle. -/
def repinPotential (a b : ℂ) (x : ℂ) : ℝ :=
  ∫ u, gffKernel x u ∂circleMeasure b (-Real.log ‖a‖)

/-- The unit-circle average `κ` of the affine defect. -/
def repinKappa (a b : ℂ) : ℝ :=
  ∫ u, affineDefect a b u ∂circleMeasure 0 0

/-- The repinning circle is the affine image of the unit circle. -/
theorem circleMeasure_repin (a b : ℂ) (ha : a ≠ 0) :
    circleMeasure b (-Real.log ‖a‖) = (circleMeasure 0 0).map (a * · + b) := by
  simp [circleMeasure_map_affine a b ha 0 0]

/-- The unit circle carries no atoms. -/
theorem circleMeasure_zero_singleton (y : ℂ) : circleMeasure 0 0 {y} = 0 := by
  have hcount : (circleMap 0 (Real.exp (-0)) ⁻¹' {y}).Countable := by
    by_cases hne : (circleMap 0 (Real.exp (-0)) ⁻¹' {y}).Nonempty
    · obtain ⟨θ₀, hθ₀⟩ := hne
      refine (Set.countable_range fun n : ℤ => θ₀ + n * (2 * Real.pi)).mono ?_
      intro θ hθ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, neg_zero, Real.exp_zero,
        circleMap_zero, Complex.ofReal_one, one_mul] at hθ hθ₀
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hθ.trans hθ₀.symm)
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, sub_zero, Complex.add_im, Complex.intCast_re,
        Complex.intCast_im, zero_mul, add_zero, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat] at this
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact hne ▸ Set.countable_empty
  rw [circleMeasure, Measure.smul_apply, Measure.map_apply (measurable_circleMap _ _)
    (measurableSet_singleton y), Measure.restrict_apply' measurableSet_Ioc,
    measure_mono_null Set.inter_subset_left (hcount.measure_zero _), smul_zero]

/-- The unit circle measure is a probability measure. -/
theorem circleMeasure_zero_zero_isProbability : IsProbabilityMeasure (circleMeasure 0 0) :=
  circleMeasure_isProbability 0 0

/-- Almost every point of the unit circle differs from a given point. -/
theorem ae_ne_circleMeasure_zero (y : ℂ) : ∀ᵐ u ∂circleMeasure 0 0, u ≠ y := by
  rw [ae_iff]
  simpa using circleMeasure_zero_singleton y

/-- The affine defect is integrable on every circle. -/
theorem integrable_affineDefect_circleMeasure (a b : ℂ) (ha : a ≠ 0) (x : ℂ) (r : ℝ) :
    Integrable (affineDefect a b) (circleMeasure x r) := by
  have _ := circleMeasure_isProbability x r
  obtain ⟨C, hC⟩ := exists_abs_affineDefect_le a b ha
  exact Integrable.of_bound (continuous_affineDefect a b).aestronglyMeasurable C
    (ae_of_all _ fun y => hC y)

/-- **The repinning potential through the affine map** is the defect plus its unit average. -/
theorem repinPotential_affine (a b : ℂ) (ha : a ≠ 0) (y : ℂ) :
    repinPotential a b (a * y + b) = affineDefect a b y + repinKappa a b := by
  have _ := circleMeasure_zero_zero_isProbability
  have hmeas : Measurable (gffKernel (a * y + b)) :=
    CirclePotential.measurable_gffKernel _
  unfold repinPotential
  rw [circleMeasure_repin a b ha, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  have hae : (fun u => gffKernel (a * y + b) (a * u + b)) =ᵐ[circleMeasure 0 0]
      fun u => gffKernel y u + affineDefect a b y + affineDefect a b u := by
    filter_upwards [ae_ne_circleMeasure_zero y] with u hu
    exact gffKernel_affine a b ha (Ne.symm hu)
  have hG :=
    integrable_gffKernel_circleMeasure 0 y 0
  have hGc : Integrable (gffKernel y · + affineDefect a b y) (circleMeasure 0 0) :=
    hG.add (integrable_const _)
  rw [integral_congr_ae hae, integral_add hGc (integrable_affineDefect_circleMeasure a b ha 0 0),
    integral_add hG (integrable_const _), integral_gffKernel_circleMeasure_unit, integral_const,
    probReal_univ, one_smul, zero_add]
  rfl

/-- The constant part of the repinning potential. -/
def repinConst (a b : ℂ) : ℝ :=
  ∫ w, Real.log (normPlus w) ∂circleMeasure b (-Real.log ‖a‖)

/-- Closed form of the repinning potential. -/
theorem repinPotential_eq (a b : ℂ) (ha : a ≠ 0) (x : ℂ) :
    repinPotential a b x =
      -Real.log (max ‖a‖ ‖b - x‖) + Real.log (normPlus x) + repinConst a b := by
  unfold repinPotential repinConst
  rw [integral_gffKernel_circleMeasure, neg_neg,
    Real.exp_log (norm_pos_iff.mpr ha)]

/-- `log ∘ max m` is `1/m`-Lipschitz. -/
theorem abs_log_max_sub_log_max_le {m p q : ℝ} (hm : 0 < m) :
    |Real.log (max m p) - Real.log (max m q)| ≤ |p - q| / m := by
  have key : ∀ p q : ℝ, max m q ≤ max m p →
      |Real.log (max m p) - Real.log (max m q)| ≤ |p - q| / m := by
    intro p q hle
    have ht : 0 < max m q := lt_of_lt_of_le hm (le_max_left _ _)
    have hs := lt_of_lt_of_le ht hle
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht hle)), ← Real.log_div hs.ne' ht.ne']
    have h2 : max m p / max m q - 1 = (max m p - max m q) / max m q := by
      field_simp
    trans |p - q| / max m q
    · exact le_trans ((Real.log_le_sub_one_of_pos (div_pos hs ht)).trans h2.le) (div_le_div_of_nonneg_right (by
        have := abs_max_sub_max_le_abs p q m
        rw [max_comm, max_comm q m] at this
        exact (le_abs_self _).trans this) ht.le)
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm (le_max_left _ _)
  rcases le_total (max m q) (max m p) with h | h
  · exact key p q h
  · grind

/-- The repinning potential is Lipschitz. -/
theorem abs_repinPotential_sub_le (a b : ℂ) (ha : a ≠ 0) (x x' : ℂ) :
    |repinPotential a b x - repinPotential a b x'| ≤ (‖a‖⁻¹ + 1) * ‖x - x'‖ := by
  have hapos := norm_pos_iff.mpr ha
  simp only [repinPotential_eq a b ha, normPlus]
  trans |‖b - x'‖ - ‖b - x‖| / ‖a‖ + |‖x‖ - ‖x'‖| / 1
  · refine le_trans ?_ (add_le_add (abs_log_max_sub_log_max_le hapos) (abs_log_max_sub_log_max_le (p := ‖x‖) one_pos))
    refine le_of_eq_of_le ?_ (abs_add_le _ _)
    ring_nf
  refine le_of_le_of_eq (b := ‖x - x'‖ / ‖a‖ + ‖x - x'‖ / 1) ?_ ?_
  · exact add_le_add (div_le_div_of_nonneg_right (by
      have := abs_norm_sub_norm_le (b - x') (b - x)
      rwa [show b - x' - (b - x) = x - x' by ring] at this) hapos.le)
      (div_le_div_of_nonneg_right (abs_norm_sub_norm_le x x') one_pos.le)
  field_simp

/-- The repinning potential is continuous. -/
theorem continuous_repinPotential (a b : ℂ) (ha : a ≠ 0) : Continuous (repinPotential a b) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨‖a‖⁻¹ + 1, (by positivity)⟩) fun x x' => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_repinPotential_sub_le a b ha x x'

/-- The repinning potential is bounded. -/
theorem exists_abs_repinPotential_le (a b : ℂ) (ha : a ≠ 0) :
    ∃ C : ℝ, ∀ x : ℂ, |repinPotential a b x| ≤ C := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set K₁ : ℝ := (1 + ‖b‖) / ‖a‖ + 1 with hK₁
  set K₂ : ℝ := ‖a‖ + ‖b‖ + 1 with hK₂
  have hK₁1 : 1 ≤ K₁ := by
    have : 0 ≤ (1 + ‖b‖) / ‖a‖ := by positivity
    linarith
  have hK₂1 : 1 ≤ K₂ := by
    have := norm_nonneg b
    have := norm_nonneg a
    linarith
  refine ⟨Real.log K₁ + Real.log K₂ + |repinConst a b|, fun x => ?_⟩
  rw [repinPotential_eq a b ha]
  set A := max ‖a‖ ‖b - x‖ with hA
  set N := normPlus x with hN
  have hApos : 0 < A := lt_of_lt_of_le hapos (le_max_left _ _)
  have hNpos : 0 < N := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hNA : N ≤ K₁ * A := by
    have hx : ‖x‖ ≤ ‖b - x‖ + ‖b‖ := by
      have := norm_sub_le b (b - x)
      conv at this => lhs; rhs; ring
      linarith
    have h1 : 1 + ‖b‖ ≤ (1 + ‖b‖) / ‖a‖ * A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hapos]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : ‖b - x‖ ≤ A := le_max_right _ _
    rw [hN]
    refine max_le ?_ ?_
    · grind
    · linarith
  have hAN : A ≤ K₂ * N := by
    have h1 : ‖a‖ ≤ (‖a‖ + ‖b‖ + 1) * normPlus x := by
      have : 1 ≤ normPlus x := le_max_left _ _
      nlinarith [norm_nonneg a, norm_nonneg b]
    apply max_le h1
    have hx : ‖x‖ ≤ normPlus x := le_max_right _ _
    have h1x : 1 ≤ normPlus x := le_max_left _ _
    have := norm_sub_le b x
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg x]
  have hl1 := (Real.log_div hNpos.ne' hApos.ne').symm ▸ Real.log_le_log (div_pos hNpos hApos) ((div_le_iff₀ hApos).mpr hNA)
  have hl2 := (Real.log_div hApos.ne' hNpos.ne').symm ▸ Real.log_le_log (div_pos hApos hNpos) ((div_le_iff₀ hNpos).mpr hAN)
  have hK₁0 := Real.log_nonneg hK₁1
  have hK₂0 := Real.log_nonneg hK₂1
  grind

/-- Circle averages of a Lipschitz function are uniformly close to it. -/
theorem abs_integral_circleMeasure_sub_le {g : ℂ → ℝ} {K : ℝ}
    (hg : ∀ u v, |g u - g v| ≤ K * ‖u - v‖) (hcont : Continuous g) (x : ℂ) (r : ℝ) :
    |(∫ u, g u ∂circleMeasure x r) - g x| ≤ K * Real.exp (-r) := by
  have _ := circleMeasure_isProbability x r
  have hint : Integrable g (circleMeasure x r) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (|g x| + K * Real.exp (-r)) ?_
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with u hu
    rw [Real.norm_eq_abs]
    have := hg u x
    rw [hu] at this
    trans |g x| + |g u - g x|
    · refine le_of_eq_of_le ?_ (abs_add_le _ _)
      ring_nf
    linarith
  conv_lhs => rhs; equals ∫ u, (g u - g x) ∂circleMeasure x r =>
    rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  trans ∫ u, |g u - g x| ∂circleMeasure x r
  · rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq (by rfl)
  refine le_of_le_of_eq (b := ∫ _u, K * Real.exp (-r) ∂circleMeasure x r) ?_ ?_
  · refine integral_mono_ae (hint.sub (integrable_const _)).abs (integrable_const _) ?_
    filter_upwards [ae_norm_sub_center_circleMeasure x r] with u hu
    have := hg u x
    rwa [hu] at this
  simp

/-- **Uniform convergence** of the circle averages of the repinning potential. -/
theorem tendstoUniformly_repinPotential (a b : ℂ) (ha : a ≠ 0) :
    TendstoUniformly (fun r x => ∫ u, repinPotential a b u ∂circleMeasure x r)
      (repinPotential a b) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun r => (‖a‖⁻¹ + 1) * Real.exp (-r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (‖a‖⁻¹ + 1))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with r hr x
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (abs_integral_circleMeasure_sub_le
    (abs_repinPotential_sub_le a b ha) (continuous_repinPotential a b ha) x r) hr

/-- **The self-energy of the repinning circle** is `2κ`. -/
theorem repin_selfEnergy (a b : ℂ) (ha : a ≠ 0) :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure b (-Real.log ‖a‖) ∂circleMeasure b (-Real.log ‖a‖) =
      2 * repinKappa a b := by
  have _ := circleMeasure_zero_zero_isProbability
  change ∫ u, repinPotential a b u ∂circleMeasure b (-Real.log ‖a‖) = _
  rw [circleMeasure_repin a b ha, integral_map (by fun_prop) (continuous_repinPotential a b ha).measurable.aestronglyMeasurable]
  simp_rw [repinPotential_affine a b ha]
  rw [integral_add (integrable_affineDefect_circleMeasure a b ha 0 0) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  unfold repinKappa
  ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

/-!
# Affine pushforward of test functions

For `a b : ℂ` the pushforward of a test function `f` by the affine map `y ↦ a y + b`, normalized
by the Jacobian `‖a‖²`, is the test function `x ↦ ‖a‖⁻² f ((x - b) / a)`. It is built as a
continuous linear map `TestFn →L[ℝ] TestFn` through the universal property of the inductive limit
topology: on the space of test functions supported in a compact set `K` it is a continuous linear
map into the test functions supported in the image of `K`, because the `i`-th derivative of the
pushforward is controlled by the `i`-th derivative of `f` with the factor `‖a⁻¹‖ ^ i`. For
`a = 0` the map is `0`. The change of variables `x = a y + b` scales Lebesgue measure on `ℂ` by
`‖a‖²`, which gives the duality identity
`∫ affinePushTestFn a b f * g = ∫ f * (g ∘ (a · + b))` without integrability hypotheses.
-/

/-- The affine homeomorphism `y ↦ a y + b` of the plane, for `a ≠ 0`. -/
def affinePushHomeo (a b : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun y := a * y + b
  invFun x := (x - b) / a
  left_inv y := by field_simp; ring
  right_inv x := by field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine map `y ↦ a y + b` scales Lebesgue measure on the plane by `‖a‖²`, so the pushforward
of `volume` is `‖a‖⁻²` times `volume`. -/
theorem affinePush_map_volume (a b : ℂ) (ha : a ≠ 0) :
    Measure.map (a * · + b) volume =
      ENNReal.ofReal (‖a‖ ^ 2)⁻¹ • volume := by
  have hdet : LinearMap.det (Algebra.lmul ℝ ℂ a) = ‖a‖ ^ 2 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖a‖ ^ 2 := by positivity
  have hcomp : (a * · + b) = (· + b) ∘ (a * ·) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const b) (measurable_const_mul a)]
  conv_lhs => rhs; equals ENNReal.ofReal (‖a‖ ^ 2)⁻¹ • volume =>
    have := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (hdet ▸ hpos.ne')
    rw [hdet, abs_of_nonneg (inv_nonneg.mpr hpos.le)] at this
    exact this
  rw [Measure.map_smul _ (measurable_add_const b).aemeasurable,
    Measure.IsAddRightInvariant.map_add_right_eq_self (μ := volume) b]

/-- Change of variables for the affine map `y ↦ a y + b` on the plane, for every real function. -/
theorem affinePush_integral_comp (a b : ℂ) (ha : a ≠ 0) (G : ℂ → ℝ) :
    ∫ y, G (a * y + b) = (‖a‖ ^ 2)⁻¹ * ∫ x, G x := by
  have h := (affinePushHomeo a b ha).measurableEmbedding.integral_map (μ := volume) G
  have hφ : ⇑(affinePushHomeo a b ha) = (a * · + b) := rfl
  rw [hφ, affinePush_map_volume a b ha, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul] at h
  exact h.symm

/-- The `i`-th derivative of the pushforward `x ↦ ‖a‖⁻² f ((x - b) / a)` of a smooth function is
bounded by `‖a‖⁻² ‖a⁻¹‖ ^ i` times the `i`-th derivative of `f` at the pulled-back point. -/
theorem affinePush_norm_iteratedFDeriv_le (a b : ℂ) {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (i : ℕ)
    (x : ℂ) :
    ‖iteratedFDeriv ℝ i (fun x => (‖a‖ ^ 2)⁻¹ * f ((x - b) / a)) x‖ ≤
      (‖a‖ ^ 2)⁻¹ * ‖a⁻¹‖ ^ i * ‖iteratedFDeriv ℝ i f ((x - b) / a)‖ := by
  set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ a⁻¹ with hL
  have hLapp : ∀ y, L y = y / a := fun y => by simp [hL, div_eq_inv_mul]
  have hfL := hf.comp L.contDiff
  have hdiff : ContDiffAt ℝ i (fun z => (f ∘ L) (z - b)) x :=
    ((hfL.comp (contDiff_id.sub contDiff_const)).contDiffAt).of_le (by exact_mod_cast le_top)
  conv_lhs => rhs; arg 3; equals fun x => (‖a‖ ^ 2)⁻¹ • (f ∘ L) (x - b) =>
    funext x
    simp [hLapp]
  rw [iteratedFDeriv_const_smul_apply' hdiff, iteratedFDeriv_comp_sub,
    L.iteratedFDeriv_comp_right hf (x - b) (i := i) (by exact_mod_cast le_top), norm_smul,
    Real.norm_of_nonneg (by positivity), hLapp]
  trans (‖a‖ ^ 2)⁻¹ * (‖iteratedFDeriv ℝ i f ((x - b) / a)‖ * ∏ _ : Fin i, ‖L‖)
  · gcongr
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  refine le_of_le_of_eq (b := (‖a‖ ^ 2)⁻¹ * (‖iteratedFDeriv ℝ i f ((x - b) / a)‖ * ‖a⁻¹‖ ^ i)) ?_ ?_
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ a⁻¹
  ring

/-- The image of a compact set `K` under the affine map `y ↦ a y + b`, as a compact set. -/
def affinePushCompacts (a b : ℂ) (K : Compacts ℂ) : Compacts ℂ :=
  K.map (fun y : ℂ => a * y + b) (by fun_prop)

/-- The underlying set of `affinePushCompacts a b K` is the image of `K`. -/
theorem affinePushCompacts_coe (a b : ℂ) (K : Compacts ℂ) :
    affinePushCompacts a b K = (a * · + b) '' K :=
  Compacts.coe_map _ _

/-- A point outside the image of `K` has its pullback `(x - b) / a` outside `K`. -/
theorem affinePush_notMem_of_notMem_image (a b : ℂ) (ha : a ≠ 0) (K : Compacts ℂ) {x : ℂ}
    (hx : x ∉ (affinePushCompacts a b K : Set ℂ)) : (x - b) / a ∉ (K : Set ℂ) := by
  intro h
  refine hx ?_
  refine ⟨(x - b) / a, h, ?_⟩
  field_simp
  ring

/-- Pushforward by `y ↦ a y + b` as a continuous linear map from the test functions supported in a
compact set `K` to those supported in the image of `K`. -/
def affinePushSupportedCLM (a b : ℂ) (ha : a ≠ 0) (K : Compacts ℂ) :
    𝓓_{K}(ℂ, ℝ) →L[ℝ] 𝓓_{affinePushCompacts a b K}(ℂ, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun f x => (‖a‖ ^ 2)⁻¹ * f ((x - b) / a))
    (fun f g x => by simp [mul_add])
    (fun c f x => by simp [mul_left_comm])
    (fun f => contDiff_const.mul (f.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)))
    (fun f x hx => by
      have := f.zero_on_compl (affinePush_notMem_of_notMem_image a b ha K hx)
      simp [this])
    (fun i _ => ⟨{i}, (‖a‖ ^ 2)⁻¹ * ‖a⁻¹‖ ^ i, by positivity, fun f x _ => by
      refine (affinePush_norm_iteratedFDeriv_le a b f.contDiff i x).trans ?_
      rw [Finset.sup_singleton]
      gcongr
      exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ⟩)

/-- The pushforward `x ↦ ‖a‖⁻² f ((x - b) / a)` of a test function, as a test function, for
`a ≠ 0`. -/
def affinePushOfNeZero (a b : ℂ) (ha : a ≠ 0) (f : TestFn) : TestFn :=
  ⟨fun x => (‖a‖ ^ 2)⁻¹ * f ((x - b) / a),
    contDiff_const.mul (f.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a)),
    (f.hasCompactSupport.comp_homeomorph (affinePushHomeo a b ha).symm).mul_left,
    fun _ _ => trivial⟩

/-- The pushforward by `y ↦ a y + b`, for `a ≠ 0`, as a continuous linear map of test functions. -/
def affinePushTestFnAux (a b : ℂ) (ha : a ≠ 0) : TestFn →L[ℝ] TestFn :=
  TestFunction.limitCLM ℝ (affinePushOfNeZero a b ha)
    (fun K _ => TestFunction.ofSupportedInCLM ℝ (fun _ _ => trivial) ∘L
      affinePushSupportedCLM a b ha K)
    (fun _ _ _ => by ext x; rfl)

open scoped Classical in
/-- Pushforward of a test function by `y ↦ a y + b`, normalized by the Jacobian:
`(affinePushTestFn a b f) x = ‖a‖⁻² f((x - b)/a)` for `a ≠ 0` (and `0` for `a = 0`). -/
def affinePushTestFn (a b : ℂ) : TestFn →L[ℝ] TestFn :=
  if ha : a = 0 then 0 else affinePushTestFnAux a b ha

/-- Pointwise formula for the pushforward of a test function by `y ↦ a y + b`, for `a ≠ 0`. -/
theorem affinePushTestFn_apply (a b : ℂ) (ha : a ≠ 0) (f : TestFn) (x : ℂ) :
    affinePushTestFn a b f x = (‖a‖ ^ 2)⁻¹ * f ((x - b) / a) := by
  have h : affinePushTestFn a b = affinePushTestFnAux a b ha := dite_eq_right ha
  rw [h]
  rfl

/-- Change of variables: pairing the pushforward with `g` is pairing `f` with `g ∘ (a · + b)`. -/
theorem integral_affinePushTestFn_mul (a b : ℂ) (ha : a ≠ 0) (f : TestFn) (g : ℂ → ℝ) :
    ∫ x, affinePushTestFn a b f x * g x = ∫ y, f y * g (a * y + b) := by
  have hc : (‖a‖ ^ 2)⁻¹ ≠ 0 := by positivity
  have h := affinePush_integral_comp a b ha (fun x => affinePushTestFn a b f x * g x)
  have hy : ∀ y, affinePushTestFn a b f (a * y + b) * g (a * y + b) =
      (‖a‖ ^ 2)⁻¹ * (f y * g (a * y + b)) := fun y => by
    rw [affinePushTestFn_apply a b ha, add_sub_cancel_right, mul_div_cancel_left₀ _ ha, mul_assoc]
  simp_rw [hy, integral_const_mul] at h
  grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Covariances of the repinned field

The affine map `ψ(y) = a y + b` changes the equator kernel by the metric defect `d` of
`AffineKernel`: `G(ψ y, ψ y') = G(y, y') + d(y) + d(y')` off the diagonal. Integrating this identity
against pushed test functions and pushed circles gives the covariance of the pushed tests, the cross
energies of a pushed test with the repinning circle and with a pushed circle, and the double energy
of two pushed circles. The diagonal is Lebesgue-null and circle-measure-null, which is why the
identity is only needed off it; circle measures carry no atoms.
-/

namespace RepinCovariance

/-- Almost every point of a circle differs from a given point. -/
theorem ae_ne_circleMeasure (x : ℂ) (r : ℝ) (y : ℂ) : ∀ᵐ u ∂circleMeasure x r, u ≠ y := by
  /- Circle measures carry no atoms. -/
  have circleMeasure_singleton_eq_zero : circleMeasure x r {y} = 0 := by
    rw [circleMeasure, Measure.smul_apply, Measure.map_apply (measurable_circleMap _ _)
      (measurableSet_singleton y), Measure.restrict_apply' measurableSet_Ioc,
      measure_mono_null Set.inter_subset_left (((Set.countable_singleton y).preimage_circleMap x (Real.exp_pos _).ne').measure_zero _), smul_zero]
  rw [ae_iff]
  simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using
    circleMeasure_singleton_eq_zero

/-- A continuous function is integrable on every circle. -/
theorem integrable_circleMeasure_of_continuous {g : ℂ → ℝ} (hg : Continuous g) (x : ℂ) (r : ℝ) :
    Integrable g (circleMeasure x r) := by
  have _ := circleMeasure_isProbability x r
  obtain ⟨C, hC⟩ :=
    (isCompact_sphere x (Real.exp (-r))).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (by filter_upwards [ae_mem_sphere_circleMeasure x r] with u hu using hC u hu)

/-- A test function is integrable. -/
theorem integrable_testFn (f : TestFn) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

/-- A test function times a continuous function is integrable. -/
theorem integrable_testFn_mul {h : ℂ → ℝ} (hh : Continuous h) (f : TestFn) :
    Integrable (fun y => f y * h y) :=
  (f.continuous.mul hh).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

/-- The potential of an affinely pushed circle at an affine image point. -/
theorem integral_gffKernel_circleMeasure_affine (a b : ℂ) (ha : a ≠ 0) (x y : ℂ) (r : ℝ) :
    ∫ z, gffKernel (a * x + b) z ∂circleMeasure (a * y + b) (r - Real.log ‖a‖) =
      (∫ v, gffKernel x v ∂circleMeasure y r) + affineDefect a b x +
        ∫ v, affineDefect a b v ∂circleMeasure y r := by
  rw [← circleMeasure_map_affine a b ha y r,
    integral_map (by fun_prop) (CirclePotential.measurable_gffKernel _).aestronglyMeasurable]
  /- The circle potential at an affine image point, with the circle left unpushed. -/
  have _ := circleMeasure_isProbability y r
  have hae : (fun v => gffKernel (a * x + b) (a * v + b)) =ᵐ[circleMeasure y r]
      fun v => gffKernel x v + affineDefect a b x + affineDefect a b v := by
    filter_upwards [ae_ne_circleMeasure y r x] with v hv
    exact gffKernel_affine a b ha (Ne.symm hv)
  have hG :=
    integrable_gffKernel_circleMeasure y x r
  have hGc : Integrable (gffKernel x · + affineDefect a b x) (circleMeasure y r) :=
    hG.add (integrable_const _)
  rw [integral_congr_ae hae, integral_add hGc (integrable_affineDefect_circleMeasure a b ha y r),
    integral_add hG (integrable_const _), integral_const, probReal_univ, one_smul]

/-- The potential of a pushed test function at an affine image point. -/
theorem integral_gffKernel_mul_affinePushTestFn (a b : ℂ) (ha : a ≠ 0) (g : TestFn) (z : ℂ) :
    ∫ w, gffKernel (a * z + b) w * affinePushTestFn a b g w =
      (∫ w, gffKernel z w * g w) + affineDefect a b z * (∫ w, g w) +
        ∫ w, g w * affineDefect a b w := by
  have hcomm : ∀ w, gffKernel (a * z + b) w * affinePushTestFn a b g w =
      affinePushTestFn a b g w * gffKernel (a * z + b) w := fun w => mul_comm _ _
  simp_rw [hcomm]
  rw [integral_affinePushTestFn_mul a b ha g (gffKernel (a * z + b))]
  have hae : (fun y => g y * gffKernel (a * z + b) (a * y + b)) =ᵐ[volume]
      fun y => gffKernel z y * g y + affineDefect a b z * g y + g y * affineDefect a b y := by
    filter_upwards [Measure.ae_ne volume z] with y hy
    rw [gffKernel_affine a b ha (Ne.symm hy)]
    ring
  have h1 := integrable_testKernel_section g z
  have h2 : Integrable (affineDefect a b z * g ·) := (integrable_testFn g).const_mul _
  have h3 :=
    integrable_testFn_mul (continuous_affineDefect a b) g
  have h12 : Integrable (fun y => gffKernel z y * g y + affineDefect a b z * g y) := h1.add h2
  rw [integral_congr_ae hae, integral_add h12 h3, integral_add h1 h2, integral_const_mul]

end RepinCovariance

/-- Test covariance of the pushed tests. -/
theorem gffCov_affinePush (a b : ℂ) (ha : a ≠ 0) (f g : TestFn) :
    gffCov (affinePushTestFn a b f) (affinePushTestFn a b g) =
      gffCov f g + (∫ y, f y) * (∫ y, g y * affineDefect a b y) +
        (∫ y, g y) * (∫ y, f y * affineDefect a b y) := by
  rw [gffCov_eq_integral_testKernel,
    gffCov_eq_integral_testKernel,
    integral_affinePushTestFn_mul a b ha f
      (fun z => ∫ w, gffKernel z w * affinePushTestFn a b g w)]
  simp_rw [RepinCovariance.integral_gffKernel_mul_affinePushTestFn a b ha g]
  have h1 :=
    RepinCovariance.integrable_testFn_mul (continuous_testKernelPotential g) f
  have h2 : Integrable (fun y => (∫ w, g w) * (f y * affineDefect a b y)) :=
    (RepinCovariance.integrable_testFn_mul (continuous_affineDefect a b) f).const_mul _
  have h3 : Integrable ((∫ w, g w * affineDefect a b w) * f ·) :=
    (RepinCovariance.integrable_testFn f).const_mul _
  have h12 : Integrable (fun y => f y * (∫ w, gffKernel y w * g w) +
      (∫ w, g w) * (f y * affineDefect a b y)) := h1.add h2
  have e : ∀ y, f y * ((∫ w, gffKernel y w * g w) + affineDefect a b y * (∫ w, g w) +
      ∫ w, g w * affineDefect a b w) = f y * (∫ w, gffKernel y w * g w) +
      (∫ w, g w) * (f y * affineDefect a b y) + (∫ w, g w * affineDefect a b w) * f y :=
    fun y => by ring
  simp_rw [e]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
  ring

/-- Cross energy of a pushed test with the repinning circle. -/
theorem circleCross_repin_affinePush (a b : ℂ) (ha : a ≠ 0) (f : TestFn) :
    circleCross b (-Real.log ‖a‖) (affinePushTestFn a b f) =
      (∫ y, f y * affineDefect a b y) + repinKappa a b * ∫ y, f y := by
  unfold circleCross
  erw [integral_affinePushTestFn_mul a b ha f (repinPotential a b)]
  simp_rw [repinPotential_affine a b ha]
  have e : ∀ y, f y * (affineDefect a b y + repinKappa a b) =
      f y * affineDefect a b y + repinKappa a b * f y := fun y => by ring
  simp_rw [e]
  rw [integral_add (RepinCovariance.integrable_testFn_mul (continuous_affineDefect a b) f) ((RepinCovariance.integrable_testFn f).const_mul _), integral_const_mul]

/-- Cross energy of a pushed test with a pushed circle. -/
theorem circleCross_affinePush (a b : ℂ) (ha : a ≠ 0) (f : TestFn) (y : ℂ) (r : ℝ) :
    circleCross (a * y + b) (r - Real.log ‖a‖) (affinePushTestFn a b f) =
      circleCross y r f + (∫ v, f v * affineDefect a b v) +
        (∫ v, f v) * ∫ u, affineDefect a b u ∂circleMeasure y r := by
  unfold circleCross
  rw [integral_affinePushTestFn_mul a b ha f
    (fun x => ∫ z, gffKernel x z ∂circleMeasure (a * y + b) (r - Real.log ‖a‖))]
  simp_rw [RepinCovariance.integral_gffKernel_circleMeasure_affine a b ha _ y r]
  have h1 : Integrable (fun v => f v * ∫ u, gffKernel v u ∂circleMeasure y r) :=
    RepinCovariance.integrable_testFn_mul (continuous_circleKernelPotential y r) f
  have h2 : Integrable (fun v => f v * affineDefect a b v) :=
    RepinCovariance.integrable_testFn_mul (continuous_affineDefect a b) f
  have h3 : Integrable ((∫ u, affineDefect a b u ∂circleMeasure y r) * f ·) :=
    (RepinCovariance.integrable_testFn f).const_mul _
  have h12 : Integrable (fun v => f v * (∫ u, gffKernel v u ∂circleMeasure y r) +
      f v * affineDefect a b v) := h1.add h2
  have e : ∀ v, f v * ((∫ u, gffKernel v u ∂circleMeasure y r) + affineDefect a b v +
      ∫ u, affineDefect a b u ∂circleMeasure y r) =
      f v * (∫ u, gffKernel v u ∂circleMeasure y r) + f v * affineDefect a b v +
        (∫ u, affineDefect a b u ∂circleMeasure y r) * f v := fun v => by ring
  simp_rw [e]
  rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
  ring

/-- Double circle energy of two pushed circles. -/
theorem circleEnergy_affine (a b : ℂ) (ha : a ≠ 0) (y y' : ℂ) (r r' : ℝ) :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure (a * y' + b) (r' - Real.log ‖a‖)
        ∂circleMeasure (a * y + b) (r - Real.log ‖a‖) =
      (∫ u, ∫ v, gffKernel u v ∂circleMeasure y' r' ∂circleMeasure y r) +
        (∫ u, affineDefect a b u ∂circleMeasure y r) +
        ∫ u, affineDefect a b u ∂circleMeasure y' r' := by
  have _ := circleMeasure_isProbability y r
  rw [← circleMeasure_map_affine a b ha y r,
    integral_map (by fun_prop)
      (continuous_circleKernelPotential (a * y' + b) (r' - Real.log ‖a‖)).aestronglyMeasurable]
  simp_rw [RepinCovariance.integral_gffKernel_circleMeasure_affine a b ha _ y' r']
  have h1 :=
    RepinCovariance.integrable_circleMeasure_of_continuous
      (continuous_circleKernelPotential y' r') y r
  have h2 :=
    integrable_affineDefect_circleMeasure a b ha y r
  have h12 : Integrable (fun u => (∫ v, gffKernel u v ∂circleMeasure y' r') +
      affineDefect a b u) (circleMeasure y r) := h1.add h2
  rw [integral_add h12 (integrable_const _), integral_add h1 h2, integral_const, probReal_univ,
    one_smul]

/-!
# The chaos of the repinned field

For `ψ(y) = a y + b` the regularized chaos of the repinned circle averages
`X̂_r(y) = X_{r - log|a|}(ψ y) - L` is, sample by sample, the pullback through `ψ` of the
regularized chaos of `X` at cutoff `r - log|a|`, tilted by `e^{-γ L - γ² Var L / 2}` and by the
deterministic factor `e^{γ² C_r(x)} w(x)`, where `C_r(x) = E[X_r(x) L]` and
`w(x) = |ψ⁻¹x|₊⁻⁴ / (|x|₊⁻⁴ |a|²)` is the ratio of background densities. As `r → ∞`,
`C_r → c` uniformly (the repinning potential), so the regularized chaoses converge in probability
to the repinned chaos `ψ⁻¹_*(M e^{-γ L - γ² Var L/2 + γ² c} w)`.
-/

/-- The inverse affine map `ψ⁻¹(x) = (x - b)/a`. -/
def affineInv (a b : ℂ) (x : ℂ) : ℂ := (x - b) / a

theorem affineInv_affine (a b : ℂ) (ha : a ≠ 0) (y : ℂ) : affineInv a b (a * y + b) = y := by
  unfold affineInv
  field_simp
  ring

theorem continuous_affineInv (a b : ℂ) : Continuous (affineInv a b) := by
  unfold affineInv
  fun_prop

/-- The ratio of background densities `w(x) = |ψ⁻¹x|₊⁻⁴ / (|x|₊⁻⁴ |a|²)`. -/
def repinWeight (a b : ℂ) (x : ℂ) : ℝ :=
  normPlus (affineInv a b x) ^ (-4 : ℝ) / (normPlus x ^ (-4 : ℝ) * ‖a‖ ^ 2)

theorem normPlus_pos' (x : ℂ) : 0 < normPlus x := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem continuous_normPlus' : Continuous normPlus := by
  unfold normPlus
  fun_prop

theorem repinWeight_pos (a b : ℂ) (ha : a ≠ 0) (x : ℂ) : 0 < repinWeight a b x := by
  unfold repinWeight
  have := normPlus_pos' (affineInv a b x)
  have := normPlus_pos' x
  have : 0 < ‖a‖ := norm_pos_iff.mpr ha
  positivity

theorem continuous_repinWeight (a b : ℂ) (ha : a ≠ 0) : Continuous (repinWeight a b) := ((continuous_normPlus'.comp (continuous_affineInv a b)).rpow_const
    fun x => Or.inl (normPlus_pos' _).ne').div ((continuous_normPlus'.rpow_const fun x => Or.inl (normPlus_pos' x).ne').mul
    continuous_const) fun x => by
    have := normPlus_pos' x
    have : 0 < ‖a‖ := norm_pos_iff.mpr ha
    positivity

/-- The background ratio is bounded. -/
theorem repinWeight_le (a b : ℂ) (ha : a ≠ 0) (x : ℂ) :
    repinWeight a b x ≤ (‖a‖ + ‖b‖ + 1) ^ (4 : ℝ) / ‖a‖ ^ 2 := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hy := normPlus_pos' (affineInv a b x)
  have hx := normPlus_pos' x
  have hcmp : normPlus x ≤ (‖a‖ + ‖b‖ + 1) * normPlus (affineInv a b x) := by
    have := AffineKernel.normPlus_affine_le a b (affineInv a b x)
    have he : a * affineInv a b x + b = x := by unfold affineInv; field_simp; ring
    rwa [he] at this
  unfold repinWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hK : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  have h4 : normPlus x ^ (4 : ℝ) ≤ ((‖a‖ + ‖b‖ + 1) * normPlus (affineInv a b x)) ^ (4 : ℝ) :=
    Real.rpow_le_rpow hx.le hcmp (by norm_num)
  rw [Real.mul_rpow hK.le hy.le] at h4
  field_simp
  linarith

/-- The repinned circle-average process `X̂_r(y) = X_{r - log|a|}(ψ y) - L`. -/
def repinCircle {Ω : Type*} (Xc : Ω → ℂ → ℝ → ℝ) (L : Ω → ℝ) (a b : ℂ) :
    Ω → ℂ → ℝ → ℝ :=
  fun ω y r => Xc ω (a * y + b) (r - Real.log ‖a‖) - L ω

/-- Second moment of a difference of square-integrable variables. -/
theorem integral_sub_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → ℝ}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    ∫ ω, (U ω - V ω) ^ 2 ∂P =
      ∫ ω, U ω ^ 2 ∂P - 2 * ∫ ω, U ω * V ω ∂P + ∫ ω, V ω ^ 2 ∂P := by
  have h1 := hU.integrable_sq
  have h2 : Integrable (fun ω => U ω * V ω) P := hU.integrable_mul hV
  have h3 := hV.integrable_sq
  have h2' : Integrable (fun ω => 2 * U ω * V ω) P :=
    (h2.const_mul 2).congr (ae_of_all _ fun ω => by ring)
  have hA : Integrable (fun ω => U ω ^ 2 - 2 * U ω * V ω) P := h1.sub h2'
  simp_rw [sub_sq]
  rw [integral_add hA h3, integral_sub h1 h2']
  conv_lhs => lhs; rhs; rhs; equals fun ω => 2 * (U ω * V ω) => ring
  rw [integral_const_mul]

/-- A regularized chaos integral as a Lebesgue integral. -/
theorem integral_regularizedGMC_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (Xc : Ω → ℂ → ℝ → ℝ) (γ r : ℝ) (hmeas : Measurable fun p : Ω × ℂ => Xc p.1 p.2 r)
    (ω : Ω) (f : ℂ → ℝ) :
    ∫ x, f x ∂regularizedGMC P Xc γ r ω =
      ∫ x, Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
        normPlus x ^ (-4 : ℝ) * f x := by
  have hsec : Measurable (Xc ω · r) := hmeas.comp (measurable_const.prodMk measurable_id)
  /- The variance profile of a jointly measurable process is measurable. -/
  have hV : Measurable fun x => ∫ ω, (fun ω x => Xc ω x r) ω x ^ 2 ∂P := by
    exact ((hmeas.comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  have hn := continuous_normPlus'.measurable
  unfold regularizedGMC
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (normPlus_pos' x).le _)), smul_eq_mul]

/-- The repinned circle process is jointly measurable. -/
theorem measurable_repinCircle {Ω : Type*} [MeasurableSpace Ω] (Xc : Ω → ℂ → ℝ → ℝ)
    (L : Ω → ℝ) (hmeas : ∀ r, Measurable fun p : Ω × ℂ => Xc p.1 p.2 r) (hL : Measurable L)
    (a b : ℂ) (r : ℝ) : Measurable fun p : Ω × ℂ => repinCircle Xc L a b p.1 p.2 r :=
  ((hmeas (r - Real.log ‖a‖)).comp (measurable_fst.prodMk
    ((measurable_const.mul measurable_snd).add measurable_const))).sub (hL.comp measurable_fst)

/-- **The repinned chaos** `ψ⁻¹_*(M e^{-γ L - γ² V/2 + γ² c} w)`. -/
def repinChaos {Ω : Type*} (M : Ω → Measure ℂ) (L : Ω → ℝ) (a b : ℂ) (γ V : ℝ)
    (ω : Ω) : Measure ℂ :=
  ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (-γ * L ω - γ ^ 2 / 2 * V +
    γ ^ 2 * repinPotential a b x) * repinWeight a b x)).map (affineInv a b)

/-- Integrals against the repinned chaos. -/
theorem integral_repinChaos {Ω : Type*} (M : Ω → Measure ℂ) (L : Ω → ℝ) (a b : ℂ)
    (ha : a ≠ 0) (γ V : ℝ) (ω : Ω) {f : ℂ → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂repinChaos M L a b γ V ω =
      Real.exp (-γ * L ω - γ ^ 2 / 2 * V) *
        ∫ x, f (affineInv a b x) * Real.exp (γ ^ 2 * repinPotential a b x) *
          repinWeight a b x ∂M ω := by
  have hc := continuous_repinPotential a b ha
  have hw := continuous_repinWeight a b ha
  unfold repinChaos
  rw [integral_map (continuous_affineInv a b).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (repinWeight_pos a b ha x).le),
    smul_eq_mul, Real.exp_add]
  ring

/-- The repinned chaos of a finite measure is finite. -/
theorem isFiniteMeasure_repinChaos {Ω : Type*} (M : Ω → Measure ℂ) (L : Ω → ℝ) (a b : ℂ)
    (ha : a ≠ 0) (γ V : ℝ) (ω : Ω) [IsFiniteMeasure (M ω)] :
    IsFiniteMeasure (repinChaos M L a b γ V ω) := by
  obtain ⟨C, hC⟩ := exists_abs_repinPotential_le a b ha
  unfold repinChaos
  have : IsFiniteMeasure ((M ω).withDensity fun x => ENNReal.ofReal (Real.exp (-γ * L ω -
      γ ^ 2 / 2 * V + γ ^ 2 * repinPotential a b x) * repinWeight a b x)) := by
    refine isFiniteMeasure_withDensity_ofReal (HasFiniteIntegral.of_bounded (C :=
      Real.exp (|-γ * L ω - γ ^ 2 / 2 * V| + γ ^ 2 * C) *
        ((‖a‖ + ‖b‖ + 1) ^ (4 : ℝ) / ‖a‖ ^ 2)) (ae_of_all _ fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (repinWeight_pos a b ha x).le)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (repinWeight_le a b ha x)
      (repinWeight_pos a b ha x).le (Real.exp_pos _).le
    have h1 := le_abs_self (-γ * L ω - γ ^ 2 / 2 * V)
    have h2 :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC x)) (sq_nonneg γ)
    linarith
  infer_instance

end DOZZ.Proofs

section

/-!
# The repinned field of an affine map

For `ψ(y) = a y + b` with `a ≠ 0`, let `L` be the average of the equator field over the circle
`ψ(S¹)` (center `b`, radius `|a|`). The repinned field `X̂ = X ∘ ψ - L`, acting on tests by
`X̂(f) = X(ψ_* f) - L ∫ f`, is again an equator GFF, and `X̂_r(y) = X_{r - log|a|}(ψ y) - L` is a
circle-average process for it. All covariances reduce to those of `X` through the kernel identity
`G(ψy, ψy') = G(y,y') + d(y) + d(y')`.
-/

open MeasureTheory _root_.ProbabilityTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The repinned field as a continuous test functional. -/
def repinFieldCLM {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (a b : ℂ) (ω : Ω) :
    TestFn →L[ℝ] ℝ :=
  (distributionToTestCLM (X ω)).comp (affinePushTestFn a b) - L ω • testAreaIntegralCLM

/-- The repinned field `X̂ = X ∘ ψ - L`. -/
def repinField {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (a b : ℂ) : Ω → Distr :=
  repinFieldCLM X L a b

theorem repinField_apply {Ω : Type*} (X : Ω → Distr) (L : Ω → ℝ) (a b : ℂ) (ω : Ω)
    (f : TestFn) :
    repinField X L a b ω f = X ω (affinePushTestFn a b f) - L ω * ∫ z, f z := by
  change (distributionToTestCLM (X ω)) (affinePushTestFn a b f) - L ω * testAreaIntegralCLM f = _
  rw [testAreaIntegralCLM_apply, distributionToTestCLM_apply]

section Covariances

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
  (Xc : Ω → ℂ → ℝ → ℝ)

/-- Centered covariance of two circle averages is their double circle energy. -/
theorem covariance_circleAverage_eq (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (x y : ℂ) (r s : ℝ) :
    cov[(Xc · x r), (Xc · y s); P] =
      ∫ u, ∫ v, gffKernel u v ∂circleMeasure y s ∂circleMeasure x r := by
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  simp [← isCircleAverage_covariance P X hX Xc hXc x y r s, covariance, gaussianCovariance,
    hMean, sub_zero]

/-- A circle average and the unit-circle average are uncorrelated (the equator pin). -/
theorem integral_integral_gffKernel_unit_right (y : ℂ) (r : ℝ) :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure 0 0 ∂circleMeasure y r = 0 := by
  simp_rw [integral_gffKernel_circleMeasure_unit, integral_zero]

/-- The unit-circle average is uncorrelated with every circle average. -/
theorem integral_integral_gffKernel_unit_left (hX : IsEquatorGFF P X)
    (hXc : IsCircleAverage P X Xc) (y : ℂ) (r : ℝ) :
    ∫ u, ∫ v, gffKernel u v ∂circleMeasure y r ∂circleMeasure 0 0 = 0 := by
  rw [← covariance_circleAverage_eq P X Xc hX hXc 0 y 0 r, covariance_comm,
    covariance_circleAverage_eq P X Xc hX hXc y 0 r 0,
    integral_integral_gffKernel_unit_right]

end Covariances

section Repin

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
  (Xc : Ω → ℂ → ℝ → ℝ) (a b : ℂ)

/-- The repinning circle average. -/
local notation "Lr" => fun ω => Xc ω b (-Real.log ‖a‖)

/-- The covariance of the repinning average with a pushed circle average. -/
theorem covariance_repin_circle (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) (y : ℂ) (r : ℝ) :
    cov[Lr, fun ω => Xc ω (a * y + b) (r - Real.log ‖a‖); P] =
      repinKappa a b + ∫ u, affineDefect a b u ∂circleMeasure y r := by
  rw [covariance_circleAverage_eq P X Xc hX hXc]
  have h := circleEnergy_affine a b ha 0 y 0 r
  simp only [mul_zero, zero_add, zero_sub] at h
  rw [h, integral_integral_gffKernel_unit_left P X Xc hX hXc y r, zero_add]
  rfl

/-- **The variance of the repinned field.** -/
theorem variance_repinField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) (f : TestFn) :
    Var[fun ω => repinField X (Lr) a b ω f; P] = gffCov f f := by
  have _ := hX.1
  have hXm := equatorGFF_test_memLp X hX (affinePushTestFn a b f)
  have hLm : MemLp (Lr) 2 P := hXc.2.1 b _
  have hmY : AEMeasurable (fun ω => X ω (affinePushTestFn a b f) -
      (∫ z, f z) * Xc ω b (-Real.log ‖a‖)) P :=
    hXm.aestronglyMeasurable.aemeasurable.sub (hLm.aestronglyMeasurable.aemeasurable.const_mul _)
  conv_lhs => lhs; equals fun ω => X ω (affinePushTestFn a b f) - (∫ z, f z) * Xc ω b (-Real.log ‖a‖) =>
    funext ω
    rw [repinField_apply]
    ring
  rw [← covariance_self hmY,
    covariance_fun_sub_fun_sub hXm (hLm.const_mul _) hXm (hLm.const_mul _),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, equatorGFF_test_covariance X hX,
    covariance_comm (X := fun ω => X ω (affinePushTestFn a b f)),
    circleAverage_test_covariance P X Xc hX hXc b _ (affinePushTestFn a b f),
    covariance_circleAverage_eq P X Xc hX hXc, repin_selfEnergy a b ha,
    gffCov_affinePush a b ha f f, circleCross_repin_affinePush a b ha f]
  ring

/-- **The repinned field is an equator GFF.** -/
theorem isEquatorGFF_repinField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) :
    IsEquatorGFF P (repinField X (Lr) a b) := by
  have _ := hX.1
  have hLmeas : Measurable (Lr) :=
    (hXc.1 (-Real.log ‖a‖)).comp (measurable_id.prodMk measurable_const)
  refine ⟨hX.1, fun f => ⟨?_, ?_⟩⟩
  · simp_rw [repinField_apply]
    exact (hX.2 _).1.sub (hLmeas.mul measurable_const)
  · obtain ⟨-, v, hv⟩ := (equatorGFF_finite_evaluations_with_L_jointly_gaussian P X hX _ (isCircleAverage_isGaussianL2Limit P X hX Xc hXc b (-Real.log ‖a‖))
      (fun _ : Unit => affinePushTestFn a b f)).2.2 (fun i => match i with
      | none => -(∫ z, f z)
      | some _ => 1)
    have hv' : P.map (fun ω => repinField X (Lr) a b ω f) = gaussianReal 0 v := by
      rw [← hv]
      congr 1
      funext ω
      rw [Fintype.sum_option, Fintype.sum_unique, repinField_apply]
      ring
    refine ⟨v, ?_, hv'⟩
    rw [← variance_repinField P X Xc a b hX hXc ha f, ← variance_id_map (by
      simp_rw [repinField_apply]
      exact ((hX.2 _).1.sub (hLmeas.mul measurable_const)).aemeasurable), hv',
      variance_id_gaussianReal]

/-- Covariance of the repinned field with a repinned circle average. -/
theorem covariance_repinField_repinCircle (hX : IsEquatorGFF P X)
    (hXc : IsCircleAverage P X Xc) (ha : a ≠ 0) (g : TestFn) (y : ℂ) (r : ℝ) :
    cov[fun ω => repinField X (Lr) a b ω g, fun ω => repinCircle Xc (Lr) a b ω y r; P] =
      circleCross y r g := by
  have _ := hX.1
  have hXm := equatorGFF_test_memLp X hX (affinePushTestFn a b g)
  have hLm : MemLp (Lr) 2 P := hXc.2.1 b _
  have hY : (fun ω => repinField X (Lr) a b ω g) =
      fun ω => X ω (affinePushTestFn a b g) - (∫ z, g z) * Xc ω b (-Real.log ‖a‖) := by
    funext ω
    rw [repinField_apply]
    ring
  simp [hY, repinCircle]
  rw [covariance_fun_sub_fun_sub hXm (hLm.const_mul _) (hXc.2.1 (a * y + b) (r - Real.log ‖a‖)) hLm,
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_comm (X := fun ω => X ω (affinePushTestFn a b g)),
    circleAverage_test_covariance P X Xc hX hXc _ _ (affinePushTestFn a b g),
    covariance_comm (X := fun ω => X ω (affinePushTestFn a b g)),
    circleAverage_test_covariance P X Xc hX hXc b _ (affinePushTestFn a b g),
    covariance_repin_circle P X Xc a b hX hXc ha y r,
    covariance_circleAverage_eq P X Xc hX hXc, repin_selfEnergy a b ha,
    circleCross_affinePush a b ha g y r, circleCross_repin_affinePush a b ha g]
  ring

/-- Variance of a repinned circle average. -/
theorem variance_repinCircle (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) (y : ℂ) (r : ℝ) :
    Var[fun ω => repinCircle Xc (Lr) a b ω y r; P] = circleSelfEnergy y r := by
  have _ := hX.1
  have hLm : MemLp (Lr) 2 P := hXc.2.1 b _
  have hCm := hXc.2.1 (a * y + b) (r - Real.log ‖a‖)
  have hm : AEMeasurable (fun ω => repinCircle Xc (Lr) a b ω y r) P :=
    (hCm.sub hLm).aestronglyMeasurable.aemeasurable
  rw [← covariance_self hm]
  simp only [repinCircle]
  rw [covariance_fun_sub_fun_sub hCm hLm hCm hLm,
    covariance_comm (X := fun ω => Xc ω (a * y + b) (r - Real.log ‖a‖))
      (Y := fun ω => Xc ω b (-Real.log ‖a‖)),
    covariance_repin_circle P X Xc a b hX hXc ha y r,
    covariance_circleAverage_eq P X Xc hX hXc (a * y + b) (a * y + b),
    covariance_circleAverage_eq P X Xc hX hXc b b,
    repin_selfEnergy a b ha, circleEnergy_affine a b ha y y r r]
  unfold circleSelfEnergy
  ring

/-- **The repinned circle averages are a circle-average process for the repinned field.** -/
theorem isCircleAverage_repinField (hX : IsEquatorGFF P X) (hXc : IsCircleAverage P X Xc)
    (ha : a ≠ 0) :
    IsCircleAverage P (repinField X (Lr) a b) (repinCircle Xc (Lr) a b) := by
  have _ := hX.1
  have hLmeas : Measurable (Lr) :=
    (hXc.1 (-Real.log ‖a‖)).comp (measurable_id.prodMk measurable_const)
  have hLm : MemLp (Lr) 2 P := hXc.2.1 b _
  obtain ⟨_, hMean⟩ := circleAverage_isGaussianProcess P X Xc hX hXc
  refine ⟨fun r => measurable_repinCircle Xc _ hXc.1 hLmeas a b r,
    fun y r => (hXc.2.1 _ _).sub hLm, fun y r f hf => ?_⟩
  -- the L² distance is the energy gap
  have hFm : ∀ g : TestFn, MemLp (fun ω => repinField X (Lr) a b ω g) 2 P := fun g => by
    simp_rw [repinField_apply]
    exact (equatorGFF_test_memLp X hX _).sub (hLm.mul_const _)
  have hCm : MemLp (fun ω => repinCircle Xc (Lr) a b ω y r) 2 P := (hXc.2.1 _ _).sub hLm
  have hgap : ∀ g : TestFn,
      ∫ ω, (repinField X (Lr) a b ω g - repinCircle Xc (Lr) a b ω y r) ^ 2 ∂P =
        circleEnergyGap y r g := by
    intro g
    have hmean : ∫ ω, (repinField X (Lr) a b ω g - repinCircle Xc (Lr) a b ω y r) ∂P = 0 := by
      simp only [repinField_apply, repinCircle]
      have i1 : Integrable (X · (affinePushTestFn a b g)) P :=
        (equatorGFF_test_memLp X hX _).integrable one_le_two
      have i2 : Integrable (Xc · b (-Real.log ‖a‖) * ∫ z, g z) P :=
        (hLm.integrable one_le_two).mul_const _
      have i3 : Integrable (Xc · (a * y + b) (r - Real.log ‖a‖)) P :=
        (hXc.2.1 _ _).integrable one_le_two
      have i4 : Integrable (Xc · b (-Real.log ‖a‖)) P := hLm.integrable one_le_two
      have i12 : Integrable (fun ω => X ω (affinePushTestFn a b g) -
          Xc ω b (-Real.log ‖a‖) * ∫ z, g z) P := i1.sub i2
      have i34 : Integrable (fun ω => Xc ω (a * y + b) (r - Real.log ‖a‖) -
          Xc ω b (-Real.log ‖a‖)) P := i3.sub i4
      rw [integral_sub i12 i34, integral_sub i1 i2, integral_sub i3 i4,
        integral_mul_const, equatorGFF_test_integral X hX, hMean, hMean]
      ring
    have hm : AEMeasurable (fun ω => repinField X (Lr) a b ω g -
        repinCircle Xc (Lr) a b ω y r) P := ((hFm g).sub hCm).aestronglyMeasurable.aemeasurable
    rw [← variance_of_integral_eq_zero hm hmean, ← covariance_self hm,
      covariance_fun_sub_fun_sub (hFm g) hCm (hFm g) hCm,
      covariance_self (hFm g).aestronglyMeasurable.aemeasurable,
      covariance_self hCm.aestronglyMeasurable.aemeasurable,
      covariance_comm (X := fun ω => repinCircle Xc (Lr) a b ω y r),
      variance_repinField P X Xc a b hX hXc ha g,
      covariance_repinField_repinCircle P X Xc a b hX hXc ha g y r,
      variance_repinCircle P X Xc a b hX hXc ha y r]
    unfold circleEnergyGap
    ring
  have hnorm : ∀ n, eLpNorm (fun ω => repinField X (Lr) a b ω (f n) -
      repinCircle Xc (Lr) a b ω y r) 2 P =
        ENNReal.ofReal (circleEnergyGap y r (f n) ^ (1 / 2 : ℝ)) := by
    intro n
    have hW : MemLp (fun ω => repinField X (Lr) a b ω (f n) -
        repinCircle Xc (Lr) a b ω y r) 2 P := (hFm (f n)).sub hCm
    rw [hW.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ← hgap (f n)]
    congr 2
    · simp
    · norm_num
  simp_rw [hnorm]
  have h0 : Tendsto (fun n => circleEnergyGap y r (f n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hc
    exact hc.comp hf
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
  rw [ENNReal.ofReal_zero] at h1
  exact h1

end Repin

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# Coulomb moments under inversion

The inversion `y ↦ 1/y` preserves the law of the equator chaos
(`DOZZ.equatorGFF_GMC_inversion_law`). It maps the Coulomb weight with finite nonzero roots `zₖ` and
no charge at infinity to the weight with roots `1/zₖ`, up to the constant `∏ₖ |zₖ|^{γαₖ}`, away from
the roots and the origin. The chaos is almost surely atomless at every point (its intensity has a
density), so the Coulomb masses agree almost surely and every real power moment transforms by the
corresponding power of that constant.
-/

/-- A positive finite factor commutes with every real power. -/
theorem inversionMoment_mul_rpow {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (t : ℝ≥0∞)
    (q : ℝ) : (c * t) ^ q = c ^ q * t ^ q := by
  by_cases ht : t = 0
  · subst ht
    rcases lt_trichotomy q 0 with hq | hq | hq
    · rw [mul_zero, ENNReal.zero_rpow_of_neg hq, ENNReal.mul_top]
      positivity
    · subst hq; simp
    · rw [mul_zero, ENNReal.zero_rpow_of_pos hq, mul_zero]
  · exact ENNReal.mul_rpow_of_ne_zero hc0 ht q

/-- The equator chaos is almost surely atomless at every point. -/
theorem gmc_atomless_of_isGMCOf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (M : Ω → Measure ℂ)
    (hM : IsGMCOf P X γ M) (x : ℂ) : ∀ᵐ ω ∂P, M ω {x} = 0 := by
  have hint := equatorGFF_GMC_intensity P X hX γ hγ hγ2 M hM {x} (measurableSet_singleton x)
  have href : gmcReferenceMeasure {x} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton x)
  rw [href] at hint
  exact (lintegral_eq_zero_iff' (gmc_set_mass_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM _ (measurableSet_singleton x))).1 hint

/-!
# Inversion exchanges the charges at the origin and at infinity

Under `x ↦ 1/x` the ratio `|x|_+/|x|` becomes `|y|_+`, the background `|x|_+` becomes
`|y|_+/|y|`, and a nonzero root `z` becomes `1/z` with the factor `|z|^{-1}`. With the inversion
law of the chaos, the real moments of the Coulomb mass with a root at the origin (charge `β₀`)
and a charge `βinf` at infinity equal those with the two charges exchanged and the other roots
inverted, times `∏ₖ |zₖ|^{-γ αₖ q}`.
-/

/-- The background `|y|_+` under inversion, away from the origin. -/
private theorem inversionZero_normPlus_inv {y : ℂ} (hy : y ≠ 0) :
    normPlus y⁻¹ = normPlus y / ‖y‖ := by
  have hyn := norm_pos_iff.mpr hy
  unfold normPlus
  rw [norm_inv, ← max_div_div_right hyn.le, div_self hyn.ne', one_div, max_comm]

/-- The ratio at a nonzero root `w` becomes the ratio at the root `w⁻¹`, divided by `|w|`. -/
private theorem inversionZero_root_ratio {y w : ℂ} (hy : y ≠ 0) (hw : w ≠ 0) (hyw : y ≠ w⁻¹) :
    normPlus y⁻¹ / ‖y⁻¹ - w‖ = normPlus y / (‖w‖ * ‖y - w⁻¹‖) := by
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hyw)
  rw [inversionZero_normPlus_inv hy]
  conv_lhs => rhs; rw [show y⁻¹ - w = -w * (y - w⁻¹) / y by field_simp; ring, norm_div, norm_mul, norm_neg]
  field_simp

/-- The factor `|w|` of the distance to a root splits off with the opposite exponent. -/
private theorem inversionZero_rpow_factor {a n d : ℝ} (ha : 0 < a) (hn : 0 < n) (hd : 0 < d)
    (e : ℝ) :
    ENNReal.rpow (ENNReal.ofReal (a / (n * d))) e =
      ENNReal.rpow (ENNReal.ofReal n) (-e) * ENNReal.rpow (ENNReal.ofReal (a / d)) e := by
  rw [coulombWeight_rpow_ofReal_div ha (mul_pos hn hd), coulombWeight_rpow_ofReal_div ha hd]
  simp [ENNReal.rpow_eq_pow, ENNReal.ofReal_mul hn.le,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
  ring

/-- **The Coulomb weight through inversion**, with the root at the origin. -/
theorem coulombWeight_inv_cons {N : ℕ} (γ β₀ βinf : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (hz : ∀ k, z k ≠ 0) {y : ℂ} (hy : y ≠ 0) (hyz : ∀ k, y ≠ (z k)⁻¹) :
    coulombWeight γ (Fin.cons β₀ α) (Fin.cons 0 z) βinf
        y⁻¹ =
      (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) *
        coulombWeight γ (Fin.cons βinf α)
          (Fin.cons 0 (fun k => (z k)⁻¹)) β₀ y := by
  unfold coulombWeight
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  conv_lhs => lhs; rhs; equals (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) *
    ∏ k, ENNReal.rpow (ENNReal.ofReal (normPlus y / ‖y - (z k)⁻¹‖)) (γ * α k) =>
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    exact inversionZero_root_ratio hy (hz k) (hyz k) ▸ inversionZero_rpow_factor (lt_of_lt_of_le one_pos (le_max_left _ _)) (norm_pos_iff.mpr (hz k))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hyz k))) _
  rw [show normPlus y⁻¹ / ‖y⁻¹ - 0‖ = normPlus y by
    rw [inversionZero_normPlus_inv hy, sub_zero, norm_inv]
    field_simp,
    inversionZero_normPlus_inv hy, sub_zero]
  ring

/-- The constant of the inversion identity is finite. -/
private theorem inversionZero_const_ne_top {N : ℕ} (γ : ℝ) (α : Fin N → ℝ) (z : Fin N → ℂ)
    (hz : ∀ k, z k ≠ 0) :
    (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) ≠ ⊤ :=
  ENNReal.prod_ne_top fun k _ => ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hz k))).ne' ENNReal.ofReal_ne_top

/-- **Coulomb moments through inversion**, exchanging the charges at `0` and `∞`. -/
theorem coulombMass_inv_moment_cons {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (hX : IsEquatorGFF P X) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) {N : ℕ} (β₀ βinf : ℝ) (α : Fin N → ℝ)
    (z : Fin N → ℂ) (hz : ∀ k, z k ≠ 0) (q : ℝ) :
    ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) (Fin.cons β₀ α)
        (Fin.cons 0 z) βinf) q ∂P =
      ENNReal.rpow (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) q *
        ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) (Fin.cons βinf α)
          (Fin.cons 0 (fun k => (z k)⁻¹)) β₀) q ∂P := by
  /- The constant of the inversion identity is nonzero. -/
  have hc0 : (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (hz k)))
      ENNReal.ofReal_ne_top).ne'
  have hct := inversionZero_const_ne_top γ α z hz
  have hH : Measurable fun μ =>
      ENNReal.rpow (∫⁻ x, coulombWeight γ (Fin.cons β₀ α)
        (Fin.cons 0 z) βinf x ∂μ) q :=
    (Measure.measurable_lintegral (measurable_coulombWeight _ _ _ _)).pow_const q
  -- almost surely no atom at the origin or at any inverted root
  have hatoms : ∀ᵐ ω ∂P, M ω {0} = 0 ∧ ∀ k, M ω {(z k)⁻¹} = 0 := by
    filter_upwards [(gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM 0), (ae_all_iff.2 fun k => gmc_atomless_of_isGMCOf P X hX γ hγ hγ2 M hM (z k)⁻¹)] with ω h1 h2 using ⟨h1, h2⟩
  trans ∫⁻ ω, ENNReal.rpow ((∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) *
    coulombMass γ (M ω) (Fin.cons βinf α)
      (Fin.cons 0 (fun k => (z k)⁻¹)) β₀) q ∂P
  · have inversionZero_map_lintegral (μ : Measure ℂ) (h0 : μ {0} = 0) (hk : ∀ k, μ {(z k)⁻¹} = 0) :
        ∫⁻ x, coulombWeight γ (Fin.cons β₀ α) (Fin.cons 0 z)
            βinf x ∂μ.map (fun x => x⁻¹) =
          (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) *
            coulombMass γ μ (Fin.cons βinf α)
              (Fin.cons 0 (fun k => (z k)⁻¹)) β₀ := by
      rw [lintegral_map (measurable_coulombWeight _ _ _ _) measurable_inv,
        coulombMass_eq_lintegral_coulombWeight,
        ← lintegral_const_mul' _ _ (inversionZero_const_ne_top γ α z hz)]
      apply lintegral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_union_null h0 (measure_iUnion_null hk))] with y hy
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hy
      exact coulombWeight_inv_cons γ β₀ βinf α z hz hy.1 hy.2
    trans ∫⁻ ω, ENNReal.rpow (∫⁻ x, coulombWeight γ (Fin.cons β₀ α)
      (Fin.cons 0 z) βinf x ∂M ω) q ∂P
    · congr 1
    rw [← equatorGFF_GMC_inversion_law P X hX γ hγ hγ2 M hM _ hH]
    apply lintegral_congr_ae
    filter_upwards [hatoms] with ω hω
    rw [inversionZero_map_lintegral (M ω) hω.1 hω.2]
  trans ∫⁻ ω, ENNReal.rpow (∏ k, ENNReal.rpow (ENNReal.ofReal ‖z k‖) (-(γ * α k))) q *
    ENNReal.rpow (coulombMass γ (M ω) (Fin.cons βinf α)
      (Fin.cons 0 (fun k => (z k)⁻¹)) β₀) q ∂P
  · congr 1
    funext ω
    exact inversionMoment_mul_rpow hc0 hct _ q
  exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hc0 hct)

end DOZZ.Proofs
