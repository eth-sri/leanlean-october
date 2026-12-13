/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GaussianFields.LogCorrelated.ABK.SingularIntegrability

@[expose] public noncomputable section

namespace GaussianFields

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

/-!
# GaussianFields ABK scale product section

Port of the corresponding GaussianFields source module.
-/

/-- Scalar inequality used to bound a product by square masses. -/
theorem abs_mul_le_half_sq_add_sq (a b : ℝ) :
    |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  have htwo_pos : (0 : ℝ) < 2 := by norm_num
  by_cases h : 0 ≤ a * b
  · rw [abs_of_nonneg h, le_div_iff₀ htwo_pos]
    nlinarith [two_mul_le_add_sq a b]
  · rw [abs_of_neg (lt_of_not_ge h), le_div_iff₀ htwo_pos]
    nlinarith [two_mul_le_add_sq a (-b)]

/-- The fixed-scale product section of two unnormalized ABK kernels. -/
def abkScaleProductSection {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (r : ℝ) : ℝ :=
  ∫ y : Vec d,
    abkLogKernelProd 1 ζ ψ (r, y) *
      abkLogKernelProd 1 ζ φ (r, y)
    ∂(volume : Measure (Vec d))

/-- Abel-regularized scale product section. -/
def abkRegularizedScaleProductSection {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (α r : ℝ) : ℝ :=
  if 0 < r then
    r ^ (-α) * abkScaleProductSection ζ ψ φ r
  else
    0

/-- Near `α = 0+`, the Abel-regularized product sections are a.e. strongly measurable. -/
theorem eventually_aestronglyMeasurable_abkRegularizedScaleProductSection {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    ∀ᶠ α : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (abkRegularizedScaleProductSection ζ ψ φ α)
        volume := by
  filter_upwards [self_mem_nhdsWithin] with α hα
  /- The Abel-regularized product section is a.e. strongly measurable for nonzero `α`. -/
  let S : Set ℝ := Set.Ioi 0
  have hS : MeasurableSet S := measurableSet_Ioi
  /- The product section is a.e. strongly measurable in the scale variable. -/
  have hbase :
      AEStronglyMeasurable (abkScaleProductSection ζ ψ φ) volume :=
    by
    let μ :=
      (volume : Measure ℝ).prod (volume : Measure (Vec d))
    exact ((aestronglyMeasurable_abkLogKernelProd 1 ζ ψ μ).mul (aestronglyMeasurable_abkLogKernelProd 1 ζ φ μ)).integral_prod_right'
  have hpow :
      AEStronglyMeasurable (· ^ (-α))
        (volume.restrict S) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    exact continuous_id.continuousOn.rpow_const fun r hr =>
      Or.inl (ne_of_gt hr)
  have hpiece :
      AEStronglyMeasurable
        (S.piecewise
          (fun r => r ^ (-α) * abkScaleProductSection ζ ψ φ r)
          (fun _ => 0))
        volume :=
    AEStronglyMeasurable.piecewise hS (hpow.mul hbase.restrict) aestronglyMeasurable_const
  assumption

/-- Pointwise Abel limit of the regularized scale sections. -/
theorem tendsto_abkRegularizedScaleProductSection_at {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (r : ℝ) :
    Tendsto (abkRegularizedScaleProductSection ζ ψ φ · r)
      (𝓝[>] 0) (𝓝 (abkScaleProductSection ζ ψ φ r)) := by
  by_cases hr : 0 < r
  · have hr_ne := ne_of_gt hr
    have hpow :
        Tendsto (fun α : ℝ => r ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
      have hcont :
          ContinuousAt (fun α : ℝ => r ^ (-α)) 0 := by
        fun_prop
      simpa [Real.rpow_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa [abkRegularizedScaleProductSection, hr, mul_comm] using hpow.const_mul (abkScaleProductSection ζ ψ φ r)
  · conv => arg 1; ext α; simp [abkRegularizedScaleProductSection, hr]
    conv => arg 3; rhs; equals 0 =>
      refine integral_eq_zero_of_ae ?_
      filter_upwards with y
      simp [abkLogKernelProd, hr]
    exact tendsto_const_nhds

/-- At a positive fixed scale, an ABK product-kernel spatial section is continuous. -/
theorem continuous_abkLogKernelProd_section_of_pos {d : Nat} (normalization : ℝ)
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) {r : ℝ} (hr : 0 < r) :
    Continuous (fun y => abkLogKernelProd normalization ζ ψ (r, y)) := by
  let c := normalization * r ^ (-(((d : ℝ) + 1) / 2))
  have hfun :
      (fun y => abkLogKernelProd normalization ζ ψ (r, y)) =
        (c * abkSpatialConvolution ζ ψ r ·) := by
    funext y
    simp [abkLogKernelProd, hr, c]
  exact hfun ▸ continuous_const.mul (continuous_abkSpatialConvolution ζ ψ hr.ne')

/-- At a positive scale, the unnormalized product section is the self-convolution spatial
pairing with the ABK scale power. -/
theorem abkScaleProductSection_eq_selfConvolution_integral_of_pos {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) {r : ℝ} (hr : 0 < r) :
    abkScaleProductSection ζ ψ φ r =
      r ^ (-((d : ℝ) + 1)) *
        (∫ x : Vec d,
          ψ x *
            (∫ z : Vec d,
              φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
              ∂volume)
          ∂volume) := by
  unfold abkScaleProductSection
  conv_lhs => equals r ^ (-((d : ℝ) + 1)) *
    (∫ y : Vec d,
      abkSpatialConvolution ζ ψ r y *
        abkSpatialConvolution ζ φ r y
      ∂volume) =>
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with y
    rw [abkLogKernelProd_mul, ite_eq_left hr]
    ring_nf
  rw [integral_abkSpatialConvolution_mul_abkSpatialConvolution_eq_selfConvolution_integral
    ζ ψ φ hr]

/-- If the separation is larger than twice the positive scale, the scaled self-convolution
vanishes. -/
theorem abkScaledCutoffSelfConvolution_eq_zero_of_two_mul_lt_norm {d : Nat}
    (ζ : ABKCutoff d) {r : ℝ} (hr : 0 < r) {x : Vec d}
    (hx : 2 * r < euclideanNorm x) :
    abkScaledCutoffSelfConvolution ζ r x = 0 := by
  rw [abkScaledCutoffSelfConvolution_eq_pow_mul ζ hr x,
    abkCutoffSelfConvolution_eq_zero_of_two_lt_norm ζ]
  · simp
  · conv_rhs => rw [euclideanNorm_smul, abs_of_pos (inv_pos.mpr hr)]
    rw [lt_inv_mul_iff₀ hr]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hx

/-- The scaled self-convolution is bounded by the volume of the scaled cutoff support. -/
theorem abkScaledCutoffSelfConvolution_le_volume_closedBall {d : Nat}
    (ζ : ABKCutoff d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    abkScaledCutoffSelfConvolution ζ r x ≤
      (volume {y : Vec d | euclideanNorm y ≤ r}).toReal := by
  let S : Set (Vec d) := {y : Vec d | euclideanNorm y ≤ r}
  have hS_meas : MeasurableSet S := measurableSet_euclideanClosedBall r
  have hS_finite : volume S ≠ ∞ := by
    exact ((volume_euclideanClosedBall_le hr.le).trans_lt ENNReal.ofReal_lt_top).ne
  have hkernel_int :
      Integrable
        (fun y =>
          abkScaledCutoff ζ r y * abkScaledCutoff ζ r (x - y))
        volume := by
    exact ((continuous_abkScaledCutoff ζ r).mul
      ((continuous_abkScaledCutoff ζ r).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (hasCompactSupport_abkScaledCutoff ζ hr.ne').mul_right
  refine le_of_eq_of_le rfl ?_
  refine le_of_le_of_eq (integral_mono_ae hkernel_int ((integrableOn_const (C := (1 : ℝ)) hS_finite).integrable_indicator
    hS_meas) ?_) ?_
  · filter_upwards with y
    by_cases hyS : y ∈ S
    · have hleft_le : abkScaledCutoff ζ r y ≤ 1 := ζ.le_one _
      have hright_le : abkScaledCutoff ζ r (x - y) ≤ 1 := ζ.le_one _
      have hleft_nonneg : 0 ≤ abkScaledCutoff ζ r y := ζ.nonneg _
      have hright_nonneg : 0 ≤ abkScaledCutoff ζ r (x - y) := ζ.nonneg _
      rw [Set.indicator_of_mem hyS]
      bound
    · rw [Set.indicator_of_notMem hyS, show abkScaledCutoff ζ r y = 0 by
        by_contra hne
        exact hyS (euclideanNorm_le_of_abkScaledCutoff_ne_zero ζ hr hne),
        zero_mul]
  rw [integral_indicator_const, MeasureTheory.measureReal_def, smul_eq_mul]
  · ring
  · exact hS_meas

/-- A concrete polynomial upper bound for the scaled self-convolution. -/
theorem abkScaledCutoffSelfConvolution_le_pow {d : Nat}
    (ζ : ABKCutoff d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    abkScaledCutoffSelfConvolution ζ r x ≤ (2 * r) ^ d := by
  apply (abkScaledCutoffSelfConvolution_le_volume_closedBall ζ hr x).trans
  have hvol_le :=
    volume_euclideanClosedBall_le (d := d) hr.le
  have htop : ENNReal.ofReal ((2 * r) ^ d) ≠ ∞ := ENNReal.ofReal_ne_top
  have hnonneg : 0 ≤ (2 * r) ^ d := by positivity
  simpa [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono htop hvol_le

/-- The tail `r^{-1-α}` is integrable on `[c,∞)` for `α,c>0`. -/
theorem integrable_indicator_Ici_rpow_neg_one_sub {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) :
    Integrable
      ((Set.Ici c).indicator (· ^ (-(1 + α))))
      volume := by
  exact ((integrableOn_Ioi_rpow_of_lt (by linarith) hc).congr_set_ae Ioi_ae_eq_Ici.symm).integrable_indicator measurableSet_Ici

/-- Integral of the tail `r^{-1-α}` on `[c,∞)`. -/
theorem integral_indicator_Ici_rpow_neg_one_sub {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) :
    (∫ r : ℝ,
        (Set.Ici c).indicator (· ^ (-(1 + α))) r
        ∂volume) =
      c ^ (-α) / α := by
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) hc]
  ring

/-!
# GaussianFields ABK power decomposition

Port of the corresponding GaussianFields source module.
-/

/-- Pair-space form of the ABK power-decomposition integrand. -/
def abkPowerDecompositionPairIntegrand {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (α : ℝ)
    (r : ℝ) (p : Vec d × Vec d) : ℝ :=
  if 0 < r then
    ψ p.1 * φ p.2 *
      (r ^ (-(1 + (d : ℝ) + α)) *
        abkScaledCutoffSelfConvolution ζ r (p.1 - p.2))
  else
    0

/-- Tail majorant for the pair-space power-decomposition integrand. -/
def abkPowerDecompositionPairMajorant {d : Nat}
    (ψ φ : MeanZeroTestFunction d) (α : ℝ)
    (r : ℝ) (p : Vec d × Vec d) : ℝ :=
  |ψ p.1 * φ p.2| *
    (Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator
      (fun s : ℝ => (2 : ℝ) ^ d * s ^ (-(1 + α))) r

/-- Pointwise domination of the power-decomposition pair integrand by its tail majorant. -/
theorem norm_abkPowerDecompositionPairIntegrand_le_majorant {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) {α r : ℝ}
    (p : Vec d × Vec d) :
    ‖abkPowerDecompositionPairIntegrand ζ ψ φ α r p‖ ≤
      abkPowerDecompositionPairMajorant ψ φ α r p := by
  let ρ : ℝ := euclideanNorm (p.1 - p.2)
  have hρ_nonneg : 0 ≤ ρ := euclideanNorm_nonneg _
  by_cases hr : 0 < r
  · by_cases htail : r ∈ Set.Ici (ρ / 2)
    · have hself_nonneg :
          0 ≤ abkScaledCutoffSelfConvolution ζ r (p.1 - p.2) :=
        by
        /- The scaled cutoff self-convolution is nonnegative. -/
        exact integral_nonneg fun y =>
          mul_nonneg (ζ.nonneg _) (ζ.nonneg _)
      have hpow_nonneg :
          0 ≤ r ^ (-(1 + d + α)) := Real.rpow_nonneg hr.le _
      have hkernel_bound :
          r ^ (-(1 + d + α)) *
              abkScaledCutoffSelfConvolution ζ r (p.1 - p.2) ≤
            2 ^ d * r ^ (-(1 + α)) := by
        calc
          r ^ (-(1 + d + α)) *
              abkScaledCutoffSelfConvolution ζ r (p.1 - p.2)
              ≤ r ^ (-(1 + d + α)) * (2 * r) ^ d :=
                mul_le_mul_of_nonneg_left (abkScaledCutoffSelfConvolution_le_pow ζ hr _) hpow_nonneg
          _ = 2 ^ d * r ^ (-(1 + α)) := by
            rw [mul_pow]
            rw [show r ^ d = r ^ (d : ℝ) by
              simp]
            trans 2 ^ d *
              r ^ (-(1 + d + α) + d)
            · rw [Real.rpow_add hr]
              ring_nf
            ring
      calc
        ‖abkPowerDecompositionPairIntegrand ζ ψ φ α r p‖
            = |ψ p.1 * φ p.2| *
                (r ^ (-(1 + d + α)) *
                  abkScaledCutoffSelfConvolution ζ r (p.1 - p.2)) := by
              rw [abkPowerDecompositionPairIntegrand, ite_eq_left hr, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (mul_nonneg hpow_nonneg hself_nonneg)]
        _ ≤ |ψ p.1 * φ p.2| *
              (2 ^ d * r ^ (-(1 + α))) :=
              mul_le_mul_of_nonneg_left hkernel_bound (abs_nonneg _)
      simp [abkPowerDecompositionPairMajorant, ρ, htail]
    · have hr_lt : r < ρ / 2 := lt_of_not_ge htail
      have hzero :
          abkScaledCutoffSelfConvolution ζ r (p.1 - p.2) = 0 := by
        apply abkScaledCutoffSelfConvolution_eq_zero_of_two_mul_lt_norm ζ hr
        dsimp [ρ] at hr_lt ⊢
        linarith
      have htail' : r ∉ Set.Ici (euclideanNorm (p.1 - p.2) / 2) := htail
      simp [abkPowerDecompositionPairIntegrand, abkPowerDecompositionPairMajorant,
        hr, htail', hzero]
  · have hnonneg_majorant :
        0 ≤ abkPowerDecompositionPairMajorant ψ φ α r p := by
      refine mul_nonneg (abs_nonneg _) ?_
      by_cases htail : r ∈ Set.Ici (ρ / 2)
      · rw [Set.indicator_of_mem htail]
        have hr_nonneg : 0 ≤ r := by
          refine le_trans ?_ htail
          positivity
        positivity
      · rw [Set.indicator_of_notMem htail]
    simpa [abkPowerDecompositionPairIntegrand, hr] using hnonneg_majorant

/-- The power-decomposition tail majorant is a.e. strongly measurable on pair-scale space. -/
theorem aestronglyMeasurable_abkPowerDecompositionPairMajorant {d : Nat}
    (ψ φ : MeanZeroTestFunction d) (α : ℝ) :
    AEStronglyMeasurable
      (fun q =>
        abkPowerDecompositionPairMajorant ψ φ α q.2 q.1)
      ((volume.prod volume).prod
        volume) := by
  let S : Set ((Vec d × Vec d) × ℝ) :=
    {q | euclideanNorm (q.1.1 - q.1.2) / 2 ≤ q.2}
  have hS := measurableSet_le
      (((continuous_euclideanNorm (d := d)).comp
        ((continuous_fst.fst).sub (continuous_fst.snd))).div_const 2).measurable
      continuous_snd.measurable
  have hbase :
      AEStronglyMeasurable
        (fun q =>
          |ψ q.1.1 * φ q.1.2| * (2 ^ d * q.2 ^ (-(1 + α))))
        ((volume.prod volume).prod
          volume) := by
    have hψφ_abs :
        AEStronglyMeasurable
          (fun q => |ψ q.1.1 * φ q.1.2|)
          ((volume.prod volume).prod
            (volume : Measure ℝ)) :=
      (((ψ.continuous.comp continuous_fst.fst).mul
        (φ.continuous.comp continuous_fst.snd)).abs).aestronglyMeasurable
    have hpow :
        AEStronglyMeasurable
          (fun q : (Vec d × Vec d) × ℝ => q.2 ^ (-(1 + α)))
          (((volume : Measure (Vec d)).prod (volume : Measure (Vec d))).prod
            (volume : Measure ℝ)) :=
      (continuous_snd.measurable.pow_const (-(1 + α))).aestronglyMeasurable
    exact hψφ_abs.mul (aestronglyMeasurable_const.mul hpow)
  refine (hbase.indicator hS).congr ?_
  filter_upwards with q
  by_cases hq : q ∈ S
  · have htail : q.2 ∈ Set.Ici (euclideanNorm (q.1.1 - q.1.2) / 2) := hq
    simp [abkPowerDecompositionPairMajorant, S, hq, htail, mul_assoc]
  · have htail : q.2 ∉ Set.Ici (euclideanNorm (q.1.1 - q.1.2) / 2) := hq
    simp [abkPowerDecompositionPairMajorant, S, hq, htail]

/-- The power-decomposition tail majorant is integrable on pair-scale space for small positive
`α`. -/
theorem integrable_abkPowerDecompositionPairMajorant_of_pos_le_half {d : Nat}
    (hd : 0 < d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    Integrable
      (fun q =>
        abkPowerDecompositionPairMajorant ψ φ α q.2 q.1)
      ((volume.prod volume).prod
        volume) := by
  let μ : Measure (Vec d × Vec d) :=
    volume.prod volume
  let F : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    abkPowerDecompositionPairMajorant ψ φ α q.2 q.1
  have hF_meas := aestronglyMeasurable_abkPowerDecompositionPairMajorant ψ φ α
  refine (integrable_prod_iff hF_meas).2 ?_
  constructor
  · filter_upwards [ae_fst_ne_snd_volume_prod hd] with p hp_ne
    have hdiff : p.1 - p.2 ≠ 0 := by
      intro hzero
      exact hp_ne (sub_eq_zero.mp hzero)
    have hρ_pos :=
      abkEuclideanNorm_pos_of_ne_zero hdiff
    have hc : 0 < euclideanNorm (p.1 - p.2) / 2 := by positivity
    have htail :=
      integrable_indicator_Ici_rpow_neg_one_sub hα_pos hc
    simpa [F, abkPowerDecompositionPairMajorant, mul_assoc] using
      Integrable.const_mul (by
        convert htail.const_mul (2 ^ d) using 1
        funext r
        by_cases hr : r ∈ Set.Ici (euclideanNorm (p.1 - p.2) / 2)
        · simp [hr]
        · simp [hr]) |ψ p.1 * φ p.2|
  · let C : ℝ := 2 ^ d * (2 / α)
    have hC_nonneg : 0 ≤ C := by
      positivity
    refine ((integrable_abkRieszKernel_integrand_of_pos_le_half hd ψ φ hα_pos hα_le).norm.const_mul C).mono' hF_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_fst_ne_snd_volume_prod hd] with p hp_ne
    have hdiff : p.1 - p.2 ≠ 0 := by
      intro hzero
      exact hp_ne (sub_eq_zero.mp hzero)
    have hρ_pos :=
      abkEuclideanNorm_pos_of_ne_zero hdiff
    have hc : 0 < euclideanNorm (p.1 - p.2) / 2 := by positivity
    have hnonneg : ∀ r : ℝ, 0 ≤ F (p, r) := by
      intro r
      refine mul_nonneg (abs_nonneg _) ?_
      by_cases hr : r ∈ Set.Ici (euclideanNorm (p.1 - p.2) / 2)
      · rw [Set.indicator_of_mem hr]
        have hr_nonneg : 0 ≤ r := by
          refine le_trans ?_ hr
          positivity
        positivity
      · rw [Set.indicator_of_notMem hr]
    have hdiv_bound :
        (euclideanNorm (p.1 - p.2) / 2) ^ (-α) ≤
          2 * euclideanNorm (p.1 - p.2) ^ (-α) := by
      have hhalf_pos : 0 < (1 / 2 : ℝ) := by norm_num
      have hmul :
          (euclideanNorm (p.1 - p.2) / 2) ^ (-α) =
            euclideanNorm (p.1 - p.2) ^ (-α) * (1 / 2) ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow hρ_pos.le (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
        ring_nf
      have htwo_pow_le : (2 : ℝ) ^ α ≤ 2 := by
        have hα_le_one : α ≤ 1 := by linarith
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le_one
      refine le_of_eq_of_le hmul ?_
      conv_lhs => arg 2; equals 2 ^ α =>
        rw [Real.rpow_neg hhalf_pos.le]
        rw [Real.div_rpow (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : 0 ≤ (2 : ℝ))]
        simp [Real.one_rpow]
      refine le_of_le_of_eq (b := euclideanNorm (p.1 - p.2) ^ (-α) * 2) ?_ ?_
      · gcongr
      ring_nf
    refine le_of_eq_of_le (b := ∫ r : ℝ, ‖F (p, r)‖ ∂volume) ?_ ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity
    conv_lhs => equals ∫ r : ℝ, F (p, r) ∂volume =>
      refine integral_congr_ae ?_
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg r)]
    conv_lhs => equals |ψ p.1 * φ p.2| *
      (2 ^ d *
        ((euclideanNorm (p.1 - p.2) / 2) ^ (-α) / α)) =>
      have hconst_integral :
          (∫ r : ℝ,
              (Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator
                ((2 : ℝ) ^ d * · ^ (-(1 + α))) r
              ∂volume) =
            2 ^ d *
              ∫ r : ℝ,
                (Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator
                  (· ^ (-(1 + α))) r
                ∂volume := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards with r
        by_cases hr : r ∈ Set.Ici (euclideanNorm (p.1 - p.2) / 2)
        · simp [hr]
        · simp [hr]
      change
        (∫ r : ℝ,
          |ψ p.1 * φ p.2| *
            (Set.Ici (euclideanNorm (p.1 - p.2) / 2)).indicator
              ((2 : ℝ) ^ d * · ^ (-(1 + α))) r
          ∂volume) =
        _
      rw [integral_const_mul, hconst_integral, integral_indicator_Ici_rpow_neg_one_sub hα_pos hc]
    conv_rhs => rhs; rw [Real.norm_eq_abs, abs_mul, abkRieszKernel,
      abs_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg _) _)]
    dsimp [C]
    have habs_nonneg : 0 ≤ |ψ p.1 * φ p.2| := abs_nonneg _
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ d := by positivity
    have hα_nonneg : 0 ≤ α := hα_pos.le
    calc
      |ψ p.1 * φ p.2| *
          (2 ^ d *
            ((euclideanNorm (p.1 - p.2) / 2) ^ (-α) / α))
          ≤ |ψ p.1 * φ p.2| *
              (2 ^ d *
                ((2 * euclideanNorm (p.1 - p.2) ^ (-α)) / α)) := by
            gcongr
      _ = (2 ^ d * (2 / α)) *
            (|ψ p.1 * φ p.2| *
              euclideanNorm (p.1 - p.2) ^ (-α)) := by ring_nf

/-- The pair-scale power-decomposition integrand is a.e. strongly measurable. -/
theorem aestronglyMeasurable_abkPowerDecompositionPairIntegrand {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (α : ℝ) :
    AEStronglyMeasurable
      (fun q =>
        abkPowerDecompositionPairIntegrand ζ ψ φ α q.2 q.1)
      ((volume.prod volume).prod
        volume) := by
  let μ : Measure ((Vec d × Vec d) × ℝ) :=
    (volume.prod volume).prod
      volume
  let S : Set ((Vec d × Vec d) × ℝ) := {q | 0 < q.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_snd.measurable
  have hself :
      AEStronglyMeasurable
        (fun q =>
          abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2)) μ := by
    have h_integrand :
        StronglyMeasurable
          (fun qy : ((Vec d × Vec d) × ℝ) × Vec d =>
            abkScaledCutoff ζ qy.1.2 qy.2 *
              abkScaledCutoff ζ qy.1.2 (qy.1.1.1 - qy.1.1.2 - qy.2)) := by
      exact
        (ζ.continuous.measurable.comp (by fun_prop)).stronglyMeasurable.mul
          (ζ.continuous.measurable.comp (by fun_prop)).stronglyMeasurable
    simpa [abkScaledCutoffSelfConvolution, μ] using
      (h_integrand.integral_prod_right' (ν := volume)).aestronglyMeasurable
  have hψφ :
      AEStronglyMeasurable
        (fun q => ψ q.1.1 * φ q.1.2) μ :=
    ((ψ.continuous.comp continuous_fst.fst).mul
      (φ.continuous.comp continuous_fst.snd)).aestronglyMeasurable
  have hpow :
      AEStronglyMeasurable
        (·.2 ^ (-(1 + (d : ℝ) + α))) μ :=
    (continuous_snd.measurable.pow_const (-(1 + d + α))).aestronglyMeasurable
  have hpos :
      AEStronglyMeasurable
        (fun q =>
          ψ q.1.1 * φ q.1.2 *
            (q.2 ^ (-(1 + d + α)) *
              abkScaledCutoffSelfConvolution ζ q.2 (q.1.1 - q.1.2))) (μ.restrict S) :=
    (hψφ.restrict).mul ((hpow.restrict).mul hself.restrict)
  have hzero :
      AEStronglyMeasurable (fun _ => (0 : ℝ)) (μ.restrict Sᶜ) :=
    aestronglyMeasurable_const
  refine (AEStronglyMeasurable.piecewise hS hpos hzero).congr ?_
  filter_upwards with q
  rfl

/-- The pair-scale power-decomposition integrand is integrable for small positive `α`. -/
theorem integrable_abkPowerDecompositionPairIntegrand_of_pos_le_half {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    Integrable
      (fun q =>
        abkPowerDecompositionPairIntegrand ζ ψ φ α q.2 q.1)
      ((volume.prod volume).prod
        volume) := by
  let μ :=
    ((volume : Measure (Vec d)).prod (volume : Measure (Vec d))).prod
      (volume : Measure ℝ)
  let F : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    abkPowerDecompositionPairIntegrand ζ ψ φ α q.2 q.1
  let G : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    abkPowerDecompositionPairMajorant ψ φ α q.2 q.1
  refine (integrable_abkPowerDecompositionPairMajorant_of_pos_le_half
    hd ψ φ hα_pos hα_le).mono' (by
    simpa [F, μ] using
      aestronglyMeasurable_abkPowerDecompositionPairIntegrand ζ ψ φ α) ?_
  filter_upwards with q
  simpa [F, G] using
    norm_abkPowerDecompositionPairIntegrand_le_majorant ζ ψ φ _

/-- Abel-regularized scale-product integrals are the power-decomposition/Riesz pairings. -/
theorem integral_abkRegularizedScaleProductSection_eq_mAlphaInv_mul_centeredRiesz
    {d : Nat} (hd : 0 < d) (ζ : ABKCutoff d)
    (ψ φ : MeanZeroTestFunction d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    (∫ r : ℝ, abkRegularizedScaleProductSection ζ ψ φ α r
        ∂volume) =
      abkMAlphaInv ζ α * abkCenteredRieszDifferencePairing ψ φ α := by
  let μ :=
    (volume : Measure (Vec d)).prod (volume : Measure (Vec d))
  let F : (Vec d × Vec d) × ℝ → ℝ := fun q =>
    abkPowerDecompositionPairIntegrand ζ ψ φ α q.2 q.1
  have hF_int : Integrable F (μ.prod volume) := by
    simpa [F, μ] using
      integrable_abkPowerDecompositionPairIntegrand_of_pos_le_half
        hd ζ ψ φ hα_pos hα_le
  have hR :=
    integrable_abkRieszKernel_integrand_of_pos_le_half hd ψ φ hα_pos hα_le
  have hscale :
      (∫ r : ℝ, abkRegularizedScaleProductSection ζ ψ φ α r
          ∂volume) =
        ∫ r : ℝ, ∫ p : Vec d × Vec d, F (p, r) ∂μ
          ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hF_int.prod_left_ae] with r hp_int
    by_cases hr : 0 < r
    · conv_rhs => equals r ^ (-(1 + d + α)) *
        (∫ x : Vec d,
          ψ x *
            (∫ z : Vec d,
              φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
              ∂volume)
          ∂volume) =>
        rw [integral_prod _ hp_int]
        calc
          (∫ x : Vec d,
              ∫ z : Vec d, F ((x, z), r) ∂volume
              ∂volume)
              = ∫ x : Vec d,
                  ∫ z : Vec d,
                    ψ x * φ z *
                      (r ^ (-(1 + d + α)) *
                        abkScaledCutoffSelfConvolution ζ r (x - z))
                    ∂volume
                  ∂volume := by
                refine integral_congr_ae ?_
                filter_upwards with x
                refine integral_congr_ae ?_
                filter_upwards with z
                simp [F, abkPowerDecompositionPairIntegrand, hr]
          _ = ∫ x : Vec d,
                ψ x *
                  (∫ z : Vec d,
                    φ z *
                      (r ^ (-(1 + d + α)) *
                        abkScaledCutoffSelfConvolution ζ r (x - z))
                    ∂volume)
                ∂volume := by
                refine integral_congr_ae ?_
                filter_upwards with x
                rw [← integral_const_mul]
                refine integral_congr_ae ?_
                filter_upwards with z
                ring_nf
          _ = ∫ x : Vec d,
                ψ x *
                  (r ^ (-(1 + d + α)) *
                    (∫ z : Vec d,
                      φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
                      ∂volume))
                ∂volume := by
                refine integral_congr_ae ?_
                filter_upwards with x
                congr 1
                rw [← integral_const_mul]
                refine integral_congr_ae ?_
                filter_upwards with z
                ring_nf
          _ = r ^ (-(1 + d + α)) *
                (∫ x : Vec d,
                  ψ x *
                    (∫ z : Vec d,
                      φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
                      ∂volume)
                  ∂volume) := by
                rw [← integral_const_mul]
                grind
      let A :=
        ∫ x : Vec d,
          ψ x *
            (∫ z : Vec d,
              φ z * abkScaledCutoffSelfConvolution ζ r (x - z)
              ∂volume)
          ∂volume
      calc
        abkRegularizedScaleProductSection ζ ψ φ α r
            = r ^ (-α) * abkScaleProductSection ζ ψ φ r := by
              simp [abkRegularizedScaleProductSection, hr]
        _ = r ^ (-α) * (r ^ (-((d : ℝ) + 1)) * A) := by
              rw [abkScaleProductSection_eq_selfConvolution_integral_of_pos ζ ψ φ hr]
        _ = r ^ (-(1 + d + α)) * A := by
              trans r ^ (-α + -(d + 1)) * A
              · rw [Real.rpow_add hr]
                ring_nf
              ring
    · have hprod_zero :
          (∫ p : Vec d × Vec d, F (p, r) ∂μ) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards with p
        simp [F, abkPowerDecompositionPairIntegrand, hr]
      simp [hprod_zero, abkRegularizedScaleProductSection, hr]
  have hpair :
      (∫ p : Vec d × Vec d, ∫ r : ℝ, F (p, r) ∂volume ∂μ) =
        abkMAlphaInv ζ α * abkRieszPairing ψ φ α := by
    have hinner :
        (fun p => ∫ r : ℝ, F (p, r) ∂volume) =
          fun p : Vec d × Vec d =>
            ψ p.1 * φ p.2 *
              (∫ r in Set.Ioi 0,
                r ^ (-(1 + d + α)) *
                  abkScaledCutoffSelfConvolution ζ r (p.1 - p.2)
                ∂volume) := by
      funext p
      unfold F abkPowerDecompositionPairIntegrand
      change
        (∫ r : ℝ,
          (Set.Ioi 0).indicator
            (fun r =>
            ψ p.1 * φ p.2 *
              (r ^ (-(1 + d + α)) *
                abkScaledCutoffSelfConvolution ζ r (p.1 - p.2))) r) =
        _
      rw [integral_indicator measurableSet_Ioi, integral_const_mul]
    rw [hinner]
    have hpower :=
      integral_integral_abkPowerDecomposition_kernel_eq_riesz_pairing
        hd ζ ψ φ α
    have hleft_prod :
        (∫ p : Vec d × Vec d,
            ψ p.1 * φ p.2 *
              (∫ r in Set.Ioi 0,
                r ^ (-(1 + d + α)) *
                  abkScaledCutoffSelfConvolution ζ r (p.1 - p.2)
                ∂volume) ∂μ) =
          ∫ x : Vec d,
            ψ x *
              (∫ z : Vec d,
                φ z *
                  (∫ r in Set.Ioi 0,
                    r ^ (-(1 + d + α)) *
                      abkScaledCutoffSelfConvolution ζ r (x - z)
                    ∂volume)
                ∂volume)
            ∂volume := by
      have hintF := hF_int.integral_prod_left
      rw [integral_prod _ (by simpa [hinner] using hintF)]
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with z
      ring_nf
    have hR_iter :
        abkRieszPairing ψ φ α =
          ∫ x : Vec d,
            ψ x *
              (∫ z : Vec d,
                φ z * euclideanNorm (x - z) ^ (-α)
                ∂volume)
          ∂volume := by
      unfold abkRieszPairing
      conv_lhs => unfold abkKernelPairing; rw [integral_prod _ hR]
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards with z
      simp [abkRieszKernel]
      ring_nf
    exact hR_iter ▸ Eq.trans hleft_prod hpower
  refine Eq.trans hscale ?_
  exact abkCenteredRieszDifferencePairing_eq_rieszPairing ψ φ α hR ▸ Eq.trans (integral_integral_swap
    
    
    hF_int).symm hpair

/-!
# GaussianFields ABK scale limit closure

Port of the corresponding GaussianFields source module.
-/

/-- The absolute value of a fixed-scale product section is bounded by half the sum of the two
square sections. -/
theorem abs_abkScaleProductSection_le_half_sq_sections {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) (r : ℝ) :
    |abkScaleProductSection ζ ψ φ r| ≤
      ((∫ y : Vec d, ‖abkLogKernelProd 1 ζ ψ (r, y) ^ 2‖
          ∂volume) +
        ∫ y : Vec d, ‖abkLogKernelProd 1 ζ φ (r, y) ^ 2‖
          ∂volume) / 2 := by
  let A : Vec d → ℝ := fun y => abkLogKernelProd 1 ζ ψ (r, y)
  let B : Vec d → ℝ := fun y => abkLogKernelProd 1 ζ φ (r, y)
  /- The fixed-scale product of two ABK product-kernel sections is integrable. -/
  have hprod_int :
      Integrable
        (fun y =>
          abkLogKernelProd 1 ζ ψ (r, y) *
            abkLogKernelProd 1 ζ φ (r, y))
        volume := by
    by_cases hr : 0 < r
    · have hasCompactSupport_abkLogKernelProd_section_of_pos :
          HasCompactSupport (fun y => abkLogKernelProd 1 ζ φ (r, y)) := by
        let c := 1 * r ^ (-(((d : ℝ) + 1) / 2))
        have hfun :
            (fun y => abkLogKernelProd 1 ζ φ (r, y)) =
              (c * abkSpatialConvolution ζ φ r ·) := by
          funext y
          simp [abkLogKernelProd, hr, c]
        exact hfun ▸ (hasCompactSupport_abkSpatialConvolution ζ φ hr).mul_left
      exact ((continuous_abkLogKernelProd_section_of_pos 1 ζ ψ hr).mul
        (continuous_abkLogKernelProd_section_of_pos 1 ζ φ hr)).integrable_of_hasCompactSupport (hasCompactSupport_abkLogKernelProd_section_of_pos).mul_left
    · conv_lhs => ext y; simp [abkLogKernelProd, hr]
      fun_prop
  have hA_sq := integrable_sq_abkLogKernelProd_section 1 ζ ψ r
  have hB_sq := integrable_sq_abkLogKernelProd_section 1 ζ φ r
  have hmajor_int :
      Integrable
        (fun y => (‖A y ^ 2‖ + ‖B y ^ 2‖) / 2)
        volume := by
    fun_prop
  trans ∫ y : Vec d, ‖A y * B y‖ ∂volume
  · exact norm_integral_le_integral_norm (fun y => A y * B y)
  refine le_of_le_of_eq (integral_mono_ae hprod_int.norm hmajor_int ?_) ?_
  · filter_upwards with y
    simpa [Real.norm_eq_abs, abs_of_nonneg,
      abs_of_nonneg] using abs_mul_le_half_sq_add_sq _ _
  rw [integral_div, integral_add hA_sq.norm hB_sq.norm]

/-- Small- and large-scale bounds for the fixed-scale product section. -/
theorem exists_abkScaleProductSection_bounds {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    ∃ C0 Cinf, 0 ≤ C0 ∧ 0 ≤ Cinf ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 →
        |abkScaleProductSection ζ ψ φ r| ≤ C0 * r ^ ((d : ℝ) - 1)) ∧
      (∀ r : ℝ, 1 ≤ r →
        |abkScaleProductSection ζ ψ φ r| ≤ Cinf * r ^ (-3 : ℝ)) := by
  rcases integral_norm_sq_abkLogKernelProd_le_small 1 ζ ψ with
    ⟨Cψ0, hCψ0_nonneg, hψsmall⟩
  rcases integral_norm_sq_abkLogKernelProd_le_small 1 ζ φ with
    ⟨Cφ0, hCφ0_nonneg, hφsmall⟩
  rcases integral_norm_sq_abkLogKernelProd_le_large 1 ζ ψ with
    ⟨Cψinf, hCψinf_nonneg, hψlarge⟩
  rcases integral_norm_sq_abkLogKernelProd_le_large 1 ζ φ with
    ⟨Cφinf, hCφinf_nonneg, hφlarge⟩
  refine ⟨((Cψ0 + Cφ0) / 2), ((Cψinf + Cφinf) / 2), by positivity, by positivity, ?_, ?_⟩
  · intro r hr_pos hr_le_one
    have hψ := hψsmall r hr_pos hr_le_one
      (integrable_sq_abkSpatialConvolution ζ ψ hr_pos)
    have hφ := hφsmall r hr_pos hr_le_one
      (integrable_sq_abkSpatialConvolution ζ φ hr_pos)
    have hhalf := abs_abkScaleProductSection_le_half_sq_sections ζ ψ φ r
    refine le_trans hhalf ?_
    refine le_of_le_of_eq (b := (Cψ0 * r ^ ((d : ℝ) - 1) + Cφ0 * r ^ ((d : ℝ) - 1)) / 2) ?_ ?_
    · gcongr
    ring
  · intro r hr_one
    have hψ := hψlarge r hr_one
      (integrable_sq_abkSpatialConvolution ζ ψ (lt_of_lt_of_le zero_lt_one hr_one))
    have hφ := hφlarge r hr_one
      (integrable_sq_abkSpatialConvolution ζ φ (lt_of_lt_of_le zero_lt_one hr_one))
    refine le_trans (abs_abkScaleProductSection_le_half_sq_sections ζ ψ φ r) ?_
    refine le_of_le_of_eq (b := (Cψinf * r ^ (-3 : ℝ) + Cφinf * r ^ (-3 : ℝ)) / 2) ?_ ?_
    · gcongr
    ring

/-- Scale majorant for Abel regularization: an extra `r^{-1/2}` is reserved near zero. -/
def abkRegularizedScaleMajorant (d : Nat) (C0 Cinf : ℝ) : ℝ → ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ => C0 * r ^ ((d : ℝ) - 3 / 2)) +
    (Set.Ioi (1 : ℝ)).indicator (fun r : ℝ => Cinf * r ^ (-3 : ℝ))

/-- The Abel scale majorant is integrable in positive dimension. -/
theorem integrable_abkRegularizedScaleMajorant {d : Nat} (hd : 0 < d)
    (C0 Cinf : ℝ) :
    Integrable (abkRegularizedScaleMajorant d C0 Cinf) volume := by
  have hd_ge_one : (1 : ℝ) ≤ d := by
    bound
  have hd_exp : (-1 : ℝ) < d - 3 / 2 := by linarith
  have hsmall :
      IntegrableOn (C0 * · ^ ((d : ℝ) - 3 / 2)) (Set.Ioc 0 1)
        volume := by
    exact (((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 hd_exp).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul C0
  have hlargePow :
      IntegrableOn (· ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ))
        volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num)
      (by norm_num)
  have hlarge :
      IntegrableOn (Cinf * · ^ (-3 : ℝ)) (Set.Ioi 1)
        volume := by
    exact hlargePow.const_mul Cinf
  exact (hsmall.integrable_indicator measurableSet_Ioc).add
    (hlarge.integrable_indicator measurableSet_Ioi)

/-- Pointwise domination of Abel-regularized scale sections by the scale majorant. -/
theorem norm_abkRegularizedScaleProductSection_le_majorant {d : Nat}
    (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d)
    {C0 Cinf α r : ℝ}
    (hC0_nonneg : 0 ≤ C0)
    (hsmall :
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        |abkScaleProductSection ζ ψ φ r| ≤ C0 * r ^ ((d : ℝ) - 1))
    (hlarge :
      ∀ r : ℝ, 1 ≤ r →
        |abkScaleProductSection ζ ψ φ r| ≤ Cinf * r ^ (-3 : ℝ))
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2) :
    ‖abkRegularizedScaleProductSection ζ ψ φ α r‖ ≤
      abkRegularizedScaleMajorant d C0 Cinf r := by
  by_cases hrpos : 0 < r
  · have hrpow_nonneg : 0 ≤ r ^ (-α) := Real.rpow_nonneg hrpos.le _
    by_cases hrle : r ≤ 1
    · have hsmallMem : r ∈ Set.Ioc 0 1 := ⟨hrpos, hrle⟩
      have hsec := hsmall r hrpos hrle
      have hpow_le : r ^ (-α) ≤ r ^ (-(1 / 2 : ℝ)) := by
        bound
      calc
        ‖abkRegularizedScaleProductSection ζ ψ φ α r‖
            = r ^ (-α) * |abkScaleProductSection ζ ψ φ r| := by
              rw [abkRegularizedScaleProductSection, ite_eq_left hrpos,
                Real.norm_eq_abs, abs_mul, abs_of_nonneg hrpow_nonneg]
        _ ≤ r ^ (-α) * (C0 * r ^ ((d : ℝ) - 1)) := by
              gcongr
        _ ≤ r ^ (-(1 / 2 : ℝ)) * (C0 * r ^ ((d : ℝ) - 1)) := by
              gcongr
        _ = C0 * r ^ ((d : ℝ) - 3 / 2) := by
              trans C0 * r ^ (-(1 / 2 : ℝ) + (d - 1))
              · rw [Real.rpow_add hrpos]
                ring_nf
              ring
        _ = abkRegularizedScaleMajorant d C0 Cinf r := by
              simp [abkRegularizedScaleMajorant, hsmallMem, not_lt.mpr hrle]
    · have hrlarge := lt_of_not_ge hrle
      have hsmallNot : r ∉ Set.Ioc 0 1 := (hrle ·.2)
      have hlargeMem := hrlarge
      have hsec := hlarge r (le_of_lt hrlarge)
      have hpow_le_one :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hrlarge) (neg_nonpos.mpr hα_pos.le)
      rw [abkRegularizedScaleProductSection, ite_eq_left hrpos,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hrpow_nonneg]
      refine le_of_le_of_eq (b := 1 * (Cinf * r ^ (-3 : ℝ))) ?_ ?_
      · gcongr
      trans Cinf * r ^ (-3 : ℝ)
      · ring_nf
      simp [abkRegularizedScaleMajorant, hsmallNot, hlargeMem]
  · have hsmallNot : r ∉ Set.Ioc 0 1 := (hrpos ·.1)
    simp [abkRegularizedScaleProductSection, hrpos, abkRegularizedScaleMajorant,
      hsmallNot, not_lt.mpr (le_trans (le_of_not_gt hrpos) (by norm_num : (0 : ℝ) ≤ 1))]

/-- Abel convergence of the scale-product integrals. -/
theorem tendsto_integral_abkRegularizedScaleProductSection {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    Tendsto
      (fun α =>
        ∫ r : ℝ, abkRegularizedScaleProductSection ζ ψ φ α r
          ∂volume)
      (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, abkScaleProductSection ζ ψ φ r ∂volume)) := by
  /- Concrete integrable majorant for the Abel-regularized scale sections. -/
  have exists_integrable_bound_abkRegularizedScaleProductSection :
      ∃ bound : ℝ → ℝ,
        Integrable bound volume ∧
        ∀ᶠ α : ℝ in 𝓝[>] 0,
          ∀ᵐ r : ℝ ∂volume,
            ‖abkRegularizedScaleProductSection ζ ψ φ α r‖ ≤ bound r := by
    rcases exists_abkScaleProductSection_bounds ζ ψ φ with
      ⟨C0, Cinf, hC0_nonneg, _hCinf_nonneg, hsmall, hlarge⟩
    refine ⟨abkRegularizedScaleMajorant d C0 Cinf,
      integrable_abkRegularizedScaleMajorant hd C0 Cinf, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
    exact Filter.Eventually.of_forall fun r =>
      norm_abkRegularizedScaleProductSection_le_majorant
        ζ ψ φ hC0_nonneg hsmall hlarge hα.1 hα.2
  rcases exists_integrable_bound_abkRegularizedScaleProductSection with
    ⟨bound, hbound_int, hbound⟩
  exact tendsto_integral_filter_of_dominated_convergence
    bound
    (eventually_aestronglyMeasurable_abkRegularizedScaleProductSection ζ ψ φ)
    hbound hbound_int
    (Filter.Eventually.of_forall
      (tendsto_abkRegularizedScaleProductSection_at ζ ψ φ))

/-- The unregularized scale-product integral is the logarithmic covariance pairing with the
`M₀` prefactor. -/
theorem integral_abkScaleProductSection_eq_m0_logCovariancePairing {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    (∫ r : ℝ, abkScaleProductSection ζ ψ φ r ∂volume) =
      abkM0 ζ * abkLogCovariancePairing ψ φ := by
  /- The ABK reciprocal normalization times the centered Riesz difference pairing converges to
the logarithmic covariance pairing with the `M₀` prefactor. -/
  have tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing :
      Tendsto
        (fun α =>
          abkMAlphaInv ζ α * abkCenteredRieszDifferencePairing ψ φ α)
        (𝓝[>] 0)
        (𝓝 (abkM0 ζ * abkLogCovariancePairing ψ φ)) := by
    rcases exists_integrable_bound_abkCenteredRieszSlopeKernel_integrand hd ψ φ with
      ⟨bound, hbound_int, hbound⟩
    exact tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing_of_dominated
      hd ζ ψ φ bound
      (eventually_aestronglyMeasurable_abkCenteredRieszSlopeKernel_integrand hd ψ φ)
      hbound hbound_int
  have heq :
      ∀ᶠ α : ℝ in 𝓝[>] 0,
        (fun α =>
          ∫ r : ℝ, abkRegularizedScaleProductSection ζ ψ φ α r
            ∂volume) α =
          abkMAlphaInv ζ α * abkCenteredRieszDifferencePairing ψ φ α := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
    exact integral_abkRegularizedScaleProductSection_eq_mAlphaInv_mul_centeredRiesz
      hd ζ ψ φ hα.1 hα.2
  exact tendsto_nhds_unique (tendsto_integral_abkRegularizedScaleProductSection hd ζ ψ φ) ((tendsto_abkMAlphaInv_mul_centeredRieszDifferencePairing).congr' (heq.mono fun α h => h.symm))

/-- Final Appendix A covariance formula for the canonically normalized ABK log-correlated
Gaussian field. -/
theorem covariance_abkLogCorrelatedFieldL2Canonical_eq_logCovariancePairing {d : Nat}
    (hd : 0 < d) (ζ : ABKCutoff d) (ψ φ : MeanZeroTestFunction d) :
    cov[abkLogCorrelatedFieldL2Canonical hd ζ ψ,
        abkLogCorrelatedFieldL2Canonical hd ζ φ;
        scaleSpaceWhiteNoiseMeasure d] =
      abkLGFCovarianceConstant d * abkLogCovariancePairing ψ φ := by
  rw [covariance_abkLogCorrelatedFieldL2Canonical_eq_scale_selfConvolution_integral
    hd ζ ψ φ]
  conv_lhs => equals abkNormalizationRadicand ζ *
    (∫ r : ℝ, abkScaleProductSection ζ ψ φ r ∂volume) =>
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with r
    by_cases hr : 0 < r
    · rw [ite_eq_left hr, abkScaleProductSection_eq_selfConvolution_integral_of_pos ζ ψ φ hr]
      ring_nf
    · rw [ite_eq_right hr, show abkScaleProductSection ζ ψ φ r = 0 by simp [abkScaleProductSection, abkLogKernelProd, hr]]
      ring_nf
  rw [integral_abkScaleProductSection_eq_m0_logCovariancePairing hd ζ ψ φ]
  /- The canonical normalization converts the `M_0` logarithmic limit into the ABK covariance
prefactor. -/
  rw [← mul_assoc, abkNormalizationRadicand_mul_abkM0]

end GaussianFields
