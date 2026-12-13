/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.GlobalIndependence
public import DOZZ.Correlations.Symmetry.ReflectionChaosMeasure
public import DOZZ.Correlations.Tails.GMCRandomExponentialTest

@[expose] public noncomputable section

namespace DOZZ.Proofs

open MeasureTheory _root_.ProbabilityTheory _root_.Set
open scoped Classical _root_.ENNReal _root_.NNReal

/-! # The actual independent-copy field on the two fusion regions -/

/-- Use the first field copy on `A` and the second independent copy on its complement. -/
def reflected_decoupled_field {Ω S : Type*} (Φ : Ω → S → ℝ) (A : Set S)
    (ω : Ω × Ω) (x : S) : ℝ := A.indicator (Φ ω.1) x + Aᶜ.indicator (Φ ω.2) x

/-- The independent-copy field is a jointly measurable centered Gaussian field. -/
theorem reflected_decoupled_field_gaussian {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : IsCenteredGaussianField P Φ) (A : Set S) (hA : MeasurableSet A) :
    IsCenteredGaussianField (P.prod P) (reflected_decoupled_field Φ A) := by
  constructor
  · have h1 : Measurable (fun p : (Ω × Ω) × S => Φ p.1.1 p.2) :=
      hΦ.1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun p : (Ω × Ω) × S => Φ p.1.2 p.2) :=
      hΦ.1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (h1.indicator (measurable_snd hA)).add (h2.indicator (measurable_snd hA.compl))
  · intro n x
    have he : (fun ω i => reflected_decoupled_field Φ A ω (x i)) =
        fun ω i => A.indicator (fun _ => 1) (x i) * Φ ω.1 (x i) +
          Aᶜ.indicator (fun _ => 1) (x i) * Φ ω.2 (x i) := by
      funext ω i
      unfold reflected_decoupled_field
      rw [gluedField_indicator_eq_mul, gluedField_indicator_eq_mul Aᶜ]
    exact he ▸ isCenteredJointlyGaussian_prod_add P P _ _ (isCenteredJointlyGaussian_coord_mul P _ (hΦ.2 n x)
      (fun i => A.indicator (fun _ => (1 : ℝ)) (x i))) (isCenteredJointlyGaussian_coord_mul P _ (hΦ.2 n x)
      (fun i => Aᶜ.indicator (fun _ => (1 : ℝ)) (x i)))

/-- Within either region the covariance is unchanged; across the regions it is zero. -/
theorem reflected_decoupled_field_covariance {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : IsCenteredGaussianField P Φ) (A : Set S) (x y : S) :
    gaussianCovariance (P.prod P) (fun ω => reflected_decoupled_field Φ A ω x)
      (fun ω => reflected_decoupled_field Φ A ω y) =
      if (x ∈ A ↔ y ∈ A) then gaussianCovariance P (fun ω => Φ ω x) (fun ω => Φ ω y)
        else 0 := by
  classical
  let _ : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have h := gaussianCovariance_prod_add P P
    (fun ω => A.indicator (Φ ω) x) (fun ω => A.indicator (Φ ω) y)
    (fun ω => Aᶜ.indicator (Φ ω) x) (fun ω => Aᶜ.indicator (Φ ω) y)
    (gluedField_memLp_indicator hΦ A x) (gluedField_memLp_indicator hΦ A y)
    (gluedField_memLp_indicator hΦ Aᶜ x) (gluedField_memLp_indicator hΦ Aᶜ y)
    (gluedField_integral_indicator hΦ A x) (gluedField_integral_indicator hΦ A y)
  change gaussianCovariance (P.prod P)
    (fun ω => A.indicator (Φ ω.1) x + Aᶜ.indicator (Φ ω.2) x)
    (fun ω => A.indicator (Φ ω.1) y + Aᶜ.indicator (Φ ω.2) y) = _
  rw [h]
  unfold gaussianCovariance
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    simp only [hx, hy, mem_compl_iff, Set.indicator_of_mem, Set.indicator_of_notMem,
      iff_self, iff_false, false_iff, not_true_eq_false, not_false_eq_true,
      ite_true, ite_false, zero_mul, mul_zero, integral_zero, add_zero, zero_add]

/-- The independent-copy Wick mass is the sum of the two independent regional masses. -/
theorem reflected_decoupled_field_mass {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] (P : Measure Ω) (Φ : Ω → S → ℝ)
    (hΦ : IsCenteredGaussianField P Φ) (A : Set S) (hA : MeasurableSet A)
    (ν : Measure S) (h : S → ℝ≥0) (γ : ℝ) (ω : Ω × Ω) :
    fieldChaosMass (P.prod P) (reflected_decoupled_field Φ A) ν h γ ω =
      fieldChaosMass P Φ (ν.restrict A) h γ ω.1 +
        fieldChaosMass P Φ (ν.restrict Aᶜ) h γ ω.2 := by
  have hvar (x : S) : (∫ q, (reflected_decoupled_field Φ A q x) ^ 2 ∂P.prod P) =
      ∫ q, (Φ q x) ^ 2 ∂P := by
    simpa only [iff_self, ite_true, gaussianCovariance, pow_two] using reflected_decoupled_field_covariance P Φ hΦ A x x
  unfold fieldChaosMass
  refine (lintegral_add_compl _ hA).symm.trans ?_
  congr 1
  · apply setLIntegral_congr_fun hA
    intro x hx
    dsimp only
    rw [hvar, reflected_decoupled_field, Set.indicator_of_mem hx,
      Set.indicator_of_notMem (show x ∉ Aᶜ from (· hx)), add_zero]
  · apply setLIntegral_congr_fun hA.compl
    intro x hx
    dsimp only
    rw [hvar, reflected_decoupled_field, Set.indicator_of_notMem (show x ∉ A from hx),
      Set.indicator_of_mem hx, zero_add]

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal

/-! # Exact radial likelihood identities for the inner reflected increment

The powers of the radial likelihood identify two Gaussian tilts: `2ν` for the leading term, and
`γ` for the first-order error.
-/

/-- The reflected exponent is strictly between zero and one on the reflected charge window. -/
theorem reflected_exponent_mem_Ioo (γ α : ℝ) (hγ : 0 < γ)
    (hα : α < Q γ) (hreflect : Q γ - α < γ / 2) :
    reflectionExponent γ α ∈ Set.Ioo 0 1 := by
  unfold reflectionExponent
  constructor
  · exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hα)) hγ
  · rw [div_lt_one hγ]
    linarith

/-- The leading reflection power is exactly a Cameron–Martin likelihood at shift `2ν`. -/
theorem reflected_radial_tilt_identity (γ ν B t h : ℝ) (hγ : γ ≠ 0) :
    Real.exp (γ * B - γ * ν * (t + h) - γ ^ 2 / 2 * t) ^ (2 * ν / γ) =
      Real.exp (-(γ * ν) * t) * Real.exp (2 * ν * B - 2 * ν ^ 2 * (t + h)) := by
  rw [← Real.exp_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- The first-order error is exactly the `γ` likelihood times a deterministic scale. -/
theorem reflected_radial_first_order_tilt_identity (γ ν B t h : ℝ) :
    Real.exp (γ * B - γ * ν * (t + h) - γ ^ 2 / 2 * t) =
      Real.exp (-γ * ν * (t + h) + γ ^ 2 / 2 * h) *
        Real.exp (γ * B - γ ^ 2 / 2 * (t + h)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The scale `exp(-κt)` is the literal norm power when `t=-log r`. -/
theorem reflected_log_radius_power (κ r : ℝ) (hr : 0 < r) :
    Real.exp (-κ * (-Real.log r)) = r ^ κ := by
  rw [Real.rpow_def_of_pos hr]
  congr 1
  ring

/-! # Deterministic outer-kernel domination and the reflected limiting density -/

/-- On the retained outer region the perturbed kernel is dominated by its zero kernel. -/
theorem reflected_outer_kernel_bound (γ α₁ α₂ α₃ : ℝ) (z x : ℂ)
    (hsep : ‖z‖ ≤ ‖x‖) :
    gammaHalfKernel γ α₁ α₂ α₃ z x ≤
      2 ^ (γ ^ 2 / 2) * gammaHalfKernel γ α₁ α₂ α₃ 0 x := by
  have hk : 0 ≤ γ ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  have hdist : ‖x - z‖ ≤ 2 * ‖x‖ :=
    (norm_sub_le x z).trans (by linarith)
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hdist hk
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg x)] at hpow
  unfold gammaHalfKernel
  rw [sub_zero]
  refine le_of_le_of_eq (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by unfold normPlus; positivity) _)) (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))) ?_
  ring

/-- At zero the half-charge kernel has exactly the effective first charge `α₁-γ/2`. -/
theorem reflected_zero_kernel_weight (γ α₁ α₂ α₃ : ℝ) (x : ℂ)
    (hx : x ≠ 0) (hx1 : x ≠ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ 0 x =
      normPlus x ^ (γ * ((α₁ - γ / 2) + α₂ + α₃)) /
        (‖x‖ ^ (γ * (α₁ - γ / 2)) * ‖x - 1‖ ^ (γ * α₂)) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx1pos := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  have hprod := Real.rpow_add hxpos (γ ^ 2 / 2) (γ * (α₁ - γ / 2))
  conv at hprod => lhs; rhs; ring
  unfold gammaHalfKernel
  rw [sub_zero, hprod,
    show α₁ + α₂ + α₃ - γ / 2 = (α₁ - γ / 2) + α₂ + α₃ by ring]
  field_simp

/-- The kernel is continuous in the moving insertion for every fixed integration point. -/
theorem reflected_outer_kernel_continuous (γ α₁ α₂ α₃ : ℝ) (x : ℂ) :
    Continuous (gammaHalfKernel γ α₁ α₂ α₃ · x) := by
  exact (((Real.continuous_rpow_const
    (div_nonneg (sq_nonneg γ) (by norm_num))).comp
    (continuous_const.sub continuous_id).norm).mul_const _).div_const _

/-! # Dominated removal of the moving exterior cutoff -/

/-- The literal real half-charge density is measurable, including all prescribed root values. -/
theorem reflected_gammaHalfKernel_measurable (γ α₁ α₂ α₃ : ℝ) (z : ℂ) :
    Measurable (gammaHalfKernel γ α₁ α₂ α₃ z) := by
  unfold gammaHalfKernel normPlus
  fun_prop

/-- The moving exterior integral converges whenever its zero-kernel mass is finite. -/
theorem reflected_outer_kernel_integral_tendsto (γ α₁ α₂ α₃ ξ : ℝ) (μ : Measure ℂ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (h0 : μ {0} = 0)
    (hfin : (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ) ≠ ⊤) :
    Tendsto (fun z => ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
      ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0})
      (nhds (∫⁻ x, ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x) ∂μ)) := by
  let l := nhdsWithin 0 {z : ℂ | z ≠ 0}
  let F : ℂ → ℂ → ℝ≥0∞ := fun z =>
    {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖}.indicator
      (fun x => ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x))
  let C := ENNReal.ofReal (2 ^ (γ ^ 2 / 2))
  let G : ℂ → ℝ≥0∞ := fun x => C * ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x)
  have hnorm : Tendsto (‖·‖) l (nhds 0) := by
    simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hmeas : ∀ z, Measurable (F z) := by
    intro z
    exact (ENNReal.measurable_ofReal.comp (reflected_gammaHalfKernel_measurable γ α₁ α₂ α₃ z)).indicator
      (isClosed_le continuous_const continuous_norm).measurableSet
  have hbound : ∀ᶠ z in l, ∀ᵐ x ∂μ, F z x ≤ G x := by
    filter_upwards [(hnorm.eventually (gt_mem_nhds zero_lt_one)), self_mem_nhdsWithin] with z hz hz0
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : ‖z‖ ^ (1 - ξ) ≤ ‖x‖
    · have hr : ‖z‖ ≤ ‖z‖ ^ (1 - ξ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz0) hz.le
          (by linarith : 1 - ξ ≤ 1)
      dsimp only [F, G, C]
      rw [Set.indicator_of_mem (show x ∈ {u : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖u‖} from hx),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
      exact ENNReal.ofReal_le_ofReal (reflected_outer_kernel_bound γ α₁ α₂ α₃ z x (hr.trans hx))
    · simp only [F, Set.indicator_of_notMem (show x ∉ {u : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖u‖} from hx)]
      exact bot_le
  have hfinite : (∫⁻ x, G x ∂μ) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hx0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using h0
  have hradius : Tendsto (‖·‖ ^ (1 - ξ)) l (nhds 0) := by
    have he := sub_pos.mpr hξ₁
    have ht := (Real.continuous_rpow_const he.le).tendsto 0
    simpa only [Function.comp_def, Real.zero_rpow he.ne'] using ht.comp hnorm
  have hlimit : ∀ᵐ x ∂μ, Tendsto (F · x) l
      (nhds (ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ 0 x))) := by
    filter_upwards [hx0] with x hx
    apply (((ENNReal.continuous_ofReal.comp
      (reflected_outer_kernel_continuous γ α₁ α₂ α₃ x)).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(hradius.eventually (gt_mem_nhds (norm_pos_iff.mpr hx)))] with z hz
    simp [F, Set.indicator_of_mem (show x ∈ {u : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖u‖} from hz.le)]
  have hident (z : ℂ) : (∫⁻ x, F z x ∂μ) =
      ∫⁻ x in {x : ℂ | ‖z‖ ^ (1 - ξ) ≤ ‖x‖},
        ENNReal.ofReal (gammaHalfKernel γ α₁ α₂ α₃ z x) ∂μ := by
    exact lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet _
  simpa [hident] using tendsto_lintegral_filter_of_dominated_convergence G
    (Filter.Eventually.of_forall hmeas) hbound hfinite hlimit

/-! The literal inner kernel is squeezed between the two radial Williams weights. -/

/-- Uniform bounds for the actual half-charge kernel in the inner fusion disk. The root at
one contributes a factor tending to one with the disk radius. -/
theorem reflected_inner_kernel_squeeze (γ α₁ α₂ α₃ R η : ℝ) (z x : ℂ)
    (hR : 0 ≤ R) (hR₁ : R < 1) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hz : 0 < ‖z‖) (hx : 0 < ‖x‖)
    (hsep : ‖x‖ ≤ R * ‖z‖) (hsmall : ‖x‖ ≤ η) :
    ((1 - R) ^ (γ ^ 2 / 2) * (1 - η)⁻¹ ^ (-|γ * α₂|)) *
        (‖z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁))) ≤
      gammaHalfKernel γ α₁ α₂ α₃ z x ∧
    gammaHalfKernel γ α₁ α₂ α₃ z x ≤
      ((1 + R) ^ (γ ^ 2 / 2) * (1 - η)⁻¹ ^ |γ * α₂|) *
        (‖z‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-(γ * α₁))) := by
  have hk : 0 ≤ γ ^ 2 / 2 := by positivity
  have hηp : 0 < 1 - η := by linarith
  have hL : 1 ≤ (1 - η)⁻¹ := by
    rw [one_le_inv₀ hηp]
    linarith
  have hd1 : (1 - η) ≤ ‖x - 1‖ := by
    have hh := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one, norm_sub_rev] at hh
    linarith
  have hd2 : ‖x - 1‖ ≤ (1 - η)⁻¹ := by
    have hh := norm_sub_le x (1 : ℂ)
    rw [norm_one] at hh
    apply hh.trans
    rw [← one_div]
    apply (le_div_iff₀ hηp).mpr
    nlinarith [sq_nonneg η]
  have hlo := coulombWeight_le_rpow hL (by simpa using hd1) hd2
    (-(γ * α₂))
  have hup := coulombWeight_rpow_le hL (by simpa using hd1) hd2
    (-(γ * α₂))
  simp only [abs_neg] at hlo hup
  have hdistlo : (1 - R) * ‖z‖ ≤ ‖x - z‖ := by
    have hh := norm_sub_norm_le z x
    rw [norm_sub_rev] at hh
    nlinarith only [hh, hsep]
  have hdisthi : ‖x - z‖ ≤ (1 + R) * ‖z‖ := by
    have hh := norm_sub_le x z
    nlinarith only [hh, hsep]
  have hpowlo := Real.rpow_le_rpow (by positivity) hdistlo hk
  have hpowhi := Real.rpow_le_rpow (norm_nonneg _) hdisthi hk
  rw [Real.mul_rpow (by linarith : 0 ≤ 1-R) hz.le] at hpowlo
  rw [Real.mul_rpow (by positivity : 0 ≤ 1+R) hz.le] at hpowhi
  rw [show gammaHalfKernel γ α₁ α₂ α₃ z x =
    ‖x-z‖ ^ (γ^2/2) * ‖x‖ ^ (-(γ*α₁)) * ‖x-1‖ ^ (-(γ*α₂)) by
    unfold gammaHalfKernel normPlus
    rw [max_eq_left (hsmall.trans hη₁.le), Real.one_rpow, mul_one,
      Real.rpow_neg hx.le, Real.rpow_neg (hηp.trans_le hd1).le]
    ring]
  constructor
  · have hh' := mul_le_mul (mul_le_mul_of_nonneg_right hpowlo (Real.rpow_nonneg hx.le (-(γ*α₁)))) hlo (by positivity) (by positivity)
    linarith
  · have hh' := mul_le_mul (mul_le_mul_of_nonneg_right hpowhi (Real.rpow_nonneg hx.le (-(γ*α₁)))) hup (by positivity) (by positivity)
    linarith

/-- The extra factor from the root at one vanishes in the first, insertion-point limit. -/
theorem reflected_inner_root_factor_limit (R e : ℝ) :
    Tendsto (fun z : ℂ => (1 - R * ‖z‖)⁻¹ ^ e) (𝓝 0) (𝓝 1) := by
  have hb : Tendsto (fun z : ℂ => 1 - R * ‖z‖) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((continuous_norm.tendsto (0 : ℂ)).const_mul R)
  simpa using (hb.inv₀ (by norm_num)).rpow_const (Or.inl (by norm_num))

/-- Both scalar bounds approach one in the final large-buffer limit. -/
theorem reflected_inner_scalar_squeeze_limit (γ : ℝ) :
    Tendsto (fun h => ((1 - Real.exp (-h)) ^ (γ ^ 2 / 2),
      (1 + Real.exp (-h)) ^ (γ ^ 2 / 2))) atTop (𝓝 (1, 1)) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have hm : Tendsto (fun h => 1 - Real.exp (-h)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he
  have hp : Tendsto (fun h => 1 + Real.exp (-h)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add he
  simpa only [Real.one_rpow] using
    (hm.rpow_const (Or.inl (by norm_num))).prodMk_nhds
      (hp.rpow_const (Or.inl (by norm_num)))

/-! Ordered spatial and depth limits of the two literal kernel coefficients. -/

theorem reflected_kernel_coefficient_spatial_limits (γ α h : ℝ) :
    Tendsto (fun z : ℂ => max 1 ((1+Real.exp (-h))^(γ^2/2)*
      (1-Real.exp (-h)*‖z‖)⁻¹^|γ*α|)) (𝓝 0) (𝓝 (max 1 ((1+Real.exp (-h))^(γ^2/2)))) ∧
    Tendsto (fun z : ℂ => min 1 ((1-Real.exp (-h))^(γ^2/2)*
      (1-Real.exp (-h)*‖z‖)⁻¹^(-|γ*α|))) (𝓝 0) (𝓝 (min 1 ((1-Real.exp (-h))^(γ^2/2)))) := by
  constructor
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).max ((reflected_inner_root_factor_limit _ |γ*α|).const_mul
    ((1+Real.exp (-h))^(γ^2/2)))
  · simpa using (tendsto_const_nhds).min ((reflected_inner_root_factor_limit _ _).const_mul
    ((1-Real.exp (-h))^(γ^2/2)))

theorem reflected_kernel_coefficient_depth_limit (γ : ℝ) :
    Tendsto (fun h => (max 1 ((1+Real.exp (-h))^(γ^2/2)),
      min 1 ((1-Real.exp (-h))^(γ^2/2)))) atTop (𝓝 (1,1)) := by
  have h := reflected_inner_scalar_squeeze_limit γ
  simpa only [max_self,min_self] using
    ((tendsto_const_nhds (x := 1)).max h.snd_nhds).prodMk_nhds
      ((tendsto_const_nhds (x := 1)).min h.fst_nhds)

/-! # Remainder calculus at the punctured complex origin -/

/-- The complex norm convention agrees with a signed real remainder limit. -/
theorem isComplexLittleOAtZero_ofReal_iff (κ : ℝ) (f : ℂ → ℝ) :
    IsComplexLittleOAtZero κ (fun z => f z) ↔
      Tendsto (fun z => f z / ‖z‖ ^ κ)
        (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  simp [IsComplexLittleOAtZero, tendsto_zero_iff_norm_tendsto_zero]

/-- Addition preserves the little-o remainder convention. -/
theorem IsComplexLittleOAtZero.add {κ : ℝ} {f g : ℂ → ℂ}
    (hf : DOZZ.IsComplexLittleOAtZero κ f) (hg : DOZZ.IsComplexLittleOAtZero κ g) :
    DOZZ.IsComplexLittleOAtZero κ (fun z => f z + g z) := by
  unfold DOZZ.IsComplexLittleOAtZero at hf hg ⊢
  apply squeeze_zero (fun z => div_nonneg (norm_nonneg _) (Real.rpow_nonneg
    (norm_nonneg _) _))
  · intro z
    refine le_of_le_of_eq (div_le_div_of_nonneg_right (norm_add_le _ _) (Real.rpow_nonneg (norm_nonneg _) _)) ?_
    exact add_div _ _ _
  · simpa only [add_zero] using hf.add hg

/-- A strictly higher power of the radius is negligible at the reflected scale. -/
theorem reflected_radius_power_ratio_tendsto (κ η : ℝ) (hη : κ < η) :
    Tendsto (fun z => ‖z‖ ^ η / ‖z‖ ^ κ)
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
  have he := sub_pos.mpr hη
  have ht : Tendsto (‖·‖ ^ (η - κ))
      (nhdsWithin 0 {z : ℂ | z ≠ 0}) (nhds 0) := by
    simpa [Function.comp_def, norm_zero, Real.zero_rpow he.ne'] using (((Real.continuous_rpow_const he.le).comp continuous_norm).tendsto
      (0 : ℂ)).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Real.rpow_sub (norm_pos_iff.mpr hz) η κ

/-- Uniform power bounds suffice for every decorrelation and buffer remainder. -/
theorem isComplexLittleOAtZero_of_norm_le_power {κ η C : ℝ} {f : ℂ → ℂ}
    (hη : κ < η)
    (hb : ∀ᶠ z in nhdsWithin 0 {z : ℂ | z ≠ 0}, ‖f z‖ ≤ C * ‖z‖ ^ η) :
    DOZZ.IsComplexLittleOAtZero κ f := by
  unfold DOZZ.IsComplexLittleOAtZero
  apply squeeze_zero' (Filter.Eventually.of_forall (fun z =>
    div_nonneg (norm_nonneg (f z)) (Real.rpow_nonneg (norm_nonneg z) κ)))
  · filter_upwards [hb] with z hz
    exact le_of_le_of_eq (div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg z) κ)) (mul_div_assoc _ _ _)
  · simpa only [mul_zero] using (reflected_radius_power_ratio_tendsto κ η hη).const_mul C

/-! # Separated-region lateral covariance bounds

The plane-coordinate form of [KRV, (majkah)]. The estimate is
uniform in both angular variables and applies throughout the ξ window.
-/

/-- A logarithm near one is controlled uniformly by the relative distance. -/
theorem reflected_log_near_one_bound (x q : ℝ) (hq : 0 ≤ q) (hq₂ : q ≤ 1 / 2)
    (hlo : 1 - q ≤ x) (hhi : x ≤ 1 + q) : |Real.log x| ≤ 2 * q := by
  have hx : 0 < x := by linarith
  have hu := Real.log_le_sub_one_of_pos hx
  have hl := Real.one_sub_inv_le_log_of_pos hx
  have hinv : x⁻¹ ≤ 1 + 2 * q := by
    rw [inv_eq_one_div, div_le_iff₀ hx]
    have hm : (1 + 2 * q) * (1 - q) ≤ (1 + 2 * q) * x :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    nlinarith only [hm, hq, hq₂]
  grind

/-- Two concentric regions separated by a factor of two have small lateral cross covariance. -/
theorem reflected_lateral_cross_bound (w v : ℂ) (hw : w ≠ 0) (hv : v ≠ 0)
    (hsep : ‖v‖ ≤ ‖w‖ / 2) :
    |gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v| ≤
      2 * (‖v‖ / ‖w‖) := by
  have hwpos := norm_pos_iff.mpr hw
  have hnorm : ‖v‖ < ‖w‖ := by linarith
  have hwv : w ≠ v := fun h => hnorm.ne (congrArg norm h.symm)
  have hupper := norm_sub_le w v
  have hlower : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by
    simpa using norm_add_le (w - v) v
  have hlog := reflected_log_near_one_bound (‖w - v‖ / ‖w‖)
    (‖v‖ / ‖w‖) (div_nonneg (norm_nonneg _) hwpos.le) ((div_le_iff₀ hwpos).mpr (by linarith)) (by
      rw [← div_self hwpos.ne', ← sub_div, div_le_div_iff_of_pos_right hwpos]
      linarith only [hlower]) (by
      rw [← div_self hwpos.ne', ← add_div, div_le_div_iff_of_pos_right hwpos]
      exact hupper)
  rw [origin_lateralKernel_cancellation hw hv, max_eq_left hnorm.le]
  conv_lhs => rhs; equals -Real.log (‖w - v‖ / ‖w‖) =>
    rw [Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hwv)).ne' hwpos.ne']
    ring
  rw [abs_neg]
  exact hlog

/-- Relative-radius separation gives the cross-covariance error used by Kahane. -/
theorem reflected_lateral_cross_bound_relative (w v : ℂ) (ρ : ℝ)
    (hw : w ≠ 0) (hv : v ≠ 0) (hρ : ρ ≤ 1 / 2) (hsep : ‖v‖ ≤ ρ * ‖w‖) :
    |gffKernel w v - originRadialCovariance (-Real.log ‖w‖) v| ≤ 2 * ρ := by
  have hwpos := norm_pos_iff.mpr hw
  exact (reflected_lateral_cross_bound w v hw hv (by nlinarith)).trans
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hwpos).mpr hsep) (by norm_num))

/-! # Actual lateral cutoff covariances on separated charts

This identifies the off-diagonal limit with the literal plane lateral kernel,
then makes the identification uniform on compact sets. It is the finite-cutoff
input to the conditional Kahane comparison.
-/

/-- The radial point kernel on a lateral chart is the actual unclamped origin covariance. -/
theorem reflected_clamped_point_covariance_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (ρ : ℝ) (hρ : 0 < ρ) (x y : ℂ)
    (hx : x ∈ originLateralChart ρ) (hy : y ∈ originLateralChart ρ) :
    clampedRadialPointCovariance hc ρ x y = originRadialCovariance (-Real.log ‖x‖) y := by
  change 2 * ρ < _ at hx
  change 2 * ρ < _ at hy
  unfold clampedRadialPointCovariance
  rw [clampedLogRadius_eq ρ x (by linarith),
    clampedLogRadius_eq ρ y (by linarith),
    covariance_congr_ae (circleAverageL2_ae_eq hc _) (circleAverageL2_ae_eq hc _)]
  exact origin_circle_radial_covariance X Xc hX hc _ y

/-- Actual finite cutoff covariances tend uniformly to the lateral plane kernel off diagonal. -/
theorem reflected_lateral_cutoff_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (K : Set ℂ) (hK : IsCompact K)
    (hKU : K ⊆ originLateralChart ρ) (s η : ℝ) (hs : 0 < s) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε ε', 0 < ε → ε ≤ min d ρ →
      0 < ε' → ε' ≤ min d ρ → ∀ x ∈ K, ∀ y ∈ K, s ≤ ‖x - y‖ →
      |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
          (fun ω => originLateralCircleRegularization Xc ρ ω ε' y) -
        (gffKernel x y - originRadialCovariance (-Real.log ‖x‖) y)| < η := by
  obtain ⟨δ, hδ, hR⟩ := originCircleRadialL2_uniform_mixed_covariance_approx
    P X Xc hX hc ρ hρ K hK (η / 2) (half_pos hη)
  let d := min δ (min (s / 4) (η / 4))
  refine ⟨d, lt_min hδ (lt_min (by positivity) (by positivity)), ?_⟩
  intro ε ε' hε hεd hε' hε'd x hx y hy hxy
  have hdδ : d ≤ δ := min_le_left _ _
  have hds : d ≤ s / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdη : d ≤ η / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hεs := (hεd.trans (min_le_left _ _)).trans hds
  have hε's := (hε'd.trans (min_le_left _ _)).trans hds
  have hεη := (hεd.trans (min_le_left _ _)).trans hdη
  have hε'η := (hε'd.trans (min_le_left _ _)).trans hdη
  have hrad := hR ε ε' hε (le_min
    ((hεd.trans (min_le_left _ _)).trans hdδ) (hεd.trans (min_le_right _ _))) hε' (le_min
    ((hε'd.trans (min_le_left _ _)).trans hdδ) (hε'd.trans (min_le_right _ _))) x hx y hy
  have hcircle := abs_circleKernel_sub_gffKernel_le x y _ (Real.log (1 / ε')) (by
    rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε']
    linarith)
  rw [exp_neg_log_one_div hε, exp_neg_log_one_div hε'] at hcircle
  rw [originLateralCircleRegularization_gaussianCovariance P X Xc hX hc hm ρ hρ,
    originCircleLateralL2_covariance_expansion P X Xc hX hc ρ ρ hρ hρ x y _ _
      (originLateralChart_cutoff_lower ρ ε x (hKU hx) hε (hεd.trans (min_le_right _ _)))
      (originLateralChart_cutoff_lower ρ ε' y (hKU hy) hε' (hε'd.trans (min_le_right _ _))),
    ← gaussianCovariance_circleL2_eq P X Xc hX hc,
    isCircleAverage_covariance P X hX Xc hc]
  rw [reflected_clamped_point_covariance_eq P X Xc hX hc ρ hρ x y (hKU hx) (hKU hy)] at hrad
  have halg : ∀ A B C D : ℝ, (A - B) - (C - D) = (A - C) - (B - D) := by
    intros; ring
  rw [halg]
  exact ((abs_sub
    (circleKernel x (Real.log (1 / ε)) y (Real.log (1 / ε')) - gffKernel x y)
    (covariance (originCircleRadialL2 hc ρ x (Real.log (1 / ε)))
      (originCircleRadialL2 hc ρ y (Real.log (1 / ε'))) P -
        originRadialCovariance (-Real.log ‖x‖) y)).trans_lt (add_lt_add_of_le_of_lt hcircle hrad)).trans_le
    (by linarith)

end DOZZ.Proofs

section

/-! Actual compact admissible chaos tests in the field-mass limit Kahane interface. -/
open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal
namespace DOZZ.Proofs
open DOZZ.Assembly

/-- The actual compact admissible chaos convergence supplies exactly the finite-field mass
convergence required by the limiting negative-power Kahane comparison
`DOZZ.kahane_limit_field_negative_power`. -/
theorem reflected_admissible_field_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ : ℝ)
    (N : Ω → Measure ℂ) (hN : IsAdmissibleGMCVersion P U dens Y γ N)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : BoundedContinuousFunction ℂ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfK : tsupport f ⊆ K) (R₀ : ℝ) (hR₀ : Real.exp (-R₀) ≤ ε₀) :
    IsFiniteMeasure ((logRegularizationReference U dens).restrict K) ∧
    TendstoInMeasure P
      (fun r ω => (fieldChaosMass P
        (fun ω x => Y ω (Real.exp (-max r R₀)) x)
        ((logRegularizationReference U dens).restrict K)
        (fun x => (f x).toNNReal) γ ω).toReal) atTop
      (fun ω => ∫ x, f x ∂N ω) := by
  have hfin : IsFiniteMeasure ((logRegularizationReference U dens).restrict K) :=
    ⟨by simpa using lt_top_iff_ne_top.mpr (admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU)⟩
  refine ⟨hfin, ?_⟩
  have hf0 : ∀ x ∉ K, f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
  have hr (r : ℝ) : Real.exp (-max r R₀) ≤ ε₀ :=
    (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))).trans hR₀
  have hi (r : ℝ) := admissibleCutoff_integrand_integrable_ae P U dens ε₀ Y hY K hK hKU
    γ (max r R₀) (hr r) ‖f‖ f f.continuous.measurable
    (fun x => f.norm_coe_le_norm x) hf0
  have he (r : ℝ) : (fun ω => regularizedLogChaosTestMass P U dens Y γ (max r R₀) ω f) =ᵐ[P]
      (fun ω => (fieldChaosMass P (fun ω x => Y ω (Real.exp (-max r R₀)) x)
        ((logRegularizationReference U dens).restrict K)
        (fun x => (f x).toNNReal) γ ω).toReal) := by
    filter_upwards [hi r] with ω hω
    have hnon : ∀ᵐ x ∂(logRegularizationReference U dens).restrict K,
        0 ≤ f x * Real.exp (γ * Y ω (Real.exp (-max r R₀)) x - γ ^ 2 / 2 *
          ∫ ω', Y ω' (Real.exp (-max r R₀)) x ^ 2 ∂P) :=
      ae_of_all _ fun x => mul_nonneg (hf x) (Real.exp_pos _).le
    conv_rhs => rhs; equals ∫⁻ x, ENNReal.ofReal (f x * Real.exp (γ * Y ω (Real.exp (-max r R₀)) x - γ ^ 2 / 2 *
      ∫ ω', Y ω' (Real.exp (-max r R₀)) x ^ 2 ∂P))
        ∂(logRegularizationReference U dens).restrict K =>
      apply lintegral_congr
      intro x
      exact (ENNReal.ofReal_mul (hf x)).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hω.integrableOn hnon,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)]
    exact (integral_restrict_eq_integral_of_zero_on_compl _ K hK.measurableSet _
      (fun x hx => by grind)).symm
  exact TendstoInMeasure.congr he (Filter.EventuallyEq.refl _ _)
    ((hN.2.2.2 f (hK.of_isClosed_subset (isClosed_tsupport _) hfK) (hfK.trans hKU)).comp (tendsto_atTop_mono (le_max_left · R₀) tendsto_id))

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Identifying nonnegative compact real tests with their extended-real masses. -/

/-! Joint measurability of full chart masses, including unbounded radial weights. -/

/-- Local finiteness on the open chart suffices for joint measurability of an arbitrary
measurable nonnegative parameter weight; no global finiteness of the lateral measure is assumed. -/
theorem reflected_chart_parameter_mass_measurable
    {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (U : Set ℂ) (hU : IsOpen U) (N : Ω → Measure ℂ) (hN : Measurable N)
    (hfin : ∀ ω K, IsCompact K → K ⊆ U → N ω K < ⊤)
    (F : A × ℂ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun p : A × Ω => ∫⁻ x in U, F (p.1, x) ∂N p.2) := by
  let _ : LocallyCompactSpace U := hU.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K : ℕ → Set ℂ := fun n => Subtype.val '' E n
  have hK (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKU (n : ℕ) : K n ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hKm : Monotone K := fun _ _ hnm => image_mono (E.subset hnm)
  have hKe : (⋃ n, K n) = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, hx⟩
      exact hKU n hx
    · intro hx
      obtain ⟨n, hn⟩ := E.exists_mem ⟨x, hx⟩
      exact mem_iUnion.mpr ⟨n, ⟨⟨x, hx⟩, hn, rfl⟩⟩
  let NF : Ω → ℕ → FiniteMeasure ℂ := fun ω n =>
    ⟨(N ω).restrict (K n), ⟨by simpa only [Measure.restrict_apply_univ] using
      (hfin ω _ (hK n) (hKU n))⟩⟩
  have hNF (n : ℕ) : Measurable (fun ω => NF ω n) := Measurable.subtype_mk
    ((measurable_measure_restrict _ (hK n).measurableSet).comp hN)
  have hi (p : A × Ω) : (∫⁻ x in U, F (p.1, x) ∂N p.2) =
      ⨆ n, ∫⁻ x, F (p.1, x) ∂NF p.2 n := hKe.symm ▸ setLIntegral_iUnion_of_directed _ hKm.directed_le
  simp_rw [hi]
  apply Measurable.iSup
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter hF).comp
    (measurable_fst.prodMk ((hNF n).comp measurable_snd))

/-! Measurable plane-mass codes on arbitrary measure inputs for the stopped-past observable. -/

/-- A finite restriction with a measurable zero fallback. -/
def reflectedFinitePlaneRestriction (K : Set ℂ) (μ : Measure ℂ) : FiniteMeasure ℂ :=
  if h : μ K < ⊤ then ⟨μ.restrict K,isFiniteMeasure_restrict.mpr h.ne⟩ else 0

theorem reflected_finitePlaneRestriction_measurable (K : Set ℂ) (hK : MeasurableSet K) :
    Measurable (reflectedFinitePlaneRestriction K) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : (fun μ => (reflectedFinitePlaneRestriction K μ : Measure ℂ) s) =
      (fun μ => if μ K < ⊤ then μ (s ∩ K) else 0) := by
    funext μ
    by_cases h : μ K < ⊤
    · simp [reflectedFinitePlaneRestriction,h,Measure.restrict_apply hs]
    · simp [reflectedFinitePlaneRestriction,h]
  exact he ▸ Measurable.ite (measurableSet_lt (Measure.measurable_coe hK) measurable_const) (Measure.measurable_coe (hs.inter hK)) measurable_const

def reflectedPuncturedPlane : Set ℂ := ({0} : Set ℂ)ᶜ

/-- A fixed compact exhaustion of the punctured plane. -/
def reflectedPuncturedExhaustion : CompactExhaustion reflectedPuncturedPlane := by
  let _ : LocallyCompactSpace reflectedPuncturedPlane :=
    (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.locallyCompactSpace
  exact CompactExhaustion.choice _

def reflectedPuncturedCompact (n : ℕ) : Set ℂ :=
  Subtype.val '' reflectedPuncturedExhaustion n

/-- A globally measurable code agrees with the full punctured mass on locally finite inputs. -/
def reflectedPuncturedMassCode {A : Type*} (F : A × ℂ → ℝ≥0∞)
    (p : A × Measure ℂ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∫⁻ x, F (p.1,x) ∂(reflectedFinitePlaneRestriction (reflectedPuncturedCompact n) p.2 : Measure ℂ)

theorem reflected_puncturedMassCode_measurable {A : Type*} [MeasurableSpace A]
    (F : A × ℂ → ℝ≥0∞) (hF : Measurable F) : Measurable (reflectedPuncturedMassCode F) := by
  apply Measurable.iSup
  intro n
  exact (measurable_lintegral_finiteMeasure_parameter hF).comp
    (measurable_fst.prodMk ((reflected_finitePlaneRestriction_measurable _ ((reflectedPuncturedExhaustion.isCompact n).image continuous_subtype_val).measurableSet).comp measurable_snd))

theorem reflected_puncturedMassCode_eq {A : Type*} (F : A × ℂ → ℝ≥0∞)
    (p : A) (μ : Measure ℂ)
    (hfin : ∀ K, IsCompact K → K ⊆ ({0})ᶜ → μ K < ⊤) :
    reflectedPuncturedMassCode F (p,μ) = ∫⁻ x in ({0})ᶜ, F (p,x) ∂μ := by
  have hK (n : ℕ) : IsCompact (reflectedPuncturedCompact n) :=
    (reflectedPuncturedExhaustion.isCompact n).image continuous_subtype_val
  have hK0 (n : ℕ) : reflectedPuncturedCompact n ⊆ ({0})ᶜ := by
    rintro x ⟨y,-,rfl⟩
    exact y.property
  have hKm : Monotone reflectedPuncturedCompact := fun _ _ h => image_mono
    (reflectedPuncturedExhaustion.subset h)
  have hKe : (⋃ n,reflectedPuncturedCompact n) = ({0})ᶜ := by
    ext x
    constructor
    · rintro ⟨-,⟨n,rfl⟩,hx⟩
      exact hK0 n hx
    · intro hx
      obtain ⟨n,hn⟩ := reflectedPuncturedExhaustion.exists_mem ⟨x,hx⟩
      exact mem_iUnion.mpr ⟨n,⟨⟨x,hx⟩,hn,rfl⟩⟩
  unfold reflectedPuncturedMassCode
  have he (n : ℕ) : reflectedFinitePlaneRestriction (reflectedPuncturedCompact n) μ =
      μ.restrict (reflectedPuncturedCompact n) := by
    simp [reflectedFinitePlaneRestriction,hfin _ (hK n) (hK0 n)]
  simp_rw [he]
  exact hKe.symm ▸ (setLIntegral_iUnion_of_directed _ hKm.directed_le).symm

/-! Preserving the exact common-Gaussian comparison factor at the chaos limit. -/

/-- A common independent Gaussian has the exact Wick factor for any limiting mass observable,
without assuming that its negative moment is finite. -/
theorem reflected_common_scalar_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : AEMeasurable Z P) (γ c p : ℝ) :
    (∫⁻ u : Ω × ℝ, ENNReal.ofReal
      (Real.exp (γ*c*u.2-γ^2/2*c^2) * Z u.1) ^ p ∂P.prod (gaussianReal 0 1)) =
      ENNReal.ofReal (Real.exp (γ^2*c^2/2*(p^2-p))) *
        ∫⁻ ω, ENNReal.ofReal (Z ω) ^ p ∂P := by
  let Q := gaussianReal 0 1
  let G : ℝ → ℝ := fun z => Real.exp (γ*c*z-γ^2/2*c^2)
  have hGp (z : ℝ) : G z ^ p =
      Real.exp (-(p*(γ^2/2*c^2))) * Real.exp ((p*γ*c)*z) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, ← Real.exp_add]
    congr 1
    ring
  have hGi : Integrable (G · ^ p) Q := by
    simp_rw [hGp]
    exact (integrable_exp_mul_gaussianReal (p*γ*c)).const_mul _
  have hGmean : (∫ z, G z ^ p ∂Q) = Real.exp (γ^2*c^2/2*(p^2-p)) := by
    simp_rw [hGp]
    rw [integral_const_mul]
    have hm : (∫ z : ℝ, Real.exp ((p*γ*c)*z) ∂Q) = Real.exp ((p*γ*c)^2/2) := by
      change mgf id Q _ = _
      rw [mgf_id_gaussianReal]
      simp
    rw [hm, ← Real.exp_add]
    congr 1
    ring
  have hH : (∫⁻ z, ENNReal.ofReal (G z) ^ p ∂Q) =
      ENNReal.ofReal (Real.exp (γ^2*c^2/2*(p^2-p))) := by
    conv_lhs => arg 2; equals fun z => ENNReal.ofReal (G z ^ p) =>
      funext z
      exact ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)
    rw [← ofReal_integral_eq_lintegral_ofReal hGi
      (ae_of_all _ fun z => Real.rpow_nonneg (Real.exp_pos _).le p), hGmean]
  have hGm : AEMeasurable (fun z => ENNReal.ofReal (G z) ^ p) Q := by
    have hm : Measurable G := by fun_prop
    exact hm.ennreal_ofReal.aemeasurable.pow_const p
  have he (u : Ω × ℝ) : ENNReal.ofReal (G u.2 * Z u.1) ^ p =
      ENNReal.ofReal (Z u.1) ^ p * ENNReal.ofReal (G u.2) ^ p := by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, mul_comm]
  change (∫⁻ u : Ω × ℝ, ENNReal.ofReal (G u.2 * Z u.1) ^ p ∂P.prod Q) = _
  simp_rw [he]
  rw [lintegral_prod_mul (hZ.ennreal_ofReal.pow_const p) hGm, hH, mul_comm]

/-- The literal common-Gaussian field mass converges to the multiplied actual limiting mass. -/
theorem reflected_common_scalar_field_limit
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Φ : ℝ → Ω → S → ℝ)
    (hΦ : ∀ r, IsCenteredGaussianField P (Φ r))
    (ν : Measure S) (h : S → ℝ≥0) (γ c : ℝ) (Z : Ω → ℝ)
    (hconv : TendstoInMeasure P (fun r ω => (fieldChaosMass P (Φ r) ν h γ ω).toReal) atTop Z) :
    TendstoInMeasure (P.prod (gaussianReal 0 1))
      (fun r u => (fieldChaosMass (P.prod (gaussianReal 0 1))
        (fun u x => Φ r u.1 x + c*u.2) ν h γ u).toReal) atTop
      (fun u : Ω × ℝ => Real.exp (γ*c*u.2-γ^2/2*c^2) * Z u.1) := by
  have hG : Measurable (fun u : Ω × ℝ => Real.exp (γ*c*u.2-γ^2/2*c^2)) := by fun_prop
  apply TendstoInMeasure.congr _ (Filter.EventuallyEq.refl _ _) (tendstoInMeasure_mul_same_space _ _ _ hG (tendstoInMeasure_measurePreserving P (P.prod (gaussianReal 0 1))
    Prod.fst measurePreserving_fst _ _ atTop hconv))
  intro r
  apply ae_of_all
  rintro ⟨ω, z⟩
  simp [fieldChaosMass_independent_common_scalar_factor P _ (hΦ r) ν h γ c ω z,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-! Two-sided lateral comparison passes through the actual mass limits in probability. -/

/-- The exact comparison factor survives cutoff removal using the limiting Kahane comparison
`DOZZ.kahane_limit_field_negative_power`. No convergence of negative moments or uniform
integrability is assumed. -/
theorem reflected_kahane_decoupling_limit
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Φ : ℝ → Ω → S → ℝ)
    (hΦ : ∀ r, IsCenteredGaussianField P (Φ r)) (A : Set S) (hA : MeasurableSet A)
    (ν : Measure S) [IsFiniteMeasure ν] (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ b : ℝ≥0, ∀ x, h x ≤ b) (γ q c : ℝ) (hq : 0 < q)
    (hcross : ∀ r, ∀ᵐ xy ∂ν.prod ν, ¬(xy.1 ∈ A ↔ xy.2 ∈ A) →
      |gaussianCovariance P (fun ω => Φ r ω xy.1) (fun ω => Φ r ω xy.2)| ≤ c ^ 2)
    (ZX : Ω → ℝ) (ZY : Ω × Ω → ℝ)
    (hXconv : TendstoInMeasure P
      (fun r ω => (fieldChaosMass P (Φ r) ν h γ ω).toReal) atTop ZX)
    (hYconv : TendstoInMeasure (P.prod P)
      (fun r ω => (fieldChaosMass (P.prod P) (reflected_decoupled_field (Φ r) A)
        ν h γ ω).toReal) atTop ZY) :
    let m := ENNReal.ofReal (Real.exp (γ ^ 2 * c ^ 2 / 2 * (q ^ 2 + q)))
    (∫⁻ ω, ENNReal.ofReal (ZX ω) ^ (-q) ∂P) ≤
      m * (∫⁻ ω, ENNReal.ofReal (ZY ω) ^ (-q) ∂P.prod P) ∧
    (∫⁻ ω, ENNReal.ofReal (ZY ω) ^ (-q) ∂P.prod P) ≤
      m * (∫⁻ ω, ENNReal.ofReal (ZX ω) ^ (-q) ∂P) := by
  let Ψ := fun r => reflected_decoupled_field (Φ r) A
  have hΨ (r : ℝ) := reflected_decoupled_field_gaussian P (Φ r) (hΦ r) A hA
  have hsand (r : ℝ) (x y : S)
      (hb : ¬(x ∈ A ↔ y ∈ A) →
        |gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y)| ≤ c ^ 2) :
      gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y) ≤
        gaussianCovariance (P.prod P) (fun ω => Ψ r ω x) (fun ω => Ψ r ω y) + c^2 ∧
      gaussianCovariance (P.prod P) (fun ω => Ψ r ω x) (fun ω => Ψ r ω y) ≤
        gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y) + c^2 := by
    rw [reflected_decoupled_field_covariance P (Φ r) (hΦ r) A x y]
    by_cases he : x ∈ A ↔ y ∈ A
    · exact ite_eq_left he ▸ ⟨le_add_of_nonneg_right (sq_nonneg c), le_add_of_nonneg_right (sq_nonneg c)⟩
    · grind
  have hu (r : ℝ) (x y : S)
      (hb : ¬(x ∈ A ↔ y ∈ A) →
        |gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y)| ≤ c ^ 2) :
      gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y) ≤
        gaussianCovariance ((P.prod P).prod (gaussianReal 0 1))
          (fun u => Ψ r u.1 x + c*u.2) (fun u => Ψ r u.1 y + c*u.2) := by
    rw [gaussianCovariance_field_independent_common_scalar_add (P.prod P) (Ψ r) (hΨ r) c]
    exact (hsand r x y hb).1
  have hl (r : ℝ) (x y : S)
      (hb : ¬(x ∈ A ↔ y ∈ A) →
        |gaussianCovariance P (fun ω => Φ r ω x) (fun ω => Φ r ω y)| ≤ c ^ 2) :
      gaussianCovariance (P.prod P) (fun ω => Ψ r ω x) (fun ω => Ψ r ω y) ≤
        gaussianCovariance (P.prod (gaussianReal 0 1))
          (fun u => Φ r u.1 x + c*u.2) (fun u => Φ r u.1 y + c*u.2) := by
    rw [gaussianCovariance_field_independent_common_scalar_add P (Φ r) (hΦ r) c]
    exact (hsand r x y hb).2
  have hup := DOZZ.kahane_limit_field_negative_power P ((P.prod P).prod (gaussianReal 0 1))
    Φ (fun r u x => Ψ r u.1 x + c*u.2) hΦ
    (fun r => independent_common_scalar_add_isCenteredGaussianField (P.prod P) (Ψ r) (hΨ r) c)
    ν h hh hhb γ q hq
    (fun r => (hcross r).mono fun xy => hu r xy.1 xy.2)
    (fun r => ae_of_all _ fun x => by simpa [gaussianCovariance, pow_two] using hu r x x (fun he => False.elim (he Iff.rfl)))
    ZX (fun u => Real.exp (γ*c*u.2-γ^2/2*c^2)*ZY u.1) hXconv
    (reflected_common_scalar_field_limit (P.prod P) Ψ hΨ ν h γ c ZY hYconv)
  have hlo := DOZZ.kahane_limit_field_negative_power (P.prod P) (P.prod (gaussianReal 0 1))
    Ψ (fun r u x => Φ r u.1 x + c*u.2) hΨ
    (fun r => independent_common_scalar_add_isCenteredGaussianField P (Φ r) (hΦ r) c)
    ν h hh hhb γ q hq
    (fun r => (hcross r).mono fun xy => hl r xy.1 xy.2)
    (fun r => ae_of_all _ fun x => by simpa [gaussianCovariance, pow_two] using hl r x x (fun he => False.elim (he Iff.rfl)))
    ZY (fun u => Real.exp (γ*c*u.2-γ^2/2*c^2)*ZX u.1) hYconv
    (reflected_common_scalar_field_limit P Φ hΦ ν h γ c ZX hXconv)
  simp only [ENNReal.rpow_eq_pow] at hup hlo
  rw [reflected_common_scalar_moment (P.prod P) ZY (hYconv.aemeasurable fun r =>
    (centeredGaussianField_fieldChaosMass_measurable (P.prod P) (Ψ r) (hΨ r) ν h hh γ).ennreal_toReal.aemeasurable) γ c (-q)] at hup
  rw [reflected_common_scalar_moment P ZX (hXconv.aemeasurable fun r =>
    (centeredGaussianField_fieldChaosMass_measurable P (Φ r) (hΦ r) ν h hh γ).ennreal_toReal.aemeasurable) γ c (-q)] at hlo
  simpa using And.intro hup hlo

end DOZZ.Proofs

section

/-! Actual compact test convergence for the independently copied lateral chaos. -/
open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal
namespace DOZZ.Proofs
open DOZZ.Assembly

/-- Disjoint compact tests in the actual admissible chaos retain their sum limit after one
region is evaluated on an independent source copy. -/
theorem reflected_admissible_copied_test_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ) (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (γ : ℝ)
    (N : Ω → Measure ℂ) (hN : IsAdmissibleGMCVersion P U dens Y γ N)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (A : Set ℂ) (hA : MeasurableSet A)
    (f₀ f₁ : BoundedContinuousFunction ℂ ℝ) (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x)
    (hf₀K : tsupport f₀ ⊆ K) (hf₁K : tsupport f₁ ⊆ K)
    (hf₀A : tsupport f₀ ⊆ A) (hf₁A : tsupport f₁ ⊆ Aᶜ)
    (R₀ : ℝ) (hR₀ : Real.exp (-R₀) ≤ ε₀)
    (hΦ : ∀ r : ℝ, IsCenteredGaussianField P (fun ω x => Y ω (Real.exp (-max r R₀)) x)) :
    TendstoInMeasure (P.prod P)
      (fun r ω => (fieldChaosMass (P.prod P)
        (reflected_decoupled_field (fun ω x => Y ω (Real.exp (-max r R₀)) x) A)
        ((logRegularizationReference U dens).restrict K)
        (fun x => (f₀ x + f₁ x).toNNReal) γ ω).toReal) atTop
      (fun ω => (∫ x, f₀ x ∂N ω.1) + ∫ x, f₁ x ∂N ω.2) := by
  let ν := (logRegularizationReference U dens).restrict K
  obtain ⟨hν, hc₀⟩ := reflected_admissible_field_test_limit P U dens ε₀ Y hY γ N hN
    K hK hKU f₀ hf₀ hf₀K R₀ hR₀
  let _ := hν
  let Φ := fun r ω => Y ω (Real.exp (-max r R₀))
  have h0 (x : ℂ) (hx : x ∉ A) :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hf₀A h))
  have h1 (x : ℂ) (hx : x ∈ A) :=
    image_eq_zero_of_notMem_tsupport (hf₁A · hx)
  have he (r : ℝ) (ω : Ω × Ω) :
      fieldChaosMass (P.prod P) (reflected_decoupled_field (Φ r) A) ν
        (fun x => (f₀ x + f₁ x).toNNReal) γ ω =
      fieldChaosMass P (Φ r) ν (fun x => (f₀ x).toNNReal) γ ω.1 +
        fieldChaosMass P (Φ r) ν (fun x => (f₁ x).toNNReal) γ ω.2 := by
    rw [reflected_decoupled_field_mass P (Φ r) (hΦ r) A hA]
    congr 1
    · unfold fieldChaosMass
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro x
      dsimp only
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx, h1 x hx, add_zero]
      · rw [indicator_of_notMem hx, h0 x hx, Real.toNNReal_zero, ENNReal.coe_zero, zero_mul]
    · unfold fieldChaosMass
      rw [← lintegral_indicator hA.compl]
      apply lintegral_congr
      intro x
      dsimp only
      by_cases hx : x ∈ A
      · rw [indicator_of_notMem (show x ∉ Aᶜ from (· hx)), h1 x hx,
          Real.toNNReal_zero, ENNReal.coe_zero, zero_mul]
      · rw [indicator_of_mem (show x ∈ Aᶜ from hx), h0 x hx, zero_add]
  have ht := tendstoInMeasure_sub (P.prod P) _ _ _ _ (tendstoInMeasure_measurePreserving P (P.prod P) Prod.fst
    measurePreserving_fst _ _ atTop hc₀) (tendstoInMeasure_mul_same_space _ _
    (fun _ : Ω × Ω => (-1 : ℝ)) measurable_const (tendstoInMeasure_measurePreserving P (P.prod P) Prod.snd
      measurePreserving_snd _ _ atTop (reflected_admissible_field_test_limit P U dens ε₀ Y hY γ N hN
        K hK hKU f₁ hf₁ hf₁K R₀ hR₀).2))
  simp only [neg_one_mul, sub_neg_eq_add] at ht
  apply TendstoInMeasure.congr _ (Filter.EventuallyEq.refl _ _) ht
  intro r
  have hfinite (f : BoundedContinuousFunction ℂ ℝ) :=
    centeredGaussianField_fieldChaosMass_ne_top_ae P (Φ r) (hΦ r) ⟨ν, inferInstance⟩
      (fun x => (f x).toNNReal) f.continuous.measurable.real_toNNReal
      ⟨‖f‖.toNNReal, fun x => Real.toNNReal_mono ((le_abs_self (f x)).trans (f.norm_coe_le_norm x))⟩ γ
  have hfin₀ : ∀ᵐ ω : Ω × Ω ∂P.prod P,
      fieldChaosMass P (Φ r) ν (fun x => (f₀ x).toNNReal) γ ω.1 ≠ ⊤ :=
    measurePreserving_fst.quasiMeasurePreserving.ae (hfinite f₀)
  have hfin₁ : ∀ᵐ ω : Ω × Ω ∂P.prod P,
      fieldChaosMass P (Φ r) ν (fun x => (f₁ x).toNNReal) γ ω.2 ≠ ⊤ :=
    measurePreserving_snd.quasiMeasurePreserving.ae (hfinite f₁)
  filter_upwards [hfin₀, hfin₁] with ω hω hω'
  rw [he, ENNReal.toReal_add hω hω']

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Actual limiting lateral-chaos comparison on separated compact tests. -/

/-- The actual limiting lateral chaos obeys the two-sided independent-region comparison.
Both cutoff convergence hypotheses are proved from its admissible-version carrier. -/
theorem reflected_lateral_compact_chaos_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (ρ : ℝ) (hρ : 0 < ρ) (γ : ℝ) (N : Ω → Measure ℂ)
    (hN : IsAdmissibleGMCVersion P (originLateralChart ρ) originLateralPlaneDensity
      (originLateralCircleRegularization Xc ρ) γ N)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ originLateralChart ρ)
    (A : Set ℂ) (hA : MeasurableSet A)
    (R r η : ℝ) (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2) (hr : 0 < r) (hη : 0 < η)
    (hinner : ∀ x ∈ K, x ∈ A → ‖x‖ ≤ R*r)
    (houter : ∀ x ∈ K, x ∉ A → r ≤ ‖x‖)
    (f₀ f₁ : BoundedContinuousFunction ℂ ℝ) (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₁ : ∀ x, 0 ≤ f₁ x)
    (hf₀K : tsupport f₀ ⊆ K) (hf₁K : tsupport f₁ ⊆ K)
    (hf₀A : tsupport f₀ ⊆ A) (hf₁A : tsupport f₁ ⊆ Aᶜ)
    (q : ℝ) (hq : 0 < q) :
    let m := ENNReal.ofReal (Real.exp (γ^2*(2*R+η)/2*(q^2+q)))
    (∫⁻ ω, ENNReal.ofReal (∫ x, (f₀+f₁) x ∂N ω) ^ (-q) ∂P) ≤
      m * (∫⁻ ω : Ω × Ω, ENNReal.ofReal
        ((∫ x, f₀ x ∂N ω.1) + ∫ x, f₁ x ∂N ω.2) ^ (-q) ∂P.prod P) ∧
    (∫⁻ ω : Ω × Ω, ENNReal.ofReal
        ((∫ x, f₀ x ∂N ω.1) + ∫ x, f₁ x ∂N ω.2) ^ (-q) ∂P.prod P) ≤
      m * (∫⁻ ω, ENNReal.ofReal (∫ x, (f₀+f₁) x ∂N ω) ^ (-q) ∂P) := by
  /- The actual cutoff cross-covariance bound is the radius ratio plus an arbitrary cutoff error. -/
  have reflected_lateral_cutoff_cross_bound (R s η : ℝ) (hR : R ≤ 1 / 2) (hs : 0 < s)
      (hη : 0 < η) :
      ∃ d : ℝ, 0 < d ∧ ∀ ε ε', 0 < ε → ε ≤ min d ρ →
        0 < ε' → ε' ≤ min d ρ → ∀ x ∈ K, ∀ y ∈ K,
        s ≤ ‖x - y‖ → ‖y‖ ≤ R * ‖x‖ →
        |gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
          (fun ω => originLateralCircleRegularization Xc ρ ω ε' y)| ≤ 2 * R + η := by
    obtain ⟨d, hd, hb⟩ := reflected_lateral_cutoff_uniform P X Xc hX hc hm ρ hρ K hK hKU s η hs hη
    refine ⟨d, hd, ?_⟩
    intro ε ε' hε hεd hε' hε'd x hx y hy hxy hrelative
    have hlimit := hb ε ε' hε hεd hε' hε'd x hx y hy hxy
    have hkernel := reflected_lateral_cross_bound_relative x y R
      (originLateralChart_ne_zero ρ hρ x (hKU hx))
      (originLateralChart_ne_zero ρ hρ y (hKU hy)) hR hrelative
    have htri := abs_sub_le
      (gaussianCovariance P (fun ω => originLateralCircleRegularization Xc ρ ω ε x)
        (fun ω => originLateralCircleRegularization Xc ρ ω ε' y))
      (gffKernel x y - originRadialCovariance (-Real.log ‖x‖) y) 0
    grind
  let _ : IsProbabilityMeasure P := hX.1
  let Y := originLateralCircleRegularization Xc ρ
  have hY := originLateralCircleRegularization_admissible P X Xc hX hc hm ρ hρ
  have hs : 0 < (1-R)*r := mul_pos (by linarith) hr
  obtain ⟨d, hd, hb⟩ := reflected_lateral_cutoff_cross_bound R _ η hR hs hη
  let δ := min d (min ρ 1)
  let R₀ := -Real.log δ
  have hR₀ : Real.exp (-R₀) = δ := by rw [neg_neg, Real.exp_log (lt_min hd (lt_min hρ (by norm_num)))]
  have hR₀ρ : Real.exp (-R₀) ≤ min ρ 1 := hR₀ ▸ min_le_right _ _
  have hcut (a : ℝ) : Real.exp (-max a R₀) ≤ min d ρ := by
    apply (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))).trans
    exact hR₀ ▸ le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  let Φ := fun a ω => Y ω (Real.exp (-max a R₀))
  have hΦ (a : ℝ) : IsCenteredGaussianField P (Φ a) := by
    constructor
    · exact originLateralCircleRegularization_measurableAtScale Xc hm ρ hρ _
    · intro n xs
      exact originLateralCircleRegularization_gaussian P X Xc hX hc hm ρ hρ n
        (fun i => (Real.exp (-max a R₀), xs i))
  let f := f₀+f₁
  obtain ⟨hν, hXc⟩ := reflected_admissible_field_test_limit P _ _ _ Y hY γ N hN
    K hK hKU f (fun x => add_nonneg (hf₀ x) (hf₁ x)) ((tsupport_add f₀ f₁).trans (union_subset hf₀K hf₁K)) R₀ hR₀ρ
  let ν := (logRegularizationReference (originLateralChart ρ) originLateralPlaneDensity).restrict K
  let _ := hν
  have ho (a : ℝ) (x y : ℂ) (hxK : x ∈ K) (hyK : y ∈ K)
      (hx : x ∉ A) (hy : y ∈ A) :
      |gaussianCovariance P (fun ω => Φ a ω x) (fun ω => Φ a ω y)| ≤ 2*R+η := by
    have hxo := houter x hxK hx
    have hyi := hinner y hyK hy
    exact hb _ _ (Real.exp_pos _) (hcut a) (Real.exp_pos _) (hcut a) x hxK y hyK (by
      have hh := norm_sub_norm_le x y
      linarith only [hxo, hyi, hh]) (hyi.trans (mul_le_mul_of_nonneg_left hxo hR0))
  have hbill : 0 ≤ 2*R+η := by linarith
  have hcross (a : ℝ) : ∀ᵐ xy ∂ν.prod ν, ¬(xy.1 ∈ A ↔ xy.2 ∈ A) →
      |gaussianCovariance P (fun ω => Φ a ω xy.1) (fun ω => Φ a ω xy.2)| ≤
        (Real.sqrt (2*R+η))^2 := by
    have hk : ∀ᵐ x ∂ν, x ∈ K := ae_restrict_mem hK.measurableSet
    filter_upwards [((Measure.quasiMeasurePreserving_fst).ae hk), ((Measure.quasiMeasurePreserving_snd).ae hk)] with xy hxK hyK hne
    rw [Real.sq_sqrt hbill]
    by_cases hx : xy.1 ∈ A
    · have he : gaussianCovariance P (fun ω => Φ a ω xy.1) (fun ω => Φ a ω xy.2) =
          gaussianCovariance P (fun ω => Φ a ω xy.2) (fun ω => Φ a ω xy.1) := by
        simp [gaussianCovariance, mul_comm]
      exact he ▸ ho a _ _ hyK hxK (fun hy => hne ⟨fun _ => hy, fun _ => hx⟩) hx
    · exact ho a _ _ hxK hyK hx (by
        by_contra hh
        exact hne ⟨fun h => False.elim (hx h), fun h => False.elim (hh h)⟩)
  have hc' := reflected_kahane_decoupling_limit P Φ hΦ A hA ν (fun x => (f x).toNNReal)
    f.continuous.measurable.real_toNNReal ⟨‖f‖.toNNReal, fun x => Real.toNNReal_mono ((le_abs_self _).trans (f.norm_coe_le_norm x))⟩ γ q (Real.sqrt (2*R+η)) hq hcross _ _ hXc (reflected_admissible_copied_test_limit P _ _ _ Y hY γ N hN K hK hKU
      A hA f₀ f₁ hf₀ hf₁ hf₀K hf₁K hf₀A hf₁A R₀ hR₀ρ hΦ)
  simpa only [Real.sq_sqrt hbill] using hc'

/-! One actual measurable lateral carrier on the entire punctured plane. -/

/-- Radial removal preserves finite mass on every compact set away from the origin, for
every continuous radial path and every finite input measure. -/
theorem reflected_removed_mass_compact_finite (γ : ℝ) (A : TwoSidedPath)
    (μ : Measure ℂ) [IsFiniteMeasure μ] (K : Set ℂ) (hK : IsCompact K)
    (hK0 : K ⊆ ({0})ᶜ) :
    μ.withDensity (lateralRadialWeight γ A) K < ⊤ := by
  let f : ℂ → ℝ := fun x => Real.exp (-γ*A (-Real.log ‖x‖)+γ*Q γ*|Real.log ‖x‖|)
  have hc : ContinuousOn f K := by
    intro x hx
    have hl :=
      continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr (hK0 hx))
    exact ((continuousAt_const.mul (A.continuous.continuousAt.comp hl.neg)).add
      (continuousAt_const.mul hl.abs)).rexp.continuousWithinAt
  rw [withDensity_apply _ hK.measurableSet]
  conv_lhs => equals ∫⁻ x in K, ENNReal.ofReal (f x) ∂μ =>
    apply setLIntegral_congr_fun hK.measurableSet
    intro x hx
    simp only [lateralRadialWeight, ite_eq_right (norm_ne_zero_iff.mpr (hK0 hx))]
    rfl
  rw [← ofReal_integral_eq_lintegral_ofReal (ContinuousOn.integrableOn_compact hK hc (μ := μ)) (ae_of_all _ (fun x => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_lt_top

/-- A single measurable independent lateral measure agrees with the actual radial-removed
GMC and is locally finite on the entire punctured plane, on every sample. -/
theorem reflected_global_lateral_carrier
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (Xc : Ω → ℂ → ℝ → ℝ) (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc)
    (hm : Measurable (fun p : Ω × (ℂ × ℝ) => Xc p.1 p.2.1 p.2.2))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun p : ℂ × ℝ => Xc ω p.1 p.2))
    (γ : ℝ) (hγ : 0 < γ) (hγ₂ : γ < 2) (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M) :
    ∃ N : Ω → Measure ℂ, Measurable N ∧
      IndepFun (originRadialPath Xc) N P ∧
      (∀ ω K, IsCompact K → K ⊆ ({0} : Set ℂ)ᶜ → N ω K < ⊤) ∧
      N =ᵐ[P] (fun ω => (M ω).withDensity
        (lateralRadialWeight γ (originRadialPath Xc ω))) := by
  let A := originRadialPath Xc
  have hA : AEMeasurable A P := originRadialPath_aemeasurable P X Xc hc hcont
  obtain ⟨M', hM', hMf, hMeq⟩ := equatorGFF_GMC_measurable_version P X hX γ hγ hγ₂ M hM
  let MF : Ω → FiniteMeasure ℂ := fun ω => ⟨M' ω, hMf ω⟩
  have hMF : Measurable MF := Measurable.subtype_mk hM'
  let N : Ω → Measure ℂ := fun ω => (M' ω).withDensity
    (lateralRadialWeight γ (hA.mk A ω))
  have hN : Measurable N := by
    change Measurable ((fun p : (ℝ × TwoSidedPath) × FiniteMeasure ℂ =>
      (p.2 : Measure ℂ).withDensity (lateralRadialWeight p.1.1 p.1.2)) ∘
        fun ω => ((γ, hA.mk A ω), MF ω))
    exact measurable_originRadialRemovedGMC_finite.comp ((measurable_const.prodMk hA.measurable_mk).prodMk hMF)
  have heq : N =ᵐ[P] (fun ω => (M ω).withDensity (lateralRadialWeight γ (A ω))) := by
    exact (hMeq.and hA.ae_eq_mk).mono fun ω hω =>
      congrArg₂ (fun μ a =>
        μ.withDensity (lateralRadialWeight γ a)) hω.1.symm hω.2.symm
  refine Exists.intro N ?_
  apply And.intro hN
  apply And.intro
  · exact (originRadialRemovedGMC_indep P X Xc hX hc hm hcont γ hγ hγ₂ M hM).congr
      (ae_of_all P fun _ => rfl) heq.symm
  · apply And.intro
    · intro ω K hK hK0
      let _ := hMf ω
      exact reflected_removed_mass_compact_finite γ _ _ K hK hK0
    · exact heq

end DOZZ.Proofs
