/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import BergmanWeakType.Weighted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-! # Sharp positive constants and complex bounds -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Metric Filter
open scoped Topology ENNReal
namespace BergmanWeakType

/-! ## The sharp endpoint via a symmetric beta integral -/

variable {α : ℝ}

theorem gamma_pos (h : -1 < α) : 0 < gammaConstant α :=
  div_pos (Gamma_pos_of_pos (by linarith)) (sq_pos_of_pos (Gamma_pos_of_pos (by linarith)))

theorem beta {s : ℝ} (hs : 0 < s) :
    (∫ x in (0 : ℝ)..1, (x*(1-x)) ^ (s-1)) = Gamma s ^ 2 / Gamma (2*s) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, sq, two_mul]
  push_cast
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add,
    ← Complex.betaIntegral_eq_Gamma_mul_div _ _ hs hs]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  simp [mul_rpow hx.1.le (sub_nonneg.mpr hx.2.le), Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]

/-- With `x = (1 - cos θ)/2`, both `x(1-x)` and `dx/dθ` are powers of `sin θ/2`. -/
theorem sine (h : -1 < α) :
    (∫ t in Ioo (0 : ℝ) π, (2 * sin t) ^ α) = π * gammaConstant α := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le]
  let s := (α+1)/2
  have hs : 0 < s := by grind
  have ht : 2*s = α+1 := by ring
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun t ↦ (1-cos t)/2) (f' := fun t ↦ sin t/2) (g := fun x ↦ (x*(1-x))^(s-1))
    (by fun_prop) (fun t _ ↦ by differentiate; ring)
    (fun t ht ↦ by
      rw [min_eq_left pi_pos.le, max_eq_right pi_pos.le] at ht
      exact (half_pos (sin_pos_of_mem_Ioo ht)).le)
  norm_num [beta hs,ht] at he
  suffices π * gammaConstant α = (2^α)^2 * (Gamma s ^ 2 / Gamma (α+1)) by
    rw [this, ← he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le pi_pos.le
    intro t ht'
    have hp := sin_pos_of_mem_Ioo ht'
    have hu := half_pos hp
    dsimp
    rw [show (1-cos t)/2 * (1-(1-cos t)/2) = (sin t/2)^2 by
      nlinarith [sin_sq_add_cos_sq t], ← rpow_natCast_mul hu.le,
      show (↑(2:ℕ):ℝ)*(s-1) = α-1 by ring,
      rpow_sub_one hu.ne', div_rpow hp.le zero_le_two,
      mul_rpow zero_le_two hp.le]
    field_simp
  have hd := Gamma_mul_Gamma_add_half_of_pos hs
  rw [ht, sub_add_cancel_right, rpow_neg zero_le_two] at hd
  obtain ⟨h₁,h₂⟩ := div_ne_zero_iff.mp (gamma_pos h).ne'
  unfold gammaConstant
  have := sq_sqrt pi_pos.le
  have := rpow_pos_of_pos two_pos α
  grind

namespace Weighted

theorem J_end (h : -1 < α) : Tendsto (J (-α)) (𝓝[<] 1) (𝓝 (gammaConstant α)) := by
  let F r t := ‖1 - circleMap 0 r (2*t)‖ ^ α
  have e (r) : J (-α) r = π⁻¹ * ∫ t in Ioo (0:ℝ) π, F r t := by
    rw [J_eq, circleAverage_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_comp_mul_left
        (fun t ↦ ‖1-circleMap 0 r t‖ ^ α) two_ne_zero]
    ring_nf
  have hs := sine h
  have hi := Integrable.of_integral_ne_zero (hs.trans_ne (mul_pos pi_pos (gamma_pos h)).ne')
  have dist r t : ‖1-circleMap 0 r (2*t)‖^2 = (1-r)^2+4*r*(sin t)^2 := by
    have hd := d_eq 1 r (2*t)
    simp [d,X,cos_two_mul_eq_one_sub] at hd
    linarith
  have ht : Tendsto (fun r ↦ ∫ t in Ioo (0:ℝ) π, F r t) (𝓝[<] 1)
      (𝓝 (∫ t in Ioo (0:ℝ) π, (2 * sin t)^α)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 2^α + (2 * sin t)^α / 2^α)
    · exact Eventually.of_forall fun r ↦ by fun_prop
    · filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ)/2 < 1 by norm_num)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hθ
      have hs := sin_pos_of_mem_Ioo hθ
      dsimp
      rw [abs_of_nonneg (rpow_nonneg (norm_nonneg _) _),
        mul_rpow zero_le_two hs.le, mul_div_cancel_left₀ _ (by positivity)]
      rcases le_total 0 α with ha|ha
      · apply le_add_of_le_of_nonneg _ (by positivity)
        gcongr
        apply (norm_sub_le ..).trans
        simp; grind
      · apply le_add_of_nonneg_of_le (by positivity)
        apply rpow_le_rpow_of_nonpos hs _ ha
        rw [← sq_le_sq₀ hs.le (norm_nonneg _), dist]
        nlinarith [mul_nonneg (by grind : 0 ≤ 4*r-1) (sq_nonneg (sin t))]
    · fun_prop
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hs := sin_pos_of_mem_Ioo ht
    have he : ‖1-circleMap 0 1 (2*t)‖ = 2*sin t := by
      nlinarith [dist 1 t,norm_nonneg (1-circleMap 0 1 (2*t))]
    rw [← he]
    apply ContinuousWithinAt.tendsto
    fun_prop (disch := grind)
  change Tendsto (fun r ↦ J (-α) r) _ _
  simp_rw [e]
  simpa [hs] using ht.const_mul π⁻¹

theorem tail_le (h : -1 < α) {r} (hr : r ∈ U) : tail α r * J (α+2) r ≤ gammaConstant α := by
  apply ge_of_tendsto (J_end h)
  filter_upwards [Ioo_mem_nhdsLT hr.2] with x hx
  rw [complement _ hr]
  exact J_mono _ (subV hr) ⟨hr.1.le.trans hx.1.le, hx.2⟩ hx.1.le

end Weighted

/-! ## Blow up caps about the boundary point 1 -/

def profile (α R : ℝ) (z : ℂ) := (max (2*z.re - R*‖z‖^2) 0)^α

theorem boundaryConstant_le_weightedProjection_constant (α : ℝ) (hα : 0 ≤ α) :
    ENNReal.ofReal (boundaryConstant α) ≤
      weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) := by
  have ha : -1 < α := by linarith
  rcases hα.eq_or_lt with h|h
  · subst α
    exact le_trans (ENNReal.ofReal_le_one.mpr (by norm_num [boundaryConstant,gammaConstant]))
      (one_le_weightedProjection_constant _ ha)
  have hc : Continuous (Function.uncurry (profile α)) := by
    unfold Function.uncurry profile; fun_prop (disch := positivity)
  have hd := ae_disk.mono fun _ hz ↦ ball_subset_closedBall hz
  have hi R : Integrable (profile α R) diskArea :=
    slice_int (isCompact_closedBall ..) hd hc.continuousOn (mem_univ R)
  have ht : Continuous (fun R ↦ (α+1) * ∫ z, profile α R z ∂diskArea) :=
    continuous_const.mul (continuousOn_univ.mp (cont_int (isCompact_closedBall ..) hd
      isOpen_univ.isLocallyClosed hc.continuousOn))
  have he : (α+1) * (∫ z, profile α 0 z ∂diskArea) = boundaryConstant α := by
    rw [integral_disk (fun x ↦ x^(α/2)*(gammaConstant α/2)) (hi 0),
      intervalIntegral.integral_mul_const, integral_rpow (.inl (by linarith)),
      one_rpow, zero_rpow (by positivity)]
    · unfold boundaryConstant; grind
    intro r hr
    replace hr := hr.1
    -- At the limit only a semicircle contributes.
    rw [← rpow_natCast_mul hr.le, circleAverage_eq_integral_add (-(π/2)), smul_eq_mul,
      intervalIntegral.integral_of_le two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    have he : ∀ t ∈ Ioo 0 (2*π), profile α 0 (circleMap 0 r (t + -(π/2))) =
        (Iio π).indicator (fun t ↦ r^α * (2*sin t)^α) t := by
      intro t ht
      simp [profile, circleMap_zero_re, ← sub_eq_add_neg, cos_sub_pi_div_two]
      by_cases hp : t < π
      · have hs := sin_pos_of_pos_of_lt_pi ht.1 hp
        rw [indicator_of_mem (show t ∈ Iio π from hp), max_eq_left (by positivity), ← mul_rpow hr.le (by positivity)]
        ring_nf
      have hs : sin t ≤ 0 := by
        simpa using sin_nonpos_of_nonpos_of_neg_pi_le (show t-2*π ≤ 0 by grind) (by linarith)
      rw [indicator_of_notMem (show t ∉ Iio π from hp), max_eq_right (by nlinarith), zero_rpow h.ne']
    rw [setIntegral_congr_fun measurableSet_Ioo he, setIntegral_indicator measurableSet_Iio,
      Ioo_inter_Iio, min_eq_right (by linarith [pi_pos]), integral_const_mul,
      sine (by linarith)]
    ring_nf
    field_simp
  rw [← he]
  apply le_of_tendsto (ENNReal.tendsto_ofReal (ht.continuousWithinAt (s := Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with R hR
  change 0 < R at hR
  let E := ball (1:ℂ) R ∩ disk
  have hE : IsOpen E := isOpen_ball.inter isOpen_ball
  refine le_trans (le_of_eq ?_) (column_test (a := 1) ha (by simp)
    (rpow_pos_of_pos hR (-(α+2))) hE inter_subset_right ?_)
  · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((hi R).const_mul (α+1))
      (Eventually.of_forall fun z ↦ by unfold profile; positivity), weightedArea,
      withDensity_apply _ hE.measurableSet,
      diskArea, Measure.restrict_restrict_of_subset (inter_subset_right : E ⊆ disk)]
    rw [inter_comm (ball (1:ℂ) R) disk, ← setLIntegral_indicator (show MeasurableSet disk from measurableSet_ball), affine_area 1 hR,
      lintegral_smul_measure, (affine 1 hR).measurableEmbedding.lintegral_map, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    have hid : 1 - ‖affine 1 hR z‖^2 = R * (2*z.re-R*‖z‖^2) := by
      change 1 - ‖1 + (-R) • z‖^2 = _
      simp [← Complex.normSq_eq_norm_sq, ← sub_eq_add_neg, Complex.normSq_sub]; ring
    by_cases hz : affine 1 hR z ∈ disk
    · have ht := unit_sq ⟨norm_nonneg _,mem_disk_iff.mp hz⟩
      rw [hid] at ht
      have hp := pos_of_mul_pos_right ht hR.le
      rw [indicator_of_mem hz, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), hid, mul_rpow hR.le hp.le, profile,
        max_eq_left hp.le, rpow_neg hR.le, rpow_add hR, rpow_two]
      field_simp
    · have ht : 2*z.re-R*‖z‖^2 ≤ 0 := by
        simp at hz; nlinarith
      rw [indicator_of_notMem hz, profile, max_eq_right ht, zero_rpow h.ne']; simp
  intro z hz
  rw [norm_weightedKernel, star_one, mul_one]
  apply rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) _ (by linarith)
  · rintro rfl; simpa using hz.2
  · simpa [dist_eq_norm, norm_sub_rev] using (mem_ball.mp hz.1).le

/-! ## Integrating a moving truncation and the weighted weak bound -/

open Weighted

/-- All backward slopes dominate `f`. Integrate the a.e. derivative of `g`; no
absolute continuity is needed. -/
theorem moving {f g : ℝ → ℝ} (hm : MonotoneOn g (Icc 0 1))
    (hd : ∀ y ∈ U, ∀ x ∈ Ioo 0 y, f y * (y-x) ≤ g y - g x) :
    (∫ y in U, f y) ≤ g 1 - g 0 := by
  have h : MonotoneOn g (uIcc 0 1) := by simp_all
  have hu := h.intervalIntegral_deriv_mem_uIcc
  have h₀ := sub_nonneg.mpr (hm (by simp) (by simp) zero_le_one)
  by_cases! hf : IntegrableOn f U
  swap; · rwa [integral_undef hf]
  rw [uIcc_of_le h₀,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hu
  refine le_trans (integral_mono_ae hf
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h.intervalIntegrable_deriv) ?_) hu.2
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    (hm.mono Ioo_subset_Icc_self).ae_differentiableWithinAt measurableSet_Ioo] with y hy hdy
  apply ge_of_tendsto (((hdy.differentiableAt (isOpen_Ioo.mem_nhds hy)).hasDerivAt.tendsto_slope).mono_left
    (nhdsLT_le_nhdsNE y))
  filter_upwards [Ioo_mem_nhdsLT hy.1] with x hx
  rw [slope_comm, slope_def_field, le_div_iff₀ (sub_pos.mpr hx.2)]
  simp_all

theorem weighted_bound (hα : -1 < α) :
    IsWeakTypeBound (weightedArea α) (weightedPositiveProjection α)
      (ENNReal.ofReal (gammaConstant α)) := by
  intro f hf l hl
  let μ := (weightedArea α).withDensity (fun w ↦ ‖f w‖ₑ)
  have := isFiniteMeasure_withDensity hf.hasFiniteIntegral.ne
  have hm : ∀ᵐ w ∂μ, w ∈ sources := (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_weight α).mono fun _ hw ↦ ball_subset_closedBall hw)
  let s := l / gammaConstant α
  have hd := gamma_pos hα
  have hs := div_pos hl hd
  have hproj : weightedPositiveProjection α f = fun z ↦
      ∫⁻ w, ENNReal.ofReal (‖1 - z * star w‖ ^ (-(α+2))) ∂μ := by
    funext z
    rw [weightedPositiveProjection, lintegral_withDensity_eq_lintegral_mul₀ hf.1.enorm (by fun_prop)]
    simp [mul_comm]
  let E := {z | ENNReal.ofReal l < weightedPositiveProjection α f z}
  have he : MeasurableSet E := by
    apply measurableSet_lt measurable_const
    rw [hproj]
    fun_prop
  -- Compare the moving cap at two exterior masses, then integrate the backward slopes.
  let k := α+2
  let := probability hα
  let u := ratio μ k
  let G y := avg (fun p ↦ min (u p) (s*y)) (radius α y)
  have hi {y} (hy : 0 < y) c := angle_int
    ((cont_slice (cRatio k hm) (radius_mem α hy)).inf (continuous_const (y := c)))
  have hn : ∀ p, 0 ≤ u p := by
    rintro ⟨r,t⟩
    simp [u,ratio,mix,J,avg,atOne,K_eq]; positivity
  have hxy {x y} hx h :
      G x ≤ avg (fun p ↦ min (u p) (s*x)) (radius α y) :=
    cap_mean k _ hm (radius_mem α (hx.trans_le h)) (radius_mem α hx) (radius_anti hα hx h)
  have mg : MonotoneOn G (Icc 0 1) := by
    intro x hx y hy h
    rcases hx.1.eq_or_lt with h0|h0
    · rw [← h0]
      simp [G,avg,min_eq_right (hn _)]
      exact integral_nonneg fun t ↦ le_min (hn _) (mul_nonneg hs.le hy.1)
    exact (hxy h0 h).trans (integral_mono (hi (h0.trans_le h) _) (hi (h0.trans_le h) _)
      (fun t ↦ min_le_min_left _ (by gcongr)))
  suffices s * (weightedArea α).real E ≤ μ.real univ by
    rw [div_mul_eq_mul_div,div_le_iff₀' hd] at this
    replace this := ENNReal.ofReal_le_ofReal this
    rwa [ENNReal.ofReal_mul hl.le, ENNReal.ofReal_mul hd.le,ofReal_measureReal, ofReal_measureReal,
      withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at this
  rw [← integral_indicator_one he, integral_polar hα ((integrable_const _).indicator he),
    ← integral_const_mul]
  simp_rw [← angular]
  apply le_trans _ (show G 1 - G 0 ≤ μ.real univ by
    simp [G,avg,min_eq_right (hn _)]
    simp [u, ratio, radius, mix, K, d])
  apply moving mg
  intro y hy x hx
  apply le_trans _ (sub_le_sub_left (hxy hx.1 hx.2.le) _)
  unfold G avg
  rw [← integral_sub (hi hy.1 _) (hi hy.1 _), ← integral_const_mul, ← integral_mul_const]
  refine integral_mono_of_nonneg ?_ ((hi hy.1 _).sub (hi hy.1 _)) ?_
  · filter_upwards with t
    have := sub_pos.mpr hx.2
    simp [indicator]; split <;> positivity
  filter_upwards with t
  have hxy := mul_le_mul_of_nonneg_left hx.2.le hs.le
  by_cases hz : circleMap 0 (radius α y) t ∈ E
  · have hu : s*y ≤ u (radius α y,t) := by
      obtain ⟨hr,hr'⟩ := radius_spec hα hy
      have hK := slice_int (isCompact_closedBall _ _) hm (cK k)
        (show (radius α y,t) ∈ strip from ⟨subV hr,trivial⟩)
      have hlt : l < mix μ (K k) (radius α y,t) := by
        rw [mix, ← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le,
          ofReal_integral_eq_lintegral_ofReal hK (by filter_upwards with w; simp [K_eq,rpow_nonneg])]
        simpa [E,hproj,k,K_eq] using hz
      unfold u
      rw [ratio, le_div_iff₀ (J_pos _ (subV hr)),mul_assoc]
      have hb := tail_le hα hr
      rw [hr'] at hb
      exact (mul_le_mul_of_nonneg_left hb hs.le).trans (by grind)
    simp [hz]; grind
  simp [hz]; grind

/-- Pointwise domination by the weighted positive operator. -/
theorem weightedProjection_constant_le (α : ℝ) (hα : -1 < α) :
    weakTypeConstant (weightedArea α) (fun f z ↦ ‖weightedProjection α f z‖ₑ) ≤
      ENNReal.ofReal (gammaConstant α) := by
  apply sInf_le
  intro f hf t ht
  refine le_trans ?_ (weighted_bound hα f hf t ht)
  gcongr with z
  simpa only [weightedProjection,weightedPositiveProjection,enorm_mul, ofReal_norm]
    using enorm_integral_le_lintegral_enorm (fun w ↦ weightedKernel α z w * f w)

/-! ## Sharpness from outer annuli, and the zero-weight specializations -/

variable {r : ℝ}

theorem outer_mass (h : -1 < α) (hr : r ∈ U) :
    weightedArea α (outer r) = ENNReal.ofReal (tail α r) := by
  rw [← Measure.restrict_apply_univ, annulus h (subV hr), Measure.map_apply (polar_meas α) MeasurableSet.univ]
  simp [Measure.prod_apply]

theorem weightedPositiveProjection_constant_eq (α : ℝ) (hα : -1 < α) :
    weakTypeConstant (weightedArea α) (weightedPositiveProjection α) =
      ENNReal.ofReal (gammaConstant α) := by
  let := probability hα
  apply le_antisymm (sInf_le (weighted_bound hα))
  apply le_of_tendsto (ENNReal.tendsto_ofReal (J_end hα))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
  rw [← complement _ hR,mul_comm, ENNReal.ofReal_mul (J_pos _ (subV hR)).le, ← outer_mass hα hR]
  apply indicator_test (J_pos _ (subV hR))
  intro s hs
  have hc := (cJ (α+2)).continuousAt (Ico_mem_nhds hR.1 hR.2)
  have h : Tendsto (fun q ↦ R*q) (𝓝[<] 1) (𝓝 R) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := 1) tendsto_id).const_mul R
  obtain ⟨q,hq,hqs⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
    ((hc.tendsto.comp h).eventually_const_lt hs.2)).exists
  have hp : 0 < weightedArea α (outer q) := by
    rw [outer_mass hα hq,tail]; have := unit_sq (subV hq); positivity
  refine ⟨_,meas_outer _,hp,fun z hz ↦ ?_⟩
  rw [ENNReal.ofReal_mul hs.1.le, ofReal_measureReal]
  refine (ENNReal.mul_lt_mul_left hp.ne' (measure_ne_top _ _)
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.1.le).mpr hqs)).trans_le ?_
  simp only [weightedPositiveProjection,enorm_indicator_eq_indicator_enorm,Pi.one_apply,enorm_one,
    ← indicator_mul_right _ (fun w ↦ ENNReal.ofReal ‖weightedKernel α z w‖), mul_one,
    lintegral_indicator (meas_outer q)]

  rw [annulus hα (subV hq), lintegral_map (by unfold weightedKernel; fun_prop) (polar_meas _),
    lintegral_prod _ (by unfold weightedKernel; fun_prop), outer_mass hα hq,
    ← sub_zero (tail α q), ← volume_Ioo, ← setLIntegral_const, sub_zero]
  apply setLIntegral_mono' measurableSet_Ioo
  intro y hy
  have hqr := radius_anti hα hy.1 hy.2.le
  rw [radius_tail hα (subV hq)] at hqr
  have hm : J (α+2) (R*q) ≤ J (α+2) (‖z‖*radius α y) := by
    apply J_mono
    · exact (⟨R,subV hR⟩ * ⟨q,subV hq⟩ : V).2
    · exact (⟨‖z‖,norm_nonneg _,hz.2⟩ * ⟨_,radius_mem α hy.1⟩ : V).2
    exact mul_le_mul hz.1 hqr hq.1.le (norm_nonneg _)
  apply (ENNReal.ofReal_le_ofReal (hm.trans (le_norm_self _))).trans
  -- Rotate the column by the argument of the conjugate point.
  have h := enorm_integral_le_lintegral_enorm (μ := angle)
    (fun t ↦ ‖weightedKernel α z (polar α (y,t))‖)
  simp only [← ofReal_norm, norm_norm] at h
  convert h using 3
  dsimp only [polar]
  rw [J_eq, circleAverage_eq_integral_add (Complex.arg (star z)),
    angular (fun w ↦ ‖weightedKernel α z w‖)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  symm
  rw [norm_weightedKernel, ← norm_star,star_sub,star_one,star_mul,star_star]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (star z)]
  rw [← circleMap_zero, circleMap_zero_mul, norm_star, mul_comm (radius α y)]

@[simp] theorem kernel_zero z w : weightedKernel 0 z w = kernel z w := by
  simp [weightedKernel, kernel, Complex.cpow_neg]

/-- The unweighted proofs need no separate potential estimates. -/
theorem positiveProjection_constant_eq_one : weakTypeConstant diskArea positiveProjection = 1 := by
  simpa +unfoldPartialApp [weightedPositiveProjection, positiveProjection, gammaConstant] using
    weightedPositiveProjection_constant_eq 0 (by simp)

theorem projection_constant_eq_one :
    weakTypeConstant diskArea (fun f z ↦ ‖projection f z‖ₑ) = 1 := by
  simpa [weightedProjection, projection, gammaConstant] using
    le_antisymm (weightedProjection_constant_le 0 (by simp)) (by
      simpa [gammaConstant] using one_le_weightedProjection_constant 0 (by simp))

end BergmanWeakType
