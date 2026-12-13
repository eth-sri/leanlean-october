/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.LogCorrelated.ABK.Power

/-! # GaussianFields.LogCorrelated/ABK/MAlpha -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GaussianFields

/-- The Appendix A limit `α M_α^{-1} → M_0`. -/
theorem tendsto_alpha_mul_abkMAlphaInv {d : Nat} (hd : 0 < d) (ζ : ABKCutoff d) :
    Tendsto (fun α : ℝ => α * abkMAlphaInv ζ α) (𝓝[>] (0 : ℝ)) (𝓝 (abkM0 ζ)) := by
  let F : ℝ → ℝ := fun t => abkCutoffSelfConvolution ζ (abkRadialPoint d t)
  have hF_cont : Continuous F := (continuous_abkCutoffSelfConvolution ζ).comp <|
    continuous_pi fun i => by
      by_cases hi : (i : Nat) = 0
      · simp only [abkRadialPoint, ite_eq_left hi]; continuity
      · simpa [abkRadialPoint, hi] using continuous_const
  have hF0 : F 0 = abkM0 ζ := by
    dsimp [F]
    rw [show abkRadialPoint d 0 = (0 : Vec d) by ext i; simp [abkRadialPoint], abkCutoffSelfConvolution_zero]
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image ((hF_cont.sub continuous_const).abs.continuousOn : ContinuousOn (fun t => |F t - F 0|) (Set.Icc 0 2))
  have hrpow_tend {c : ℝ} (hc : 0 < c) : Tendsto (fun α : ℝ => c ^ α) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (Real.continuousAt_const_rpow (a := c) (b := 0) hc.ne').mono_left nhdsWithin_le_nhds
  have herr : Tendsto (fun α : ℝ => α * ∫ t in (0 : ℝ)..2, t ^ (α - 1) * (F t - F 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ₀, hδ₀, hδ₀f⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (ε / 4) (by positivity)
    set δ := min (δ₀ / 2) 2
    have hδ : 0 < δ := lt_min (half_pos hδ₀) (by norm_num)
    have hδ2 : δ ≤ 2 := min_le_right _ _
    have htail_ev : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), dist (B * ((2 : ℝ) ^ α - δ ^ α)) 0 < ε / 2 :=
      Metric.tendsto_nhds.mp (by simpa using ((hrpow_tend (by norm_num : (0 : ℝ) < 2)).sub (hrpow_tend hδ)).const_mul B) (ε / 2) (by positivity)
    have hnear_ev : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ), (ε / 4) * δ ^ α < ε / 2 :=
      (by simpa using (hrpow_tend hδ).const_mul (ε / 4) : Tendsto (fun α : ℝ => (ε / 4) * δ ^ α) (𝓝[>] 0) (𝓝 (ε / 4))).eventually
        (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, htail_ev, hnear_ev] with α hα htail hnear
    have hα : 0 < α := hα
    have hint_int {a b : ℝ} : IntervalIntegrable (fun t : ℝ => t ^ (α - 1) * (F t - F 0)) volume a b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).mul_continuousOn (hF_cont.sub continuous_const).continuousOn
    have hbd {a b C : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : ∀ t ∈ Set.Ioc a b, |F t - F 0| ≤ C) :
        |α * ∫ t in a..b, t ^ (α - 1) * (F t - F 0)| ≤ C * (b ^ α - a ^ α) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun t : ℝ => t ^ (α - 1) * (F t - F 0)) hab
        (Eventually.of_forall fun t ht => by
          have hp := Real.rpow_nonneg (ha.trans ht.1.le) (α - 1)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
          exact (mul_le_mul_of_nonneg_left (hb t ht) hp).trans_eq (mul_comm _ _))
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul C)
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel] at hnorm
      rw [abs_mul, abs_of_pos hα]
      calc α * |∫ t in a..b, t ^ (α - 1) * (F t - F 0)|
          ≤ α * (C * ((b ^ α - a ^ α) / α)) := mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hnorm) hα.le
        _ = C * (b ^ α - a ^ α) := by field_simp [hα.ne']
    have h1 : |α * ∫ t in (0 : ℝ)..δ, t ^ (α - 1) * (F t - F 0)| ≤ (ε / 4) * δ ^ α := by
      simpa [Real.zero_rpow hα.ne'] using hbd le_rfl hδ.le fun t ht => le_of_lt <| by
        have hd0 : dist t 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
          exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)
        simpa [Real.dist_eq, abs_sub_comm] using hδ₀f ht.1 hd0
    have h2 : |α * ∫ t in δ..2, t ^ (α - 1) * (F t - F 0)| ≤ B * ((2 : ℝ) ^ α - δ ^ α) :=
      hbd hδ.le hδ2 fun t ht => hB ⟨t, ⟨hδ.le.trans ht.1.le, ht.2⟩, rfl⟩
    rw [Real.dist_eq, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals (b := δ) hint_int hint_int, mul_add]
    rw [Real.dist_eq, sub_zero] at htail
    calc |(α * ∫ t in (0 : ℝ)..δ, t ^ (α - 1) * (F t - F 0)) + α * ∫ t in δ..2, t ^ (α - 1) * (F t - F 0)|
        ≤ |α * ∫ t in (0 : ℝ)..δ, t ^ (α - 1) * (F t - F 0)| + |α * ∫ t in δ..2, t ^ (α - 1) * (F t - F 0)| := abs_add_le _ _
      _ ≤ (ε / 4) * δ ^ α + |B * ((2 : ℝ) ^ α - δ ^ α)| := add_le_add h1 (h2.trans (le_abs_self _))
      _ < ε := by linarith
  have hsum : Tendsto (fun α : ℝ => (α * ∫ t in (0 : ℝ)..2, t ^ (α - 1) * (F t - F 0)) + F 0 * (2 : ℝ) ^ α)
      (𝓝[>] (0 : ℝ)) (𝓝 (abkM0 ζ)) := by
    rw [← hF0]
    simpa using herr.add (by simpa using (hrpow_tend (by norm_num : (0 : ℝ) < 2)).const_mul (F 0))
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα : 0 < α := hα
  have hrp : IntervalIntegrable (fun t : ℝ => t ^ (α - 1)) volume 0 2 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
  have hM : abkMAlphaInv ζ α = ∫ t in (0 : ℝ)..2, t ^ (α - 1) * F t := by
    rw [abkMAlphaInv_eq_integral_rpow_selfConvolution, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self fun t ht => by
      have h2 : 2 < t := lt_of_not_ge fun hle => ht.2 ⟨ht.1, hle⟩
      rw [abkCutoffSelfConvolution_radial_eq_zero_of_two_lt hd ζ h2, mul_zero]
  rw [hM, show (∫ t in (0 : ℝ)..2, t ^ (α - 1) * F t) =
      ∫ t in (0 : ℝ)..2, (t ^ (α - 1) * (F t - F 0) + F 0 * t ^ (α - 1)) from
      intervalIntegral.integral_congr fun t _ => by ring,
    intervalIntegral.integral_add
      (hrp.mul_continuousOn (show ContinuousOn (fun t : ℝ => F t - F 0) (Set.uIcc 0 2) from
        (hF_cont.sub continuous_const).continuousOn))
      (hrp.const_mul (F 0)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel,
    Real.zero_rpow hα.ne']
  field_simp [hα.ne']; ring

/-- Scalar logarithmic limit used in the covariance computation:
`(ρ^{-α} - 1) / α → -log ρ` as `α → 0+`. -/
theorem tendsto_rpow_neg_sub_one_div_nhdsGT_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun α : ℝ => (ρ ^ (-α) - 1) / α) (𝓝[>] (0 : ℝ)) (𝓝 (-Real.log ρ)) := by
  have hderiv : HasDerivAt (fun α : ℝ => ρ ^ (-α)) (-Real.log ρ) 0 := by
    simpa [Real.rpow_zero] using (hasDerivAt_neg' (0 : ℝ)).const_rpow hρ
  refine (hderiv.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun x hx => by simp [hx.ne'])).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  simp [div_eq_mul_inv, mul_comm]

end GaussianFields
