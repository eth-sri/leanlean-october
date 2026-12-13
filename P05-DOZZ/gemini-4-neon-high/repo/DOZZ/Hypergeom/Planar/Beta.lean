/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Support for the proof of the beta integral `DOZZ.beta_negative_power_integral`
([KRV, Lemma 12.6]). -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace DOZZ.Proofs

/-- Mathlib's complex beta integral on real parameters is the cast of the corresponding real
interval integral. -/
theorem betaIntegral_ofReal (x y : ℝ) :
    Complex.betaIntegral (x : ℂ) (y : ℂ) =
      (↑(∫ t : ℝ in Ioc (0 : ℝ) 1, t ^ (x - 1) * (1 - t) ^ (y - 1)) : ℂ) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
  calc _ = ∫ t : ℝ in Ioc (0 : ℝ) 1, ((t ^ (x - 1) * (1 - t) ^ (y - 1) : ℝ) : ℂ) := by
        refine integral_congr_ae <| (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        dsimp only
        rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
          show (y : ℂ) - 1 = ((y - 1 : ℝ) : ℂ) by push_cast; ring,
          show (1 : ℂ) - (t : ℝ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (by linarith [ht.2] : 0 ≤ 1 - t),
          Complex.ofReal_mul]
    _ = _ := integral_ofReal

private theorem beta_change_variables (x y : ℝ) :
    (∫ v : ℝ in Ioi 0, v ^ (x - 1) * (1 + v) ^ (-(x + y))) =
      ∫ t : ℝ in Ioc 0 1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  let f : ℝ → ℝ := fun v => v / (1 + v)
  have hImage : f '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨v, hv, rfl⟩
      have hd : 0 < 1 + v := by linarith [mem_Ioi.1 hv]
      exact ⟨div_pos hv hd, (div_lt_one hd).2 (by linarith)⟩
    · rintro ⟨ht, ht1⟩
      exact ⟨t / (1 - t), div_pos ht (sub_pos.2 ht1), by dsimp [f]; field_simp; ring⟩
  have hInj : InjOn f (Ioi (0 : ℝ)) := fun v hv w hw h => by
    have hcross := (div_eq_div_iff (by linarith [mem_Ioi.1 hv] : 1 + v ≠ 0)
      (by linarith [mem_Ioi.1 hw] : 1 + w ≠ 0)).1 h
    nlinarith
  have hderiv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt f ((1 + v) ^ 2)⁻¹ (Ioi (0 : ℝ)) v := fun v hv =>
    (((hasDerivAt_id v).div ((hasDerivAt_id v).const_add 1) (by simp only [id_eq]; linarith [mem_Ioi.1 hv])).congr_deriv
      (by field_simp; simp only [id_eq]; ring)).hasDerivWithinAt
  have hchange := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hInj (fun t : ℝ => t ^ (x - 1) * (1 - t) ^ (y - 1))
  rw [hImage, setIntegral_congr_set Ioo_ae_eq_Ioc] at hchange
  simp only [smul_eq_mul] at hchange
  rw [hchange]
  refine (setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_).symm
  have hv0 : 0 < v := hv
  have hd : 0 < 1 + v := by linarith
  have hcomp : 1 - f v = 1 / (1 + v) := by dsimp [f]; field_simp; ring
  change |((1 + v) ^ 2)⁻¹| * ((f v) ^ (x - 1) * (1 - f v) ^ (y - 1)) = v ^ (x - 1) * (1 + v) ^ (-(x + y))
  rw [hcomp, abs_of_pos (by positivity), ← Real.rpow_natCast (1 + v) 2]
  dsimp only [f]
  rw [Real.div_rpow hv0.le hd.le, Real.div_rpow zero_le_one hd.le, Real.one_rpow, Real.rpow_neg hd.le]
  have hpow : (1 + v) ^ (2 : ℝ) * (1 + v) ^ (x - 1) * (1 + v) ^ (y - 1) = (1 + v) ^ (x + y) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]; congr 1; ring
  field_simp [(Real.rpow_pos_of_pos hd 2).ne', (Real.rpow_pos_of_pos hd (x - 1)).ne',
    (Real.rpow_pos_of_pos hd (y - 1)).ne', (Real.rpow_pos_of_pos hd (x + y)).ne']
  rw [← hpow]; ring_nf

private theorem one_sub_rpow_abs_le {p v : ℝ} (hp : 0 < p) (hv : 0 ≤ v) :
    |(1 + v) ^ (-p) - 1| ≤ p * v := by
  have hd : 0 < 1 + v := by linarith
  have hle : (1 + v) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hlog : Real.log (1 + v) ≤ v := by linarith [Real.log_le_sub_one_of_pos hd]
  have hexp : 1 - p * Real.log (1 + v) ≤ (1 + v) ^ (-p) := by
    rw [Real.rpow_def_of_pos hd, show Real.log (1 + v) * -p = -(p * Real.log (1 + v)) by ring]
    linarith [Real.add_one_le_exp (-(p * Real.log (1 + v)))]
  rw [abs_of_nonpos (sub_nonpos.2 hle)]
  nlinarith

private lemma integrableOn_Ioi_of_rpow_bounds {f : ℝ → ℝ} {c₁ c₂ e₁ e₂ : ℝ}
    (hf : Measurable f) (he₁ : -1 < e₁) (he₂ : e₂ < -1)
    (h1 : ∀ v ∈ Ioc (0 : ℝ) 1, ‖f v‖ ≤ c₁ * v ^ e₁)
    (h2 : ∀ v ∈ Ioi (1 : ℝ), ‖f v‖ ≤ c₂ * v ^ e₂) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  have hi1 : IntegrableOn (fun v : ℝ => v ^ e₁) (Ioc 0 1) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 he₁
  have hi2 : IntegrableOn (fun v : ℝ => v ^ e₂) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt he₂ zero_lt_one
  exact ⟨(hi1.integrable.const_mul c₁).mono' hf.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono h1),
    (hi2.integrable.const_mul c₂).mono' hf.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono h2)⟩

/-- The signed negative-power integral from the one-dimensional identity of [KRV, Lemma 12.6]. -/
theorem beta_negative_power_integral (p a : ℝ) (hp : 0 < p) (ha : 1 < a)
    (ha₂ : a < 2) :
    IntegrableOn (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, ((1 + v) ^ (-p) - 1) * v ^ (-a)) =
        Real.Gamma (1 - a) * Real.Gamma (p + a - 1) / Real.Gamma p := by
  let g : ℝ → ℝ := fun x => (1 + x) ^ (-p) - 1
  let G : ℝ → ℝ := fun x => x ^ (1 - a) / (1 - a)
  let gp : ℝ → ℝ := fun x => (-p) * (1 + x) ^ (-p - 1)
  let Gp : ℝ → ℝ := fun x => x ^ (-a)
  have h1sub_abs : ∀ v : ℝ, 0 ≤ v → |(1 + v) ^ (-p) - 1| ≤ 1 := fun v hv => by
    have h0 : 0 ≤ (1 + v) ^ (-p) := Real.rpow_nonneg (by linarith) _
    have h1 : (1 + v) ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rw [abs_of_nonpos (sub_nonpos.2 h1)]; linarith
  have hleft : IntegrableOn (fun v : ℝ => ((1 + v) ^ (-p) - 1) * v ^ (-a)) (Ioi 0) :=
    integrableOn_Ioi_of_rpow_bounds
      ((((measurable_const.add measurable_id).pow_const (-p)).sub measurable_const).mul
        (measurable_id.pow_const (-a)))
      (by linarith : (-1 : ℝ) < 1 - a) (by linarith : -a < -1)
      (fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv.1 _)]
        calc |(1 + v) ^ (-p) - 1| * v ^ (-a) ≤ (p * v) * v ^ (-a) :=
              mul_le_mul_of_nonneg_right (one_sub_rpow_abs_le hp hv.1.le) (Real.rpow_nonneg hv.1.le _)
          _ = p * v ^ (1 - a) := by
              rw [mul_assoc, show v * v ^ (-a) = v ^ (1 - a) by
                rw [show v * v ^ (-a) = v ^ (1 : ℝ) * v ^ (-a) by rw [Real.rpow_one],
                  ← Real.rpow_add hv.1]; rfl])
      (fun v hv => by
        have hv0 : 0 < v := zero_lt_one.trans hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _), one_mul]
        simpa using mul_le_mul_of_nonneg_right (h1sub_abs v hv0.le) (Real.rpow_nonneg hv0.le _))
  refine ⟨hleft, ?_⟩
  have ha1 : 0 < a - 1 := sub_pos.2 ha
  have hGabs : ∀ {x : ℝ}, 0 < x → |G x| = (1 / (a - 1)) * x ^ (1 - a) := fun {x} hx => by
    dsimp [G]
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hx _), abs_of_neg (by linarith : 1 - a < 0),
      show -(1 - a) = a - 1 by ring]
    ring
  have hright : IntegrableOn (gp * G) (Ioi 0) :=
    integrableOn_Ioi_of_rpow_bounds (c₁ := p / (a - 1)) (c₂ := p / (a - 1))
      ((measurable_const.mul ((measurable_const.add measurable_id).pow_const (-p - 1))).mul
        ((measurable_id.pow_const (1 - a)).div_const (1 - a)))
      (by linarith : (-1 : ℝ) < 1 - a) (by linarith : -p - a < -1)
      (fun v hv => by
        have hfac : (1 + v) ^ (-p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hv.1]) (by linarith)
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, hGabs hv.1,
          show |gp v| = p * (1 + v) ^ (-p - 1) by
            dsimp [gp]; rw [abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hv.1]) _)]]
        calc p * (1 + v) ^ (-p - 1) * (1 / (a - 1) * v ^ (1 - a))
            ≤ p * 1 * (1 / (a - 1) * v ^ (1 - a)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hp.le)
                (mul_nonneg (by positivity) (Real.rpow_nonneg hv.1.le _))
          _ = p / (a - 1) * v ^ (1 - a) := by ring)
      (fun v hv => by
        have hv0 : 0 < v := zero_lt_one.trans hv
        have hfac : (1 + v) ^ (-p - 1) ≤ v ^ (-p - 1) :=
          Real.rpow_le_rpow_of_nonpos hv0 (by linarith) (by linarith)
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, hGabs hv0,
          show |gp v| = p * (1 + v) ^ (-p - 1) by
            dsimp [gp]; rw [abs_mul, abs_neg, abs_of_pos hp, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]]
        have hmul : v ^ (-p - 1) * v ^ (1 - a) = v ^ (-p - a) := by
          rw [← Real.rpow_add hv0]; congr 1; ring
        calc p * (1 + v) ^ (-p - 1) * (1 / (a - 1) * v ^ (1 - a))
            ≤ p * v ^ (-p - 1) * (1 / (a - 1) * v ^ (1 - a)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hp.le)
                (mul_nonneg (by positivity) (Real.rpow_nonneg hv0.le _))
          _ = p / (a - 1) * (v ^ (-p - 1) * v ^ (1 - a)) := by ring
          _ = p / (a - 1) * v ^ (-p - a) := by rw [hmul])
  have hgderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (gp x) x := fun x hx => by
    simpa [g, gp, mul_one, sub_eq_add_neg] using
      (((Real.hasDerivAt_rpow_const (x := 1 + x) (p := -p) (Or.inl (by linarith [mem_Ioi.1 hx]))).comp x
        ((hasDerivAt_id x).const_add 1)).sub_const 1)
  have hGderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt G (Gp x) x := fun x hx =>
    ((Real.hasDerivAt_rpow_const (x := x) (p := 1 - a) (Or.inl (mem_Ioi.1 hx).ne')).div_const (1 - a)).congr_deriv
      (by dsimp [Gp]; rw [show (1 - a) - 1 = -a by ring]; exact mul_div_cancel_left₀ _ (by linarith))
  have hlim0 : Tendsto (g * G) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => (p / (a - 1)) * x ^ (2 - a)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => x ^ (2 - a)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (2 - a))) :=
        (Real.continuousAt_rpow_const 0 (2 - a) (Or.inr (by linarith))).mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow (by linarith : (2 - a : ℝ) ≠ 0)] using h0.const_mul (p / (a - 1))
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, hGabs hx]
    have hmul : x * x ^ (1 - a) = x ^ (2 - a) := by
      rw [show x * x ^ (1 - a) = x ^ (1 : ℝ) * x ^ (1 - a) by rw [Real.rpow_one],
        ← Real.rpow_add hx]; congr 1; ring
    calc |g x| * (1 / (a - 1) * x ^ (1 - a)) ≤ (p * x) * (1 / (a - 1) * x ^ (1 - a)) :=
          mul_le_mul_of_nonneg_right (one_sub_rpow_abs_le hp hx.le)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hx.le _))
      _ = p / (a - 1) * (x * x ^ (1 - a)) := by ring
      _ = p / (a - 1) * x ^ (2 - a) := by rw [hmul]
  have hlimTop : Tendsto (g * G) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => (1 / (a - 1)) * x ^ (1 - a)) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < a - 1)).const_mul (1 / (a - 1))
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, hGabs hx]
    simpa using mul_le_mul_of_nonneg_right (h1sub_abs x hx.le)
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (a - 1)) (Real.rpow_nonneg hx.le _))
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hgderiv hGderiv hleft hright hlim0 hlimTop
  have hbetaR : (∫ v : ℝ in Ioi 0, v ^ (1 - a) * (1 + v) ^ (-(p + 1))) =
      Real.Gamma (2 - a) * Real.Gamma (p + a - 1) / Real.Gamma (p + 1) := by
    have hsub := beta_change_variables (2 - a) (p + a - 1)
    rw [show (2 - a) - 1 = 1 - a by ring, show (2 - a) + (p + a - 1) = p + 1 by ring] at hsub
    rw [hsub]
    apply Complex.ofReal_injective
    have hC := Complex.betaIntegral_eq_Gamma_mul_div ((2 - a : ℝ) : ℂ) ((p + a - 1 : ℝ) : ℂ)
      (by simpa using show 0 < 2 - a by linarith) (by simpa using show 0 < p + a - 1 by linarith)
    rw [betaIntegral_ofReal, ← Complex.ofReal_add, show (2 - a) + (p + a - 1) = p + 1 by ring,
      show (2 - a) - 1 = 1 - a by ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hC
    simpa [Complex.ofReal_mul, Complex.ofReal_div] using hC
  have hfun : (fun v : ℝ => gp v * G v) = fun v => ((-p) / (1 - a)) * (v ^ (1 - a) * (1 + v) ^ (-(p + 1))) :=
    funext fun v => by
      dsimp [gp, G]; rw [show -p - 1 = -(p + 1) by ring]; field_simp [(by linarith : 1 - a ≠ 0)]
  change (∫ v : ℝ in Ioi 0, g v * Gp v) = _
  rw [hibp, hfun, integral_const_mul, hbetaR, show 2 - a = (1 - a) + 1 by ring,
    Real.Gamma_add_one (by linarith : 1 - a ≠ 0), Real.Gamma_add_one hp.ne']
  field_simp [hp.ne', (Real.Gamma_pos_of_pos hp).ne', (by linarith : 1 - a ≠ 0)]; ring

end DOZZ.Proofs
