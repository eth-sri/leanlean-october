/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionEulerSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real-variable substitution lemmas for Euler's hypergeometric integral. -/

@[expose] public section

open MeasureTheory Set

namespace DOZZ.Proofs

/-- Euler's transformation for the characterized Gauss family on the positive real interval. -/
theorem realGaussEulerTransform_family
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (hca : 0 < c - a)
    (hcb : 0 < c - b) (hx : 0 < x) (hx1 : x < 1) :
    H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      (1 - (x : ℂ)) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ)) *
        H (c - a : ℝ) (c - b : ℝ) (c : ℝ) (x : ℝ) := by
  let K (a' b' : ℝ) (t : ℝ) : ℝ := t ^ (b' - 1) * (1 - t) ^ (c - b' - 1) * (1 - x * t) ^ (-a')
  let φ : ℝ → ℝ := fun t => (1 - t) / (1 - x * t)
  let d : ℝ → ℝ := fun t => -(1 - x) / (1 - x * t) ^ 2
  have hden {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < 1 - x * t := by nlinarith [mul_le_of_le_one_right hx.le ht.2]
  have hKint (a' b' : ℝ) (hb' : 0 < b') (hcb' : 0 < c - b') : IntegrableOn (K a' b') (Icc 0 1) :=
    ((integrableOn_Icc_iff_integrableOn_Ioc).2 (realEulerBetaWeight_integrable b' (c - b') hb' hcb')).mul_continuousOn
      (ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (hden ht).ne') isCompact_Icc
  have hmemIcc {t : ℝ} (ht : t ∈ Icc 0 1) : φ t ∈ Icc 0 1 :=
    ⟨div_nonneg (by linarith [ht.2]) (hden ht).le,
      (div_le_one (hden ht)).mpr (by nlinarith [mul_le_of_le_one_left ht.1 hx1.le])⟩
  have hmemIoo {t : ℝ} (ht : t ∈ Ioo 0 1) : φ t ∈ Ioo 0 1 :=
    ⟨div_pos (by linarith [ht.2]) (hden ⟨ht.1.le, ht.2.le⟩),
      (div_lt_one (hden ⟨ht.1.le, ht.2.le⟩)).mpr (by nlinarith [mul_lt_mul_of_pos_right hx1 ht.1])⟩
  have hmob {t : ℝ} (ht : t ∈ Ioo 0 1) : K (c - a) (c - b) (φ t) * d t = -((1 - x) ^ (-(c - a - b))) * K a b t := by
    let q := 1 - x * t; let r := 1 - x
    have hq : 0 < q := hden ⟨ht.1.le, ht.2.le⟩
    have hr : 0 < r := by dsimp [r]; linarith
    have h1φ : 1 - φ t = t * r / q := by
      have hq' : 1 - x * t ≠ 0 := hq.ne'
      dsimp only [φ, q, r]; rw [one_sub_div hq']; ring
    have hxφ : 1 - x * φ t = r / q := by
      have hq' : 1 - x * t ≠ 0 := hq.ne'
      dsimp only [φ, q, r]; field_simp [hq']; ring
    have hφp : φ t ^ (c - b - 1) = (1 - t) ^ (c - b - 1) * q ^ (-(c - b - 1)) := by
      dsimp [φ, q]; rw [Real.div_rpow (by linarith [ht.2]) hq.le, div_eq_mul_inv, ← Real.rpow_neg hq.le]
    have h1φp : (1 - φ t) ^ (c - (c - b) - 1) = t ^ (b - 1) * r ^ (b - 1) * q ^ (-(b - 1)) := by
      rw [show c - (c - b) - 1 = b - 1 by ring, h1φ, Real.div_rpow (mul_pos ht.1 hr).le hq.le,
        Real.mul_rpow ht.1.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hq.le]
    have hxφp : (1 - x * φ t) ^ (-(c - a)) = r ^ (-(c - a)) * q ^ (c - a) := by
      rw [hxφ, Real.div_rpow hr.le hq.le, div_eq_mul_inv, Real.rpow_neg hr.le, Real.rpow_neg hq.le, inv_inv]
    have hdq : d t = -r * q ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hq.le, Real.rpow_two]; dsimp [d, r, q]; field_simp
    have hqp : q ^ (-(c - b - 1)) * q ^ (-(b - 1)) * q ^ (c - a) * q ^ (-(2 : ℝ)) = q ^ (-a) := by
      rw [← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_add hq]; congr 1; ring
    have hrp : r ^ (b - 1) * r ^ (-(c - a)) * r = r ^ (-(c - a - b)) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add_one hr.ne']; congr 1; ring
    dsimp only [K]; rw [hφp, h1φp, hxφp, hdq]
    calc _ = -(r ^ (b - 1) * r ^ (-(c - a)) * r) *
            (t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (q ^ (-(c - b - 1)) * q ^ (-(b - 1)) * q ^ (c - a) * q ^ (-(2 : ℝ)))) := by ring
      _ = _ := by rw [hrp, hqp]
  have hEq : (fun t => K (c - a) (c - b) (φ t) * d t) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t => -((1 - x) ^ (-(c - a - b))) * K a b t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [volume.ae_ne (1 : ℝ)] with t ht1 hmem
    exact hmob ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  have hsub := intervalIntegral.integral_comp_mul_deriv''' (f := φ) (f' := d) (g := K (c - a) (c - b))
    (a := (0 : ℝ)) (b := 1)
    (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun t ht => (hden ht).ne')
    (fun t ht => by
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hq : HasDerivAt φ (d t) t := by
        have hd1 := ((hasDerivAt_id t).const_sub (1 : ℝ)).div
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul x))
          (hden ⟨ht.1.le, ht.2.le⟩).ne'
        have hfeq : ((fun u : ℝ => 1 - id u) / ((fun _ : ℝ => (1 : ℝ)) - fun u => x * id u)) = φ := rfl
        rw [hfeq] at hd1
        convert hd1 using 1
        dsimp [d]; field_simp [(hden ⟨ht.1.le, ht.2.le⟩).ne']; ring
      exact hq.hasDerivWithinAt)
    (by
      have hg : ContinuousOn (K (c - a) (c - b)) (Ioo 0 1) :=
        ((ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl hu.1.ne').mul
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun u hu => Or.inl (sub_pos.mpr hu.2).ne')).mul
          (ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
            fun u hu => Or.inl (hden ⟨hu.1.le, hu.2.le⟩).ne')
      exact hg.mono fun _ hu => by
        rcases hu with ⟨t, ht, rfl⟩
        rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hmemIoo ht)
    (by
      exact (hKint (c - a) (c - b) hcb (by linarith)).mono_set fun _ hu => by
        rcases hu with ⟨t, ht, rfl⟩
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hmemIcc ht)
    (by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (integrableOn_Icc_iff_integrableOn_Ioc).2
        ((((hKint a b hb hcb).mono_set Ioc_subset_Icc_self).const_mul (-((1 - x) ^ (-(c - a - b))))).congr hEq.symm))
  rw [show φ 0 = 1 by dsimp [φ]; norm_num, show φ 1 = 0 by dsimp [φ]; simp [sub_self]] at hsub
  rw [intervalIntegral.integral_symm 0 1,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    show (fun t => (K (c - a) (c - b) ∘ φ) t * d t) = fun t => K (c - a) (c - b) (φ t) * d t from rfl,
    integral_congr_ae hEq, integral_const_mul] at hsub
  have hIeq : (∫ t in Ioc 0 1, K a b t) = (1 - x) ^ (c - a - b) * ∫ u in Ioc 0 1, K (c - a) (c - b) u := by
    have h1 : (∫ u in Ioc 0 1, K (c - a) (c - b) u) = (1 - x) ^ (-(c - a - b)) * ∫ t in Ioc 0 1, K a b t := by linarith
    rw [h1, ← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 - x), add_neg_cancel, Real.rpow_zero, one_mul]
  have hOrig := realGaussEulerIntegral_eq_family hH a b c x ha hb hcb hx hx1
  have hTrans := realGaussEulerIntegral_eq_family hH (c - a) (c - b) c x hca hcb (by linarith) hx hx1
  rw [← hOrig, ← hTrans]
  have hIeqC := congrArg (fun y : ℝ => (y : ℂ)) hIeq
  rw [Complex.ofReal_mul, show ((1 - x) ^ (c - a - b) : ℝ) = (1 - (x : ℂ)) ^ ((c : ℂ) - (a : ℂ) - (b : ℂ)) from by
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ 1 - x)]] at hIeqC
  have hN : ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) =
      ((Real.Gamma c / (Real.Gamma (c - b) * Real.Gamma (c - (c - b))) : ℝ) : ℂ) := by
    congr 1; rw [show c - (c - b) = b by ring]; ring
  have hItrans : (∫ t in Ioc 0 1, t ^ (c - b - 1) * (1 - t) ^ (c - (c - b) - 1) * (1 - x * t) ^ (-(c - a))) =
      ∫ u in Ioc 0 1, K (c - a) (c - b) u := rfl
  change _ * ((∫ t in Ioc 0 1, K a b t : ℝ) : ℂ) = _
  rw [hIeqC, hN, hItrans]; ring

end DOZZ.Proofs
