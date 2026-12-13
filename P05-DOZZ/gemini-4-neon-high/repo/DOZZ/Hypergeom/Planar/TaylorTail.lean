/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Hypergeom.PlanarTaylorRemainder
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Complex.Norm
public import DOZZ.Hypergeom.Planar.RadialCriteria

/-! Uniform second-order tail bounds for the corrected planar Taylor numerator. -/

@[expose] public section

open Set Metric MeasureTheory

namespace DOZZ.Proofs

/-- The normalized corrected Taylor remainder is quadratically small on the half-unit disk. -/
theorem norm_unit_taylor_remainder_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (w : ℂ) (hw : ‖w‖ ≤ 1 / 2) :
    |‖(1 : ℂ) - w‖ ^ k - 1 + k * w.re| ≤
      (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))) * ‖w‖ ^ 2 := by
  let q : ℝ → ℝ := fun t => Complex.normSq ((1 : ℂ) - (t : ℂ) * w)
  let p : ℝ := k / 2 - 1
  let L : ℝ := (-p) * (1 / 4 : ℝ) ^ (p - 1)
  have hp : p < 0 := by dsimp [p]; linarith
  have hL : 0 ≤ L := mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hqPoly : ∀ t : ℝ, q t = 1 - 2 * t * w.re + t ^ 2 * ‖w‖ ^ 2 := fun t => by
    dsimp [q]; rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_one, Complex.normSq_eq_norm_sq]
    have hstar : star ((t : ℂ) * w) = (t : ℂ) * star w := by simp
    simp only [starRingEnd_apply, hstar]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have hqBd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → q t ∈ Icc (1 / 4 : ℝ) (9 / 4) := fun {t} ht => by
    have hv : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
    have hlow : 1 / 2 ≤ ‖(1 : ℂ) - (t : ℂ) * w‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w); rw [norm_one] at h; linarith
    have hupp : ‖(1 : ℂ) - (t : ℂ) * w‖ ≤ 3 / 2 := by
      have h := norm_sub_le (1 : ℂ) ((t : ℂ) * w); rw [norm_one] at h; linarith
    have hqn : q t = ‖(1 : ℂ) - (t : ℂ) * w‖ ^ 2 := Complex.normSq_eq_norm_sq _
    rw [hqn]
    exact ⟨by nlinarith [pow_le_pow_left₀ (by norm_num) hlow 2],
      by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hupp 2]⟩
  have hLip : LipschitzOnWith L.toNNReal (fun x : ℝ => x ^ p) (Icc (1 / 4 : ℝ) (9 / 4)) := by
    refine (convex_Icc (1 / 4 : ℝ) (9 / 4)).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x hx => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))).differentiableAt) fun x hx => ?_
    have hxpos : 0 < x := by linarith [hx.1]
    apply NNReal.coe_le_coe.1
    rw [coe_nnnorm, Real.coe_toNNReal _ hL]
    change ‖deriv (fun y : ℝ => y ^ p) x‖ ≤ L
    rw [Real.deriv_rpow_const, Real.norm_eq_abs, abs_mul, abs_of_neg hp,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1 (by linarith)) (by linarith)
  let f : ℝ → ℝ := fun t => q t ^ (k / 2) - 1 + k * t * w.re
  let D : ℝ → ℝ := fun t => k * ((q t ^ p - 1) * (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (D t) (Icc 0 1) t := fun t ht => by
    have hqpos : 0 < q t := by linarith [(hqBd ht).1]
    have hqd : HasDerivAt q (2 * t * ‖w‖ ^ 2 - 2 * w.re) t := by
      rw [show q = fun s => 1 - 2 * s * w.re + s ^ 2 * ‖w‖ ^ 2 from funext hqPoly]
      have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s * w.re) (-(2 * w.re)) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id t).const_mul (2 * w.re)).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * ‖w‖ ^ 2) (2 * t * ‖w‖ ^ 2) t :=
        ((hasDerivAt_pow 2 t).mul_const (‖w‖ ^ 2)).congr_deriv (by simp)
      exact (h1.add h2).congr_deriv (by ring)
    have hfp : HasDerivAt (fun s => q s ^ (k / 2)) ((k / 2) * q t ^ p * (2 * t * ‖w‖ ^ 2 - 2 * w.re)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl hqpos.ne')).comp t hqd
    have hlin : HasDerivAt (fun s : ℝ => k * s * w.re) (k * w.re) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_id t).const_mul (k * w.re)
    exact (((hfp.sub_const 1).add hlin).congr_deriv (by dsimp [D]; ring)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖D t‖ ≤ (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))) * ‖w‖ ^ 2 := fun t ht => by
    have htIcc := Ico_subset_Icc_self ht
    have hpd : |q t ^ p - 1| ≤ L * |q t - 1| := by
      have h := hLip.norm_sub_le (hqBd htIcc) (by norm_num : (1 : ℝ) ∈ Icc (1 / 4 : ℝ) (9 / 4))
      rwa [Real.coe_toNNReal _ hL, Real.norm_eq_abs, Real.norm_eq_abs, Real.one_rpow] at h
    have hRe : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    have hss : ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖w‖ := by nlinarith [norm_nonneg w]
    have hts : t * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) htIcc.2
    have htw : |t * w.re| ≤ ‖w‖ := by
      rw [abs_mul, abs_of_nonneg htIcc.1]; exact (mul_le_of_le_one_left (abs_nonneg _) htIcc.2).trans hRe
    have hqd : |q t - 1| ≤ (5 / 2 : ℝ) * ‖w‖ := by
      rw [show q t - 1 = -(2 * (t * w.re)) + t ^ 2 * ‖w‖ ^ 2 by rw [hqPoly]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖w‖))]
      have := mul_le_of_le_one_left (sq_nonneg ‖w‖) (pow_le_one₀ (n := 2) htIcc.1 htIcc.2)
      linarith
    have hlin : |t * ‖w‖ ^ 2 - w.re| ≤ (3 / 2 : ℝ) * ‖w‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg htIcc.1 (sq_nonneg _))]; linarith
    have h1 := hpd.trans (mul_le_mul_of_nonneg_left hqd hL)
    have hmain : |(q t ^ p - 1) * (t * ‖w‖ ^ 2 - w.re) + t * ‖w‖ ^ 2| ≤
        ((15 / 4 : ℝ) * L + 1) * ‖w‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (mul_nonneg htIcc.1 (sq_nonneg _))]
      have hm := mul_le_mul h1 hlin (abs_nonneg _) (by positivity)
      linarith
    rw [Real.norm_eq_abs]; dsimp only [D]; rw [abs_mul, abs_of_nonneg hk.le]
    exact (mul_le_mul_of_nonneg_left hmain hk.le).trans_eq (by dsimp [L, p]; ring_nf)
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
    (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1))
  have hzero : f 0 = 0 := by simp [f, q]
  have hone : f 1 = ‖(1 : ℂ) - w‖ ^ k - 1 + k * w.re := by
    simp only [f, q, Complex.ofReal_one, one_mul, mul_one, Complex.normSq_eq_norm_sq]
    rw [← Real.rpow_natCast ‖(1 : ℂ) - w‖ 2, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * (k / 2) = k by push_cast; ring]
  simpa [hzero, hone, Real.norm_eq_abs] using hmean

/-- The corrected Taylor kernel is absolutely integrable in the convergence window of
`DOZZ.planar_taylor_integral`. -/
theorem integrable_planarTaylorRemainder (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβlin : β < k + 1) :
    ∀ z : ℂ, Integrable (DOZZ.planarTaylorRemainder k β z) volume := by
  intro z
  by_cases hz : z = 0
  · subst z
    rw [show DOZZ.planarTaylorRemainder k β 0 = fun _ => 0 from funext fun _ => by simp [DOZZ.planarTaylorRemainder]]
    exact integrable_zero ℂ ℝ volume
  have hR : 0 < 2 * ‖z‖ := by positivity
  have hm : Measurable (DOZZ.planarTaylorRemainder k β z) := by
    change Measurable (fun u : ℂ =>
      (‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re) / ‖u‖ ^ β)
    exact ((((measurable_id.sub measurable_const).norm.pow_const k).sub (measurable_norm.pow_const k)).add
      ((measurable_const.mul (measurable_norm.pow_const k)).mul (by fun_prop))).div (measurable_norm.pow_const β)
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : ℂ) (2 * ‖z‖)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · -- Ball: dominated by (3‖z‖)^k ‖u‖^{-β} + ‖u‖^{k-β} + k‖z‖ ‖u‖^{k-1-β}
    have hmajor : IntegrableOn (fun u : ℂ =>
        (3 * ‖z‖) ^ k * ‖u‖ ^ (-β) + ‖u‖ ^ (k - β) + (k * ‖z‖) * ‖u‖ ^ (k - 1 - β))
        (ball 0 (2 * ‖z‖)) volume :=
      ((((integrableOn_norm_rpow_ball_iff (-β) (2 * ‖z‖) hR).2 (by linarith)).const_mul _).add
        ((integrableOn_norm_rpow_ball_iff (k - β) (2 * ‖z‖) hR).2 (by linarith))).add
        (((integrableOn_norm_rpow_ball_iff (k - 1 - β) (2 * ‖z‖) hR).2 (by linarith)).const_mul _)
    refine hmajor.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
    have hball : ‖u‖ < 2 * ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [Real.norm_eq_abs]
    by_cases hu0 : u = 0
    · subst hu0
      simp [DOZZ.planarTaylorRemainder, Real.zero_rpow, hk.ne', (lt_trans hk hβ).ne',
        ne_of_lt (by linarith : k - β < 0), ne_of_lt (by linarith : k - 1 - β < 0)]
    · have hr : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hden : 0 < ‖u‖ ^ β := Real.rpow_pos_of_pos hr β
      have hshift : ‖u - z‖ ^ k ≤ (3 * ‖z‖) ^ k :=
        Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) hk.le
      have hlin : |(z / u + star z / star u).re| ≤ 2 * (‖z‖ / ‖u‖) := by
        rw [show star z / star u = star (z / u) by simp]
        calc _ ≤ ‖z / u + star (z / u)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖z / u‖ + ‖star (z / u)‖ := norm_add_le _ _
          _ = 2 * (‖z‖ / ‖u‖) := by simp [two_mul]
      have hnum : |‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re| ≤
          (3 * ‖z‖) ^ k + ‖u‖ ^ k + k * ‖z‖ * ‖u‖ ^ (k - 1) := by
        have hct : |(k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re| ≤ k * ‖z‖ * ‖u‖ ^ (k - 1) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq ?_
          rw [Real.rpow_sub_one hr.ne']; field_simp
        have h1 := (abs_add_le _ _).trans (add_le_add (abs_sub (‖u - z‖ ^ k) (‖u‖ ^ k)) hct)
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (Real.rpow_nonneg hr.le _)] at h1
        linarith
      change |(‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re) / ‖u‖ ^ β| ≤ _
      rw [abs_div, abs_of_pos hden]
      refine (div_le_div_of_nonneg_right hnum hden.le).trans_eq ?_
      rw [add_div, add_div, div_eq_mul_inv ((3 * ‖z‖) ^ k), ← Real.rpow_neg hr.le,
        ← Real.rpow_sub hr k β, mul_div_assoc, ← Real.rpow_sub hr (k - 1) β]
  · -- Tail: dominated by C ‖z‖² ‖u‖^{k-2-β}
    set C : ℝ := k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))
    have hmajor : IntegrableOn (fun u : ℂ => (C * ‖z‖ ^ 2) * ‖u‖ ^ (k - 2 - β))
        (ball 0 (2 * ‖z‖))ᶜ volume :=
      ((integrableOn_norm_rpow_ball_compl_iff (k - 2 - β) (2 * ‖z‖) hR).2 (by linarith)).const_mul _
    refine hmajor.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with u hu
    have hlarge : 2 * ‖z‖ ≤ ‖u‖ := not_lt.1 fun h => hu (by simpa [Metric.mem_ball, dist_zero_right] using h)
    have hr : 0 < ‖u‖ := lt_of_lt_of_le hR hlarge
    have hu0 : u ≠ 0 := norm_pos_iff.1 hr
    have hw : ‖z / u‖ ≤ 1 / 2 := by rw [norm_div, div_le_iff₀ hr]; linarith
    have hunit := norm_unit_taylor_remainder_le k hk (lt_trans hβ hβ₂) (z / u) hw
    have hnum : ‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re =
        ‖u‖ ^ k * (‖(1 : ℂ) - z / u‖ ^ k - 1 + k * (z / u).re) := by
      rw [show u - z = u * ((1 : ℂ) - z / u) by field_simp [hu0], norm_mul,
        Real.mul_rpow hr.le (norm_nonneg _), show star z / star u = star (z / u) by simp,
        show (z / u + star (z / u)).re = 2 * (z / u).re by
          simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring]
      ring
    rw [Real.norm_eq_abs]
    change |(‖u - z‖ ^ k - ‖u‖ ^ k + (k / 2) * ‖u‖ ^ k * (z / u + star z / star u).re) / ‖u‖ ^ β| ≤ _
    rw [hnum, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _),
      abs_of_pos (Real.rpow_pos_of_pos hr β)]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [norm_div, div_pow, show ‖u‖ ^ k * (C * (‖z‖ ^ 2 / ‖u‖ ^ 2)) / ‖u‖ ^ β =
      C * ‖z‖ ^ 2 * ((‖u‖ ^ k / ‖u‖ ^ 2) / ‖u‖ ^ β) by ring,
      ← Real.rpow_two ‖u‖, ← Real.rpow_sub hr k 2, ← Real.rpow_sub hr (k - 2) β]

end DOZZ.Proofs
