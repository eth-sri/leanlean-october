/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.ConnectionEulerEndpoint
public import DOZZ.Hypergeom.Series
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Binomial
import Mathlib.Analysis.Analytic.Binomial

/-! Coefficient identities for matching Euler's binomial expansion with the Gauss series. -/

@[expose] public section

namespace DOZZ.Proofs

open Set MeasureTheory

/-- For a characterized Gauss family, the normalized real Euler integral agrees with its value
on the open unit interval. -/
theorem realGaussEulerIntegral_eq_family
    {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H)
    (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (hcb : 0 < c - b)
    (hx : 0 < x) (hx1 : x < 1) :
    ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) *
        (∫ t : ℝ in Ioc 0 1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) =
      H (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hc : 0 < c := by linarith
  have hpochCast (y : ℝ) (n : ℕ) : Complex.ofReal ((ascPochhammer ℝ n).eval y) = (ascPochhammer ℂ n).eval (y : ℂ) := by
    simpa [ascPochhammer_map] using (Polynomial.eval_map_apply (p := ascPochhammer ℝ n) (f := Complex.ofRealHom) y).symm
  have hgammaShift (y : ℝ) (n : ℕ) (hy : 0 < y) : Real.Gamma (y + n) / Real.Gamma y = (ascPochhammer ℝ n).eval y := by
    have h := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (y : ℂ) fun k hk => by
      have h1 : y = -(k : ℝ) := by exact_mod_cast hk
      linarith
    rw [show (y : ℂ) + (n : ℂ) = ((y + n : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← hpochCast y n] at h
    exact Complex.ofReal_injective (by simpa only [Complex.ofReal_div] using h)
  have hpochPos {y : ℝ} (hy : 0 < y) (n : ℕ) : 0 < (ascPochhammer ℝ n).eval y := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hchooseEq (n : ℕ) : Ring.choose (a + n - 1) n = (ascPochhammer ℝ n).eval a / (n.factorial : ℝ) := by
    rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval, show a + (n : ℝ) - 1 - (n : ℝ) + 1 = a by ring]
    simp [div_eq_mul_inv, mul_comm]
  let coeff (n : ℕ) : ℝ := ((n.factorial : ℝ)⁻¹) * (ascPochhammer ℝ n).eval a *
    (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval c)⁻¹
  have hcoeffCast (n : ℕ) : (coeff n : ℂ) = ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n := by
    simp only [coeff, ordinaryHypergeometricCoefficient]; push_cast
    rw [hpochCast a n, hpochCast b n, hpochCast c n]
  let N : ℝ := Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b))
  have hN : 0 < N := div_pos (Real.Gamma_pos_of_pos hc) (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))
  let F : ℕ → ℝ → ℝ := fun n t => N * (Ring.choose (a + n - 1) n * (x * t) ^ n * t ^ (b - 1) * (1 - t) ^ (c - b - 1))
  have hFae (n : ℕ) : F n =ᵐ[volume.restrict (Ioc 0 1)]
      fun t => (N * (Ring.choose (a + n - 1) n * x ^ n)) * (t ^ (b + n - 1) * (1 - t) ^ (c - b - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hrpow : t ^ (b - 1) * t ^ (n : ℝ) = t ^ (b + n - 1) := by rw [← Real.rpow_add ht.1]; congr 1; ring
    dsimp [F]; rw [mul_pow, ← Real.rpow_natCast t n]; linear_combination
      N * Ring.choose (a + n - 1) n * x ^ n * (1 - t) ^ (c - b - 1) * hrpow
  have hFint (n : ℕ) : IntegrableOn (F n) (Ioc 0 1) := by
    have hw : IntegrableOn (fun t => (N * (Ring.choose (a + n - 1) n * x ^ n)) *
        (t ^ (b + n - 1) * (1 - t) ^ (c - b - 1))) (Ioc 0 1) :=
      (realEulerBetaWeight_integrable (b + n) (c - b) (by positivity) hcb).const_mul _
    exact hw.congr_fun_ae (hFae n).symm
  have hFval (n : ℕ) : (∫ t : ℝ in Ioc 0 1, F n t) = coeff n * x ^ n := by
    rw [integral_congr_ae (hFae n), integral_const_mul]
    have hbeta := realEulerBetaIntegral_eq_gamma_ratio (b + n) (c - b) (by positivity) hcb
    rw [show b + (n : ℝ) + (c - b) = c + n by ring] at hbeta
    have hΓb := (Real.Gamma_pos_of_pos hb).ne'
    have hΓq := (Real.Gamma_pos_of_pos hcb).ne'
    have hΓc := (Real.Gamma_pos_of_pos hc).ne'
    have hPC := (hpochPos hc n).ne'
    have hGB : Real.Gamma (b + n) = (ascPochhammer ℝ n).eval b * Real.Gamma b := by
      have h := hgammaShift b n hb; field_simp [hΓb] at h; linarith
    have hGC : Real.Gamma (c + n) = (ascPochhammer ℝ n).eval c * Real.Gamma c := by
      have h := hgammaShift c n hc; field_simp [hΓc] at h; linarith
    rw [hbeta, hGB, hGC, hchooseEq n]
    dsimp [N, coeff]; field_simp [hΓb, hΓq, hΓc, hPC]
  have hcC : ∀ n : ℕ, (c : ℂ) ≠ -(n : ℂ) := fun n hn => by
    have h1 : c = -(n : ℝ) := by exact_mod_cast hn
    linarith
  have hxnorm : ‖(x : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]; exact hx1
  have hsumm : Summable fun n : ℕ => coeff n * x ^ n := by
    let P := ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)
    have hball : (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using
        ENNReal.coe_lt_coe.mpr (show ‖(x : ℂ)‖₊ < 1 by exact_mod_cast hxnorm)
    have hsum := P.hasSum (Metric.eball_subset_eball
      (ordinaryHypergeometricSeries_one_le_radius (a : ℂ) (b : ℂ) (c : ℂ) hcC) hball)
    have hsum' : HasSum (fun n : ℕ => ((coeff n * x ^ n : ℝ) : ℂ)) (P.sum (x : ℂ)) :=
      hsum.congr_fun fun n => by
        dsimp [P]; rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
        simp only [coeff, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast, hpochCast]
    exact Complex.summable_ofReal.mp hsum'.summable
  have hFnorm (n : ℕ) : (∫ t : ℝ in Ioc 0 1, ‖F n t‖) = coeff n * x ^ n := by
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      have hch : 0 ≤ Ring.choose (a + n - 1) n := by rw [hchooseEq]; exact (div_pos (hpochPos ha n) (by positivity)).le
      exact mul_nonneg hN.le (mul_nonneg (mul_nonneg (mul_nonneg hch (pow_nonneg (mul_nonneg hx.le ht.1.le) _))
        (Real.rpow_nonneg ht.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _))), hFval n]
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc 0 1), (∑' n : ℕ, F n t) =
      N * (t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hu1 : x * t < 1 := by nlinarith [mul_le_mul_of_nonneg_left ht.2 hx.le]
    have huBall : (x * t : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
      have hn : ‖(x * t : ℝ)‖₊ < 1 := by exact_mod_cast (by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.le ht.1.le)]; exact hu1 : ‖x * t‖ < 1)
      simpa [Metric.mem_eball, edist_eq_enorm_sub, enorm_eq_nnnorm, dist_zero_right] using ENNReal.coe_lt_coe.mpr hn
    have hbin : HasSum (fun n : ℕ => Ring.choose (a + n - 1) n * (x * t) ^ n) (1 / (1 - x * t) ^ a) := by
      convert (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero a).hasSum huBall using 1
      · funext n; simp [smul_eq_mul]; ring
      · simp
    have hhs : HasSum (fun n : ℕ => F n t) (N * (t ^ (b - 1) * (1 - t) ^ (c - b - 1)) * (1 / (1 - x * t) ^ a)) :=
      (hbin.mul_left (N * (t ^ (b - 1) * (1 - t) ^ (c - b - 1)))).congr_fun fun n => by dsimp [F]; ring
    rw [hhs.tsum_eq, Real.rpow_neg (by linarith : 0 ≤ 1 - x * t)]; ring
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioc 0 1)) hFint (hsumm.congr fun n => (hFnorm n).symm)
  rw [integral_congr_ae hpoint, MeasureTheory.integral_const_mul] at hswap
  have hEuler : N * (∫ t : ℝ in Ioc 0 1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)) =
      ∑' n : ℕ, coeff n * x ^ n := (hswap.congr_fun fun n => (hFval n).symm).tsum_eq.symm
  have hcast := congrArg (fun y : ℝ => (y : ℂ)) hEuler
  rw [Complex.ofReal_mul, Complex.ofReal_tsum] at hcast
  rw [show ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) = (N : ℂ) from rfl,
    hcast, (hH (a : ℂ) (b : ℂ) (c : ℂ) hcC).2 (x : ℂ) hxnorm, ordinaryHypergeometric_eq_tsum]
  exact tsum_congr fun n => by simp only [Complex.ofReal_mul, Complex.ofReal_pow, hcoeffCast n, smul_eq_mul]

end DOZZ.Proofs
