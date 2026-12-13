/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Calculus.Taylor
public import DOZZ.Hypergeom.Planar.TaylorTail

/-! Smooth radial-power calculations away from the moving singularity. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace DOZZ.Proofs

private lemma norm_rpow_eq_sq (x : ℂ) (k : ℝ) : ‖x‖ ^ k = (‖x‖ ^ 2) ^ (k / 2) := by
  rw [← Real.rpow_natCast_mul (norm_nonneg x) 2 (k / 2)]; congr 1; ring

/-- A global second-difference majorant, including increments that reach or cross the origin.
The constant is deliberately explicit so it can be used under an integral. -/
theorem norm_rpow_centered_difference_le_global (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (x y : ℂ) (hx : x ≠ 0) :
    |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤
      (2 * (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
  set C : ℝ := k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))
  set B : ℝ := 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hC : 0 ≤ C := by
    dsimp [C]
    have : 0 ≤ 1 - k / 2 := by linarith
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  by_cases hsmall : ‖y‖ ≤ ‖x‖ / 2
  · set q : ℂ := y / x
    have hqnorm : ‖q‖ = ‖y‖ / ‖x‖ := by simp [q]
    have hq : ‖q‖ ≤ 1 / 2 := by rw [hqnorm, div_le_iff₀ hxpos]; linarith
    have hremM : |‖1 - q‖ ^ k - 1 + k * q.re| ≤ C * ‖q‖ ^ 2 :=
      norm_unit_taylor_remainder_le k hk hk₂ q hq
    have hremP : |‖1 + q‖ ^ k - 1 - k * q.re| ≤ C * ‖q‖ ^ 2 := by
      rw [show ‖1 + q‖ ^ k - 1 - k * q.re = ‖1 - -q‖ ^ k - 1 + k * (-q).re by
        simp only [sub_neg_eq_add, Complex.neg_re]; ring]
      simpa [C] using norm_unit_taylor_remainder_le k hk hk₂ (-q) (by simpa using hq)
    have hpair : ‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k =
        ‖x‖ ^ k * ((‖1 + q‖ ^ k - 1 - k * q.re) + (‖1 - q‖ ^ k - 1 + k * q.re)) := by
      rw [show x + y = x * (1 + q) by dsimp [q]; field_simp [hx],
        show x - y = x * (1 - q) by dsimp [q]; field_simp [hx],
        norm_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      ring
    have hloc : |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤ 2 * C * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
      calc _ = ‖x‖ ^ k * |(‖1 + q‖ ^ k - 1 - k * q.re) + (‖1 - q‖ ^ k - 1 + k * q.re)| := by
            rw [hpair, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) k)]
        _ ≤ ‖x‖ ^ k * (C * ‖q‖ ^ 2 + C * ‖q‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hremP hremM))
              (Real.rpow_nonneg (norm_nonneg x) k)
        _ = 2 * C * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
            rw [hqnorm, div_pow, ← Real.rpow_natCast ‖x‖ 2,
              show ‖x‖ ^ k * (C * (‖y‖ ^ 2 / ‖x‖ ^ ((2 : ℕ) : ℝ)) +
                C * (‖y‖ ^ 2 / ‖x‖ ^ ((2 : ℕ) : ℝ))) =
                2 * C * ‖y‖ ^ 2 * (‖x‖ ^ k / ‖x‖ ^ (2 : ℝ)) by push_cast; ring,
              ← Real.rpow_sub hxpos]
    have hwt : 0 ≤ ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by positivity
    nlinarith
  · have hlarge : ‖x‖ / 2 < ‖y‖ := lt_of_not_ge hsmall
    have hypos : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hlarge
    have hplusPow : ‖x + y‖ ^ k ≤ (3 * ‖y‖) ^ k :=
      Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) hk.le
    have hminusPow : ‖x - y‖ ^ k ≤ (3 * ‖y‖) ^ k :=
      Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) hk.le
    have hxPow : ‖x‖ ^ k ≤ (2 * ‖y‖) ^ k :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) hk.le
    have hraw : |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤ 2 * (3 ^ k + 2 ^ k) * ‖y‖ ^ k := by
      have h1 := abs_sub (‖x + y‖ ^ k + ‖x - y‖ ^ k) (2 * ‖x‖ ^ k)
      rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
        abs_of_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (norm_nonneg _) _))] at h1
      rw [Real.mul_rpow (by norm_num) (norm_nonneg y)] at hplusPow hminusPow hxPow
      linarith
    have hySplit : ‖y‖ ^ k = ‖y‖ ^ 2 * ‖y‖ ^ (k - 2) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hypos]; congr 1; push_cast; ring
    have hhalf : (‖x‖ / 2) ^ (k - 2) = 2 ^ (2 - k) * ‖x‖ ^ (k - 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg x) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
        Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(k - 2) = 2 - k by ring, mul_comm]
    have hyBound : ‖y‖ ^ k ≤ ‖y‖ ^ 2 * (2 ^ (2 - k) * ‖x‖ ^ (k - 2)) := by
      rw [hySplit]
      exact mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_nonpos (by positivity) hlarge.le (by linarith)).trans_eq hhalf)
        (sq_nonneg _)
    have hwt : 0 ≤ ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by positivity
    calc _ ≤ 2 * (3 ^ k + 2 ^ k) * ‖y‖ ^ k := hraw
      _ ≤ B * (‖y‖ ^ 2 * ‖x‖ ^ (k - 2)) := by
          have := mul_le_mul_of_nonneg_left hyBound (show 0 ≤ 2 * (3 ^ k + 2 ^ k) by positivity)
          dsimp [B]; linarith
      _ ≤ (2 * C + B) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
          rw [mul_assoc (2 * C + B)]; exact mul_le_mul_of_nonneg_right (by linarith) hwt

/-- The four-direction discrete Laplacian is dominated by the positive radial kernel, uniformly
in every nonzero step. -/
theorem norm_rpow_discrete_laplacian_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (x : ℂ) (t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    |(‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k +
      ‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
      4 * ‖x‖ ^ k) / t ^ 2| ≤
      (2 * (2 * (k * (1 + (15 / 4) *
        ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))) * ‖x‖ ^ (k - 2) := by
  have hR := norm_rpow_centered_difference_le_global k hk hk₂ x (t : ℂ) hx
  have hI := norm_rpow_centered_difference_le_global k hk hk₂ x ((t : ℂ) * Complex.I) hx
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_I, mul_one] at hR hI
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  rw [show ‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k +
      ‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k - 4 * ‖x‖ ^ k =
      (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k) +
      (‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k - 2 * ‖x‖ ^ k) by ring,
    abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  linarith [abs_add_le (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k)
    (‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k - 2 * ‖x‖ ^ k)]

/-- The real-coordinate centered difference of `‖x+t‖^k` converges to its second derivative
at every nonzero center. -/
theorem norm_rpow_real_centered_difference_tendsto (k : ℝ) (x : ℂ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ =>
      (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
          (2 * x.re) ^ 2 + (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2)) := by
  let q : ℝ → ℝ := fun t => ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2
  have hqeq : ∀ t : ℝ, q t = ‖x + (t : ℂ)‖ ^ 2 := fun t => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    simp only [q, Complex.mul_re, Complex.normSq_eq_norm_sq]
    simp; ring
  let f : ℝ → ℝ := fun t => ‖x + (t : ℂ)‖ ^ k
  have hfeq : f = fun t => q t ^ (k / 2) := funext fun t => by
    dsimp [f]; rw [norm_rpow_eq_sq, ← hqeq]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let s : Set ℝ := Ioo (-(‖x‖ / 2)) (‖x‖ / 2)
  have h0 : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have hqpos : ∀ t ∈ s, 0 < q t := fun t ht => by
    rw [hqeq]
    have hlow : ‖x‖ - |t| ≤ ‖x + (t : ℂ)‖ := by
      simpa [norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] using
        norm_sub_norm_le x (-(t : ℂ))
    have : 0 < ‖x + (t : ℂ)‖ := lt_of_lt_of_le (by linarith [abs_lt.mpr ht]) hlow
    positivity
  have hqCont : ContDiff ℝ 2 q := by dsimp [q]; fun_prop
  have hf : ContDiffOn ℝ 2 f s := by
    rw [hfeq]; exact hqCont.contDiffOn.rpow_const_of_ne fun t ht => (hqpos t ht).ne'
  -- Second-order Taylor expansion gives limit = deriv (deriv f) 0
  let P : ℝ → ℝ := fun t => taylorWithinEval f 2 s 0 t
  have hTaylor : Tendsto (fun t : ℝ => (f t - P t) / t ^ 2) (𝓝 0) (𝓝 0) := by
    have h := Real.taylor_tendsto (f := f) (x₀ := 0) (s := s) (convex_Ioo _ _) h0 hf
    rw [isOpen_Ioo.nhdsWithin_eq h0] at h
    simpa [P] using h
  have hid : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by simpa using hid.neg
  have hnegErr : Tendsto (fun t : ℝ => (f (-t) - P (-t)) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    convert hTaylor.comp hneg using 1; ext t; simp [P, pow_two]
  have hsum : Tendsto (fun t : ℝ => deriv (deriv f) 0 +
      ((f t - P t) / t ^ 2 + (f (-t) - P (-t)) / t ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) 0)) := by
    simpa using tendsto_const_nhds.add ((hTaylor.comp hid).add hnegErr)
  have hPval : ∀ t : ℝ, P t = f 0 + t * deriv f 0 + (t ^ 2 / 2) * deriv (deriv f) 0 := fun t => by
    have h1 : iteratedDerivWithin 1 f s 0 = deriv f 0 := by
      simpa [iteratedDeriv_eq_iterate] using iteratedDerivWithin_of_isOpen_eq_iterate (n := 1) isOpen_Ioo h0
    have h2 : iteratedDerivWithin 2 f s 0 = deriv (deriv f) 0 := by
      simpa [iteratedDeriv_eq_iterate] using iteratedDerivWithin_of_isOpen_eq_iterate (n := 2) isOpen_Ioo h0
    dsimp [P]
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, h1, h2, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_zero, Nat.cast_one, zero_add, one_mul, inv_one, sub_zero, pow_one]
    ring
  have hlim : Tendsto (fun t : ℝ => (f t + f (-t) - 2 * f 0) / t ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv f) 0)) := hsum.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [hPval t, hPval (-t)]; field_simp [ht0]; ring
  -- Compute deriv (deriv f) 0 directly
  have hqd : ∀ t : ℝ, HasDerivAt q (2 * x.re + 2 * t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => x.re * s * 2) (2 * x.re) t := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_id t).const_mul (2 * x.re)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hasDerivAt_const t (‖x‖ ^ 2)).add (h1.add h2) using 1
    · ext u; simp only [q, Pi.add_apply]; ring
    · ring
  have hfd : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t => (k / 2) * q t ^ (k / 2 - 1) * (2 * x.re + 2 * t) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    rw [hfeq]
    exact ((Real.hasDerivAt_rpow_const (Or.inl (hqpos t ht).ne')).comp t (hqd t)).deriv
  have hq0 : q 0 = ‖x‖ ^ 2 := by simp [q]
  have h2nd : HasDerivAt (fun t => (k / 2) * q t ^ (k / 2 - 1) * (2 * x.re + 2 * t))
      ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.re) ^ 2 +
        (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2) 0 := by
    have hp : HasDerivAt (fun t : ℝ => q t ^ (k / 2 - 1))
        ((k / 2 - 1) * q 0 ^ (k / 2 - 2) * (2 * x.re + 2 * 0)) 0 := by
      refine ((Real.hasDerivAt_rpow_const (x := q 0) (p := k / 2 - 1)
        (Or.inl (by rw [hq0]; positivity))).comp 0 (hqd 0)).congr_deriv ?_
      rw [show k / 2 - 1 - 1 = k / 2 - 2 by ring]
    have hl : HasDerivAt (fun t : ℝ => 2 * x.re + 2 * t) 2 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (2 * x.re) using 1 <;> norm_num
    convert (hp.mul hl).const_mul (k / 2) using 1
    · ext t; simp only [Pi.mul_apply]; ring
    · rw [hq0]; ring
  rw [(h2nd.congr_of_eventuallyEq hfd).deriv] at hlim
  simpa [f, sub_eq_add_neg] using hlim

/-- The symmetric four-direction discrete Laplacian of a radial power converges to its
planar Laplacian away from the origin. -/
theorem norm_rpow_discrete_laplacian_tendsto (k : ℝ) (x : ℂ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ =>
      (‖x + (t : ℂ)‖ ^ k + ‖x - (t : ℂ)‖ ^ k +
        ‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k -
        4 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (k ^ 2 * ‖x‖ ^ (k - 2))) := by
  have hRe := norm_rpow_real_centered_difference_tendsto k x hx
  set y : ℂ := -Complex.I * x
  have hIm : Tendsto (fun t : ℝ =>
      (‖x + (t : ℂ) * Complex.I‖ ^ k + ‖x - (t : ℂ) * Complex.I‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.im) ^ 2 +
        (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2)) := by
    have h := norm_rpow_real_centered_difference_tendsto k y (mul_ne_zero (by simp) hx)
    have hyn : ‖y‖ = ‖x‖ := by simp [y]
    have hyre : y.re = x.im := by simp [y, Complex.mul_re]
    rw [hyn, hyre] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    have hIt : (-Complex.I) * ((t : ℂ) * Complex.I) = (t : ℂ) := by
      rw [neg_mul, show Complex.I * ((t : ℂ) * Complex.I) = (t : ℂ) * (Complex.I * Complex.I) by ring]; simp
    have hp : ‖y + (t : ℂ)‖ = ‖x + (t : ℂ) * Complex.I‖ := by
      rw [show y + (t : ℂ) = (-Complex.I) * (x + (t : ℂ) * Complex.I) by rw [mul_add, hIt]]; simp
    have hm : ‖y - (t : ℂ)‖ = ‖x - (t : ℂ) * Complex.I‖ := by
      rw [show y - (t : ℂ) = (-Complex.I) * (x - (t : ℂ) * Complex.I) by rw [mul_sub, hIt]]; simp
    rw [hp, hm]
  have hcoef : ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.re) ^ 2 +
        (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2) +
      ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (2 * x.im) ^ 2 +
        (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2) = k ^ 2 * ‖x‖ ^ (k - 2) := by
    have hr : 0 < ‖x‖ ^ 2 := by positivity
    have hcoord : (2 * x.re) ^ 2 + (2 * x.im) ^ 2 = 4 * ‖x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hpow : (‖x‖ ^ 2) ^ (k / 2 - 2) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (k / 2 - 1) := by
      rw [← Real.rpow_add_one hr.ne']; congr 1; ring
    calc _ = (k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * ((2 * x.re) ^ 2 + (2 * x.im) ^ 2) +
            4 * (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) := by ring
      _ = 4 * (k / 2) ^ 2 * (‖x‖ ^ 2) ^ (k / 2 - 1) := by
          rw [hcoord, show (k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) * (4 * ‖x‖ ^ 2) =
            4 * (k / 2) * (k / 2 - 1) * ((‖x‖ ^ 2) ^ (k / 2 - 2) * ‖x‖ ^ 2) by ring, hpow]; ring
      _ = k ^ 2 * ‖x‖ ^ (k - 2) := by
          rw [show k / 2 - 1 = (k - 2) / 2 by ring, ← norm_rpow_eq_sq]; ring
  rw [← hcoef]
  exact (hRe.add hIm).congr' (Eventually.of_forall fun t => by ring)

end DOZZ.Proofs
