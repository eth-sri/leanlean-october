/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.Planar.TaylorTail
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter Set
open scoped Topology

/-! Smooth radial-power calculations away from the moving singularity. -/

/-- Squared norm along a real coordinate line through `x`. -/
def radialShiftSq (x : ℂ) (t : ℝ) : ℝ :=
  ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2

/-- First derivative of the `p`-power of `radialShiftSq`. -/
def radialShiftFirstDerivative (p : ℝ) (x : ℂ) (t : ℝ) : ℝ :=
  p * radialShiftSq x t ^ (p - 1) * (2 * x.re + 2 * t)

/-- Derivative of the squared norm along a real coordinate line. -/
theorem hasDerivAt_radialShiftSq (x : ℂ) (t : ℝ) :
    HasDerivAt (radialShiftSq x) (2 * x.re + 2 * t) t := by
  change HasDerivAt (fun s => ‖x‖ ^ 2 + x.re * s * 2 + s ^ 2) _ _
  have hlin : HasDerivAt (x.re * · * 2) (2 * x.re) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_id t).const_mul (2 * x.re)
  have hsq : HasDerivAt (· ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).pow 2 using 1
    · rfl
    · norm_num
  convert (hasDerivAt_const t (‖x‖ ^ 2)).add (hlin.add hsq) using 1
  · ext s
    simp only [Pi.add_apply]
    ring
  · ring

/-- Derivative of a real power of the squared norm along a coordinate line, away from its zero. -/
theorem hasDerivAt_radialShiftRpow (p : ℝ) (x : ℂ) (t : ℝ)
    (hpos : 0 < radialShiftSq x t) :
    HasDerivAt (radialShiftSq x · ^ p)
      (radialShiftFirstDerivative p x t) t := by
  convert (Real.hasDerivAt_rpow_const (p := p)
    (Or.inl hpos.ne')).comp t (hasDerivAt_radialShiftSq x t) using 1 <;> rfl

/-- The coordinate formula for the squared norm in `ℂ`. -/
theorem radialShiftSq_eq_normSq (x : ℂ) (t : ℝ) :
    radialShiftSq x t = Complex.normSq (x + t) := by
  simp [Complex.normSq_add, radialShiftSq, Complex.normSq_ofReal, Complex.mul_re]
  rw [Complex.normSq_eq_norm_sq]
  ring_nf

/-- A norm power is a real power of the squared norm. -/
private theorem norm_rpow_eq_norm_sq_rpow (x : ℂ) (k : ℝ) :
    ‖x‖ ^ k = (‖x‖ ^ 2) ^ (k / 2) := by
  refine Eq.trans ?_ (Real.rpow_natCast_mul (norm_nonneg x) 2 _)
  ring

/-- The derivative of the first derivative of `‖x + t‖^(2p)` at `t=0`, for `x ≠ 0`.
This is the one-dimensional second-derivative calculation used away from the collision point. -/
theorem hasDerivAt_radialShiftFirstDerivative (p : ℝ) (x : ℂ) (hx : x ≠ 0) :
    HasDerivAt (radialShiftFirstDerivative p x)
      (p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (2 * x.re) ^ 2 +
        p * (‖x‖ ^ 2) ^ (p - 1) * 2) 0 := by
  let q := radialShiftSq x
  have hq : HasDerivAt q (2 * x.re) 0 := by
    change HasDerivAt (fun t => ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2) _ _
    have hlin := (hasDerivAt_id 0).const_mul (2 * x.re)
    simp [mul_comm, mul_left_comm] at hlin
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      convert (hasDerivAt_id (0 : ℝ)).pow 2 using 1
      · rfl
      · norm_num
    convert (hasDerivAt_const 0 (‖x‖ ^ 2)).add (hlin.add hsq)
      using 1
    · ext t
      simp only [Pi.add_apply]
      ring
    · ring
  have hq0 : q 0 = ‖x‖ ^ 2 := by simp [q, radialShiftSq]
  have hqpos : 0 < q 0 := by rw [hq0]; positivity
  have hpow : HasDerivAt (q · ^ (p - 1))
      ((p - 1) * q 0 ^ (p - 2) * (2 * x.re)) 0 := by
    convert (Real.hasDerivAt_rpow_const (p := p - 1)
      (Or.inl hqpos.ne')).comp 0 hq using 1
    · rfl
    · ring
  have hlin : HasDerivAt (2 * x.re + 2 * ·) 2 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x.re)
      using 1 <;> norm_num
  rw [show radialShiftFirstDerivative p x =
    fun t => p * q t ^ (p - 1) * (2 * x.re + 2 * t) by
    funext t
    rfl]
  convert (hpow.mul hlin).const_mul p using 1
  · ext t
    simp only [Pi.mul_apply]
    ring
  · rw [hq0]
    ring

/-- The second derivative of a radial power along a real coordinate line, at its nonzero center. -/
theorem hasDerivAt_deriv_radialShiftRpow (p : ℝ) (x : ℂ) (hx : x ≠ 0) :
    HasDerivAt (deriv (fun s => radialShiftSq x s ^ p))
      (p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (2 * x.re) ^ 2 +
        p * (‖x‖ ^ 2) ^ (p - 1) * 2) 0 := by
  let q := radialShiftSq x
  have hqpos : 0 < q 0 := by simp [q, radialShiftSq]; positivity
  have hqcont : Continuous q := by
    change Continuous (fun t => ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2)
    fun_prop
  exact (hasDerivAt_radialShiftFirstDerivative p x hx).congr_of_eventuallyEq (by
    filter_upwards [(hqcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hqpos))] with t ht
    exact (hasDerivAt_radialShiftRpow p x t ht).deriv)

/-- A centered second difference of a radial power is quadratically bounded when the
increment is at most half the distance to the origin. -/
theorem norm_rpow_centered_difference_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (x y : ℂ) (hx : x ≠ 0) (hy : ‖y‖ ≤ ‖x‖ / 2) :
    |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤
      (2 * (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2))))) *
        ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
  let q : ℂ := y / x
  let C : ℝ := k * (1 + (15 / 4) *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
  have hxpos := norm_pos_iff.mpr hx
  have hqnorm : ‖q‖ = ‖y‖ / ‖x‖ := by simp [q]
  have hq : ‖q‖ ≤ 1 / 2 := by
    rw [hqnorm]
    apply (div_le_iff₀ hxpos).2
    nlinarith [hy]
  have hremMinus := norm_unit_taylor_remainder_le k hk hk₂ q hq
  have hremPlus := norm_unit_taylor_remainder_le k hk hk₂ (-q) (by simpa using hq)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hfactor : 0 ≤ 1 - k / 2 := by linarith
    positivity
  have hCnorm := hremMinus
  have hCnorm' : |‖1 + q‖ ^ k - 1 - k * q.re| ≤ C * ‖q‖ ^ 2 := by
    refine le_of_eq_of_le (b := |‖1 - -q‖ ^ k - 1 + k * (-q).re|) ?_ ?_
    · congr 1
      simp only [sub_neg_eq_add, Complex.neg_re]
      ring
    refine le_of_le_of_eq (b := C * ‖-q‖ ^ 2) ?_ ?_
    · assumption
    simp
  have hnormx : 0 ≤ ‖x‖ ^ k := Real.rpow_nonneg (norm_nonneg x) k
  calc
    _ = ‖x‖ ^ k * |(‖1 + q‖ ^ k - 1 - k * q.re) +
          (‖1 - q‖ ^ k - 1 + k * q.re)| := by
            conv_lhs => arg 1; equals ‖x‖ ^ k * ((‖1 + q‖ ^ k - 1 - k * q.re) +
              (‖1 - q‖ ^ k - 1 + k * q.re)) =>
              conv_lhs => lhs; lhs; rw [show x + y = x * (1 + q) by
                dsimp [q]
                field_simp [hx], norm_mul,
                Real.mul_rpow (norm_nonneg x) (norm_nonneg (1 + q))]
              conv_lhs => lhs; rhs; rw [show x - y = x * (1 - q) by
                dsimp [q]
                field_simp [hx], norm_mul,
                Real.mul_rpow (norm_nonneg x) (norm_nonneg (1 - q))]
              ring
            rw [abs_mul, abs_of_nonneg hnormx]
    _ ≤ ‖x‖ ^ k * (|‖1 + q‖ ^ k - 1 - k * q.re| +
          |‖1 - q‖ ^ k - 1 + k * q.re|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hnormx
    _ ≤ ‖x‖ ^ k * (C * ‖q‖ ^ 2 + C * ‖q‖ ^ 2) := by
          gcongr
    _ = (2 * C) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
          rw [hqnorm, div_pow, ← Real.rpow_natCast ‖x‖ 2, ← (Real.rpow_sub hxpos k 2).symm]
          ring

/-- A global second-difference majorant, including increments that reach or cross the origin.
The constant is deliberately explicit so it can be used under an integral. -/
theorem norm_rpow_centered_difference_le_global (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (x y : ℂ) (hx : x ≠ 0) :
    |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤
      (2 * (k * (1 + (15 / 4) * ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by
  let C : ℝ := k * (1 + (15 / 4) *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
  let B : ℝ := 2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)
  have hxpos := norm_pos_iff.mpr hx
  have hC : 0 ≤ C := by
    dsimp [C]
    have hfactor : 0 ≤ 1 - k / 2 := by linarith
    positivity
  have hB : 0 ≤ B := by
    positivity
  by_cases hsmall : ‖y‖ ≤ ‖x‖ / 2
  · have hlocal := norm_rpow_centered_difference_le k hk hk₂ x y hx hsmall
    have hweight : 0 ≤ ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by positivity
    nlinarith
  · have hypos := lt_of_le_of_lt (by positivity) (lt_of_not_ge hsmall)
    have hxle : ‖x‖ ≤ 2 * ‖y‖ := by linarith
    have hplusPow :=
      Real.rpow_le_rpow (norm_nonneg _) (by
        calc
          _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
          _ ≤ 3 * ‖y‖ := by linarith) hk.le
    have hminusPow :=
      Real.rpow_le_rpow (norm_nonneg _) (by
        calc
          _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 3 * ‖y‖ := by linarith) hk.le
    have hxPow :=
      Real.rpow_le_rpow (norm_nonneg _) hxle hk.le
    have hraw : |‖x + y‖ ^ k + ‖x - y‖ ^ k - 2 * ‖x‖ ^ k| ≤
        2 * (3 * ‖y‖) ^ k + 2 * (2 * ‖y‖) ^ k := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)), abs_of_nonneg (by positivity)]
      linarith
    have hmul3 : (3 * ‖y‖) ^ k = 3 ^ k * ‖y‖ ^ k :=
      Real.mul_rpow (by norm_num) (norm_nonneg y)
    have hmul2 : (2 * ‖y‖) ^ k = 2 ^ k * ‖y‖ ^ k :=
      Real.mul_rpow (by norm_num) (norm_nonneg y)
    have hhalf : (‖x‖ / 2) ^ (k - 2) =
        2 ^ (2 - k) * ‖x‖ ^ (k - 2) := by
      conv_lhs => lhs; ring
      rw [Real.mul_rpow (norm_nonneg x) (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      conv_lhs => rhs; equals 2 ^ (2 - k) =>
        conv_lhs => arg 1; equals 2⁻¹ => norm_num
        rw [Real.inv_rpow (by norm_num)]
        rw [show 2 - k = -(k - 2) by ring,
          ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      ring
    have hnegative : k - 2 ≤ 0 := by linarith
    have hyBound : ‖y‖ ^ k ≤
        ‖y‖ ^ 2 * (2 ^ (2 - k) * ‖x‖ ^ (k - 2)) := by
      conv_lhs => equals ‖y‖ ^ 2 * ‖y‖ ^ (k - 2) =>
        refine Eq.trans ?_ (congrArg (· * ‖y‖ ^ (k - 2)) (Real.rpow_natCast _ 2))
        rw [← Real.rpow_add hypos _ _]
        ring
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hnegative).trans_eq hhalf) (sq_nonneg _)
    calc
      _ ≤ 2 * (3 * ‖y‖) ^ k + 2 * (2 * ‖y‖) ^ k := hraw
      _ = 2 * (3 ^ k + 2 ^ k) * ‖y‖ ^ k := by grind
      _ ≤ B * (‖y‖ ^ 2 * ‖x‖ ^ (k - 2)) := by
        dsimp [B]
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hyBound (by positivity)) ?_
        ring
      _ ≤ (2 * C + B) * (‖y‖ ^ 2 * ‖x‖ ^ (k - 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 * C + B) * ‖y‖ ^ 2 * ‖x‖ ^ (k - 2) := by ring

/-- The four-direction discrete Laplacian is dominated by the positive radial kernel, uniformly
in every nonzero step. -/
theorem norm_rpow_discrete_laplacian_le (k : ℝ) (hk : 0 < k) (hk₂ : k < 2)
    (x : ℂ) (t : ℝ) (hx : x ≠ 0) (ht : t ≠ 0) :
    |(‖x + t‖ ^ k + ‖x - t‖ ^ k +
      ‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
      4 * ‖x‖ ^ k) / t ^ 2| ≤
      (2 * (2 * (k * (1 + (15 / 4) *
        ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2)))) +
        2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k))) * ‖x‖ ^ (k - 2) := by
  let C := 2 * (k * (1 + (15 / 4) *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))) +
    2 * (3 ^ k + 2 ^ k) * 2 ^ (2 - k)
  have hsum :
      |(‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k) +
        (‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
          2 * ‖x‖ ^ k)| ≤ 2 * C * t ^ 2 * ‖x‖ ^ (k - 2) := by
    refine le_of_le_of_eq (b := C * t ^ 2 * ‖x‖ ^ (k - 2) + C * t ^ 2 * ‖x‖ ^ (k - 2)) ?_ ?_
    · exact le_trans (abs_add_le _ _) (add_le_add (by
        simpa [C, Complex.norm_real, Real.norm_eq_abs, sq_abs] using norm_rpow_centered_difference_le_global k hk hk₂ x (t : ℂ) hx) (by
        simpa [C, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] using norm_rpow_centered_difference_le_global k hk hk₂ x
          ((t : ℂ) * Complex.I) hx))
    ring
  have ht2 := sq_pos_of_ne_zero ht
  conv_lhs => rhs; lhs; equals (‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k) +
    (‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
      2 * ‖x‖ ^ k) =>
    ring
  rw [abs_div, abs_of_pos ht2]
  apply (div_le_iff₀ ht2).2
  refine le_of_le_of_eq hsum ?_
  ring

/-- Explicit second-order Taylor polynomial at an interior point of an open interval. -/
theorem taylorWithinEval_two_eq (f : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s)
    (h0 : (0 : ℝ) ∈ s) (t : ℝ) (_ht : t ∈ s) :
    taylorWithinEval f 2 s 0 t =
      f 0 + t * deriv f 0 + (t ^ 2 / 2) * deriv (deriv f) 0 := by
  have h1 : iteratedDerivWithin 1 f s 0 = deriv f 0 := by
    have h := iteratedDerivWithin_of_isOpen_eq_iterate (n := 1) (f := f) hs h0
    simpa [iteratedDeriv_eq_iterate] using h
  have h2 : iteratedDerivWithin 2 f s 0 = deriv (deriv f) 0 := by
    simpa [iteratedDeriv_eq_iterate] using iteratedDerivWithin_of_isOpen_eq_iterate (n := 2) hs h0
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, h1, h2,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one,
    zero_add, one_mul, inv_one, sub_zero, pow_one]
  ring

/-- For a function that is twice continuously differentiable near zero, the symmetric
second-difference quotient converges to its second derivative. -/
theorem central_second_difference_tendsto {f : ℝ → ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hso : IsOpen s) (h0 : 0 ∈ s)
    (hf : ContDiffOn ℝ 2 f s) :
    Tendsto (fun t => (f t + f (-t) - 2 * f 0) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0)) := by
  let P := taylorWithinEval f 2 s 0
  have hsNhds := hso.mem_nhds h0
  have hTaylor : Tendsto (fun t => (f t - P t) / t ^ 2)
      (𝓝 0) (𝓝 0) := by
    have h := Real.taylor_tendsto hs h0 hf
    rw [hso.nhdsWithin_eq h0] at h
    simpa [P] using h
  have hid : Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hid.neg
  have hnegErr : Tendsto (fun t => (f (-t) - P (-t)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    convert hTaylor.comp hneg using 1
    ext t
    simp [P, pow_two]
  have hsum : Tendsto
      (fun t => deriv (deriv f) 0 +
        ((f t - P t) / t ^ 2 + (f (-t) - P (-t)) / t ^ 2))
      (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0)) := by
    have hsumErr := (hTaylor.comp hid).add hnegErr
    simpa [add_assoc] using tendsto_const_nhds.add hsumErr
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hmem : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ s ∧ -t ∈ s := by
    filter_upwards [hid.eventually hsNhds, hneg.eventually hsNhds] with t ht₁ ht₂
    change t ∈ s at ht₁
    change _ ∈ s at ht₂
    exact ⟨ht₁, ht₂⟩
  have heq : (fun t => (f t + f (-t) - 2 * f 0) / t ^ 2) =ᶠ[𝓝[≠] 0]
      fun t => deriv (deriv f) 0 +
        ((f t - P t) / t ^ 2 + (f (-t) - P (-t)) / t ^ 2) := by
    filter_upwards [hne, hmem] with t ht hmem
    obtain ⟨hts, hnts⟩ := hmem
    simp only [P, taylorWithinEval_two_eq f s hso h0 t hts,
      taylorWithinEval_two_eq f s hso h0 (-t) hnts]
    field_simp [ht]
    ring
  exact hsum.congr' heq.symm

/-- The real-coordinate centered difference of `‖x+t‖^k` converges to its second derivative
at every nonzero center. -/
theorem norm_rpow_real_centered_difference_tendsto (k : ℝ) (x : ℂ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ =>
      (‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
          (2 * x.re) ^ 2 + (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2)) := by
  /- The second derivative of `‖x+t‖^k` at `t=0`, written through the squared norm. -/
  have hasDerivAt_deriv_norm_rpow_shift :
      HasDerivAt (deriv (fun s : ℝ => ‖x + (s : ℂ)‖ ^ k))
        ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
            (2 * x.re) ^ 2 +
          (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2) 0 := by
    exact (hasDerivAt_deriv_radialShiftRpow _ x hx).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by conv_lhs => arg 1; equals (fun t => radialShiftSq x t ^ (k / 2)) =>
                                                                                                           funext t
                                                                                                           rw [norm_rpow_eq_norm_sq_rpow, ← Complex.normSq_eq_norm_sq, radialShiftSq_eq_normSq]))
  let ρ : ℝ := ‖x‖ / 2
  let s := Ioo (-ρ) ρ
  let f : ℝ → ℝ := fun t => ‖x + t‖ ^ k
  let q := radialShiftSq x
  have hρ : 0 < ρ := by positivity
  have hxpos := norm_pos_iff.mpr hx
  have h0 : 0 ∈ s := by
    simp only [s, mem_Ioo]
    constructor <;> linarith
  have hqpos : ∀ t ∈ s, q t ≠ 0 := by
    intro t ht
    have htAbs := abs_lt.mpr ⟨ht.1, ht.2⟩
    have hpositive : 0 < ‖x + t‖ := by
      have : 0 < ‖x‖ - |t| := by dsimp [ρ] at htAbs; linarith
      apply lt_of_lt_of_le this
      have h := norm_sub_norm_le x (-(t : ℂ))
      conv at h => lhs; rhs; simp
      conv at h => rhs; rhs; ring
      exact h
    rw [show q t = ‖x + t‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, ← radialShiftSq_eq_normSq]]
    positivity
  have hqCont : ContDiff ℝ 2 q := by
    change ContDiff ℝ 2
      (fun t => ‖x‖ ^ 2 + x.re * t * 2 + t ^ 2)
    fun_prop
  have hfun : f = (q · ^ (k / 2)) := by
    funext t
    simp [f, q, norm_rpow_eq_norm_sq_rpow, ← Complex.normSq_eq_norm_sq,
      radialShiftSq_eq_normSq]
  have hf := hfun ▸ (hqCont.contDiffOn.rpow_const_of_ne hqpos)
  have hlimit := central_second_difference_tendsto (convex_Ioo _ _) isOpen_Ioo h0 hf
  rw [(hasDerivAt_deriv_norm_rpow_shift).deriv] at hlimit
  simpa [f, sub_eq_add_neg] using hlimit

/-- The imaginary-coordinate centered difference has the corresponding second derivative
limit. -/
theorem norm_rpow_imag_centered_difference_tendsto (k : ℝ) (x : ℂ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ =>
      (‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
        2 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
          (2 * x.im) ^ 2 + (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2)) := by
  let y := -Complex.I * x
  have hnorm : ‖y‖ = ‖x‖ := by
    rw [norm_mul]
    simp
  have hRe : y.re = x.im := by
    simp [y, Complex.mul_re]
  have hplus : ∀ t : ℝ, ‖x + t * Complex.I‖ = ‖y + t‖ := by
    intro t
    have hm : (-Complex.I) * (x + t * Complex.I) = y + t := by
      simp only [y, mul_add]
      congr 1
      trans -(t * (Complex.I * Complex.I))
      · ring
      simp
    simp [← hm]
  have hminus : ∀ t : ℝ, ‖x - t * Complex.I‖ = ‖y - t‖ := by
    intro t
    rw [← show (-Complex.I) * (x - t * Complex.I) = y - t by
      dsimp [y]
      rw [mul_sub]
      congr 1
      trans -(t * (Complex.I * Complex.I))
      · ring
      simp]
    simp
  have hreal := norm_rpow_real_centered_difference_tendsto k y (mul_ne_zero (by simp) hx)
  have hEq : (fun t : ℝ =>
      (‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
        2 * ‖x‖ ^ k) / t ^ 2) =ᶠ[𝓝[≠] 0]
      fun t => (‖y + t‖ ^ k + ‖y - t‖ ^ k -
        2 * ‖y‖ ^ k) / t ^ 2 := by
    filter_upwards [] with t
    rw [hplus, hminus, hnorm]
  simpa [hRe, hnorm] using hreal.congr' hEq.symm

/-- The symmetric four-direction discrete Laplacian of a radial power converges to its
planar Laplacian away from the origin. -/
theorem norm_rpow_discrete_laplacian_tendsto (k : ℝ) (x : ℂ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ =>
      (‖x + t‖ ^ k + ‖x - t‖ ^ k +
        ‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
        4 * ‖x‖ ^ k) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (k ^ 2 * ‖x‖ ^ (k - 2))) := by
  let dRe := (k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
    (2 * x.re) ^ 2 + (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2
  let dIm := (k / 2) * (k / 2 - 1) * (‖x‖ ^ 2) ^ (k / 2 - 2) *
    (2 * x.im) ^ 2 + (k / 2) * (‖x‖ ^ 2) ^ (k / 2 - 1) * 2
  have hsum := (norm_rpow_real_centered_difference_tendsto k x hx).add (norm_rpow_imag_centered_difference_tendsto k x hx)
  have hEq : (fun t : ℝ =>
      (‖x + t‖ ^ k + ‖x - t‖ ^ k +
        ‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
        4 * ‖x‖ ^ k) / t ^ 2) =ᶠ[𝓝[≠] 0]
      fun t =>
        (‖x + t‖ ^ k + ‖x - t‖ ^ k - 2 * ‖x‖ ^ k) / t ^ 2 +
        (‖x + t * Complex.I‖ ^ k + ‖x - t * Complex.I‖ ^ k -
          2 * ‖x‖ ^ k) / t ^ 2 := by
    filter_upwards [] with t
    ring
  rw [show dRe + dIm = k ^ 2 * ‖x‖ ^ (k - 2) by let p := k / 2
                                                let r := ‖x‖ ^ 2
                                                have hpow : r ^ (p - 2) * r = r ^ (p - 1) := by
                                                  trans r ^ ((p - 2) + 1)
                                                  · refine Eq.trans ?_ (Real.rpow_add (by
                                                      positivity) _ 1).symm
                                                    simp
                                                  ring
                                                have hnormpow : r ^ (p - 1) = ‖x‖ ^ (k - 2) := by
                                                  dsimp [p, r]
                                                  conv_lhs => arg 2; equals (k - 2) / 2 => ring
                                                  exact (norm_rpow_eq_norm_sq_rpow x _).symm
                                                trans p * (p - 1) * r ^ (p - 2) * (4 * r) +
                                                  4 * p * r ^ (p - 1)
                                                · rw [← show (2 * x.re) ^ 2 + (2 * x.im) ^ 2 = 4 * r by
                                                    simp [r, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
                                                    ring]
                                                  ring
                                                rw [← hpow]
                                                grind] at hsum
  exact hsum.congr' hEq.symm

end DOZZ.Proofs

section

/-! Rotation and scaling identities for the corrected planar Taylor kernel. -/

noncomputable section

open MeasureTheory
open scoped Topology

namespace DOZZ.Proofs

theorem planarTaylorRemainder_rotate (k β : ℝ) (hk : 0 < k) (hβ : k < β)
    (ξ z v : ℂ) (hξ : ‖ξ‖ = 1) :
    DOZZ.planarTaylorRemainder k β (ξ * z) (ξ * v) =
      DOZZ.planarTaylorRemainder k β z v := by
  by_cases hv : v = 0
  · subst v
    simp [DOZZ.planarTaylorRemainder, Real.zero_rpow, ne_of_gt hk, ne_of_gt (lt_trans hk hβ)]
  · have hξ0 : ξ ≠ 0 := by
      intro h
      simp [h] at hξ
    have hshift : ξ * v - ξ * z = ξ * (v - z) := by ring
    have hquot : (ξ * z) / (ξ * v) = z / v := by
      field_simp
    have hstarquot : star (ξ * z) / star (ξ * v) = star z / star v := by
      simpa only [star_div₀, star_mul] using congrArg star hquot
    rw [DOZZ.planarTaylorRemainder, DOZZ.planarTaylorRemainder, hshift, norm_mul, hξ, one_mul,
      norm_mul, hξ, one_mul, hquot, hstarquot]

theorem planarTaylorRemainder_real_scale (k β : ℝ) (hk : 0 < k) (hβ : k < β)
    (r : ℝ) (hr : 0 < r) (v : ℂ) :
    DOZZ.planarTaylorRemainder k β r (r • v) =
      r ^ (k - β) * DOZZ.planarTaylorRemainder k β 1 v := by
  by_cases hv : v = 0
  · subst v
    simp [DOZZ.planarTaylorRemainder, Real.zero_rpow, ne_of_gt hk, ne_of_gt (lt_trans hk hβ)]
  · have hnormv : ‖r • v‖ = r * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hnormshift : ‖r • v - r‖ = r * ‖v - 1‖ := by
      conv_lhs => arg 1; equals r * (v - 1) =>
        change r * v - r = _
        ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hquot : r / (r • v) = 1 / v := by
      change r / (r * v) = _
      field_simp [hrC, hv]
    have hstarquot : star (r : ℂ) / star (r • v) = star 1 / star v := by
      simpa only [star_div₀, star_one] using congrArg star hquot
    change (‖r • v - r‖ ^ k - ‖r • v‖ ^ k +
        (k / 2) * ‖r • v‖ ^ k *
          (r / (r • v) + star (r : ℂ) / star (r • v)).re) /
        ‖r • v‖ ^ β =
      r ^ (k - β) *
        ((‖v - 1‖ ^ k - ‖v‖ ^ k + (k / 2) * ‖v‖ ^ k *
          (1 / v + star 1 / star v).re) / ‖v‖ ^ β)
    conv_lhs => arg 1; equals r ^ k * (‖v - 1‖ ^ k - ‖v‖ ^ k +
      (k / 2) * ‖v‖ ^ k * (1 / v + star 1 / star v).re) =>
      rw [hnormshift, hnormv, hquot, hstarquot, Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg v)]
      ring
    rw [hnormv, Real.mul_rpow hr.le (norm_nonneg v)]
    rw [Real.rpow_sub hr k β]
    ring

theorem planarTaylorRemainder_integral_scale (k β : ℝ) (hk : 0 < k) (hβ : k < β)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) (r : ℝ) (hr : 0 < r) (z : ℂ)
    (hz : ξ * (r : ℂ) = z) :
    (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u) =
      r ^ (2 + k - β) *
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u) := by
  let g : ℂ → ℝ := fun u => DOZZ.planarTaylorRemainder k β z (ξ * u)
  have hscaling := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  simp only [Complex.finrank_real_complex, smul_eq_mul] at hscaling
  conv at hscaling => lhs; rhs; equals (r ^ (k - β) * DOZZ.planarTaylorRemainder k β 1 ·) =>
    funext u
    refine Eq.trans ?_ (planarTaylorRemainder_real_scale k β hk hβ r hr u)
    refine Eq.trans ?_ (planarTaylorRemainder_rotate k β hk hβ ξ r (r • u) hξ)
    rw [hz]
  rw [integral_const_mul] at hscaling
  conv at hscaling => rhs; rhs; equals (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u) =>
    change (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z (ξ * u)) = _
    let c : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
    simpa only [rotation_apply] using
      (LinearIsometryEquiv.measurePreserving (rotation c)).integral_comp
        ((rotation c).toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
        _
  have hmul := congrArg (fun x : ℝ => r ^ 2 * x) hscaling
  have hleft : r ^ 2 * (r ^ (k - β) *
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u)) =
      r ^ (2 + k - β) *
        (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u) := by
    trans (r ^ 2 * r ^ (k - β)) *
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u)
    · ring
    conv_lhs => arg 1; equals r ^ (2 + (k - β)) =>
      rw [← Real.rpow_natCast r 2]
      exact (Real.rpow_add hr 2 _).symm
    ring
  have hright : r ^ 2 * ((r ^ 2)⁻¹ *
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u)) =
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u) := by
    field_simp [pow_ne_zero 2 hr.ne']
  grind

end DOZZ.Proofs

end

end

namespace DOZZ.Proofs

open MeasureTheory

/-! Rotation and scaling give the integral of the corrected Taylor kernel at every center. -/

/-- The parent Taylor integral is homogeneous of degree `2 + k - β`, including at the zero
center. -/
theorem planarTaylorRemainder_integral_scale_norm (k β : ℝ) (hk : 0 < k)
    (hβ : k < β) (hβ₂ : β < 2) :
    ∀ z : ℂ,
      (∫ u : ℂ, DOZZ.planarTaylorRemainder k β z u) =
        ‖z‖ ^ (2 + k - β) *
          (∫ u : ℂ, DOZZ.planarTaylorRemainder k β 1 u) := by
  intro z
  have hα : 0 < 2 + k - β := by linarith
  by_cases hz : z = 0
  · subst z
    have hzero : DOZZ.planarTaylorRemainder k β 0 = fun _ => 0 := by
      funext u
      simp [DOZZ.planarTaylorRemainder]
    simp [hzero, Real.zero_rpow, hα.ne']
  · let r := ‖z‖
    let ξ := z / r
    have hr := norm_pos_iff.mpr hz
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hscale := planarTaylorRemainder_integral_scale k β hk hβ ξ (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact div_self (norm_ne_zero_iff.mpr hz)) r hr z (by
      dsimp [ξ]
      field_simp [hrC])
    assumption

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory Metric Set
open scoped Topology

/-! Absolute integrability of the first-order-subtracted difference kernel. -/

private theorem measurable_nonneg_rpow {f : ℂ → ℝ} (hf : Measurable f)
    (hfn : ∀ u, 0 ≤ f u) (p : ℝ) : Measurable (f · ^ p) := by
  have hrepr : (f · ^ p) =
      fun u => if f u = 0 then 0 ^ p else Real.exp (p * Real.log (f u)) := by
    funext u
    by_cases hu : f u = 0
    · simp [hu]
    · rw [ite_eq_right hu,
        Real.rpow_def_of_pos (lt_of_le_of_ne (hfn u) (Ne.symm hu))]
      congr 1
      ring
  fun_prop

private theorem measurable_complex_norm_rpow (p : ℝ) :
    Measurable (fun u : ℂ => ‖u‖ ^ p) :=
  measurable_nonneg_rpow (by fun_prop) norm_nonneg p

private theorem measurable_planarDifferenceKernel (k β : ℝ) (z : ℂ) :
    Measurable (DOZZ.planarDifferenceKernel k β z) := by
  unfold DOZZ.planarDifferenceKernel
  fun_prop

private theorem abs_planarDifferenceKernel_local_le (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (z u : ℂ)
    (hball : ‖u‖ < 2 * ‖z‖) :
    |DOZZ.planarDifferenceKernel k β z u| ≤
      (3 * ‖z‖) ^ k * ‖u‖ ^ (-β) + ‖u‖ ^ (k - β) := by
  by_cases hu : u = 0
  · subst u
    simp [DOZZ.planarDifferenceKernel, Real.zero_rpow, ne_of_gt hk,
      ne_of_gt (lt_trans hk hβ), ne_of_lt (by linarith : k - β < 0),
      ne_of_lt (by linarith : -β < 0)]
  · have hr := norm_pos_iff.mpr hu
    have hden := Real.rpow_pos_of_pos hr β
    simp [DOZZ.planarDifferenceKernel, abs_div, abs_of_pos hden]
    calc
      _ ≤ ((3 * ‖z‖) ^ k + ‖u‖ ^ k) / ‖u‖ ^ β :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add
          (by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact Real.rpow_le_rpow (norm_nonneg _) (by
            calc
              _ ≤ ‖u‖ + ‖z‖ := norm_sub_le _ _
              _ ≤ 3 * ‖z‖ := by linarith) hk.le)
          (by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ]))) hden.le
      _ = (3 * ‖z‖) ^ k * (1 / ‖u‖ ^ β) +
          ‖u‖ ^ k / ‖u‖ ^ β := by ring
    rw [← Real.rpow_zero, ← Real.rpow_sub hr, ← show -β = 0 - β by ring,
      (Real.rpow_sub hr k β).symm]

private theorem abs_planarDifferenceKernel_tail_le (k β : ℝ)
    (hk : 0 < k) (hk₂ : k < 2) (z u : ℂ) (hu : u ≠ 0)
    (hlarge : 2 * ‖z‖ ≤ ‖u‖) :
    |DOZZ.planarDifferenceKernel k β z u| ≤
      (k + (k * (1 + (15 / 4) *
        ((1 - k / 2) * (1 / 4 : ℝ) ^ (k / 2 - 2))) / 2)) * ‖z‖ *
        ‖u‖ ^ (k - 1 - β) := by
  have hr := norm_pos_iff.mpr hu
  let w := z / u
  have hw : ‖w‖ ≤ 1 / 2 := by
    rw [norm_div]
    apply (div_le_iff₀ hr).2
    nlinarith [norm_nonneg z]
  let T := k * (1 + (15 / 4) *
    ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
  have hT : 0 ≤ T := by
    dsimp [T]
    have hfactor : 0 ≤ 1 - k / 2 := by linarith
    positivity
  have hRe := Complex.abs_re_le_norm w
  have hfirst : |‖1 - w‖ ^ k - 1| ≤ (k + T / 2) * ‖w‖ := by
    trans |‖1 - w‖ ^ k - 1 + k * w.re| + |k * w.re|
    · refine le_of_eq_of_le ?_ (abs_sub _ _)
      ring
    trans T * ‖w‖ ^ 2 + k * ‖w‖
    · refine add_le_add (norm_unit_taylor_remainder_le k hk hk₂ w hw) ?_
      rw [abs_mul, abs_of_nonneg hk.le]
      gcongr
    refine le_of_le_of_eq (b := (T / 2) * ‖w‖ + k * ‖w‖) ?_ ?_
    · have hsq : ‖w‖ ^ 2 ≤ (1 / 2) * ‖w‖ := by nlinarith [hw, norm_nonneg w]
      nlinarith
    ring
  have hnum : |‖u - z‖ ^ k - ‖u‖ ^ k| ≤
      (k + T / 2) * ‖u‖ ^ k * ‖w‖ := by
    conv_lhs => arg 1; arg 1; equals ‖u‖ ^ k * ‖1 - w‖ ^ k =>
      rw [show u - z = u * (1 - w) by
        dsimp [w]
        field_simp [hu], norm_mul,
        Real.mul_rpow (norm_nonneg u) (norm_nonneg (1 - w))]
    have hpow := Real.rpow_nonneg (norm_nonneg u) k
    conv_lhs => rhs; equals ‖u‖ ^ k * (‖1 - w‖ ^ k - 1) => ring
    rw [abs_mul, abs_of_nonneg hpow]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left hfirst hpow) ?_
    ring
  have hden := Real.rpow_pos_of_pos hr β
  have hpow₁ : ‖u‖ ^ k / ‖u‖ = ‖u‖ ^ (k - 1) := by
    simpa using (Real.rpow_sub hr k 1).symm
  have hpow₂ :=
    (Real.rpow_sub hr (k - 1) β).symm
  conv_lhs => unfold DOZZ.planarDifferenceKernel
  rw [abs_div, abs_of_pos hden]
  refine le_trans (div_le_div_of_nonneg_right hnum hden.le) ?_
  conv_lhs => lhs; rhs; rw [norm_div]
  refine le_of_eq_of_le ?_ le_rfl
  grind

theorem integrableOn_planarDifferenceKernel_ball (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (z : ℂ) (hz : z ≠ 0) :
    IntegrableOn (DOZZ.planarDifferenceKernel k β z)
      (ball (0 : ℂ) (2 * ‖z‖)) volume := by
  let R := 2 * ‖z‖
  have hR : 0 < R := by positivity
  have h₀ :=
    ((integrableOn_norm_rpow_ball_iff (-β) R hR).2 (by linarith)).const_mul ((3 * ‖z‖) ^ k)
  apply (h₀.add ((integrableOn_norm_rpow_ball_iff (k - β) R hR).2 (by linarith))).mono' (measurable_planarDifferenceKernel k β z).aestronglyMeasurable
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
  have hpoint := abs_planarDifferenceKernel_local_le k β hk hβ z u (by
    dsimp [R] at hu
    simpa [Metric.mem_ball, dist_zero_right] using hu)
  assumption

theorem integrable_planarDifferenceKernel (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) (hβtail : k + 1 < β) :
    ∀ z : ℂ, Integrable (DOZZ.planarDifferenceKernel k β z) volume := by
  intro z
  by_cases hz : z = 0
  · subst z
    conv_lhs => ext u; simp [DOZZ.planarDifferenceKernel]
    fun_prop
  · have integrableOn_planarDifferenceKernel_tail :
        IntegrableOn (DOZZ.planarDifferenceKernel k β z)
          (ball 0 (2 * ‖z‖))ᶜ volume := by
      let R := 2 * ‖z‖
      let T := k * (1 + (15 / 4) *
        ((1 - k / 2) * (1 / 4) ^ (k / 2 - 2)))
      have hR : 0 < R := by positivity
      have hrad :=
        (integrableOn_norm_rpow_ball_compl_iff (k - 1 - β) R hR).2 (by linarith)
      apply (hrad.const_mul ((k + T / 2) * ‖z‖)).mono' (measurable_planarDifferenceKernel k β z).aestronglyMeasurable
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with u hu
      have hlarge : 2 * ‖z‖ ≤ ‖u‖ := by
        by_contra h
        have : ‖u‖ < 2 * ‖z‖ := lt_of_not_ge h
        exact hu (by simpa using this)
      have hu : u ≠ 0 := by
        intro hu0
        subst u
        exact hu (by simpa using hR)
      have hpoint := abs_planarDifferenceKernel_tail_le k β hk (by linarith) z u hu hlarge
      assumption
    rw [← integrableOn_univ, ← Set.union_compl_self (ball 0 (2 * ‖z‖)),
      integrableOn_union]
    exact ⟨integrableOn_planarDifferenceKernel_ball k β hk hβ hβ₂ z hz, integrableOn_planarDifferenceKernel_tail⟩

end DOZZ.Proofs

namespace DOZZ.Proofs

open MeasureTheory
open scoped Topology

/-! Rotation and scaling of the first-order-subtracted difference integral. -/

theorem planarDifferenceKernel_rotate (k β : ℝ) (ξ z v : ℂ) (hξ : ‖ξ‖ = 1) :
    DOZZ.planarDifferenceKernel k β (ξ * z) (ξ * v) =
      DOZZ.planarDifferenceKernel k β z v := by
  have hshift : ξ * v - ξ * z = ξ * (v - z) := by ring
  simp [DOZZ.planarDifferenceKernel, hshift, hξ, one_mul]

theorem planarDifferenceKernel_real_scale (k β : ℝ) (hk : 0 < k) (hβ : k < β)
    (r : ℝ) (hr : 0 < r) (v : ℂ) :
    DOZZ.planarDifferenceKernel k β r (r • v) =
      r ^ (k - β) * DOZZ.planarDifferenceKernel k β 1 v := by
  by_cases hv : v = 0
  · subst v
    simp [DOZZ.planarDifferenceKernel, Real.zero_rpow, ne_of_gt hk, ne_of_gt (lt_trans hk hβ)]
  · have hnormv : ‖r • v‖ = r * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hshift : r • v - r = r * (v - 1) := by
      change r * v - r = _
      ring
    have hnum : ‖r • v - r‖ ^ k - ‖r • v‖ ^ k =
        r ^ k * (‖v - 1‖ ^ k - ‖v‖ ^ k) := by
      rw [hshift, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hnormv,
        Real.mul_rpow hr.le (norm_nonneg _), Real.mul_rpow hr.le (norm_nonneg v)]
      ring
    change (‖r • v - r‖ ^ k - ‖r • v‖ ^ k) / ‖r • v‖ ^ β =
      r ^ (k - β) * ((‖v - 1‖ ^ k - ‖v‖ ^ k) / ‖v‖ ^ β)
    rw [hnum, hnormv, Real.mul_rpow hr.le (norm_nonneg v), Real.rpow_sub hr k β]
    ring

theorem planarDifferenceKernel_integral_scale (k β : ℝ) (hk : 0 < k) (hβ : k < β)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) (r : ℝ) (hr : 0 < r) (z : ℂ)
    (hz : ξ * (r : ℂ) = z) :
    (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u) =
      r ^ (2 + k - β) *
        (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u) := by
  let g : ℂ → ℝ := fun u => DOZZ.planarDifferenceKernel k β z (ξ * u)
  have hscaling := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  simp only [Complex.finrank_real_complex, smul_eq_mul] at hscaling
  conv at hscaling => lhs; rhs; equals (r ^ (k - β) * DOZZ.planarDifferenceKernel k β 1 ·) =>
    funext u
    refine Eq.trans ?_ (planarDifferenceKernel_real_scale k β hk hβ r hr u)
    refine Eq.trans ?_ (planarDifferenceKernel_rotate k β ξ r (r • u) hξ)
    rw [hz]
  rw [integral_const_mul] at hscaling
  conv at hscaling => rhs; rhs; equals (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u) =>
    change (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z (ξ * u)) = _
    let c : Circle := ⟨ξ, by simpa [Submonoid.unitSphere] using hξ⟩
    simpa only [rotation_apply] using
      (LinearIsometryEquiv.measurePreserving (rotation c)).integral_comp
        ((rotation c).toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
        _
  have hmul := congrArg (fun x : ℝ => r ^ 2 * x) hscaling
  have hleft : r ^ 2 * (r ^ (k - β) *
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u)) =
      r ^ (2 + k - β) *
        (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u) := by
    trans (r ^ 2 * r ^ (k - β)) *
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u)
    · ring
    conv_lhs => arg 1; equals r ^ (2 + (k - β)) =>
      rw [← Real.rpow_natCast r 2]
      exact (Real.rpow_add hr 2 _).symm
    ring
  have hright : r ^ 2 * ((r ^ 2)⁻¹ *
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u)) =
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u) := by
    field_simp [pow_ne_zero 2 hr.ne']
  grind

theorem planarDifferenceKernel_integral_scale_norm (k β : ℝ)
    (hk : 0 < k) (hβ : k < β) (hβ₂ : β < 2) :
    ∀ z : ℂ,
      (∫ u : ℂ, DOZZ.planarDifferenceKernel k β z u) =
        ‖z‖ ^ (2 + k - β) *
          (∫ u : ℂ, DOZZ.planarDifferenceKernel k β 1 u) := by
  intro z
  have hα : 0 < 2 + k - β := by linarith
  by_cases hz : z = 0
  · subst z
    have hzero : DOZZ.planarDifferenceKernel k β 0 = fun _ => 0 := by
      funext u
      simp [DOZZ.planarDifferenceKernel]
    simp [hzero, Real.zero_rpow, hα.ne']
  · let r := ‖z‖
    let ξ := z / r
    have hr := norm_pos_iff.mpr hz
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hscale := planarDifferenceKernel_integral_scale k β hk hβ ξ (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact div_self (norm_ne_zero_iff.mpr hz)) r hr z (by
      dsimp [ξ]
      field_simp [hrC])
    assumption

end DOZZ.Proofs
