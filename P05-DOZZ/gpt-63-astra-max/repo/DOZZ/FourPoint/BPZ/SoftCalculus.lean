/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.SharpMoments.CoulombCutoffLimit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public noncomputable section

section

/-! # The real weight of the degenerate four-point mass

The reduced four-point function integrates the Coulomb weight with roots `z, 0, 1`,
charges `-χ, α₁, α₂` and charge `α₃` at infinity. Off its three finite roots this weight is the
real number `|x - z|^{γχ} |x|^{-γα₁} |x - 1|^{-γα₂} |x|₊^{γ(α₁+α₂+α₃-χ)}`. We record it
together with a softened version in which `|x - z|²` is replaced by `|x - z|² + ε²`; the
softened weight is smooth in `z` and is used to prove regularity of the four-point function. -/

open MeasureTheory
open scoped _root_.ENNReal _root_.NNReal

namespace DOZZ.Proofs

/-- The `z`-independent factor of the degenerate four-point weight. -/
def bpzBaseWeight (γ χ α₁ α₂ α₃ : ℝ) (x : ℂ) : ℝ :=
  ‖x‖ ^ (-(γ * α₁)) * ‖x - 1‖ ^ (-(γ * α₂)) * normPlus x ^ (γ * (α₁ + α₂ + α₃ - χ))

/-- The degenerate four-point weight with the degenerate root softened at scale `ε`. At
`ε = 0` it is the Coulomb weight off the finite roots. -/
def bpzSoftWeight (γ χ α₁ α₂ α₃ ε : ℝ) (z x : ℂ) : ℝ :=
  (Complex.normSq (x - z) + ε ^ 2) ^ (γ * χ / 2) * bpzBaseWeight γ χ α₁ α₂ α₃ x

variable {γ χ α₁ α₂ α₃ : ℝ}

theorem bpz_normPlus_pos (x : ℂ) : 0 < normPlus x :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem bpz_one_le_normPlus (x : ℂ) : 1 ≤ normPlus x := le_max_left _ _

theorem bpz_measurable_normPlus : Measurable normPlus := by
  unfold normPlus
  fun_prop

theorem bpz_continuous_normPlus : Continuous normPlus := by
  unfold normPlus
  fun_prop

theorem bpzBaseWeight_nonneg (x : ℂ) : 0 ≤ bpzBaseWeight γ χ α₁ α₂ α₃ x := by
  unfold bpzBaseWeight
  have h1 := Real.rpow_nonneg (norm_nonneg x) (-(γ * α₁))
  have h2 := Real.rpow_nonneg (norm_nonneg (x - 1)) (-(γ * α₂))
  have h3 := Real.rpow_nonneg (bpz_normPlus_pos x).le (γ * (α₁ + α₂ + α₃ - χ))
  positivity

theorem bpzSoftWeight_nonneg (ε : ℝ) (z x : ℂ) : 0 ≤ bpzSoftWeight γ χ α₁ α₂ α₃ ε z x :=
  mul_nonneg (Real.rpow_nonneg (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg ε)) _) (bpzBaseWeight_nonneg x)

theorem measurable_bpzBaseWeight : Measurable (bpzBaseWeight γ χ α₁ α₂ α₃) := by
  refine ((measurable_norm.pow_const _).mul ?_).mul (bpz_measurable_normPlus.pow_const _)
  fun_prop

theorem measurable_bpzSoftWeight (ε : ℝ) (z : ℂ) :
    Measurable (bpzSoftWeight γ χ α₁ α₂ α₃ ε z) := by
  refine Measurable.mul ?_ measurable_bpzBaseWeight
  fun_prop

/-- At `ε = 0` the softened factor is the power of the distance to the degenerate root. -/
theorem bpzSoftWeight_zero (z x : ℂ) :
    bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x =
      ‖x - z‖ ^ (γ * χ) * bpzBaseWeight γ χ α₁ α₂ α₃ x := by
  unfold bpzSoftWeight
  conv_lhs => lhs; lhs; equals ‖x - z‖ ^ ((2 : ℕ) : ℝ) =>
    rw [Real.rpow_natCast, Complex.normSq_eq_norm_sq]
    ring
  rw [← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

private theorem bpz_div_rpow_eq (n d e : ℝ) (hn : 0 < n) (hd : 0 < d) :
    (n / d) ^ e = n ^ e * d ^ (-e) := by
  rw [Real.div_rpow hn.le hd.le, Real.rpow_neg hd.le, div_eq_mul_inv]

/-- The real identity behind the Coulomb weight off the finite roots. -/
theorem bpz_coulomb_real_identity (n d₀ d₁ d₂ : ℝ) (hn : 0 < n) (h₀ : 0 < d₀) (h₁ : 0 < d₁)
    (h₂ : 0 < d₂) :
    (n / d₀) ^ (γ * -χ) * ((n / d₁) ^ (γ * α₁) * (n / d₂) ^ (γ * α₂)) * n ^ (γ * α₃) =
      d₀ ^ (γ * χ) * (d₁ ^ (-(γ * α₁)) * d₂ ^ (-(γ * α₂)) *
        n ^ (γ * (α₁ + α₂ + α₃ - χ))) := by
  rw [bpz_div_rpow_eq n d₀ _ hn h₀, bpz_div_rpow_eq n d₁ _ hn h₁, bpz_div_rpow_eq n d₂ _ hn h₂]
  conv_rhs => rhs; rhs; rhs; equals γ * -χ + (γ * α₁ + (γ * α₂ + γ * α₃)) => ring
  rw [Real.rpow_add hn, Real.rpow_add hn, Real.rpow_add hn]
  conv_lhs => lhs; lhs; rhs; rhs; ring
  ring

/-- For a measure without atoms at the three finite roots, the Coulomb mass is the
integral of the real weight. -/
theorem coulombMass_eq_lintegral_bpzSoftWeight (μ : Measure ℂ) (z : ℂ) (hz : μ {z} = 0)
    (h0 : μ {0} = 0) (h1 : μ {1} = 0) :
    coulombMass γ μ ![-χ, α₁, α₂] ![z, 0, 1] α₃ =
      ∫⁻ x, ENNReal.ofReal (bpzSoftWeight γ χ α₁ α₂ α₃ 0 z x) ∂μ := by
  rw [coulombMass_eq_lintegral_coulombWeight]
  apply lintegral_congr_ae
  have hz' : ∀ᵐ x ∂μ, x ≠ z := by apply ae_iff.mpr; simpa using hz
  have h0' : ∀ᵐ x ∂μ, x ≠ 0 := by apply ae_iff.mpr; simpa using h0
  have h1' : ∀ᵐ x ∂μ, x ≠ 1 := by apply ae_iff.mpr; simpa using h1
  filter_upwards [hz', h0', h1'] with x hxz hx0 hx1
  /- Off the three finite roots the Coulomb weight is the real weight at `ε = 0`. -/
  have hn := bpz_normPlus_pos x
  have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  have h₁ := norm_pos_iff.mpr hx0
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1)
  unfold coulombWeight
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, sub_zero]
  change ((ENNReal.ofReal (normPlus x / ‖x - z‖)) ^ (γ * -χ) *
      ((ENNReal.ofReal (normPlus x / ‖x‖)) ^ (γ * α₁) *
      (ENNReal.ofReal (normPlus x / ‖x - 1‖)) ^ (γ * α₂))) *
      (ENNReal.ofReal (normPlus x)) ^ (γ * α₃) = _
  rw [ENNReal.ofReal_rpow_of_pos (div_pos hn h₀), ENNReal.ofReal_rpow_of_pos (div_pos hn h₁),
    ENNReal.ofReal_rpow_of_pos (div_pos hn h₂), ENNReal.ofReal_rpow_of_pos hn,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hn h₁).le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hn h₀).le _), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_pos hn h₀).le _)
        (mul_nonneg (Real.rpow_nonneg (div_pos hn h₁).le _)
          (Real.rpow_nonneg (div_pos hn h₂).le _))),
    bpzSoftWeight_zero, bpz_coulomb_real_identity _ _ _ _ hn h₀ h₁ h₂]
  rfl

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal Real

/-! # Circle-average covariance kernels

At circle cutoff `r` (radius `ρ = e^{-r}`) the covariance of two circle averages of the equator
field is `Λ_r(x - u) + h_r(x) + h_r(u)`, where `h_r` is the circle average of `log |·|₊` and
`Λ_r(w)` is the circle average over the circle of center `w` of `-log max(ρ, |·|)`. The kernel
`Λ_r` is even, equals `-log |w|` for `|w| ≥ 2ρ`, is `1/ρ`-Lipschitz, and is differentiable away
from `0` with derivative of norm at most `2/|w|`. These are the inputs for the symmetric
regularization of the screening Ward identity. -/

/-- The truncated logarithmic potential `-log max(ρ, |v|)`. -/
def bpzTruncLog (r : ℝ) (v : ℂ) : ℝ := -Real.log (max (Real.exp (-r)) ‖v‖)

/-- The logarithmic part `Λ_r` of the circle-average covariance. -/
def bpzLam (r : ℝ) (w : ℂ) : ℝ := ∫ a, bpzTruncLog r a ∂circleMeasure w r

/-- The circle average `h_r` of `log |·|₊`. -/
def bpzPin (r : ℝ) (x : ℂ) : ℝ := ∫ a, Real.log (normPlus a) ∂circleMeasure x r

theorem measurable_bpzTruncLog (r : ℝ) : Measurable (bpzTruncLog r) := by
  unfold bpzTruncLog
  fun_prop

theorem continuous_bpzTruncLog (r : ℝ) : Continuous (bpzTruncLog r) := by
  unfold bpzTruncLog
  refine (Real.continuousOn_log.comp_continuous (continuous_const.max continuous_norm)
    fun v => ?_).neg
  exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'

/-- The circle integral is the average over the parameter interval. -/
theorem bpz_integral_circleMeasure_eq (c : ℂ) (r : ℝ) (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ a, f a ∂circleMeasure c r) =
      (2 * π)⁻¹ * ∫ θ in 0..2 * π, f (circleMap c (Real.exp (-r)) θ) := by
  rw [integral_circleMeasure_eq_circleAverage c r f hf, Real.circleAverage_def, smul_eq_mul]

/-- The kernel `Λ_r` as an average over the parameter interval. -/
theorem bpzLam_eq_interval (r : ℝ) (w : ℂ) :
    bpzLam r w = (2 * π)⁻¹ *
      ∫ θ in 0..2 * π, bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) := by
  rw [bpzLam, bpz_integral_circleMeasure_eq w r _ (measurable_bpzTruncLog r)]
  rfl

/-- Translating the averaging circle translates the argument. -/
theorem bpz_integral_circleMeasure_sub (x u : ℂ) (r : ℝ) (f : ℂ → ℝ) (hf : Measurable f) :
    (∫ a, f (a - u) ∂circleMeasure x r) = ∫ a, f a ∂circleMeasure (x - u) r := by
  rw [bpz_integral_circleMeasure_eq x r (fun a => f (a - u)) (hf.comp (measurable_id.sub_const u)),
    bpz_integral_circleMeasure_eq (x - u) r f hf]
  congr 2
  funext θ
  congr 1
  simp only [circleMap]
  ring

/-- The kernel `Λ_r` is even. -/
theorem bpzLam_neg (r : ℝ) (w : ℂ) : bpzLam r (-w) = bpzLam r w := by
  rw [bpzLam_eq_interval, bpzLam_eq_interval]
  congr 1
  set g : ℝ → ℝ := fun θ => bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I))
  have hper : Function.Periodic g (2 * π) := by
    intro θ
    simp only [g]
    congr 2
    conv_lhs => arg 2; arg 1; equals θ * Complex.I + 2 * π * Complex.I => push_cast; ring
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift : ∀ θ : ℝ, bpzTruncLog r (-w + Real.exp (-r) * Complex.exp (θ * Complex.I)) =
      g (θ + π) := by
    intro θ
    simp only [g, bpzTruncLog]
    congr 3
    rw [← norm_neg]
    congr 1
    conv_rhs => rhs; rhs; rhs; equals θ * Complex.I + π * Complex.I => push_cast; ring
    rw [Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  simp_rw [hshift]
  rw [intervalIntegral.integral_comp_add_right g π]
  have h := hper.intervalIntegral_add_eq π 0
  grind

theorem bpzTruncLog_le (r : ℝ) (v : ℂ) : bpzTruncLog r v ≤ r := by
  unfold bpzTruncLog
  have h := Real.log_le_log (Real.exp_pos (-r)) (le_max_left (Real.exp (-r)) ‖v‖)
  rw [Real.log_exp] at h
  linarith

/-- The truncated potential is `e^r`-Lipschitz. -/
theorem abs_bpzTruncLog_sub_le (r : ℝ) (v v' : ℂ) :
    |bpzTruncLog r v - bpzTruncLog r v'| ≤ Real.exp r * ‖v - v'‖ := by
  unfold bpzTruncLog
  have hmax : |max (Real.exp (-r)) ‖v‖ - max (Real.exp (-r)) ‖v'‖| ≤ ‖v - v'‖ :=
    by rw [max_comm, max_comm _ ‖v'‖]
       exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le v v')
  conv_lhs => rhs; equals -(Real.log (max (Real.exp (-r)) ‖v‖) - Real.log (max (Real.exp (-r)) ‖v'‖)) =>
    ring
  rw [abs_neg]
  refine le_trans (CirclePotential.abs_log_sub_log_le (Real.exp_pos _) (le_max_left _ _) (le_max_left _ _)) ?_
  rw [← mul_comm, ← div_inv_eq_mul, ← Real.exp_neg]
  gcongr

/-- The inner circle integral of the equator kernel. -/
theorem bpz_integral_gffKernel_circle (a u : ℂ) (r : ℝ) :
    (∫ b, gffKernel a b ∂circleMeasure u r) =
      bpzTruncLog r (a - u) + Real.log (normPlus a) + bpzPin r u := by
  let _ := circleMeasure_isProbability u r
  have h1 : Integrable (fun b => -Real.log ‖a - b‖) (circleMeasure u r) := by
    have := integrable_log_norm_sub_circleMeasure u a r
    refine this.neg.congr (Filter.Eventually.of_forall fun b => ?_)
    simp only [Pi.neg_apply, norm_sub_rev]
  have h2 : Integrable (fun _ => Real.log (normPlus a)) (circleMeasure u r) :=
    integrable_const _
  have h3 := integrable_log_normPlus_circleMeasure u r
  have h12 : Integrable (-Real.log ‖a - ·‖ + Real.log (normPlus a))
      (circleMeasure u r) := h1.add h2
  have hsplit : (gffKernel a) =
      fun b => (-Real.log ‖a - b‖ + Real.log (normPlus a)) + Real.log (normPlus b) := rfl
  rw [hsplit, integral_add h12 h3, integral_add h1 h2, integral_neg,
    integral_log_norm_rev_sub_circleMeasure, integral_const, probReal_univ, one_smul]
  unfold bpzTruncLog bpzPin
  rw [norm_sub_rev u a]

/-- The covariance of two circle averages at a common cutoff. -/
theorem bpz_circle_covariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (hX : IsEquatorGFF P X) (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (x u : ℂ) (r : ℝ) :
    gaussianCovariance P (fun ω => Xc ω x r) (fun ω => Xc ω u r) =
      bpzLam r (x - u) + bpzPin r x + bpzPin r u := by
  let _ := circleMeasure_isProbability x r
  rw [isCircleAverage_covariance P X hX Xc hXc x u r r]
  simp_rw [bpz_integral_gffKernel_circle _ u r]
  /- The truncated potential is integrable on every circle. -/
  have h1 : Integrable (fun a => bpzTruncLog r (a - u)) (circleMeasure x r) := integrable_circleMeasure_of_circleIntegrable x r
    ((measurable_bpzTruncLog r).comp (measurable_id.sub_const u))
    ((continuous_bpzTruncLog r).comp (continuous_id.sub continuous_const)).continuousOn.circleIntegrable'
  have h2 := integrable_log_normPlus_circleMeasure x r
  have h3 : Integrable (fun _ => bpzPin r u) (circleMeasure x r) := integrable_const _
  have h12 : Integrable (fun a => bpzTruncLog r (a - u) + Real.log (normPlus a))
      (circleMeasure x r) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2,
    bpz_integral_circleMeasure_sub x u r _ (measurable_bpzTruncLog r), integral_const,
    probReal_univ, one_smul]
  rfl

/-- The kernel `Λ_r` is `e^r`-Lipschitz. -/
theorem abs_bpzLam_sub_le (r : ℝ) (w w' : ℂ) :
    |bpzLam r w - bpzLam r w'| ≤ Real.exp r * ‖w - w'‖ := by
  rw [bpzLam_eq_interval, bpzLam_eq_interval, ← mul_sub,
    ← intervalIntegral.integral_sub]
  rotate_left
  · exact ((continuous_bpzTruncLog r).comp (continuous_const.add
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))))).intervalIntegrable _ _
  · exact ((continuous_bpzTruncLog r).comp (continuous_const.add
      (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))))).intervalIntegrable _ _
  have hpi : 0 < 2 * π := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpi)]
  have hb : ∀ θ ∈ Set.uIoc 0 (2 * π),
      ‖bpzTruncLog r (w + Real.exp (-r) * Complex.exp (θ * Complex.I)) -
        bpzTruncLog r (w' + Real.exp (-r) * Complex.exp (θ * Complex.I))‖ ≤
        Real.exp r * ‖w - w'‖ := by
    intro θ _
    refine (abs_bpzTruncLog_sub_le r _ _).trans (le_of_eq ?_)
    congr 2
    ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hpi] at hint
  refine le_of_le_of_eq (b := (2 * π)⁻¹ * (Real.exp r * ‖w - w'‖ * (2 * π))) ?_ ?_
  · gcongr
  field_simp

/-- The derivative of the truncated potential off its truncation circle. -/
def bpzTruncLogDeriv (r : ℝ) (v : ℂ) : ℂ →L[ℝ] ℝ :=
  if Real.exp (-r) < ‖v‖ then (-(‖v‖ ^ 2)⁻¹) • innerSL ℝ v else 0

theorem hasFDerivAt_neg_log_norm {v : ℂ} (hv : v ≠ 0) :
    HasFDerivAt (fun x : ℂ => -Real.log ‖x‖) ((-(‖v‖ ^ 2)⁻¹) • innerSL ℝ v) v := by
  have hlog := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.log (by positivity)).const_mul (-(1 / 2 : ℝ))
  conv at hlog => arg 1; equals fun x => -Real.log ‖x‖ =>
    funext x
    rw [Real.log_pow]
    push_cast
    ring
  convert hlog using 1
  ext h
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem hasFDerivAt_bpzTruncLog (r : ℝ) {v : ℂ} (hv : ‖v‖ ≠ Real.exp (-r)) :
    HasFDerivAt (bpzTruncLog r) (bpzTruncLogDeriv r v) v := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · have hev : bpzTruncLog r =ᶠ[𝓝 v] fun _ => -Real.log (Real.exp (-r)) := by
      have : ∀ᶠ x in 𝓝 v, ‖x‖ < Real.exp (-r) :=
        (continuous_norm.tendsto v).eventually (gt_mem_nhds hlt)
      filter_upwards [this] with x hx
      simp only [bpzTruncLog, max_eq_left hx.le]
    have hd : bpzTruncLogDeriv r v = 0 := by
      simp [bpzTruncLogDeriv, not_lt.mpr hlt.le, ↓reduceIte]
    exact hd ▸ (hasFDerivAt_const _ v).congr_of_eventuallyEq hev
  · have hd : bpzTruncLogDeriv r v = (-(‖v‖ ^ 2)⁻¹) • innerSL ℝ v := by
      simp [bpzTruncLogDeriv, hgt, ↓reduceIte]
    refine hd ▸ (hasFDerivAt_neg_log_norm ?_).congr_of_eventuallyEq (by
      have : ∀ᶠ x in 𝓝 v, Real.exp (-r) < ‖x‖ :=
        (continuous_norm.tendsto v).eventually (lt_mem_nhds hgt)
      filter_upwards [this] with x hx
      simp only [bpzTruncLog, max_eq_right hx.le])
    intro h; rw [h, norm_zero] at hgt; exact absurd hgt (not_lt.mpr (Real.exp_pos _).le)

theorem norm_bpzTruncLogDeriv_le (r : ℝ) (v : ℂ) :
    ‖bpzTruncLogDeriv r v‖ ≤ Real.exp r ∧
      (Real.exp (-r) < ‖v‖ → ‖bpzTruncLogDeriv r v‖ ≤ ‖v‖⁻¹) := by
  unfold bpzTruncLogDeriv
  split_ifs with h
  · have hv := lt_trans (Real.exp_pos _) h
    rw [show ‖(-(‖v‖ ^ 2)⁻¹) • innerSL ℝ v‖ = ‖v‖⁻¹ by
      rw [norm_smul, innerSL_apply_norm, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs,
        abs_of_pos hv]
      field_simp]
    refine ⟨?_, fun _ => le_rfl⟩
    have := (inv_lt_inv₀ hv (Real.exp_pos _)).mpr h
    rw [Real.exp_neg, inv_inv] at this
    exact this.le
  · simp only [norm_zero]
    exact ⟨(Real.exp_pos r).le, fun _ => le_of_lt (inv_pos.mpr (lt_trans (Real.exp_pos _)
      (by assumption)))⟩

/-- The truncation circle is met at countably many parameter values. -/
theorem countable_bpz_truncation_hits (ρ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    {θ : ℝ | ‖w + ρ * Complex.exp (θ * Complex.I)‖ = ρ}.Countable := by
  set S := {θ : ℝ | ‖w + ρ * Complex.exp (θ * Complex.I)‖ = ρ} with hS
  have hkey : ∀ θ : ℝ, ‖w + ρ * Complex.exp (θ * Complex.I)‖ ^ 2 =
      ‖w‖ ^ 2 + ρ ^ 2 + 2 * ρ * ‖w‖ * Real.cos (θ - Complex.arg w) := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Real.cos_sub, Complex.cos_arg hw, Complex.sin_arg]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have hn : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ, hn]
  rcases S.eq_empty_or_nonempty with h | ⟨θ₀, hθ₀⟩
  · exact h ▸ Set.countable_empty
  · have hθ₀' : ‖w + ρ * Complex.exp (θ₀ * Complex.I)‖ = ρ := hθ₀
    have hρ : ρ ≠ 0 := by
      intro h0
      rw [h0, Complex.ofReal_zero, zero_mul, add_zero] at hθ₀'
      exact (norm_pos_iff.mpr hw).ne' hθ₀'
    have hsub : S ⊆ Set.range (fun k : ℤ => θ₀ + 2 * k * π) ∪
        Set.range (fun k : ℤ => 2 * Complex.arg w - θ₀ + 2 * k * π) := by
      intro θ hθ
      have h1 := hkey θ
      have h2 := hkey θ₀
      rw [hθ] at h1
      rw [hθ₀'] at h2
      have hc : Real.cos (θ₀ - Complex.arg w) = Real.cos (θ - Complex.arg w) := by
        have hne : 2 * ρ * ‖w‖ ≠ 0 := by positivity
        apply mul_left_cancel₀ hne
        linarith
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hc
      · left; exact ⟨k, by linarith⟩
      · right; exact ⟨k, by linarith⟩
    exact ((Set.countable_range _).union (Set.countable_range _)).mono hsub

theorem measurable_bpzTruncLogDeriv (r : ℝ) : Measurable (bpzTruncLogDeriv r) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_norm) ?_ measurable_const
  fun_prop

/-- The derivative of `Λ_r` away from the origin. -/
def bpzLamDeriv (r : ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π,
    bpzTruncLogDeriv r (w + Real.exp (-r) * Complex.exp (θ * Complex.I))

private theorem continuous_bpz_circle_param (w : ℂ) (ρ : ℝ) :
    Continuous fun θ : ℝ => w + ρ * Complex.exp (θ * Complex.I) :=
  continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)))

theorem hasFDerivAt_bpzLam (r : ℝ) {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (bpzLam r) (bpzLamDeriv r w) w := by
  set ρ : ℝ := Real.exp (-r) with hρ
  have hfun : bpzLam r = fun x => (2 * π)⁻¹ *
      ∫ θ in 0..2 * π, bpzTruncLog r (x + ρ * Complex.exp (θ * Complex.I)) := by
    funext x
    exact bpzLam_eq_interval r x
  have hnull : ∀ᵐ θ : ℝ ∂volume,
      ‖w + ρ * Complex.exp (θ * Complex.I)‖ ≠ ρ := by
    refine ae_iff.mpr ?_
    simpa only [ne_eq, not_not] using (countable_bpz_truncation_hits ρ hw).measure_zero _
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := 0) (b := 2 * π) (s := Set.univ) (x₀ := w)
    (F := fun x θ => bpzTruncLog r (x + ρ * Complex.exp (θ * Complex.I)))
    (F' := fun θ => bpzTruncLogDeriv r (w + ρ * Complex.exp (θ * Complex.I)))
    (bound := fun _ => Real.exp r) Filter.univ_mem
    (Filter.Eventually.of_forall fun x =>
      ((continuous_bpzTruncLog r).comp (continuous_bpz_circle_param x ρ)).aestronglyMeasurable)
    (((continuous_bpzTruncLog r).comp (continuous_bpz_circle_param w ρ)).intervalIntegrable _ _)
    ((measurable_bpzTruncLogDeriv r).comp
      (continuous_bpz_circle_param w ρ).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ => by
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      rw [Real.dist_eq, Real.coe_nnabs, abs_of_pos (Real.exp_pos r), dist_eq_norm]
      refine (abs_bpzTruncLog_sub_le r _ _).trans (le_of_eq ?_)
      congr 2
      ring)
    intervalIntegrable_const
    (by
      filter_upwards [hnull] with θ hθ _
      exact (hasFDerivAt_bpzTruncLog r hθ).comp w ((hasFDerivAt_id w).add_const _))
  exact hfun ▸ hmain.2.const_mul _

theorem norm_bpzLamDeriv_le (r : ℝ) {w : ℂ} (hw : w ≠ 0) : ‖bpzLamDeriv r w‖ ≤ 2 / ‖w‖ := by
  set ρ : ℝ := Real.exp (-r) with hρdef
  have hρ : 0 < ρ := Real.exp_pos _
  have hwn := norm_pos_iff.mpr hw
  have hpt : ∀ θ : ℝ, ‖bpzTruncLogDeriv r (w + ρ * Complex.exp (θ * Complex.I))‖ ≤ 2 / ‖w‖ := by
    intro θ
    set v := w + ρ * Complex.exp (θ * Complex.I)
    obtain ⟨hb1, hb2⟩ := norm_bpzTruncLogDeriv_le r v
    have hvw : ‖w‖ - ρ ≤ ‖v‖ := by
      have h1 := norm_sub_norm_le w (-(ρ * Complex.exp (θ * Complex.I)))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ] at h1
      linarith
    by_cases hv : ρ < ‖v‖
    · rcases le_or_gt (2 * ρ) ‖w‖ with h2 | h2
      · refine (hb2 hv).trans ?_
        have hv2 : ‖w‖ / 2 ≤ ‖v‖ := by linarith
        rw [div_eq_mul_inv, ← one_div]
        refine le_of_le_of_eq (one_div_le_one_div_of_le (by positivity) hv2) ?_
        field_simp
      · refine hb1.trans ?_
        have : Real.exp r = ρ⁻¹ := by rw [hρdef, Real.exp_neg, inv_inv]
        rw [this, le_div_iff₀ hwn]
        refine le_of_le_of_eq (b := ρ⁻¹ * (2 * ρ)) ?_ ?_
        · gcongr
        field_simp
    · have hv' : ¬ Real.exp (-r) < ‖v‖ := hv
      have : bpzTruncLogDeriv r v = 0 := by
        simp [bpzTruncLogDeriv, hv', ↓reduceIte]
      rw [this, norm_zero]
      positivity
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun θ (_ : θ ∈ Set.uIoc 0 (2 * π)) => hpt θ)
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hint
  unfold bpzLamDeriv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * π))]
  refine le_of_le_of_eq (b := (2 * π)⁻¹ * (2 / ‖w‖ * (2 * π))) ?_ ?_
  · gcongr
  field_simp

/-- Away from the diagonal the derivative is that of `-log |w|`. -/
theorem bpzLamDeriv_eq_of_far (r : ℝ) {w : ℂ} (hw : 2 * Real.exp (-r) < ‖w‖) :
    bpzLamDeriv r w = (-(‖w‖ ^ 2)⁻¹) • innerSL ℝ w := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith [Real.exp_pos (-r)]
  exact (hasFDerivAt_bpzLam r hw0).unique
    ((hasFDerivAt_neg_log_norm hw0).congr_of_eventuallyEq (by
      have : ∀ᶠ x in 𝓝 w, 2 * Real.exp (-r) < ‖x‖ :=
        (continuous_norm.tendsto w).eventually (lt_mem_nhds hw)
      filter_upwards [this] with x hx
      /- Away from the diagonal the kernel is exactly `-log |w|`. -/
      have hρ : 0 < Real.exp (-r) := Real.exp_pos _
      have hae : (bpzTruncLog r) =ᵐ[circleMeasure x r] fun a => -Real.log ‖a - 0‖ := by
        filter_upwards [ae_mem_sphere_circleMeasure x r] with a ha
        rw [Metric.mem_sphere, dist_eq_norm] at ha
        have hge : Real.exp (-r) ≤ ‖a‖ := by
          have := norm_sub_norm_le x a
          rw [norm_sub_rev] at this
          linarith
        simp only [bpzTruncLog, sub_zero, max_eq_right hge]
      rw [bpzLam, integral_congr_ae hae, integral_neg, integral_log_norm_sub_circleMeasure,
        sub_zero, max_eq_right (by linarith)]))

theorem abs_log_normPlus_sub_le' (a b : ℂ) :
    |Real.log (normPlus a) - Real.log (normPlus b)| ≤ ‖a - b‖ := by
  have h := CirclePotential.abs_log_sub_log_le one_pos (le_max_left 1 ‖a‖) (le_max_left 1 ‖b‖)
  have hmax : |max 1 ‖a‖ - max 1 ‖b‖| ≤ ‖a - b‖ := by
    rw [max_comm, max_comm 1 ‖b‖]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le a b)
  unfold normPlus
  bound

/-- The pinning average is within `e^{-r}` of `log |x|₊`. -/
theorem abs_bpzPin_sub_le (r : ℝ) (x : ℂ) :
    |bpzPin r x - Real.log (normPlus x)| ≤ Real.exp (-r) := by
  let _ := circleMeasure_isProbability x r
  have hint := integrable_log_normPlus_circleMeasure x r
  have hconst : Integrable (fun _ => Real.log (normPlus x)) (circleMeasure x r) :=
    integrable_const _
  conv_lhs => rhs; equals ∫ a, (Real.log (normPlus a) - Real.log (normPlus x)) ∂circleMeasure x r =>
    rw [integral_sub hint hconst, integral_const, probReal_univ, one_smul]
    rfl
  refine le_trans abs_integral_le_integral_abs ?_
  refine le_of_le_of_eq (b := ∫ _a, Real.exp (-r) ∂circleMeasure x r) ?_ ?_
  · apply integral_mono_ae (hint.sub hconst).abs (integrable_const _)
    filter_upwards [ae_mem_sphere_circleMeasure x r] with a ha
    rw [Metric.mem_sphere, dist_eq_norm] at ha
    exact (abs_log_normPlus_sub_le' a x).trans ha.le
  simp

/-- The circle-averaged equator kernel seen from a fixed point. -/
theorem bpz_integral_gffKernel_circle_left (x u : ℂ) (r : ℝ) :
    (∫ a, gffKernel a u ∂circleMeasure x r) =
      bpzTruncLog r (x - u) + bpzPin r x + Real.log (normPlus u) := by
  let _ := circleMeasure_isProbability x r
  have h1 : Integrable (fun a => -Real.log ‖a - u‖) (circleMeasure x r) :=
    (integrable_log_norm_sub_circleMeasure x u r).neg
  have h2 := integrable_log_normPlus_circleMeasure x r
  have h3 : Integrable (fun _ => Real.log (normPlus u)) (circleMeasure x r) :=
    integrable_const _
  have h12 : Integrable (fun a => -Real.log ‖a - u‖ + Real.log (normPlus a))
      (circleMeasure x r) := h1.add h2
  have hsplit : (gffKernel · u) =
      fun a => (-Real.log ‖a - u‖ + Real.log (normPlus a)) + Real.log (normPlus u) := rfl
  rw [hsplit, integral_add h12 h3, integral_add h1 h2, integral_neg,
    integral_log_norm_sub_circleMeasure, integral_const, probReal_univ, one_smul]
  rfl

end DOZZ.Proofs

section

/-! # Convergence in probability toolkit

A small toolkit about convergence in measure of real random variables on a finite measure space.
It contains a continuous mapping theorem (for one and for two sequences) together with its
consequences for sums, products, deterministic scalar multiples and finite sums, an approximation
lemma, a lemma turning domination by a sequence converging in measure into smallness in
probability, and the dominated convergence theorem for convergence in measure.  The proofs go
through the subsequence criterion `MeasureTheory.exists_seq_tendstoInMeasure_atTop_iff`. -/

open MeasureTheory Filter Topology
open scoped _root_.ENNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Continuous mapping theorem for convergence in measure of two real sequences. -/
theorem bpz_tendstoInMeasure_map₂ {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hfc : TendstoInMeasure P f atTop f₀) (hgc : TendstoInMeasure P g atTop g₀)
    (Φ : ℝ → ℝ → ℝ) (hΦm : Measurable (Function.uncurry Φ))
    (hΦ : ∀ᵐ ω ∂P, ContinuousAt (Function.uncurry Φ) (f₀ ω, g₀ ω)) :
    TendstoInMeasure P (fun n ω => Φ (f n ω) (g n ω)) atTop (fun ω => Φ (f₀ ω) (g₀ ω)) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun ω => Φ (f n ω) (g n ω)) P := fun n =>
    (hΦm.comp_aemeasurable ((hf n).aemeasurable.prodMk (hg n).aemeasurable)).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff hmeas]
  intro ns hns
  obtain ⟨ns', hns', hfae⟩ := (exists_seq_tendstoInMeasure_atTop_iff hf).1 hfc ns hns
  obtain ⟨ns'', hns'', hgae⟩ :=
    (exists_seq_tendstoInMeasure_atTop_iff hg).1 hgc (ns ∘ ns') (hns.comp hns')
  refine ⟨ns' ∘ ns'', hns'.comp hns'', ?_⟩
  filter_upwards [hfae, hgae, hΦ] with ω hfω hgω hΦω
  exact hΦω.tendsto.comp ((hfω.comp hns''.tendsto_atTop).prodMk_nhds hgω)

theorem bpz_tendstoInMeasure_add {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hfc : TendstoInMeasure P f atTop f₀) (hgc : TendstoInMeasure P g atTop g₀) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun ω => f₀ ω + g₀ ω) :=
  bpz_tendstoInMeasure_map₂ hf hg hfc hgc (fun x y => x + y) measurable_add
    (Eventually.of_forall fun _ => continuous_add.continuousAt)

theorem bpz_tendstoInMeasure_mul {f g : ℕ → Ω → ℝ} {f₀ g₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hg : ∀ n, AEStronglyMeasurable (g n) P)
    (hfc : TendstoInMeasure P f atTop f₀) (hgc : TendstoInMeasure P g atTop g₀) :
    TendstoInMeasure P (fun n ω => f n ω * g n ω) atTop (fun ω => f₀ ω * g₀ ω) :=
  bpz_tendstoInMeasure_map₂ hf hg hfc hgc (fun x y => x * y) measurable_mul
    (Eventually.of_forall fun _ => continuous_mul.continuousAt)

/-- A deterministic convergent scalar sequence times a sequence converging in measure. -/
theorem bpz_tendstoInMeasure_const_mul_of_tendsto {c : ℕ → ℝ} {c₀ : ℝ}
    (hc : Tendsto c atTop (𝓝 c₀)) {f : ℕ → Ω → ℝ} {f₀ : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) P) (hfc : TendstoInMeasure P f atTop f₀) :
    TendstoInMeasure P (fun n ω => c n * f n ω) atTop (c₀ * f₀ ·) := by
  have hcm : ∀ n, AEStronglyMeasurable (fun _ : Ω => c n) P := fun _ => aestronglyMeasurable_const
  exact bpz_tendstoInMeasure_mul hcm hf
    (tendstoInMeasure_of_tendsto_ae hcm (Eventually.of_forall fun _ => hc)) hfc

theorem bpz_tendstoInMeasure_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Ω → ℝ}
    {f₀ : ι → Ω → ℝ} (hf : ∀ i n, AEStronglyMeasurable (f i n) P)
    (hc : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (f₀ i)) :
    TendstoInMeasure P (fun n ω => ∑ i ∈ s, f i n ω) atTop (fun ω => ∑ i ∈ s, f₀ i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact bpz_tendstoInMeasure_add (hf a)
      (fun n => Finset.aestronglyMeasurable_fun_sum s fun i _ => hf i n)
      (hc a (Finset.mem_insert_self a s))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

omit [IsFiniteMeasure P]

/-- Approximation lemma: uniform-in-probability approximation by convergent sequences. -/
theorem bpz_tendstoInMeasure_of_approx {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (A : ℕ → Ω → ℝ) (A₀ : Ω → ℝ), TendstoInMeasure P A atTop A₀ ∧
      (∀ᶠ n in atTop, P {ω | ε ≤ |Z n ω - A n ω|} ≤ ENNReal.ofReal ε) ∧
      P {ω | ε ≤ |Z₀ ω - A₀ ω|} ≤ ENNReal.ofReal ε) :
    TendstoInMeasure P Z atTop Z₀ := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, -, hr0, hrδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  have hr := ENNReal.ofReal_pos.1 hr0
  have hε' : 0 < min (ε / 3) (r / 3) := lt_min (by positivity) (by positivity)
  obtain ⟨A, A₀, hA, hZA, hZA₀⟩ := h _ hε'
  filter_upwards [hZA, (ENNReal.tendsto_nhds_zero.1 ((tendstoInMeasure_iff_norm.1 hA) _ hε') _
    (ENNReal.ofReal_pos.2 hε'))] with n hn1 hn2
  have hsub : {ω | ε ≤ ‖Z n ω - Z₀ ω‖} ⊆
      ({ω | min (ε / 3) (r / 3) ≤ |Z n ω - A n ω|} ∪
        {ω | min (ε / 3) (r / 3) ≤ ‖A n ω - A₀ ω‖}) ∪
        {ω | min (ε / 3) (r / 3) ≤ |Z₀ ω - A₀ ω|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    rw [abs_sub_comm] at h3
    have htri : |Z n ω - Z₀ ω| ≤ |Z n ω - A n ω| + |A n ω - A₀ ω| + |A₀ ω - Z₀ ω| := by
      trans |(Z n ω - A n ω) + (A n ω - A₀ ω)| + |A₀ ω - Z₀ ω|
      · refine le_of_eq_of_le ?_ (abs_add_le _ _)
        ring
      gcongr; exact abs_add_le _ _
    have hm1 : min (ε / 3) (r / 3) ≤ ε / 3 := min_le_left _ _
    linarith
  calc P {ω | ε ≤ ‖Z n ω - Z₀ ω‖}
      ≤ P (({ω | min (ε / 3) (r / 3) ≤ |Z n ω - A n ω|} ∪
        {ω | min (ε / 3) (r / 3) ≤ ‖A n ω - A₀ ω‖}) ∪
        {ω | min (ε / 3) (r / 3) ≤ |Z₀ ω - A₀ ω|}) := measure_mono hsub
    _ ≤ (P {ω | min (ε / 3) (r / 3) ≤ |Z n ω - A n ω|} +
          P {ω | min (ε / 3) (r / 3) ≤ ‖A n ω - A₀ ω‖}) +
          P {ω | min (ε / 3) (r / 3) ≤ |Z₀ ω - A₀ ω|} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ (ENNReal.ofReal (min (ε / 3) (r / 3)) + ENNReal.ofReal (min (ε / 3) (r / 3))) +
          ENNReal.ofReal (min (ε / 3) (r / 3)) := by gcongr
    _ = ENNReal.ofReal (min (ε / 3) (r / 3) + min (ε / 3) (r / 3) + min (ε / 3) (r / 3)) := by
        rw [ENNReal.ofReal_add (add_nonneg hε'.le hε'.le) hε'.le,
          ENNReal.ofReal_add hε'.le hε'.le]
    _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by
      have := min_le_right (ε / 3) (r / 3)
      linarith)
    _ ≤ δ := hrδ.le

/-- An error dominated by a sequence converging in measure is eventually small in probability
when the limit is small in probability. -/
theorem bpz_eventually_measure_le_of_le_tendstoInMeasure {E B : ℕ → Ω → ℝ} {B₀ : Ω → ℝ}
    (hB : TendstoInMeasure P B atTop B₀) (hEB : ∀ n, ∀ᵐ ω ∂P, |E n ω| ≤ B n ω) {ε : ℝ}
    (hε : 0 < ε) (hB₀ : P {ω | ε / 2 ≤ B₀ ω} < ENNReal.ofReal ε) :
    ∀ᶠ n in atTop, P {ω | ε ≤ |E n ω|} ≤ ENNReal.ofReal ε := by
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 ((tendstoInMeasure_iff_norm.1 hB) (ε / 2) (half_pos hε))
    _ (tsub_pos_of_lt hB₀))] with n hn
  calc _
      ≤ P ({ω | ε / 2 ≤ B₀ ω} ∪ {ω | ε / 2 ≤ ‖B n ω - B₀ ω‖}) := measure_mono_ae (by
        filter_upwards [hEB n] with ω hω hεω
        by_contra hcon
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon
        obtain ⟨h1, h2⟩ := hcon
        have h3 : B n ω - B₀ ω ≤ |B n ω - B₀ ω| := le_abs_self _
        linarith)
    _ ≤ P {ω | ε / 2 ≤ B₀ ω} + P {ω | ε / 2 ≤ ‖B n ω - B₀ ω‖} := measure_union_le _ _
    _ ≤ P {ω | ε / 2 ≤ B₀ ω} + (ENNReal.ofReal ε - P {ω | ε / 2 ≤ B₀ ω}) := by gcongr
    _ = ENNReal.ofReal ε := add_tsub_cancel_of_le hB₀.le

/-- Dominated convergence for convergence in measure. -/
theorem bpz_tendsto_integral_of_tendstoInMeasure {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ} {W : Ω → ℝ}
    (hZm : ∀ n, AEStronglyMeasurable (Z n) P) (hc : TendstoInMeasure P Z atTop Z₀)
    (hW : Integrable W P) (hb : ∀ n, ∀ᵐ ω ∂P, |Z n ω| ≤ W ω) :
    Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 (∫ ω, Z₀ ω ∂P)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ms, -, hae⟩ := (hc.comp hns).exists_seq_tendsto_ae
  exact ⟨ms, tendsto_integral_of_dominated_convergence W (fun k => hZm _) hW
    (fun k => hb _) hae⟩

/-- Two sequences with equal expectations and dominated, in-measure convergent integrands have
limits with equal expectations. -/
theorem bpz_integral_eq_of_tendstoInMeasure {Z W : ℕ → Ω → ℝ} {Z₀ W₀ : Ω → ℝ} {B : Ω → ℝ}
    (hZm : ∀ n, AEStronglyMeasurable (Z n) P) (hWm : ∀ n, AEStronglyMeasurable (W n) P)
    (hZ : TendstoInMeasure P Z atTop Z₀) (hW : TendstoInMeasure P W atTop W₀)
    (hB : Integrable B P) (hZb : ∀ n, ∀ᵐ ω ∂P, |Z n ω| ≤ B ω)
    (hWb : ∀ n, ∀ᵐ ω ∂P, |W n ω| ≤ B ω)
    (heq : ∀ᶠ n in atTop, ∫ ω, Z n ω ∂P = ∫ ω, W n ω ∂P) :
    ∫ ω, Z₀ ω ∂P = ∫ ω, W₀ ω ∂P :=
  tendsto_nhds_unique (bpz_tendsto_integral_of_tendstoInMeasure hZm hZ hB hZb)
    ((bpz_tendsto_integral_of_tendstoInMeasure hWm hW hB hWb).congr'
      (heq.mono fun _ hn => hn.symm))

end DOZZ.Proofs

end

namespace DOZZ.Proofs

open Filter MeasureTheory Topology
open scoped _root_.ENNReal

/-! # Square grids in the plane

The half-open squares `[a h, (a+1) h) × [b h, (b+1) h)`, `(a, b) ∈ ℤ²`, partition the plane. A
function of the square index is a finite step function on any bounded region, and its integral
against a finite measure is the corresponding finite sum. -/

/-- The index of the half-open grid square of side `h` containing `x`. -/
def bpzGridIdx (h : ℝ) (x : ℂ) : ℤ × ℤ := (⌊x.re / h⌋, ⌊x.im / h⌋)

/-- The lower-left corner of the grid square of side `h` with index `i`. -/
def bpzGridCorner (h : ℝ) (i : ℤ × ℤ) : ℂ := ⟨i.1 * h, i.2 * h⟩

/-- The index box `[-N, N]²`. -/
def bpzGridBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem measurable_bpzGridIdx (h : ℝ) : Measurable (bpzGridIdx h) :=
  (Int.measurable_floor.comp (Complex.measurable_re.div_const h)).prodMk
    (Int.measurable_floor.comp (Complex.measurable_im.div_const h))

theorem measurableSet_bpzGridCell (h : ℝ) (i : ℤ × ℤ) :
    MeasurableSet (bpzGridIdx h ⁻¹' {i}) :=
  measurable_bpzGridIdx h (measurableSet_singleton i)

theorem bpzGrid_floor_bounds {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (⌊t / h⌋) * h ≤ t ∧ t < (⌊t / h⌋) * h + h := by
  constructor
  · exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (Int.floor_le _) hh.le) (div_mul_cancel₀ t hh.ne')
  · refine lt_of_eq_of_lt (div_mul_cancel₀ t hh.ne').symm ?_
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / h)) hh) ?_
    ring

theorem abs_sub_bpzGrid_floor_le {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |t - (⌊t / h⌋) * h| ≤ h := by
  obtain ⟨h1, h2⟩ := bpzGrid_floor_bounds hh t
  rw [abs_le]
  constructor <;> linarith

/-- A point is within `2h` of the corner of its grid square. -/
theorem norm_sub_bpzGridCorner_le {h : ℝ} (hh : 0 < h) (x : ℂ) :
    ‖x - bpzGridCorner h (bpzGridIdx h x)‖ ≤ 2 * h := by
  have him : (x - bpzGridCorner h (bpzGridIdx h x)).im = x.im - (⌊x.im / h⌋) * h := rfl
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  refine le_of_le_of_eq (b := h + h) ?_ ?_
  · conv_lhs => arg 1; arg 1; equals x.re - (⌊x.re / h⌋) * h => rfl
    rw [him]
    exact add_le_add (abs_sub_bpzGrid_floor_le hh _) (abs_sub_bpzGrid_floor_le hh _)
  ring

theorem bpzGrid_floor_mem_Icc {h R t : ℝ} (hh : 0 < h) (ht : |t| ≤ R) :
    ⌊t / h⌋ ∈ Finset.Icc (-(⌈R / h⌉₊ : ℤ)) ⌈R / h⌉₊ := by
  rw [Finset.mem_Icc]
  have hc : R / h ≤ (⌈R / h⌉₊) := Nat.le_ceil _
  have hlo : -(R / h) ≤ t / h := by
    rw [neg_div', div_le_div_iff_of_pos_right hh]
    linarith [neg_abs_le t]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith
  · have : (⌊t / h⌋ : ℝ) ≤ (⌈R / h⌉₊) := ((Int.floor_le _).trans (div_le_div_of_nonneg_right ((le_abs_self t).trans ht) hh.le)).trans hc
    exact_mod_cast this

/-- Points of a closed ball have grid indices in a fixed finite box. -/
theorem bpzGridIdx_mem_box {h R : ℝ} (hh : 0 < h) {x : ℂ} (hx : ‖x‖ ≤ R) :
    bpzGridIdx h x ∈ bpzGridBox ⌈R / h⌉₊ := by
  unfold bpzGridIdx bpzGridBox
  rw [Finset.mem_product]
  exact ⟨bpzGrid_floor_mem_Icc hh ((Complex.abs_re_le_norm x).trans hx),
    bpzGrid_floor_mem_Icc hh ((Complex.abs_im_le_norm x).trans hx)⟩

theorem bpzGrid_abs_le_of_floor_mem {h t : ℝ} (hh : 0 < h) {N : ℕ}
    (ht : ⌊t / h⌋ ∈ Finset.Icc (-(N : ℤ)) N) : |t| ≤ (N + 1) * h := by
  rw [Finset.mem_Icc] at ht
  obtain ⟨h1, h2⟩ := bpzGrid_floor_bounds hh t
  have hlo : (-N) ≤ (⌊t / h⌋ : ℝ) := by exact_mod_cast ht.1
  have hhi : (⌊t / h⌋ : ℝ) ≤ N := by exact_mod_cast ht.2
  rw [abs_le]
  constructor <;> nlinarith

/-- Points whose grid index lies in the box `[-N, N]²` lie in a ball. -/
theorem norm_le_of_bpzGridIdx_mem_box {h : ℝ} (hh : 0 < h) {N : ℕ} {x : ℂ}
    (hx : bpzGridIdx h x ∈ bpzGridBox N) : ‖x‖ ≤ 2 * ((N + 1) * h) := by
  unfold bpzGridIdx bpzGridBox at hx
  rw [Finset.mem_product] at hx
  refine le_trans (Complex.norm_le_abs_re_add_abs_im x) ?_
  refine le_of_le_of_eq (add_le_add (bpzGrid_abs_le_of_floor_mem hh hx.1) (bpzGrid_abs_le_of_floor_mem hh hx.2)) ?_
  ring

/-- A step function of the grid index on a finite set of squares is a finite sum of
indicators. -/
theorem bpzGrid_step_eq_sum (h : ℝ) (s : Finset (ℤ × ℤ)) (G : ℤ × ℤ → ℝ) (x : ℂ) :
    (if bpzGridIdx h x ∈ s then G (bpzGridIdx h x) else 0) =
      ∑ i ∈ s, (bpzGridIdx h ⁻¹' {i}).indicator (fun _ => G i) x := by
  classical
  have hterm : ∀ i ∈ s, (bpzGridIdx h ⁻¹' {i}).indicator (fun _ => G i) x =
      if bpzGridIdx h x = i then G i else 0 := by
    intro i _
    by_cases hi : bpzGridIdx h x = i
    · rw [Set.indicator_of_mem (by exact hi), ite_eq_left hi]
    · rw [Set.indicator_of_notMem (by exact hi), ite_eq_right hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-- The integral of a step function of the grid index against a finite measure. -/
theorem integral_bpzGrid_step {μ : Measure ℂ} [IsFiniteMeasure μ] (h : ℝ)
    (s : Finset (ℤ × ℤ)) (G : ℤ × ℤ → ℝ) :
    ∫ x, (if bpzGridIdx h x ∈ s then G (bpzGridIdx h x) else 0) ∂μ =
      ∑ i ∈ s, μ.real (bpzGridIdx h ⁻¹' {i}) * G i := by
  simp_rw [bpzGrid_step_eq_sum h s G]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_const (G i)).indicator (measurableSet_bpzGridCell h i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (measurableSet_bpzGridCell h i), smul_eq_mul]

theorem measurable_bpzGrid_step (h : ℝ) (s : Finset (ℤ × ℤ)) (G : ℤ × ℤ → ℝ) :
    Measurable fun x => if bpzGridIdx h x ∈ s then G (bpzGridIdx h x) else 0 := by
  classical
  have hm : Measurable fun i => if i ∈ s then G i else 0 := measurable_of_countable _
  exact hm.comp (measurable_bpzGridIdx h)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Complex
open scoped ComplexConjugate

/-! # Calculus of the softened distance factor

For `a ε : ℝ` and `x : ℂ` the softened distance factor `z ↦ (|x - z|² + ε²)^a` is a smooth
function of `z`, viewed as a point of the real two-dimensional space `ℂ`, wherever
`N = |x - z|² + ε²` is positive. We record its first and second real derivatives as the
continuous (multi)linear maps `bpzSoftDeriv` and `bpzSoftDeriv2`, prove the derivative
formulas and the operator-norm bounds, compute the Wirtinger combinations of the derivatives
(which at `ε = 0` become the meromorphic expressions `a |x - z|^{2a} / (z - x)` and
`a (a - 1) |x - z|^{2a} / (z - x)²`), and prove joint continuity in `(ε, z)`. -/

/-- The real `z`-derivative of `(|x − z|² + ε²)^a`: `h ↦ −2a N^{a−1} ⟨x − z, h⟩`. -/
def bpzSoftDeriv (a ε : ℝ) (x z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) • innerSL ℝ (x - z)

/-- The second real `z`-derivative:
`(h, k) ↦ 4a(a−1) N^{a−2} ⟨x−z,h⟩⟨x−z,k⟩ + 2a N^{a−1} ⟨h,k⟩`.

The last term is the real inner product viewed as an `ℝ`-bilinear map; the `id` records the
(definitional) identification of `innerSL ℝ`, a map that is conjugate-linear over the trivially
conjugated `ℝ`, with an ordinary bilinear map. -/
def bpzSoftDeriv2 (a ε : ℝ) (x z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) •
      (innerSL ℝ (x - z)).smulRight (innerSL ℝ (x - z)) +
    (2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1)) •
      (id (innerSL ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

/-! ### Coordinates -/

/-- The real inner product on `ℂ` in coordinates. -/
theorem bpzSoft_innerSL_apply (u h : ℂ) : innerSL ℝ u h = u.re * h.re + u.im * h.im := by
  simp only [innerSL_apply_apply, Complex.inner, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

/-- The bilinear form `id (innerSL ℝ)` used in `bpzSoftDeriv2`, in coordinates. -/
theorem bpzSoft_innerBilin_apply (h k : ℂ) :
    (id (innerSL ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) h k = h.re * k.re + h.im * k.im :=
  bpzSoft_innerSL_apply h k

/-- Cauchy–Schwarz for the real inner product on `ℂ`, in coordinates. -/
theorem bpzSoft_abs_inner_le (u h : ℂ) : |u.re * h.re + u.im * h.im| ≤ ‖u‖ * ‖h‖ := by
  rw [← bpzSoft_innerSL_apply, innerSL_apply_apply]
  exact abs_real_inner_le_norm u h

/-- The softened base `|x - z|² + ε²` is nonnegative. -/
theorem bpzSoft_normSq_add_nonneg (ε : ℝ) (u : ℂ) : 0 ≤ Complex.normSq u + ε ^ 2 :=
  add_nonneg (Complex.normSq_nonneg u) (sq_nonneg ε)

/-- The first derivative in coordinates. -/
theorem bpzSoftDeriv_apply (a ε : ℝ) (x z h : ℂ) :
    bpzSoftDeriv a ε x z h =
      -2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) *
        ((x - z).re * h.re + (x - z).im * h.im) := by
  simp only [bpzSoftDeriv, smul_apply, smul_eq_mul, bpzSoft_innerSL_apply]

/-- The second derivative in coordinates. -/
theorem bpzSoftDeriv2_apply (a ε : ℝ) (x z h k : ℂ) :
    bpzSoftDeriv2 a ε x z h k =
      4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2) *
          (((x - z).re * h.re + (x - z).im * h.im) * ((x - z).re * k.re + (x - z).im * k.im)) +
        2 * a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * (h.re * k.re + h.im * k.im) := by
  simp only [bpzSoftDeriv2, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, bpzSoft_innerBilin_apply,
    bpzSoft_innerSL_apply]

/-- The second derivative is a symmetric bilinear form. -/
theorem bpzSoftDeriv2_symm (a ε : ℝ) (x z h k : ℂ) :
    bpzSoftDeriv2 a ε x z h k = bpzSoftDeriv2 a ε x z k h := by
  rw [bpzSoftDeriv2_apply, bpzSoftDeriv2_apply]
  ring

/-! ### Derivatives -/

/-- The derivative of the softened base `z ↦ |x - z|² + ε²`. -/
theorem bpzSoft_hasFDerivAt_base (ε : ℝ) (x z : ℂ) :
    HasFDerivAt (fun w => Complex.normSq (x - w) + ε ^ 2)
      ((-2 : ℝ) • innerSL ℝ (x - z)) z := by
  conv => arg 1; ext w; rw [Complex.normSq_eq_norm_sq]
  refine ((((hasFDerivAt_id z).const_sub x).norm_sq).add_const (ε ^ 2)).congr_fderiv ?_
  ext h
  simp
  ring

/-- `bpzSoftDeriv` is the `z`-derivative of `z ↦ (|x - z|² + ε²)^a` where `N > 0`. -/
theorem hasFDerivAt_bpzSoft (a ε : ℝ) (x z : ℂ) (hN : 0 < Complex.normSq (x - z) + ε ^ 2) :
    HasFDerivAt (fun w => (Complex.normSq (x - w) + ε ^ 2) ^ a) (bpzSoftDeriv a ε x z) z := by
  refine ((bpzSoft_hasFDerivAt_base ε x z).rpow_const (Or.inl hN.ne')).congr_fderiv ?_
  ext h
  simp only [bpzSoftDeriv_apply, smul_apply, smul_eq_mul,
    bpzSoft_innerSL_apply]
  ring

/-- `bpzSoftDeriv2` is the `z`-derivative of `bpzSoftDeriv` where `N > 0`. -/
theorem hasFDerivAt_bpzSoftDeriv (a ε : ℝ) (x z : ℂ)
    (hN : 0 < Complex.normSq (x - z) + ε ^ 2) :
    HasFDerivAt (fun w : ℂ => bpzSoftDeriv a ε x w) (bpzSoftDeriv2 a ε x z) z := by
  have hc : HasFDerivAt (fun w : ℂ => -2 * a * (Complex.normSq (x - w) + ε ^ 2) ^ (a - 1))
      ((4 * a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2)) • innerSL ℝ (x - z)) z := by
    refine (((bpzSoft_hasFDerivAt_base ε x z).rpow_const (p := a - 1)
      (Or.inl hN.ne')).const_mul (-2 * a)).congr_fderiv ?_
    ext h
    have e : a - 1 - 1 = a - 2 := by ring
    simp only [e, smul_apply, smul_eq_mul, bpzSoft_innerSL_apply]
    ring
  have hL : HasFDerivAt (fun w : ℂ => innerSL ℝ (x - w))
      ((id (innerSL ℝ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).comp (-(ContinuousLinearMap.id ℝ ℂ))) z :=
    (id (innerSL ℝ)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_sub x)
  refine (hc.smul hL).congr_fderiv ?_
  ext h k
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    neg_apply, ContinuousLinearMap.id_apply, bpzSoftDeriv2_apply, bpzSoft_innerBilin_apply,
    map_neg, smul_eq_mul, bpzSoft_innerSL_apply, neg_mul, mul_neg]
  ring

/-! ### Norm bounds -/

/-- Operator-norm bound on the first derivative. -/
theorem norm_bpzSoftDeriv_le (a ε : ℝ) (x z : ℂ) :
    ‖bpzSoftDeriv a ε x z‖ ≤ 2 * |a| * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) * ‖x - z‖ := by
  simp only [bpzSoftDeriv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg ε _) _)]
  norm_num

/-- Operator-norm bound on the second derivative: the factor `|x - z|² ≤ N` absorbs one power
of `N`. -/
theorem norm_bpzSoftDeriv2_le (a ε : ℝ) (x z : ℂ)
    (hN : 0 < Complex.normSq (x - z) + ε ^ 2) :
    ‖bpzSoftDeriv2 a ε x z‖ ≤
      (4 * |a * (a - 1)| + 2 * |a|) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) := by
  set N : ℝ := Complex.normSq (x - z) + ε ^ 2
  have hP : 0 ≤ N ^ (a - 2) := Real.rpow_nonneg hN.le _
  have hu : ‖x - z‖ ^ 2 ≤ N := by
    rw [← Complex.normSq_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg ε)
  have hM : 0 ≤ (4 * |a * (a - 1)| + 2 * |a|) * N ^ (a - 1) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun h => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun k => ?_)
  rw [bpzSoftDeriv2_apply, Real.norm_eq_abs]
  have hhk := bpzSoft_abs_inner_le h k
  have hnk := norm_nonneg k
  have habs1 : |4 * a * (a - 1) * N ^ (a - 2)| = 4 * |a * (a - 1)| * N ^ (a - 2) := by
    rw [mul_assoc 4 a _, abs_mul, abs_mul, abs_of_nonneg hP]
    norm_num
  have habs2 : |2 * a * N ^ (a - 1)| = 2 * |a| * N ^ (a - 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hN.le _)]
    norm_num
  have hprod : |((x - z).re * h.re + (x - z).im * h.im) *
        ((x - z).re * k.re + (x - z).im * k.im)| ≤ ‖x - z‖ ^ 2 * (‖h‖ * ‖k‖) := by
    rw [abs_mul]
    refine le_of_le_of_eq (mul_le_mul (bpzSoft_abs_inner_le (x - z) h) (bpzSoft_abs_inner_le (x - z) k) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg h))) ?_
    ring
  trans (4 * |a * (a - 1)| * N ^ (a - 2)) * (‖x - z‖ ^ 2 * (‖h‖ * ‖k‖)) +
    (2 * |a| * N ^ (a - 1)) * (‖h‖ * ‖k‖)
  · trans |4 * a * (a - 1) * N ^ (a - 2) *
        (((x - z).re * h.re + (x - z).im * h.im) * ((x - z).re * k.re + (x - z).im * k.im))| +
      |2 * a * N ^ (a - 1) * (h.re * k.re + h.im * k.im)|
    · exact abs_add_le _ _
    refine le_of_eq_of_le (b := (4 * |a * (a - 1)| * N ^ (a - 2)) *
        |((x - z).re * h.re + (x - z).im * h.im) * ((x - z).re * k.re + (x - z).im * k.im)| +
      (2 * |a| * N ^ (a - 1)) * |h.re * k.re + h.im * k.im|) ?_ ?_
    · grind
    gcongr
  refine le_of_le_of_eq (b := (4 * |a * (a - 1)| * N ^ (a - 2)) * (N * (‖h‖ * ‖k‖)) +
    (2 * |a| * N ^ (a - 1)) * (‖h‖ * ‖k‖)) ?_ ?_
  · gcongr
  rw [show N ^ (a - 1) = N ^ (a - 2) * N by
    rw [show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hN, Real.rpow_one]]
  ring

/-! ### Wirtinger derivatives -/

/-- Wirtinger form of the first derivative. -/
theorem bpzSoftDeriv_wirtinger (a ε : ℝ) (x z : ℂ) :
    (bpzSoftDeriv a ε x z 1 - Complex.I * bpzSoftDeriv a ε x z Complex.I) / 2 =
      -(a * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 1) : ℝ) * conj (x - z) := by
  rw [bpzSoftDeriv_apply, bpzSoftDeriv_apply]
  apply Complex.ext <;> simp <;> ring

/-- Wirtinger form of the second derivative. -/
theorem bpzSoftDeriv2_wirtinger (a ε : ℝ) (x z : ℂ) :
    (bpzSoftDeriv2 a ε x z 1 1 - 2 * Complex.I * bpzSoftDeriv2 a ε x z 1 Complex.I -
        bpzSoftDeriv2 a ε x z Complex.I Complex.I) / 4 =
      ((a * (a - 1) * (Complex.normSq (x - z) + ε ^ 2) ^ (a - 2) : ℝ) : ℂ) * conj (x - z) ^ 2 := by
  rw [bpzSoftDeriv2_apply, bpzSoftDeriv2_apply, bpzSoftDeriv2_apply]
  apply Complex.ext <;> simp [pow_two] <;> ring

/-- At `ε = 0` and `x ≠ z` the Wirtinger derivatives are the meromorphic expressions. -/
theorem bpzSoftDeriv_wirtinger_zero (a : ℝ) {x z : ℂ} (hxz : x ≠ z) :
    (bpzSoftDeriv a 0 x z 1 - Complex.I * bpzSoftDeriv a 0 x z Complex.I) / 2 =
      (a * Complex.normSq (x - z) ^ a : ℝ) / (z - x) := by
  rw [bpzSoftDeriv_wirtinger]
  have hu : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hN : 0 < Complex.normSq (x - z) := Complex.normSq_pos.mpr hu
  have hz : (z - x) = -(x - z) := by ring
  have hc : conj (x - z) ≠ 0 := (map_ne_zero _).mpr hu
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.rpow_sub_one hN.ne' a, hz]
  push_cast
  rw [(Complex.mul_conj _).symm]
  field_simp

/-- Second-order version of `bpzSoftDeriv_wirtinger_zero`. -/
theorem bpzSoftDeriv2_wirtinger_zero (a : ℝ) {x z : ℂ} (hxz : x ≠ z) :
    (bpzSoftDeriv2 a 0 x z 1 1 - 2 * Complex.I * bpzSoftDeriv2 a 0 x z 1 Complex.I -
        bpzSoftDeriv2 a 0 x z Complex.I Complex.I) / 4 =
      ((a * (a - 1) * Complex.normSq (x - z) ^ a : ℝ) : ℂ) / (z - x) ^ 2 := by
  rw [bpzSoftDeriv2_wirtinger]
  have hu : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have hN : 0 < Complex.normSq (x - z) := Complex.normSq_pos.mpr hu
  have hc : conj (x - z) ≠ 0 := (map_ne_zero _).mpr hu
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  rw [Real.rpow_sub hN, Real.rpow_two]
  conv_rhs => rhs; lhs; equals -(x - z) => ring
  push_cast
  rw [(Complex.mul_conj _).symm]
  field_simp

/-! ### Joint continuity in `(ε, z)` -/

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-! # Second-order Taylor formula with a singular endpoint

* `bpz_taylor_singular`: for a function `g` that is `C²` only on `(0, t]`, with one-sided limits
  `g₀` of `g` and `d₀` of `g'` at `0` and an integrable second derivative `g''` on `(0, t]`,
  `g t = g₀ + d₀ * t + ∫ u in 0..t, (t - u) * g'' u`. The proof applies the improper fundamental
  theorem of calculus to `φ u = g u + (t - u) * g' u`, whose derivative on `(0, t)` is
  `(t - u) * g'' u` (the terms in `g'` cancel).
* `bpz_taylor_remainder_subst`, `bpz_taylor_remainder_subst_complex`: the substitution `u = s t`
  in the Taylor remainder, `∫ u in 0..t, (t - u) * f u = t ^ 2 * ∫ s in Icc 0 1, (1 - s) * f (s t)`.
  No integrability of `f` is needed, since an affine change of variables is valid for all
  Bochner integrals (non-integrable integrands have value `0` on both sides). -/

/-! ### The Taylor formula -/

/-- Second-order Taylor formula on `[0, t]` for a function that is `C²` only on `(0, t]`, with
one-sided limits of the function and its derivative at `0` and an integrable second derivative. -/
theorem bpz_taylor_singular {g g' g'' : ℝ → ℝ} {t g₀ d₀ : ℝ} (ht : 0 < t)
    (hg : ∀ u ∈ Ioc 0 t, HasDerivAt g (g' u) u)
    (hg' : ∀ u ∈ Ioc 0 t, HasDerivAt g' (g'' u) u)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 g₀)) (hg'0 : Tendsto g' (𝓝[>] 0) (𝓝 d₀))
    (hint : IntegrableOn g'' (Ioc 0 t)) :
    g t = g₀ + d₀ * t + ∫ u in 0..t, (t - u) * g'' u := by
  /- The weighted second derivative `u ↦ (t - u) * g'' u` is interval integrable on `[0, t]` when
`g''` is integrable on `(0, t]`: the weight `t - u` is continuous, hence bounded on `[0, t]`. -/
  have bpzTS_intervalIntegrable_mul : IntervalIntegrable (fun u => (t - u) * g'' u) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact hint.continuousOn_mul_of_subset
      (by fun_prop) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have htmem : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
  -- the primitive `u ↦ g u + (t - u) * g' u` tends to `g₀ + t * d₀` at `0⁺`
  -- and to `g t` at `t⁻`, by continuity of `g` and `g'` at `t`
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun u hu => show HasDerivAt (fun v => g v + (t - v) * g' v) ((t - u) * g'' u) u by
        have h1 : HasDerivAt (t - ·) (-1) u := (hasDerivAt_id u).const_sub t
        convert (hg u (Ioo_subset_Ioc_self hu)).add (h1.mul (hg' u (Ioo_subset_Ioc_self hu))) using 1
        ring)
    (bpzTS_intervalIntegrable_mul) (by
      have hw : Tendsto (t - ·) (𝓝[>] 0) (𝓝 (t - 0)) :=
        ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      exact hg0.add (hw.mul hg'0)) (by
      have hgc := (hg t htmem).continuousAt
      have hg'c := (hg' t htmem).continuousAt
      have hcont : ContinuousAt (fun u => g u + (t - u) * g' u) t := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hftc]
  ring

/-! ### Substitution in the Taylor remainder -/

/-- The substitution `u = s t` in the Taylor remainder, for a function with values in a real
normed space. -/
theorem bpzTS_subst_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {t : ℝ} (ht : 0 < t) :
    ∫ u in (0 : ℝ)..t, (t - u) • f u = t ^ 2 • ∫ s in Icc (0 : ℝ) 1, (1 - s) • f (s * t) := by
  have h1 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun u : ℝ => (t - u) • f u) ht.ne'
  rw [zero_mul, one_mul] at h1
  conv at h1 => lhs; equals t • ∫ s in (0 : ℝ)..1, (1 - s) • f (s * t) =>
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext s
    rw [smul_smul]
    congr 1
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, pow_two,
    mul_smul, h1, smul_inv_smul₀ ht.ne']

end DOZZ.Proofs
