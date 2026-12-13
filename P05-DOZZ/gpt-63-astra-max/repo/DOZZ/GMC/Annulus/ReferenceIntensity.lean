/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.UpperConditionedBlocks
public import DOZZ.GMC.Annulus.CutoffScale
public import Mathlib.MeasureTheory.Function.UniformIntegrable

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-!
# Higher-order clipped-scale moment estimates

At order q above one the dyadic pieces are assembled with Minkowski. The reference
moment input is exactly the preceding induction interval, at the same charge and
source circle field. No spatial independence or limiting rooted identity is used.
-/

/-- A preceding cutoff-uniform reference estimate transfers to every active local ball.
The rescaled reference cutoff is nonnegative because its circle radius is at most R. -/
theorem regularizedGMC_local_ball_moment_upper_of_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (C : ℝ≥0∞)
    (hRef : ∀ r : ℝ, 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) q ≤ C)
    {s t : ℝ} (hs : 0 < s) (hsR : s ≤ R) (hcut : Real.exp (-t) ≤ s)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball z s) q ≤
      ENNReal.ofReal ((s / R) ^ (gmcRootOrderExponent γ q)) * C := by
  have hscaleCircle : Real.exp (-(t + Real.log (s / R))) = Real.exp (-t) * (R / s) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (s / R)),
      Real.exp_log (div_pos hs hR), inv_div]
  have hm : Real.exp (-t) * (R / s) ≤ R := by
    apply (mul_le_mul_of_nonneg_right hcut (div_nonneg hR.le hs.le)).trans_eq
    field_simp
  have hr := neg_nonpos.mp (Real.exp_le_one_iff.mp (by linarith))
  have hbase : R + Real.exp (-t) * (R / s) ≤ 1 := by linarith
  have htarget : ‖z‖ + s + Real.exp (-t) ≤ 1 := by linarith
  rw [regularizedGMC_local_ball_moment_scale P X hX γ Xc hXc z hs hsR hR (by linarith)
    (by linarith) hbase htarget q]
  bound

/-- The actual active dyadic pieces carry the sharp geometric moment factor at arbitrary
positive order. The preceding reference bound is the only induction input. -/
theorem regularizedGMC_clipped_dyadic_moment_bound_of_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hq : 0 < q) {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (C : ℝ≥0∞)
    (hRef : ∀ r : ℝ, 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) q ≤ C)
    (t : ℝ) (u : ℂ) (hu : ‖u‖ ≤ R) (n : ℕ) :
    (∫⁻ ω, (gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
      γ R (Real.exp (-t)) u n) ^ q ∂P) ≤
      ENNReal.ofReal (R ^ (-γ ^ 2 * q) * (2 : ℝ) ^ (γ ^ 2 * q)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ q)) ^ n * C := by
  by_cases ha : Real.exp (-t) ≤ gmcDyadicRadius R n
  · have hnR : gmcDyadicRadius R n ≤ R := by
      apply (div_le_iff₀ (by positivity)).mpr
      exact le_of_eq_of_le (mul_one R).symm (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hR.le)
    have hn1 : 0 < gmcDyadicRadius R (n + 1) := by unfold gmcDyadicRadius; positivity
    conv_lhs => equals ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2 * q)) *
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (gmcDyadicRadius R n)) q =>
      simp only [gmcClippedDyadicTerm, ite_eq_left ha, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hn1 _), ← Real.rpow_mul hn1.le,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    have h := mul_le_mul' (le_refl (ENNReal.ofReal ((gmcDyadicRadius R (n + 1)) ^ (-γ ^ 2 * q)))) (regularizedGMC_local_ball_moment_upper_of_reference P X hX Xc hXc γ q hR
      hRsmall C hRef (by unfold gmcDyadicRadius; positivity) hnR ha u hu)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn1.le _), gmc_dyadic_weight_scale_eq_geometric γ q (gmcRootOrderExponent γ q) R hR n,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)] at h
    exact h
  · simp only [gmcClippedDyadicTerm, ite_eq_right ha, ENNReal.zero_rpow_of_pos hq, lintegral_zero]
    exact zero_le

/-- The explicit higher-order dyadic constant obtained by Minkowski and a geometric series. -/
def gmcRootHigherDyadicConstant (γ q R : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (R ^ (-γ ^ 2 * q) * (2 : ℝ) ^ (γ ^ 2 * q)) ^ (1 / q) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-gmcRootAnnularExponent γ q)) ^ (1 / q))⁻¹ * C ^ (1 / q)) ^ q

/-- The inner cutoff disk also consumes exactly the preceding uniform reference bound. -/
theorem regularizedGMC_root_inner_moment_uniform_of_reference
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (C : ℝ≥0∞)
    (hRef : ∀ r : ℝ, 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) q ≤ C)
    (t : ℝ) (hcut : 2 * Real.exp (-t) ≤ R) (u : ℂ) (hu : ‖u‖ ≤ R) :
    (∫⁻ ω, (ENNReal.ofReal ((Real.exp (-t)) ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))) ^ q ∂P) ≤
        gmcRootInnerConstant γ q R * C := by
  let δ := Real.exp (-t)
  let ξ := gmcRootOrderExponent γ q
  have hδ : 0 < δ := Real.exp_pos _
  have he : (∫⁻ ω, (ENNReal.ofReal (δ ^ (-γ ^ 2)) *
      regularizedGMC P Xc γ t ω (Metric.ball u (2 * δ))) ^ q ∂P) =
      ENNReal.ofReal (δ ^ (-γ ^ 2 * q)) *
        gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball u (2 * δ)) q := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hδ _), ← Real.rpow_mul hδ.le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [he]
  have h := mul_le_mul' (le_refl (ENNReal.ofReal (δ ^ (-γ ^ 2 * q)))) (regularizedGMC_local_ball_moment_upper_of_reference P X hX Xc hXc γ q hR
    hRsmall C hRef (mul_pos (by norm_num) hδ) hcut (by linarith) u hu)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), show δ ^ (-γ ^ 2 * q) * ((2 * δ) / R) ^ ξ =
      2 ^ ξ * R ^ (-ξ) * δ ^ (ξ - γ ^ 2 * q) by
    rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow (by norm_num) hδ.le,
      div_eq_mul_inv, ← Real.rpow_neg hR.le, sub_eq_add_neg, Real.rpow_add hδ]
    ring_nf] at h
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (Real.rpow_le_one hδ.le (by linarith)
    (gmcRootAnnularExponent_pos γ q hγ hq hcrit).le) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg hR.le _))).trans_eq (mul_one _))) le_rfl)

/-- A finite three-piece power bound for the inner, outer and dyadic contributions. -/
theorem gmc_root_three_piece_rpow_le (a b c : ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q) := by
  let f := ![a, b, c]
  simpa [f, Fin.sum_univ_succ, add_assoc] using ennreal_finset_sum_rpow_le_card_rpow_sum _
    ⟨0, Finset.mem_univ 0⟩ f q hq

/-- Explicit complete clipped-root constant in the higher-order step. -/
def gmcRootHigherClippedConstant (γ q R : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (3 : ℝ≥0∞) ^ q * (gmcRootInnerConstant γ q R * C +
    ENNReal.ofReal (R ^ (-γ ^ 2 * q)) * C + gmcRootHigherDyadicConstant γ q R C)

/-- The higher-order clipped-root constant is finite from the preceding finite reference bound. -/
theorem gmcRootHigherClippedConstant_lt_top
    (γ q R : ℝ) (hγ : 0 < γ) (hq : 0 < q) (hcrit : q + 1 < 4 / γ ^ 2)
    (C : ℝ≥0∞) (hC : C < ∞) : gmcRootHigherClippedConstant γ q R C < ∞ := by
  /- The higher-order geometric constant is finite at the strict subcritical next order. -/
  have gmcRootHigherDyadicConstant_lt_top : gmcRootHigherDyadicConstant γ q R C < ∞ := by
    have hd : 1 - ENNReal.ofReal (2 ^ (-gmcRootAnnularExponent γ q)) ^ (1 / q) ≠ 0 := by
      intro h
      exact (not_le_of_gt (ENNReal.rpow_lt_one (gmc_clipped_dyadic_ratio_lt_one γ q hγ hq hcrit) (one_div_pos.mpr hq))) (tsub_eq_zero_iff_le.mp h)
    unfold gmcRootHigherDyadicConstant
    apply lt_top_iff_ne_top.mpr
    apply ENNReal.rpow_ne_top_of_nonneg hq.le
    finiteness
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hq.le (by simp)))
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC⟩,
        gmcRootHigherDyadicConstant_lt_top⟩)

/-- Complete higher-order clipped-mass assembly. No independence between its spatial pieces
is assumed: a finite-sum bound handles three pieces, and Minkowski handles the dyadic sum. -/
theorem regularizedGMC_root_clipped_higher_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ q : ℝ) (hγ : 0 < γ) (hq : 1 ≤ q) (hcrit : q + 1 < 4 / γ ^ 2)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (C : ℝ≥0∞)
    (hRef : ∀ r : ℝ, 0 ≤ r → gmcMassMoment P (regularizedGMC P Xc γ r) (Metric.ball 0 R) q ≤ C)
    (t : ℝ) (ht : 0 ≤ t) (hcut : 2 * Real.exp (-t) ≤ R) (u : ℂ) (hu : ‖u‖ ≤ R) :
    (∫⁻ ω, (∫⁻ x in Metric.ball (0 : ℂ) R,
      ENNReal.ofReal ((max ‖x - u‖ (Real.exp (-t))) ^ (-γ ^ 2))
        ∂regularizedGMC P Xc γ t ω) ^ q ∂P) ≤ gmcRootHigherClippedConstant γ q R C := by
  /- Actual Minkowski assembly of the active clipped dyadic pieces at higher orders. -/
  have regularizedGMC_root_dyadic_higher_moment_uniform :
      (∫⁻ ω, (∑' n : ℕ, gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω)
        γ R (Real.exp (-t)) u n) ^ q ∂P) ≤ gmcRootHigherDyadicConstant γ q R C := by
    have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
    let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n
    let a := ENNReal.ofReal (2 ^ (-gmcRootAnnularExponent γ q))
    let D : ℝ≥0∞ := ENNReal.ofReal (R ^ (-γ ^ 2 * q) * 2 ^ (γ ^ 2 * q))
    have hF (n : ℕ) : AEMeasurable (F n) P :=
      (measurable_regularizedGMC_clipped_dyadic_term P X hX Xc hXc γ R t u n).aemeasurable
    have hb (n : ℕ) : (∫⁻ ω, F n ω ^ q ∂P) ^ (1 / q) ≤
        D ^ (1 / q) * (a ^ (1 / q)) ^ n * C ^ (1 / q) := by
      have h := ENNReal.rpow_le_rpow
        (regularizedGMC_clipped_dyadic_moment_bound_of_reference P X hX Xc hXc γ q hq0
          hR hRsmall C hRef t u hu n) (one_div_pos.mpr hq0).le
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le] at h
      exact h.trans_eq (by rw [show (a ^ n) ^ (1 / q) = (a ^ (1 / q)) ^ n by
                             rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
                             congr 1
                             ring])
    exact (lintegral_tsum_rpow_le_root_moments_power P F hF q hq).trans
      (ENNReal.rpow_le_rpow (by
        have h := ENNReal.tsum_le_tsum hb
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h
        exact h) hq0.le)
  have hq0 := lt_of_lt_of_le zero_lt_one hq
  let I : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((Real.exp (-t)) ^ (-γ ^ 2)) *
    regularizedGMC P Xc γ t ω (Metric.ball u (2 * Real.exp (-t)))
  let O : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (R ^ (-γ ^ 2)) *
    regularizedGMC P Xc γ t ω (Metric.ball 0 R)
  let S : Ω → ℝ≥0∞ := fun ω => ∑' n : ℕ,
    gmcClippedDyadicTerm (regularizedGMC P Xc γ t ω) γ R (Real.exp (-t)) u n
  have hI : Measurable (fun ω => (I ω) ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ t)))
  have hO : Measurable (fun ω => (O ω) ^ q) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_const.mul
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
        (regularizedGMC_measurable P X hX Xc hXc γ t)))
  calc
    _ ≤ ∫⁻ ω, (3 : ℝ≥0∞) ^ q * ((I ω) ^ q + (O ω) ^ q + (S ω) ^ q) ∂P := by
      apply lintegral_mono
      intro ω
      exact (ENNReal.rpow_le_rpow (gmc_clipped_mass_le_dyadic
        _ γ R _ hR (Real.exp_pos _) u
          _) hq0.le).trans (gmc_root_three_piece_rpow_le _ _ _ q hq0.le)
    _ = 3 ^ q * ((∫⁻ ω, I ω ^ q ∂P) + (∫⁻ ω, O ω ^ q ∂P) +
        (∫⁻ ω, S ω ^ q ∂P)) := by
      have hIO : AEMeasurable (fun ω => I ω ^ q + O ω ^ q) P := (hI.add hO).aemeasurable
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp)),
        lintegral_add_left' hIO, lintegral_add_left' hI.aemeasurable]
  exact mul_le_mul' le_rfl (add_le_add (add_le_add
    (regularizedGMC_root_inner_moment_uniform_of_reference P X hX Xc hXc γ q hγ hq0 hcrit
      hR hRsmall C hRef t hcut u hu) (by
        simp only [O, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _),
          ← Real.rpow_mul hR.le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (hRef t ht)))
        (regularizedGMC_root_dyadic_higher_moment_uniform))

/-- Integer-interval induction closes every strictly subcritical positive reference moment
above one, uniformly in the actual circle cutoff. -/
theorem regularizedGMC_reference_positive_moment_uniform
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 1 < p) (hcrit : p < 4 / γ ^ 2)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
  have hstep : ∀ n : ℕ, ∀ p : ℝ, 1 < p → p ≤ (n : ℝ) + 2 → p < 4 / γ ^ 2 →
      ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
        gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
    intro n
    induction n with
    | zero =>
      intro p hp hp2 hcrit
      /- Coarse and fine cutoff estimates together give one uniform reference bound at every
cutoff `t>=0`, for every subcritical order in the first induction interval. -/
      let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
      let T := Real.log (2 / R)
      let F := ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
        (gmcRootClippedConstant γ (p - 1) R * gmcReferenceMeasure (Metric.ball 0 R))
      let B := gmcReferenceMeasure (Metric.ball 0 R) ^ p *
        ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R)))
      refine ⟨F + B, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (gmcRootClippedConstant_lt_top γ (p - 1) R hγ (by linarith)
          (by linarith)) (measure_lt_top _ _)), ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)))
        ENNReal.ofReal_lt_top⟩, ?_⟩
      intro t ht
      by_cases hcut : 2 * Real.exp (-t) ≤ R
      · exact (regularizedGMC_reference_positive_moment_fine_upto_two P X hX Xc hXc γ p hγ hp (by grind)
          hcrit hR hRsmall ht hcut).trans (le_add_of_nonneg_right zero_le)
      · refine (regularizedGMC_coarse_chart_moment_upper P X hX Xc hXc γ R T p hR.le hp.le
          (Metric.ball 0 R) Metric.isOpen_ball.measurableSet (by
            intro x hx
            exact (show ‖x‖ < R by simpa using hx).le) t ht ?_).trans
            (le_add_of_nonneg_left zero_le)
        have he : Real.exp (-T) = R / 2 := by
          rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hR), inv_div]
        exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (by linarith))).le
    | succ n ih =>
      intro p hp hpn hcrit
      by_cases hsmall : p ≤ n + 2
      · exact ih p hp hsmall hcrit
      · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        obtain ⟨C, hC, hRef⟩ := ih (p - 1) (by linarith) (by
          simp only [Nat.cast_add, Nat.cast_one] at hpn
          linarith) (by linarith)
        /- The higher-order root step preserves cutoff uniformity. Its sole moment input is the
proved preceding order `p-1`, on the actual same source field and reference disk. -/
        have hp : 2 ≤ p := by linarith
        let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
        have hcritq : (p - 1) + 1 < 4 / γ ^ 2 := by linarith
        let T := Real.log (2 / R)
        let F := ENNReal.ofReal (Real.exp (γ ^ 2 * gmcCircleChartRemainder R * (p - 1))) *
          (gmcRootHigherClippedConstant γ (p - 1) R C * gmcReferenceMeasure (Metric.ball 0 R))
        let B := gmcReferenceMeasure (Metric.ball 0 R) ^ p *
          ENNReal.ofReal (Real.exp (γ ^ 2 * (p ^ 2 - p) / 2 * (T + gmcCircleChartRemainder R)))
        have hchart : ∀ x ∈ Metric.ball (0 : ℂ) R, ‖x‖ ≤ R := by
          intro x hx
          exact (show ‖x‖ < R by simpa using hx).le
        refine ⟨F + B, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (gmcRootHigherClippedConstant_lt_top γ (p - 1) R hγ ?_ hcritq C hC)
            (measure_lt_top _ _)), ENNReal.mul_lt_top
          (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (by linarith) (measure_ne_top _ _)))
          ENNReal.ofReal_lt_top⟩, ?_⟩
        · linarith
        intro t ht
        by_cases hcut : 2 * Real.exp (-t) ≤ R
        · refine ((regularizedGMC_positive_moment_le_clipped P X hX Xc hXc γ R t p hR.le ht
            (by linarith) (Metric.ball 0 R) Metric.isOpen_ball.measurableSet hchart).trans (mul_le_mul' le_rfl ?_)).trans (le_add_of_nonneg_right zero_le)
          calc
            _ ≤ ∫⁻ _u in Metric.ball (0 : ℂ) R,
                gmcRootHigherClippedConstant γ (p - 1) R C ∂gmcReferenceMeasure := by
              apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
              intro u hu
              exact regularizedGMC_root_clipped_higher_moment_uniform P X hX Xc hXc γ _
                hγ (by linarith) hcritq hR hRsmall C hRef t ht hcut u (hchart u hu)
            _ = _ := by simp
        · refine (regularizedGMC_coarse_chart_moment_upper P X hX Xc hXc γ R T p hR.le (by linarith)
            _ Metric.isOpen_ball.measurableSet hchart t ht ?_).trans
              (le_add_of_nonneg_left zero_le)
          have he : Real.exp (-T) = R / 2 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hR), inv_div]
          exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp (by linarith))).le
  obtain ⟨n, hn⟩ := exists_nat_gt p
  exact hstep n p hp (by linarith) hcrit

/-- The starting subunit range and higher-order induction together cover every positive
order in the literal sharp range, uniformly over all nonnegative cutoff parameters. -/
theorem regularizedGMC_reference_moment_uniform_nonnegative
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (Xc : Ω → ℂ → ℝ → ℝ) (hXc : IsCircleAverage P X Xc)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 0 ≤ p) (hcrit : p < 4 / γ ^ 2)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ t : ℝ, 0 ≤ t →
      gmcMassMoment P (regularizedGMC P Xc γ t) (Metric.ball 0 R) p ≤ C := by
  by_cases hp1 : p ≤ 1
  · refine ⟨gmcRootSubunitReference R, gmcRootSubunitReference_lt_top R, ?_⟩
    intro t ht
    exact regularizedGMC_subunit_moment_uniform P X hX Xc hXc γ t p hp hp1
      _ Metric.isOpen_ball.measurableSet
  · exact regularizedGMC_reference_positive_moment_uniform P X hX Xc hXc γ p hγ
      (lt_of_not_ge hp1) hcrit hR hRsmall

/-- All nonnegative limiting reference moments in the sharp range are finite, including the
subunit starting range and zero order. -/
theorem gmc_reference_nonnegative_moment_finite
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ p : ℝ) (hγ : 0 < γ) (hp : 0 ≤ p) (hcrit : p < 4 / γ ^ 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    gmcMassMoment P M (Metric.ball 0 R) p < ∞ := by
  by_cases hp1 : p ≤ 1
  · let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    exact (gmc_mass_subunit_moment_bound P X hX γ M hM _ hp hp1).trans_lt (ENNReal.add_lt_top.mpr ⟨by simp, measure_lt_top _ _⟩)
  · let _ := hX.1
    obtain ⟨Xc, hXc, hlimit⟩ := hM.2
    obtain ⟨C, hC, hbound⟩ := regularizedGMC_reference_positive_moment_uniform
      P X hX Xc hXc γ p hγ (lt_of_not_ge hp1) hcrit hR hRsmall
    let f : ℕ → BoundedContinuousFunction ℂ ℝ := openBallApprox 0 R
    let F : ℕ → Ω → ℝ := fun k ω => ∫ x, f k x ∂M ω
    have hcut (k n : ℕ) := regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ n
        (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet (by
          intro x hx
          have hxR : ‖x‖ ≤ R := by simpa using hx
          linarith)
          (f k) (f k).continuous.measurable (boundedContinuousFunction_eq_zero_off_tsupport_subset (f k) (Metric.closedBall 0 R)
            (openBallApprox_tsupport_subset 0 R k))
    have hconv (k : ℕ) :=
      (hlimit (f k)).comp tendsto_natCast_atTop_atTop
    have hF (k : ℕ) := (hconv k).aemeasurable (hcut k)
    have hFn (k : ℕ) (ω : Ω) : 0 ≤ F k ω :=
      integral_nonneg (fun x => (openBallApproxFun_bounds 0 R k x).1)
    have hfirst (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (F k ω) ^ p ∂P) ≤ C := by
      have hmeas (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal
          (max (∫ x, f k x ∂regularizedGMC P Xc γ n ω) 0) ^ p) P := by
        fun_prop
      have hb (n : ℕ) : (∫⁻ ω, ENNReal.ofReal
          (max (∫ x, f k x ∂regularizedGMC P Xc γ n ω) 0) ^ p ∂P) ≤ C := by
        refine le_trans ?_ (hbound n (Nat.cast_nonneg n))
        apply lintegral_mono_ae
        filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hfin
        let _ := hfin
        rw [max_eq_left (integral_nonneg (fun x => (openBallApproxFun_bounds 0 R k x).1))]
        exact ENNReal.rpow_le_rpow
          (gmc_ball_approx_ofReal_integral_le_mass _ 0 R k) (by linarith)
      exact lintegral_ennreal_rpow_le_of_tendstoInMeasure P _ _ p C (hconv k) hmeas
        (ae_of_all P (hFn k)) hb
    let G : Ω → ℝ := fun ω => (M ω (Metric.ball 0 R)).toReal
    have hseq : TendstoInMeasure P F atTop G := by
      apply tendstoInMeasure_of_tendsto_ae (fun k => (hF k).aestronglyMeasurable)
      filter_upwards with ω
      let _ := hM.1 ω
      simpa only [F, f, G, measureReal_def] using openBallApprox_integral_tendsto 0 R _
    have hpow (k : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (max (F k ω) 0) ^ p) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
        (ENNReal.measurable_ofReal.comp_aemeasurable ((hF k).max aemeasurable_const))
    have hb (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (max (F k ω) 0) ^ p ∂P) ≤ C := by
      have he : (fun ω => ENNReal.ofReal (max (F k ω) 0) ^ p) =
          (fun ω => ENNReal.ofReal (F k ω) ^ p) := by
        funext ω
        rw [max_eq_left (hFn k ω)]
      simpa using hfirst k
    have hf := lintegral_ennreal_rpow_le_of_tendstoInMeasure P F G p C hseq hpow
      (ae_of_all P (fun ω => ENNReal.toReal_nonneg)) hb
    have he : (∫⁻ ω, ENNReal.ofReal (G ω) ^ p ∂P) = gmcMassMoment P M (Metric.ball 0 R) p := by
      apply lintegral_congr
      intro ω
      let _ := hM.1 ω
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rfl
    change (∫⁻ ω, ENNReal.ofReal (G ω) ^ p ∂P) ≤ C at hf
    grind

/-! Higher reference moments prevent loss of the first moment in the GMC limit. -/

/-- Convergence in measure and a bounded higher moment preserve expectations. -/
theorem gmc_integral_limit_of_higher_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Ω → ℝ) (G : Ω → ℝ)
    (hF : ∀ n, AEStronglyMeasurable (F n) P)
    (hconv : TendstoInMeasure P F atTop G)
    (q : ℝ) (hq : 1 < q) (C : ℝ≥0∞) (hC : C < ∞)
    (hbound : ∀ n, ∫⁻ ω, ‖F n ω‖ₑ ^ q ∂P ≤ C) :
    Integrable G P ∧ Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) := by
  /- A bounded higher moment gives uniform absolute continuity of the first-moment integrals.
The restricted Holder estimate retains the strictly positive measure exponent. -/
  have hui : UnifIntegrable F 1 P := by
    have hq0 : 0 < q := by linarith
    have hqE : 1 ≤ ENNReal.ofReal q := by
      simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith)
    have ha : 0 < 1 - 1 / q := by
      have h := (div_lt_one hq0).mpr hq
      linarith
    have hnorm (i : ℕ) : eLpNorm (F i) (ENNReal.ofReal q) P ≤ C ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top (hF i), ENNReal.toReal_ofReal hq0.le]
      exact ENNReal.rpow_le_rpow (hbound i) (by positivity)
    have hscale : Tendsto (fun ε : ℝ≥0∞ => C ^ (1 / q) * ε ^ (1 - 1 / q))
        (𝓝 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := C ^ (1 / q))
        ((ENNReal.continuous_rpow_const (y := 1 - 1 / q)).tendsto (0 : ℝ≥0∞))
        (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne).ne)
      rw [ENNReal.zero_rpow_of_pos ha, mul_zero] at h
      exact h
    apply UnifIntegrable.mk_iff.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
    · intro ε
      exact zero_le
    · intro ε
      refine iSup_le fun i => iSup_le fun s => iSup_le fun _hs => iSup_le fun hε => ?_
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict s) hqE (hF i).restrict
      simp only [ENNReal.toReal_one, div_one, ENNReal.toReal_ofReal hq0.le,
        Measure.restrict_apply_univ] at h
      exact h.trans (mul_le_mul'
        ((eLpNorm_restrict_le _ _ P s).trans (hnorm i))
        (ENNReal.rpow_le_rpow hε ha.le))
  have hq0 : 0 < q := by linarith
  have hnorm (n : ℕ) : eLpNorm (F n) (ENNReal.ofReal q) P < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top (hF n), ENNReal.toReal_ofReal hq0.le]
    exact (ENNReal.rpow_le_rpow (hbound n) (by positivity)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne)
  have hmem (n : ℕ) : MemLp (F n) 1 P := by
    have hhigh : MemLp (F n) (ENNReal.ofReal q) P := hnorm n
    exact hhigh.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith))
  have hUI : UniformIntegrable F 1 P := by
    refine ⟨hui, ?_⟩
    refine ⟨(C ^ (1 / q)).toNNReal, fun n => ?_⟩
    rw [ENNReal.coe_toNNReal
      (ENNReal.rpow_lt_top_of_nonneg (by positivity : 0 ≤ 1 / q) hC.ne).ne]
    have hhigh : eLpNorm (F n) (ENNReal.ofReal q) P ≤ C ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top (hF n), ENNReal.toReal_ofReal hq0.le]
      exact ENNReal.rpow_le_rpow (hbound n) (by positivity)
    exact (eLpNorm_le_eLpNorm_of_exponent_le
      (by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ q by linarith))).trans hhigh
  have hG := hUI.integrable_of_tendstoInMeasure hconv
  refine ⟨hG, ?_⟩
  apply tendsto_integral_of_L1' G (Eventually.of_forall (fun n => (hmem n).integrable le_rfl))
  exact tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hF
    (memLp_one_iff_integrable.mpr hG) hui hconv

/-- There is always an order above one and below the sharp critical value at a subcritical
charge. This is the order used to retain the first moment in the limiting chaos. -/
theorem gmc_subcritical_higher_order_exists {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ q : ℝ, 1 < q ∧ q < 4 / γ ^ 2 := by
  have hsq : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hc : 1 < 4 / γ ^ 2 := (lt_div_iff₀ hsq).mpr (by nlinarith)
  exact ⟨(1 + 4 / γ ^ 2) / 2, by linarith, by linarith⟩

/-- The open-ball continuous approximants retain their exact reference expectations for any GMC
version. Higher cutoff moments supply Vitali convergence, rather than a hypothesis asserting that
the limiting first moment is already known. -/
theorem gmc_reference_ball_approx_expected_mass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∫ x, openBallApprox 0 R k x ∂M ω) ∂P =
      ∫⁻ x, ENNReal.ofReal (openBallApprox 0 R k x) ∂gmcReferenceMeasure := by
  let _ := hX.1
  obtain ⟨Xc, hXc, hlimit⟩ := hM.2
  obtain ⟨q, hq, hcrit⟩ := gmc_subcritical_higher_order_exists hγ hγ2
  obtain ⟨C, hC, hbound⟩ := regularizedGMC_reference_positive_moment_uniform
    P X hX Xc hXc γ q hγ hq hcrit hR hRsmall
  let f := openBallApprox 0 R k
  let F : ℕ → Ω → ℝ := fun n ω => ∫ x, f x ∂regularizedGMC P Xc γ n ω
  let G : Ω → ℝ := fun ω => ∫ x, f x ∂M ω
  have hf0 (x : ℂ) := (openBallApproxFun_bounds 0 R k x).1
  have hF0 (n : ℕ) (ω : Ω) : 0 ≤ F n ω := integral_nonneg hf0
  have hG0 (ω : Ω) : 0 ≤ G ω := integral_nonneg hf0
  have hF (n : ℕ) := regularizedGMC_test_integral_aemeasurable P X hX Xc hXc γ n
      (Metric.closedBall 0 R) Metric.isClosed_closedBall.measurableSet (by
        intro x hx
        have hxR : ‖x‖ ≤ R := by simpa using hx
        linarith)
        f f.continuous.measurable (boundedContinuousFunction_eq_zero_off_tsupport_subset f (Metric.closedBall 0 R)
          (openBallApprox_tsupport_subset 0 R k))
  have hmoment (n : ℕ) : (∫⁻ ω, ‖F n ω‖ₑ ^ q ∂P) ≤ C := by
    refine le_trans ?_ (hbound n (Nat.cast_nonneg n))
    apply lintegral_mono_ae
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hfin
    let _ := hfin
    exact Real.enorm_of_nonneg (hF0 n ω) ▸ ENNReal.rpow_le_rpow
      (gmc_ball_approx_ofReal_integral_le_mass _ 0 R k)
      (by linarith)
  obtain ⟨hGint, hmeans⟩ := gmc_integral_limit_of_higher_moment P F G
    (fun n => (hF n).aestronglyMeasurable) ((hlimit f).comp tendsto_natCast_atTop_atTop) q hq C hC hmoment
  let a := ∫⁻ x, ENNReal.ofReal (f x) ∂gmcReferenceMeasure
  have ha : a < ∞ := by
    let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
    conv_lhs => unfold a
    rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable (μ := gmcReferenceMeasure)) (ae_of_all _ hf0)]
    exact ENNReal.ofReal_lt_top
  have hE (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂P) = a := by
    refine Eq.trans ?_ (regularizedGMC_lintegral_test_eq_reference P X hX Xc hXc γ n _
      (ENNReal.measurable_ofReal.comp f.continuous.measurable))
    apply lintegral_congr_ae
    filter_upwards [regularizedGMC_finite_ae P X hX Xc hXc γ n] with ω hfin
    let _ := hfin
    exact ofReal_integral_eq_lintegral_ofReal
      (f.integrable (μ := regularizedGMC P Xc γ n ω)) (ae_of_all _ hf0)
  have hmeanEq (n : ℕ) : (∫ ω, F n ω ∂P) = a.toReal := by
    have h := ofReal_integral_eq_lintegral_ofReal (by
      refine ⟨(hF n).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hF0 n)), hE n]
      exact ha) (ae_of_all _ (hF0 n))
    rw [hE n] at h
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (hF0 n))] using congrArg ENNReal.toReal h
  rw [← ofReal_integral_eq_lintegral_ofReal hGint (ae_of_all _ hG0), tendsto_nhds_unique hmeans (by simpa only [hmeanEq] using
    tendsto_const_nhds)]
  exact ENNReal.ofReal_toReal ha.ne

/-- Nonnegative bounded continuous test integrals of finite random measures are measurable
whenever the random measure is measurable almost everywhere. -/
theorem gmc_nonnegative_test_integral_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (hM : AEMeasurable M P) (hfinite : ∀ ω, IsFiniteMeasure (M ω))
    (f : BoundedContinuousFunction ℂ ℝ) (hf : ∀ x, 0 ≤ f x) :
    AEMeasurable (fun ω => ∫ x, f x ∂M ω) P := by
  apply ((Measure.measurable_lintegral
    (ENNReal.measurable_ofReal.comp f.continuous.measurable)).comp_aemeasurable hM).ennreal_toReal.congr
  filter_upwards with ω
  let _ := hfinite ω
  simp [Function.comp,
    ← ofReal_integral_eq_lintegral_ofReal (f.integrable (μ := M ω)) (ae_of_all _ hf),
    ENNReal.toReal_ofReal (integral_nonneg hf)]

/-- Every small reference ball has exactly its reference mean under an arbitrary GMC version.
The second limit is dominated by the ball mass, whose first moment was already bounded by Fatou. -/
theorem gmc_reference_ball_expected_mass
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) :
    ∫⁻ ω, M ω (Metric.ball 0 R) ∂P = gmcReferenceMeasure (Metric.ball 0 R) := by
  let _ := hX.1
  let _ : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
  let F : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (∫ x, openBallApprox 0 R k x ∂M ω)
  have hmeas (k : ℕ) := ENNReal.measurable_ofReal.comp_aemeasurable
    (gmc_nonnegative_test_integral_aemeasurable P M
      (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM) hM.1 (openBallApprox 0 R k)
      (fun x => (openBallApproxFun_bounds 0 R k x).1))
  have hdom (k : ℕ) : F k ≤ᵐ[P] (M · (Metric.ball 0 R)) := by
    filter_upwards with ω
    let _ := hM.1 ω
    exact gmc_ball_approx_ofReal_integral_le_mass _ 0 R k
  obtain ⟨q, hq, hc⟩ := gmc_subcritical_higher_order_exists hγ hγ2
  have hleft := tendsto_lintegral_of_dominated_convergence'
    (M · (Metric.ball 0 R)) hmeas hdom (by
      have h := gmc_reference_nonnegative_moment_finite P X hX γ 1 hγ
        (by norm_num) (lt_trans hq hc) M hM hR hRsmall
      dsimp [DOZZ.gmcMassMoment] at h
      simpa only [ENNReal.rpow_one] using h.ne) (by
      filter_upwards with ω
      let _ := hM.1 ω
      simpa only [Function.comp_def, F, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (openBallApprox_integral_tendsto 0 R (M ω)))
  have href : Tendsto (fun k : ℕ => ∫⁻ ω, F k ω ∂P) atTop
      (𝓝 (gmcReferenceMeasure (Metric.ball 0 R))) := by
    have he (k : ℕ) : (∫⁻ ω, F k ω ∂P) =
        ENNReal.ofReal (∫ x, openBallApprox 0 R k x ∂gmcReferenceMeasure) := gmc_reference_ball_approx_expected_mass P X hX γ hγ hγ2 M hM hR hRsmall k ▸ (ofReal_integral_eq_lintegral_ofReal
        ((openBallApprox 0 R k).integrable (μ := gmcReferenceMeasure))
        (ae_of_all _ (fun x => (openBallApproxFun_bounds 0 R k x).1))).symm
    simpa only [Function.comp_def, he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (openBallApprox_integral_tendsto 0 R gmcReferenceMeasure)
  exact tendsto_nhds_unique hleft href

/-- The reference intensity on a ball in the unit chart is strictly positive. -/
theorem gmc_reference_ball_intensity_pos {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    0 < gmcReferenceMeasure (Metric.ball 0 R) := by
  have hv := congrArg (· Set.univ) (gmcReferenceMeasure_restrict_unit_chart (Metric.ball 0 R)
    Metric.isOpen_ball.measurableSet (fun x hx => by
      have h : ‖x‖ < R := by simpa using hx
      exact h.le.trans hR1))
  simp only [Measure.restrict_apply_univ] at hv
  rw [hv, Complex.volume_ball]
  exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hR).ne') (ENNReal.coe_pos.mpr NNReal.pi_pos).ne'

/-- At nonpositive orders a finite mass cannot have zero extended power. This includes zero
mass at negative order, whose extended power is infinite. -/
theorem gmc_finite_mass_nonpositive_power_ne_zero (μ : Measure ℂ) [IsFiniteMeasure μ]
    (A : Set ℂ) {p : ℝ} (hp : p ≤ 0) : ENNReal.rpow (μ A) p ≠ 0 := by
  intro hzero
  rcases ENNReal.rpow_eq_zero_iff.mp hzero with h | h
  · grind
  · exact (measure_ne_top μ A) h.1

/-- Reference moments are positive at every real order, without presupposing that any
negative moment is finite. -/
theorem gmc_reference_ball_moment_pos
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (hX : IsEquatorGFF P X)
    (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (M : Ω → Measure ℂ) (hM : IsGMCOf P X γ M)
    {R : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (p : ℝ) :
    0 < gmcMassMoment P M (Metric.ball 0 R) p := by
  let _ := hX.1
  by_cases hp : 0 < p
  · have hm : AEMeasurable (M · (Metric.ball 0 R)) P :=
      (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp_aemeasurable
        (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM)
    apply pos_iff_ne_zero.mpr
    intro hz
    have hzero : (M · (Metric.ball 0 R)) =ᵐ[P] 0 := by
      filter_upwards [((lintegral_eq_zero_iff' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm)).mp hz)] with ω hω
      exact (ENNReal.rpow_eq_zero_iff_of_pos hp).mp hω
    have hmean : (∫⁻ ω, M ω (Metric.ball 0 R) ∂P) = 0 := by
      simpa using lintegral_congr_ae hzero
    rw [gmc_reference_ball_expected_mass P X hX γ hγ hγ2 M hM hR hRsmall] at hmean
    exact (gmc_reference_ball_intensity_pos hR (by linarith)).ne' hmean
  · have hm : AEMeasurable (M · (Metric.ball 0 R)) P :=
      (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp_aemeasurable
        (gmc_measure_aemeasurable_of_isGMCOf P X hX γ hγ hγ2 M hM)
    apply pos_iff_ne_zero.mpr
    intro hz
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [((lintegral_eq_zero_iff' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hm)).mp hz)] with ω hω
      let _ := hM.1 ω
      exact gmc_finite_mass_nonpositive_power_ne_zero (M ω) (Metric.ball 0 R) (le_of_not_gt hp) hω
    obtain ⟨ω, hω⟩ := hfalse.exists
    exact hω

end DOZZ.Proofs
