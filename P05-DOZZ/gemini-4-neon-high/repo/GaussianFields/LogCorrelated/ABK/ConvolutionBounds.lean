/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Amélie Loher
-/
module

public import GaussianFields.LogCorrelated.ABK.Convolution

public section

open MeasureTheory ProbabilityTheory
open scoped Convolution ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace GaussianFields

private theorem integral_norm_sq_le_ball {d : Nat} {f : Vec d → ℝ} {M A : ℝ}
    (hf_int : Integrable (fun y : Vec d => (f y) ^ (2 : Nat)) (volume : Measure (Vec d)))
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hpt : ∀ y : Vec d, |f y| ≤ M)
    (hsupp : Function.support f ⊆ {y : Vec d | euclideanNorm y ≤ A}) :
    ∫ y : Vec d, ‖(f y) ^ (2 : Nat)‖ ∂(volume : Measure (Vec d)) ≤
      ((volume : Measure (Vec d)) {y : Vec d | euclideanNorm y ≤ A}).toReal * M ^ (2 : Nat) := by
  let S : Set (Vec d) := {y : Vec d | euclideanNorm y ≤ A}
  have hSfin : (volume : Measure (Vec d)) S ≠ ∞ :=
    ((volume_euclideanClosedBall_le hA).trans_lt ENNReal.ofReal_lt_top).ne
  refine (integral_mono_ae hf_int.norm
    ((integrableOn_const (C := M ^ (2 : Nat)) (μ := volume) hSfin).integrable_indicator (measurableSet_euclideanClosedBall A))
    (Filter.Eventually.of_forall fun y => by
      dsimp only
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.2 (by simpa [abs_of_nonneg hM] using hpt y)
      · rw [Set.indicator_of_notMem hy, show f y = 0 from Classical.byContradiction fun h => hy (hsupp h)]; simp)).trans_eq ?_
  rw [integral_indicator_const _ (measurableSet_euclideanClosedBall A), MeasureTheory.measureReal_def, smul_eq_mul]

/-- Small-scale spatial square estimate: `‖ζ_r * ψ‖₂² = O(r^{2d})`. -/
theorem integral_norm_sq_abkSpatialConvolution_le_small {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Integrable (fun y : Vec d => (abkSpatialConvolution ζ ψ r y) ^ (2 : Nat)) (volume : Measure (Vec d)) →
      (∫ y : Vec d, ‖(abkSpatialConvolution ζ ψ r y) ^ (2 : Nat)‖ ∂(volume : Measure (Vec d))) ≤ C * r ^ (2 * d) := by
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with ⟨R, hR, hψs⟩
  rcases exists_abs_meanZeroTestFunction_le ψ with ⟨B, hB0, hB⟩
  let M : ℝ := B * 2 ^ d
  have hpoint (r : ℝ) (y : Vec d) (hr : 0 < r) : |abkSpatialConvolution ζ ψ r y| ≤ M * r ^ d := by
    let S : Set (Vec d) := Metric.closedBall y r
    have hSfin : (volume : Measure (Vec d)) S ≠ ∞ := by
      rw [Real.volume_pi_closedBall y hr.le, Fintype.card_fin]; exact ENNReal.ofReal_ne_top
    have hbd := (norm_integral_le_integral_norm _).trans <|
      integral_mono_ae (integrable_abkSpatialConvolution_integrand ζ ψ r y).norm
        ((integrableOn_const (C := B) (μ := volume) hSfin).integrable_indicator measurableSet_closedBall)
        (Filter.Eventually.of_forall fun x => by
          dsimp only
          by_cases hx : x ∈ S
          · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by unfold abkScaledCutoff; exact ζ.nonneg _)]
            exact (mul_le_mul (by unfold abkScaledCutoff; exact ζ.le_one _) (hB x) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
          · have h0 : abkScaledCutoff ζ r (y - x) = 0 := Classical.byContradiction fun hne => hx <| by
              simpa [S, Metric.mem_closedBall, dist_eq_norm] using
                (norm_le_euclideanNorm (x - y)).trans ((euclideanNorm_sub_comm x y).trans_le (euclideanNorm_le_of_abkScaledCutoff_ne_zero ζ hr hne))
            simp [Set.indicator_of_notMem hx, h0])
    rw [integral_indicator_const _ measurableSet_closedBall, MeasureTheory.measureReal_def, smul_eq_mul,
      Real.volume_pi_closedBall y hr.le, Fintype.card_fin, ENNReal.toReal_ofReal (by positivity)] at hbd
    exact (show |abkSpatialConvolution ζ ψ r y| ≤ (2 * r) ^ d * B from hbd).trans_eq (by dsimp [M]; rw [mul_pow]; ring)
  let A : ℝ := (d : ℝ) * (R + 1); let V : ℝ := (2 * A) ^ d
  have hA : 0 ≤ A := by positivity
  refine ⟨V * M ^ (2 : Nat), by positivity, fun r hr hr1 hint => ?_⟩
  have hRr : (d : ℝ) * (R + r) ≤ A := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
  have hbasic := integral_norm_sq_le_ball hint (by positivity) hA (fun y => hpoint r y hr)
    (fun y hy => (support_abkSpatialConvolution_subset_euclideanClosedBall ζ ψ hψs hr hy).trans hRr)
  have hvol : ((volume : Measure (Vec d)) {y : Vec d | euclideanNorm y ≤ A}).toReal ≤ V := by
    simpa [V, ENNReal.toReal_ofReal (by positivity : 0 ≤ V)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_euclideanClosedBall_le (d := d) hA)
  exact hbasic.trans <| (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)).trans_eq (by
    rw [mul_pow, ← pow_mul, Nat.mul_comm d 2]; ring)

/-- The large-scale ABK spatial square estimate following from mean-zero cancellation. -/
theorem integral_norm_sq_abkSpatialConvolution_le_large {d : Nat}
    (ζ : ABKCutoff d) (ψ : MeanZeroTestFunction d) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      Integrable (fun y : Vec d => (abkSpatialConvolution ζ ψ r y) ^ (2 : Nat)) (volume : Measure (Vec d)) →
      (∫ y : Vec d, ‖(abkSpatialConvolution ζ ψ r y) ^ (2 : Nat)‖ ∂(volume : Measure (Vec d))) ≤
        C * r ^ d * |r|⁻¹ ^ (2 : Nat) := by
  rcases exists_support_subset_euclideanClosedBall_meanZeroTestFunction ψ with ⟨R, hR, hψs⟩
  rcases abs_abkSpatialConvolution_le_scaled_moment ζ ψ with ⟨L, hL, hpoint⟩
  let J : ℝ := ∫ x : Vec d, euclideanNorm x * |ψ x|
  have hJ : 0 ≤ J := integral_nonneg fun x => mul_nonneg (euclideanNorm_nonneg x) (abs_nonneg _)
  let Cvol : ℝ := (2 * (d : ℝ) * (R + 1)) ^ d
  refine ⟨Cvol * (L * J) ^ (2 : Nat), by positivity, fun r hr hint => ?_⟩
  have hA : 0 ≤ (d : ℝ) * (R + r) := mul_nonneg (Nat.cast_nonneg d) (by linarith)
  have hbasic := integral_norm_sq_le_ball hint (by positivity) hA (hpoint r)
    (support_abkSpatialConvolution_subset_euclideanClosedBall ζ ψ hψs (zero_lt_one.trans_le hr))
  have hvol_le : volume {y : Vec d | euclideanNorm y ≤ (d : ℝ) * (R + r)} ≤ ENNReal.ofReal (Cvol * r ^ d) :=
    (volume_euclideanClosedBall_le hA).trans <| (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (by have : R + r ≤ (R + 1) * r := by nlinarith [mul_nonneg hR (sub_nonneg.mpr hr)]
          nlinarith [Nat.cast_nonneg (α := ℝ) d] : 2 * ((d : ℝ) * (R + r)) ≤ (2 * (d : ℝ) * (R + 1)) * r) d)).trans_eq
      (by dsimp [Cvol]; rw [mul_pow])
  have hvol : ((volume : Measure (Vec d)) {y : Vec d | euclideanNorm y ≤ (d : ℝ) * (R + r)}).toReal ≤ Cvol * r ^ d := by
    simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Cvol * r ^ d)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
  exact hbasic.trans <| (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)).trans_eq (by
    simp only [abs_of_nonneg (zero_le_one.trans hr)]; ring)

/-- The large-scale ABK power count: `r^{-(d+1)} r^d r^{-2} = r^{-3}`. -/
theorem abk_largeScale_power_identity {d : Nat} {r : ℝ} (hr : 0 < r) :
    (r ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : Nat) * r ^ d * (|r|⁻¹) ^ (2 : Nat) = r ^ (-3 : ℝ) := by
  rw [← Real.rpow_mul_natCast hr.le, abs_of_pos hr, ← Real.rpow_neg_one r,
    ← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast r d, ← Real.rpow_add hr, ← Real.rpow_add hr]
  congr 1; ring

/-- The small-scale ABK power count: `r^{-(d+1)} r^{2d} = r^{d-1}`. -/
theorem abk_smallScale_power_identity {d : Nat} {r : ℝ} (hr : 0 < r) :
    (r ^ (-(((d : ℝ) + 1) / 2))) ^ (2 : Nat) * r ^ (2 * d) = r ^ ((d : ℝ) - 1) := by
  rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast r (2 * d), ← Real.rpow_add hr]
  congr 1; push_cast; ring

end GaussianFields

end
