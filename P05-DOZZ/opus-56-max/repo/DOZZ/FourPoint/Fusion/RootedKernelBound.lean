module

public import DOZZ.FourPoint.TaylorTimeIntegration
public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.Statements.FourPoint.GammaHalfMoment
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- On the half-unit disk the remaining insertion at one contributes a bounded factor. -/
theorem fusion_oneRoot_factor_bound (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) (e : ℝ) :
    (‖x - 1‖ ^ e)⁻¹ ≤ 2 ^ |e| := by
  have hd :  1 / 2  ≤ ‖x - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) x
    rw [norm_sub_rev] at h
    norm_num at h
    linarith
  have hu : ‖x - 1‖ ≤ 2 := by
    have h := norm_sub_le x (1 : ℂ)
    norm_num at h
    linarith
  rw [← Real.rpow_neg (by positivity)]
  have h := coulombWeight_rpow_le  (by norm_num)
     (by linarith) hu (-e)
  simp_all

/-- The local rooted kernel is bounded by the sum of the two fused-charge weights. -/
theorem fusion_rootedKernel_local_bound {γ α₁ : ℝ} (α₂ α₃ : ℝ) (hγ : 0 < γ) (hα : γ / 2 ≤ α₁) {y z x : ℂ} (hy : y ≠ 0) (hx : x ≠ 0) (hxu : x ≠ y * z) (hsmall : ‖x‖ ≤ 1 / 2) (hu : ‖y * z‖ ≤ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel (y * z) x) ≤
       2 ^ |γ * α₂| * (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2)  *
        (‖x‖ ^ (-γ * (α₁ + γ / 2)) + ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2))) := by
  have hpx : normPlus x = 1 := max_eq_left (by linarith)
  have hpu : normPlus _ = 1 := max_eq_left hu
  have hd  := norm_pos_iff.mpr (sub_ne_zero.mpr hxu)
  rw [show Real.exp _ = ‖x - y * z‖ ^ (-γ ^ 2) by
      grind [gffKernel, Real.log_one, norm_sub_rev, Real.rpow_def_of_pos]]
  unfold gammaHalfKernel
  rw [hpx, Real.one_rpow, mul_one, Real.rpow_neg hd.le]
  exact (Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (fusion_oneRoot_factor_bound x hsmall _) (by positivity))).trans ((mul_le_mul_of_nonneg_right (show ‖x - z‖ ^ (γ ^ 2 / 2) / (‖x‖ ^ (γ * α₁) * ‖x - y * z‖ ^  γ ^ 2 ) ≤ (1 + 2 / ‖y‖) ^ (γ ^ 2 / 2) * (‖x‖ ^ (-γ * (α₁ + γ / 2)) + ‖x - y * z‖ ^ (-γ * (α₁ + γ / 2))) by
      have h := fusion_mixed_power_bound (γ ^ 2 / 2) (γ * α₁) (norm_pos_iff.mpr hx) (by positivity) (norm_nonneg _) (by positivity) (by positivity) (by nlinarith) (show ‖x - z‖ ≤ (1 + 2 / ‖y‖) * max _ ‖x - y * z‖ by
          have ha : ‖x‖ ≤ max _ ‖x - y * z‖ := le_max_left ..
          have hb : ‖x - y * z‖ ≤ max ‖x‖ _ := le_max_right ..
          have hu : ‖y * z‖ ≤ ‖x‖ + ‖x - y * z‖ := by
            have h := norm_sub_le x (x - y * z)
            grind
          rw [norm_mul] at hu
          have hz : ‖z‖ ≤ 2 / ‖y‖ * max ‖x‖ ‖x - y * z‖ := by
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ (norm_pos_iff.mpr hy)).mpr
            linarith
          grind [norm_sub_le])
      grind) (by positivity)).trans_eq (by ring))

end DOZZ.Proofs
