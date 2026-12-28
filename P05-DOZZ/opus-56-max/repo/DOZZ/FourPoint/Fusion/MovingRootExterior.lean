module

public import DOZZ.FourPoint.Reflected.InverseIncrementIntegrable
public import DOZZ.FourPoint.Fusion.MovingRootFiniteness
import DOZZ.GMC.Construction.RootedMeasureKernel
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.GammaHalfMoment

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The rooting density as a product of distance powers away from the diagonal. -/
theorem fusion_rootDensity_formula (γ : ℝ) {u x : ℂ} (hxu : x ≠ u) :
    Real.exp (γ ^ 2 * gffKernel u x) =
      normPlus u ^  γ ^ 2  * normPlus x ^  γ ^ 2  * ‖x - u‖ ^ (-γ ^ 2) := by
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..) : 0 < normPlus u), Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..) : 0 < normPlus x), Real.rpow_def_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxu)),
    ← Real.exp_add, ← Real.exp_add, gffKernel, norm_sub_rev]
  ring_nf

/-- The distance powers are bounded by the fused zero-root power away from a collision. -/
theorem fusion_exterior_power_bound {a b c : ℝ} (k : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hk : 0 ≤ k) (hca : c ≤ 2 * a) (hab : a / 2 ≤ b) :
    c ^ k * b ^ (-(2 * k)) ≤ 2 ^ (3 * k) * a ^ (-k) := (mul_le_mul (Real.rpow_le_rpow hc hca hk) (Real.rpow_le_rpow_of_nonpos (by positivity) hab (by linarith)) (by positivity) (by positivity)).trans_eq (by
                                                               rw [Real.mul_rpow (by positivity) ha.le,
                                                                 Real.div_rpow ha.le (by positivity),
                                                                 Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
                                                               calc
                                                                 _ =  (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)  * (a ^ k * a ^ (-(2 * k))) := by ring
                                                                 _ = (2 : ℝ) ^ (k + 2 * k) * a ^ (k + -(2 * k)) := by
                                                                   grind [Real.rpow_add]
                                                                 _ = _ := by ring_nf)

/-- Moving rooted kernels are dominated by the limiting kernel outside a fixed disk. -/
theorem fusion_rootedKernel_exterior_bound (γ α₁ α₂ α₃ : ℝ) (z : ℂ) {u x : ℂ} (hx : x ≠ 0) (hz : ‖z‖ ≤ ‖x‖) (hu : ‖u‖ ≤ ‖x‖ / 2) (hu1 : ‖u‖ ≤ 1) :
    gammaHalfKernel γ α₁ α₂ α₃ z x * Real.exp (γ ^ 2 * gffKernel u x) ≤
      2 ^ (3 * (γ ^ 2 / 2)) *
        (gammaHalfKernel γ α₁ α₂ α₃ 0 x * Real.exp (γ ^ 2 * gffKernel 0 x)) := by
  have ha  := norm_pos_iff.mpr hx
  have hxu : x ≠ u := by
    grind
  have hm := fusion_exterior_power_bound (γ ^ 2 / 2) ha (norm_pos_iff.mpr (sub_ne_zero.mpr hxu)) (norm_nonneg _) (by positivity) (by
      have h := norm_sub_le x z
      linarith) (by
      grind [norm_sub_norm_le])
  have hp : 0 < normPlus x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hpx : normPlus u = 1 := max_eq_left hu1
  rw [fusion_rootDensity_formula γ hxu, hpx, Real.one_rpow, one_mul,
    fusion_rootDensity_formula γ hx]
  simp only [normPlus, norm_zero, max_eq_left zero_le_one, Real.one_rpow, one_mul,
    gammaHalfKernel, sub_zero]
  rw [show -(2 * (γ ^ 2 / 2)) = -γ ^ 2 by ring] at hm
  have hf : 0 ≤ normPlus x ^ (γ * (α₁ + α₂ + α₃ - γ / 2)) * normPlus x ^  γ ^ 2  /
      (‖x‖ ^ (γ * α₁) * ‖x - 1‖ ^ (γ * α₂)) := by positivity
  have h := mul_le_mul_of_nonneg_right hm hf
  rw [(show ‖x‖ ^ (γ ^ 2 / 2) * ‖x‖ ^ (-γ ^ 2) = ‖x‖ ^ (-(γ ^ 2 / 2)) by
rw [← Real.rpow_add ha]
ring_nf).symm] at h
  unfold normPlus at h
  grind

end DOZZ.Proofs
