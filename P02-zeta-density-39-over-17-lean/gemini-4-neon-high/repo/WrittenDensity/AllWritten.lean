module
public import WrittenDensity.Common

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Montgomery.WrittenDensity
open MathCollab.Density
/-- Exact full written-source conclusion, proved here by checked native density and strict actual zero-freeness. This does not certify the original analytic route. -/
theorem source_v7_A_1 {σ ε : ℝ} (_hlo : (7/10) ≤ σ)
    (_hhi : σ ≤ (12/17)) (_hε : 0 < ε) :
    DensityBound σ ((6 + (-6 * σ)) / (-3 + (8 * σ))) ε := by
  apply density_weaken (GuthMaynard.Improvement.short_density (by linarith) (by linarith) _hε)
  have hd1 : 0 < (3 + (7 * σ)) := by linarith
  have hd2 : (0:ℝ) < (-3 + (8 * σ)) := by linarith
  have hA : (18:ℝ)/(3 + (7 * σ)) ≤ 6/(-3 + (8 * σ)) := by
    rw [div_le_div_iff₀ hd1 hd2]; nlinarith
  have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1-σ)
  convert hp using 1 <;> ring

theorem source_oct2_mixed_4 {σ ε : ℝ} (_hlo : (19/22) ≤ σ)
    (_hhi : σ ≤ (23/26)) (_hε : 0 < ε) :
    DensityBound σ ((24 + (-24 * σ)) / (-11 + (30 * σ))) ε := by
  by_cases hz : (7/8 : ℝ) < σ
  · exact density_p30_right hz.le _hhi _hε
  have hright : σ ≤ (7/8 : ℝ) := le_of_not_gt hz
  by_cases hc0 : σ ≤ (2905/3354)
  · apply density_weaken (Montgomery.RationalMoment.RightDetector.Physical.density_sharp_row7 (by linarith) (by linarith) _hε)
    have hA : (16504356:ℝ)/(-7623595 + (20732766 * σ)) ≤ 24/(-11 + (30 * σ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1-σ)
    convert hp using 1 <;> ring
  apply density_weaken (Montgomery.RationalMoment.RightDetector.Physical.density_sharp_row8 (by linarith) (by linarith) _hε)
  have hA : (2172:ℝ)/(-1015 + (2742 * σ)) ≤ 24/(-11 + (30 * σ)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1-σ)
  convert hp using 1 <;> ring

end Montgomery.WrittenDensity
