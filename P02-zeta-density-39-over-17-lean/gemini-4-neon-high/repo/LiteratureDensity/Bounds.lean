module
public import WrittenDensity.Common

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace Montgomery.LiteratureDensity
open MathCollab.Density Montgomery.WrittenDensity

private lemma weaken_frac {σ ε a b c d : ℝ}
    (h : DensityBound σ (a * (1 - σ) / b) ε)
    (hb : 0 < b) (hd : 0 < d) (hσ1 : σ ≤ 1) (hcross : a * d ≤ c * b) :
    DensityBound σ ((c + (-c * σ)) / d) ε := by
  apply density_weaken h
  have hA : a / b ≤ c / d := (div_le_div_iff₀ hb hd).2 hcross
  have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ)
  convert hp using 1 <;> ring

theorem source_extra_baseline_tty_1 {σ ε : ℝ} (_hlo : (1/2) ≤ σ)
    (_hhi : σ ≤ (7/10)) (_hε : 0 < ε) :
    DensityBound σ ((-3 + (3 * σ)) / (-2 + σ)) ε := by
  by_cases hc0 : σ ≤ (9/13)
  · apply density_weaken (GuthMaynard.Improvement.ingham_lower_density σ (by linarith) (by linarith) ε _hε)
    apply le_of_eq; field_simp [show (2 - σ : ℝ) ≠ 0 by linarith, show (-2 + σ : ℝ) ≠ 0 by linarith]; ring
  · apply density_weaken (GuthMaynard.Improvement.short_density (by linarith) (by linarith) _hε)
    have hA : (18:ℝ)/(7*σ + 3) ≤ 3/(2 - σ) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ)
    have hrew : 3 / (2 - σ) * (1 - σ) = (-3 + 3 * σ) / (-2 + σ) := by
      field_simp [show (2 - σ : ℝ) ≠ 0 by linarith, show (-2 + σ : ℝ) ≠ 0 by linarith]; ring
    linarith [show 18 * (1 - σ) / (7 * σ + 3) = 18 / (7 * σ + 3) * (1 - σ) by ring]

theorem source_extra_baseline_tty_2 {σ ε : ℝ} (_hlo : (7/10) ≤ σ)
    (_hhi : σ < (19/25)) (_hε : 0 < ε) :
    DensityBound σ ((15 + (-15 * σ)) / (3 + (5 * σ))) ε := by
  by_cases hc0 : σ ≤ (12/17)
  · exact weaken_frac (GuthMaynard.Improvement.short_density (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) (by linarith) (by nlinarith)
  by_cases hc1 : σ ≤ (5/7)
  · exact weaken_frac (Montgomery.RationalMoment.two_term_density_first (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) (by linarith) (by nlinarith)
  by_cases hc2 : σ ≤ (113/153)
  · exact weaken_frac (Montgomery.RationalMoment.adjacent_density_second (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) (by linarith) (by nlinarith)
  by_cases hc3 : σ ≤ (3/4)
  · exact weaken_frac (Montgomery.RationalMoment.third_density_segment (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) (by linarith) (by nlinarith)
  exact weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_tty_3 {σ ε : ℝ} (_hlo : (19/25) ≤ σ)
    (_hhi : σ < (127/167)) (_hε : 0 < ε) :
    DensityBound σ ((9 + (-9 * σ)) / (-2 + (8 * σ))) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_tty_4 {σ ε : ℝ} (_hlo : (127/167) ≤ σ)
    (_hhi : σ < (13/17)) (_hε : 0 < ε) :
    DensityBound σ ((15 + (-15 * σ)) / (-3 + (13 * σ))) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_tty_5 {σ ε : ℝ} (_hlo : (13/17) ≤ σ)
    (_hhi : σ < (17/22)) (_hε : 0 < ε) :
    DensityBound σ ((6 + (-6 * σ)) / (-1 + (5 * σ))) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_tty_6 {σ ε : ℝ} (_hlo : (17/22) ≤ σ)
    (_hhi : σ < (41/53)) (_hε : 0 < ε) :
    DensityBound σ ((2 + (-2 * σ)) / (-6 + (9 * σ))) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_tty_7 {σ ε : ℝ} (_hlo : (41/53) ≤ σ)
    (_hhi : σ < (7/9)) (_hε : 0 < ε) :
    DensityBound σ ((9 + (-9 * σ)) / (-1 + (7 * σ))) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_tty_8 {σ ε : ℝ} (_hlo : (7/9) ≤ σ)
    (_hhi : σ < (1867/2347)) (_hε : 0 < ε) :
    DensityBound σ ((9 + (-9 * σ)) / (-8 + (16 * σ))) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) (by linarith) (by nlinarith)

theorem source_extra_baseline_kerr6 {σ ε : ℝ} (_hlo : (23/29) ≤ σ)
    (_hhi : σ ≤ 1) (_hε : 0 < ε) :
    DensityBound σ ((3 + (-3 * σ)) / (2 * σ)) ε :=
  weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
    (by linarith) (by linarith) _hhi (by nlinarith)

theorem source_extra_baseline_full_hb {σ ε : ℝ} (_hlo : (7/10) < σ)
    (_hhi : σ ≤ 1) (_hε : 0 < ε) :
    DensityBound σ ((3 + (-3 * σ)) / (-7 + (10 * σ))) ε := by
  by_cases hc0 : σ ≤ (12/17)
  · exact weaken_frac (GuthMaynard.Improvement.short_density (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) _hhi (by nlinarith)
  by_cases hc1 : σ ≤ (5/7)
  · exact weaken_frac (Montgomery.RationalMoment.two_term_density_first (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) _hhi (by nlinarith)
  by_cases hc2 : σ ≤ (113/153)
  · exact weaken_frac (Montgomery.RationalMoment.adjacent_density_second (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) _hhi (by nlinarith)
  by_cases hc3 : σ ≤ (3/4)
  · exact weaken_frac (Montgomery.RationalMoment.third_density_segment (by linarith) (by linarith) _hε)
      (by linarith) (by linarith) _hhi (by nlinarith)
  by_cases hc4 : σ ≤ (7/8)
  · exact weaken_frac (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) _hε)
      (by linarith) (by linarith) _hhi (by nlinarith)
  by_cases hc5 : σ ≤ (23/26)
  · apply density_weaken (density_p30_right (by linarith) hc5 _hε)
    have hA : (24 : ℝ) / (-11 + 30 * σ) ≤ 3 / (-7 + 10 * σ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ)
    convert hp using 1 <;> ring
  by_cases hc6 : σ < (17/19)
  · apply density_weaken (density_p31_full (by linarith) _hhi _hε)
    have hA : (6 : ℝ) / (3 + σ) ≤ 3 / (-7 + 10 * σ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ)
    convert hp using 1 <;> ring
  by_cases hc7 : σ < 1
  · exact density_weaken (density_p10_right (by linarith) hc7 _hε) (le_of_eq (by ring))
  refine ⟨1, one_pos, fun T hT => ?_⟩
  rw [zetaDensityCount_eq_zero_of_one_le (by linarith) T, Nat.cast_zero]
  positivity

end Montgomery.LiteratureDensity
