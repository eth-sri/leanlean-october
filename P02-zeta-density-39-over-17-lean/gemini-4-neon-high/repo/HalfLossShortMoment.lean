module
public import GuthMaynard.Improvement.WeakShortMoment
public import MathCollab.Density.MollifierBound
public import AdjacentMomentEnvelope

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set MathCollab.Density MathCollab.Density.Stronger
open scoped Interval
namespace GuthMaynard.Improvement

theorem shortTwistedNorm_fourth_half_loss_le {H : ℝ} (hH : 0 ≤ H) (t : ℝ) :
    (shortTwistedNorm H t)^4 ≤
      64*H^((1:ℝ)/50)*(zetaMomentCriticalNorm t)^4 := by
  have hm := norm_zetaMollifier_le_two_sqrt (X:=2*H^((1:ℝ)/100))
    (s:=(1/2:ℂ)+(t:ℂ)*Complex.I) (by positivity) (by norm_num)
  have hp : shortTwistedNorm H t ≤ zetaMomentCriticalNorm t*(2*Real.sqrt (2*H^((1:ℝ)/100))) := by
    unfold shortTwistedNorm zetaMomentCriticalNorm; rw [norm_mul]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      mul_le_mul_of_nonneg_left hm (norm_nonneg (riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)))
  have hh := pow_le_pow_left₀ (show 0 ≤ shortTwistedNorm H t by unfold shortTwistedNorm; positivity) hp 4
  have he : (2*Real.sqrt (2*H^((1:ℝ)/100)))^4=64*H^((1:ℝ)/50) := by
    have hs := Real.sq_sqrt (show 0 ≤ 2*H^((1:ℝ)/100) by positivity)
    calc _ = 16*(Real.sqrt (2*H^((1:ℝ)/100))^2)^2 := by ring
      _ = 16*(2*H^((1:ℝ)/100))^2 := by rw [hs]
      _ = 64*(H^((1:ℝ)/100))^2 := by ring
      _ = _ := by rw [Montgomery.RationalMoment.adjacent_rpow_nat hH]; norm_num
  rw [mul_pow,he] at hh; nlinarith only [hh]

theorem half_loss_short_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C H0 : ℝ, 0 < C ∧ 2 ≤ H0 ∧ ∀ H : ℝ, H0 ≤ H →
      (∫ t in Icc (H/2) (3*H), (shortTwistedNorm H t)^4) ≤ C*H^(1+(1:ℝ)/50+ε) :=
  short_moment_of_pointwise (by norm_num) hε (fun _ hH => shortTwistedNorm_fourth_half_loss_le hH)

end GuthMaynard.Improvement
