module
public import GuthMaynard.Improvement.ShortDetectorLocalMass
public import MathCollab.Density.Stronger.Fourth.FourthMoment

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Set MathCollab.Density MathCollab.Density.Stronger
open scoped Interval
namespace GuthMaynard.Improvement

theorem shortTwistedNorm_fourth_le {H : ℝ} (hH : 0 ≤ H) (t : ℝ) :
    (shortTwistedNorm H t)^4 ≤
      16*H^((1:ℝ)/25)*(zetaMomentCriticalNorm t)^4 := by
  have hm := (norm_zetaMollifier_le_cutoff (2*H^((1:ℝ)/100))
    (s := (1/2:ℂ)+(t:ℂ)*Complex.I) (by norm_num)).trans (Nat.floor_le (by positivity))
  have hp : shortTwistedNorm H t ≤ zetaMomentCriticalNorm t*(2*H^((1:ℝ)/100)) := by
    unfold shortTwistedNorm zetaMomentCriticalNorm; rw [norm_mul]
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
      mul_le_mul_of_nonneg_left hm (norm_nonneg (riemannZeta ((1/2:ℂ)+(t:ℂ)*Complex.I)))
  have hh := pow_le_pow_left₀ (show 0 ≤ shortTwistedNorm H t by unfold shortTwistedNorm; positivity) hp 4
  have he : (H^((1:ℝ)/100))^4 = H^((1:ℝ)/25) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hH]; norm_num
  simp only [mul_pow,he] at hh; nlinarith [hh]

theorem short_moment_of_pointwise {K α ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hpt : ∀ H : ℝ, 0 ≤ H → ∀ t : ℝ, (shortTwistedNorm H t)^4 ≤ K*H^α*(zetaMomentCriticalNorm t)^4) :
    ∃ C H0 : ℝ, 0 < C ∧ 2 ≤ H0 ∧ ∀ H : ℝ, H0 ≤ H →
      (∫ t in Icc (H/2) (3*H), (shortTwistedNorm H t)^4) ≤ C*H^(1+α+ε) := by
  obtain ⟨B,Hb,hB,hb⟩ := Fourth.zeta_fourth_dyadic ε hε
  refine ⟨3*K*(B+1)*2^(1+ε),max 2 (2*Hb),by positivity,le_max_left _ _,fun H hH => ?_⟩
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hHb : 2*Hb ≤ H := (le_max_right _ _).trans hH
  have hpos : 0 < H := by linarith
  let f : ℝ → ℝ := fun t => (zetaMomentCriticalNorm t)^4
  have hc : Continuous f := continuous_zetaMomentCriticalNorm.pow 4
  have hbound (x : ℝ) (hx : Hb ≤ x) (hx0 : 0 < x) (hxH : x ≤ 2*H) :
      (∫ t in x..2*x, f t) ≤ (B+1)*(2*H)^(1+ε) :=
    (hb x hx hx0).trans (mul_le_mul (by linarith) (Real.rpow_le_rpow hx0.le hxH (by linarith))
      (by positivity) (by positivity))
  have hs : (∫ t in H/2..4*H, f t) ≤ 3*(B+1)*(2*H)^(1+ε) := by
    have h1 := hbound (H/2) (by linarith) (by positivity) (by linarith)
    have h2 := hbound H (by linarith) hpos (by linarith)
    have h3 := hbound (2*H) (by linarith) (by positivity) le_rfl
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (a := H/2) (b := H)) (hc.intervalIntegrable (μ := volume) (a := H) (b := 2*H))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (a := H/2) (b := 2*H)) (hc.intervalIntegrable (μ := volume) (a := 2*H) (b := 4*H))
    rw [show 2*(H/2) = H by ring] at h1; rw [show 2*(2*H) = 4*H by ring] at h3; linarith
  have hi : (∫ t in Icc (H/2) (3*H),f t) ≤ 3*(B+1)*(2*H)^(1+ε) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : H/2 ≤ 3*H)]
    exact (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => pow_nonneg (norm_nonneg _) _)
      (hc.intervalIntegrable (μ := volume) (a := H/2) (b := 4*H))).trans hs
  calc
    _ ≤ ∫ t in Icc (H/2) (3*H), K*H^α*f t :=
      integral_mono ((shortTwistedNorm_continuous H).pow 4).integrableOn_Icc
        (hc.const_mul _).integrableOn_Icc (hpt H hpos.le)
    _ = (K*H^α)*(∫ t in Icc (H/2) (3*H),f t) := integral_const_mul _ _
    _ ≤ (K*H^α)*(3*(B+1)*(2*H)^(1+ε)) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos.le,
        show (K*H^α)*(3*(B+1)*(2^(1+ε)*H^(1+ε))) = (3*K*(B+1)*2^(1+ε))*(H^α*H^(1+ε)) by ring,
        ← Real.rpow_add hpos]; congr 2; ring

theorem weak_short_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ C H0 : ℝ, 0 < C ∧ 2 ≤ H0 ∧ ∀ H : ℝ, H0 ≤ H →
      (∫ t in Icc (H/2) (3*H), (shortTwistedNorm H t)^4) ≤ C*H^(1+(1:ℝ)/25+ε) :=
  short_moment_of_pointwise (by norm_num) hε (fun _ hH => shortTwistedNorm_fourth_le hH)

end GuthMaynard.Improvement
