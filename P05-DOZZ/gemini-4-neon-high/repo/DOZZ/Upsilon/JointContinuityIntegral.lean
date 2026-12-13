/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Statements.Defs.DualMu
import DOZZ.Upsilon.IntegralBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Joint parameter and argument continuity of the defining Upsilon integral -/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace DOZZ.Proofs

private lemma joint_pointwise_bound {γ₀ γ t W C κ η : ℝ} {z : ℂ}
    (hγ₀ : 0 < γ₀) (hγlo : γ₀ / 2 ≤ γ) (hγhi : γ ≤ γ₀ + 1)
    (hW : ‖(Q γ / 2 : ℂ) - z‖ ≤ W) (hC0 : 0 ≤ C)
    (hC : W ^ 2 * (1 + ((γ₀ + 1) / 4) ^ 2 * Real.exp ((γ₀ + 1) / 4) +
        (2 / γ₀) ^ 2 * Real.exp (2 / γ₀)) + W ^ 3 * Real.exp W ≤ C)
    (hκ : 0 < κ) (hκle : κ ≤ tailConst γ) (hη : 0 < η)
    (hleft : η < z.re) (hright : η < Q γ - z.re) (ht : 0 < t) :
    ‖upsilonLogIntegrand γ z t‖ ≤
      (C * Real.exp 1 + W ^ 2) * Real.exp (-t) + κ⁻¹ * Real.exp (-η * t) := by
  have hγpos : 0 < γ := by linarith
  have hinv : γ⁻¹ ≤ 2 / γ₀ := by
    rw [inv_eq_one_div]
    calc 1 / γ ≤ 1 / (γ₀ / 2) := one_div_le_one_div_of_le (by positivity) hγlo
      _ = 2 / γ₀ := by field_simp [hγ₀.ne']
  by_cases ht1 : t ≤ 1
  · have hsmall : ‖upsilonLogIntegrand γ z t‖ ≤ C := by
      refine (upsilonLogIntegrand_norm_le_small hγpos z ht ht1).trans (le_trans ?_ hC)
      have ha := mul_le_mul (pow_le_pow_left₀ (by positivity) (show γ / 4 ≤ (γ₀ + 1) / 4 by linarith) 2)
        (Real.exp_le_exp.2 (show γ / 4 ≤ (γ₀ + 1) / 4 by linarith)) (Real.exp_pos _).le (by positivity)
      have hb := mul_le_mul (pow_le_pow_left₀ (by positivity) hinv 2)
        (Real.exp_le_exp.2 hinv) (Real.exp_pos _).le (by positivity)
      have hK : 1 + (γ / 4) ^ 2 * Real.exp (γ / 4) + γ⁻¹ ^ 2 * Real.exp γ⁻¹ ≤
          1 + ((γ₀ + 1) / 4) ^ 2 * Real.exp ((γ₀ + 1) / 4) + (2 / γ₀) ^ 2 * Real.exp (2 / γ₀) := by linarith only [ha, hb]
      have hW0 : 0 ≤ W := (norm_nonneg _).trans hW
      have h1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW 2) hK (by positivity) (by positivity)
      have h2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW 3) (Real.exp_le_exp.2 hW) (Real.exp_pos _).le (by positivity)
      linarith only [h1, h2]
    have hexp : 1 ≤ Real.exp 1 * Real.exp (-t) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith only [ht1])
    have hle : C ≤ (C * Real.exp 1 + W ^ 2) * Real.exp (-t) := by
      calc C = C * 1 := (mul_one C).symm
        _ ≤ C * (Real.exp 1 * Real.exp (-t)) := mul_le_mul_of_nonneg_left hexp hC0
        _ = C * Real.exp 1 * Real.exp (-t) := (mul_assoc _ _ _).symm
        _ ≤ (C * Real.exp 1 + W ^ 2) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg W)) (Real.exp_pos _).le
    exact hsmall.trans (hle.trans (le_add_of_nonneg_right (mul_nonneg (inv_pos.2 hκ).le (Real.exp_pos _).le)))
  · have htail := upsilonLogIntegrand_norm_le_tail hγpos z (by linarith only [hη, hleft]) (by linarith only [hη, hright]) (le_of_not_ge ht1)
    have hW2 : ‖(Q γ / 2 : ℂ) - z‖ ^ 2 ≤ C * Real.exp 1 + W ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hW 2
      have := mul_nonneg hC0 (Real.exp_pos (1 : ℝ)).le
      linarith only [‹_ ≤ W ^ 2›, ‹0 ≤ C * Real.exp 1›]
    have hinvκ : (tailConst γ)⁻¹ ≤ κ⁻¹ := (inv_le_inv₀ (tailConst_pos hγpos) hκ).2 hκle
    have habs : |Q γ / 2 - z.re| ≤ Q γ / 2 - η := abs_le.2 ⟨by linarith only [hright], by linarith only [hleft]⟩
    have hexp2 : -(Q γ / 2 - |Q γ / 2 - z.re|) * t ≤ -η * t :=
      mul_le_mul_of_nonneg_right (by linarith only [habs]) ht.le
    refine htail.trans (add_le_add (mul_le_mul_of_nonneg_right hW2 (Real.exp_pos _).le)
      (mul_le_mul hinvκ (Real.exp_le_exp.2 hexp2) (Real.exp_pos _).le (inv_pos.2 hκ).le))

theorem upsilonLog_continuousAt_joint {γ₀ : ℝ} {z₀ : ℂ}
    (hγ₀ : 0 < γ₀) (hz₀ : 0 < z₀.re) (hzQ₀ : z₀.re < Q γ₀) :
    ContinuousAt (Function.uncurry upsilonLog) (γ₀, z₀) := by
  let gap := Q γ₀ - z₀.re
  have hgap : 0 < gap := sub_pos.2 hzQ₀
  have hγ₀ne : γ₀ ≠ 0 := hγ₀.ne'
  have hQcont : ContinuousAt Q γ₀ := by unfold Q; fun_prop (disch := assumption)
  obtain ⟨δQ, hδQ, hQδ⟩ := Metric.continuousAt_iff.1 hQcont (gap / 8) (by positivity)
  let η : ℝ := min (z₀.re / 4) (gap / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let ρz : ℝ := min (z₀.re / 4) (min (gap / 8) 1)
  have hρz : 0 < ρz := lt_min (by positivity) (lt_min (by positivity) one_pos)
  let ε : ℝ := min (δQ / 2) (min (γ₀ / 2) ρz)
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) hρz)
  let W : ℝ := (γ₀ + 1) / 4 + 2 / γ₀ + ‖z₀‖ + 1
  let C : ℝ := W ^ 2 * (1 + ((γ₀ + 1) / 4) ^ 2 * Real.exp ((γ₀ + 1) / 4) +
      (2 / γ₀) ^ 2 * Real.exp (2 / γ₀)) + W ^ 3 * Real.exp W
  let κ : ℝ := ((1 - Real.exp (-2 * (γ₀ / 2 / 4))) / 2) * ((1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2)
  have hκ : 0 < κ := by
    have h1 : 0 < 1 - Real.exp (-2 * (γ₀ / 2 / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
    have h2 : 0 < 1 - Real.exp (-2 * (1 / (γ₀ + 1))) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith [div_pos one_pos (show 0 < γ₀ + 1 by linarith)]))
    exact mul_pos (div_pos h1 two_pos) (div_pos h2 two_pos)
  have hBint : Integrable (fun t => (C * Real.exp 1 + W ^ 2) * Real.exp (-t) + κ⁻¹ * Real.exp (-η * t))
      (volume.restrict (Ioi 0)) :=
    Integrable.add
      (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 0 (b := 1) one_pos).const_mul (C * Real.exp 1 + W ^ 2))
      (by simpa [mul_comm] using (exp_neg_integrableOn_Ioi 0 (b := η) hη).const_mul κ⁻¹)
  have hMeas : ∀ᶠ p : ℝ × ℂ in 𝓝 (γ₀, z₀), AEStronglyMeasurable (fun t => upsilonLogIntegrand p.1 p.2 t) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun p => (upsilonLogIntegrand_aestronglyMeasurable p.1 p.2).restrict
  have hBound : ∀ᶠ p : ℝ × ℂ in 𝓝 (γ₀, z₀), ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖upsilonLogIntegrand p.1 p.2 t‖ ≤ (C * Real.exp 1 + W ^ 2) * Real.exp (-t) + κ⁻¹ * Real.exp (-η * t) := by
    filter_upwards [Metric.ball_mem_nhds (γ₀, z₀) hε] with p hp
    have hpd : max (dist p.1 γ₀) (dist p.2 z₀) < ε := by simpa [Metric.mem_ball, Prod.dist_eq] using hp
    have hγd : |p.1 - γ₀| < ε := by simpa [Real.dist_eq] using (max_lt_iff.1 hpd).1
    have hzd : ‖p.2 - z₀‖ < ε := by simpa [dist_eq_norm] using (max_lt_iff.1 hpd).2
    have hεδ : ε ≤ δQ / 2 := min_le_left _ _
    have hεγ : ε ≤ γ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hερ : ε ≤ ρz := (min_le_right _ _).trans (min_le_right _ _)
    have hρ1 : ρz ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hγlo : γ₀ / 2 ≤ p.1 := by linarith only [(abs_lt.1 hγd).1, hεγ]
    have hγhi : p.1 ≤ γ₀ + 1 := by linarith only [(abs_lt.1 hγd).2, hερ, hρ1]
    have hγpos : 0 < p.1 := by linarith only [hγ₀, hγlo]
    have hinv : p.1⁻¹ ≤ 2 / γ₀ := by
      rw [inv_eq_one_div]
      calc 1 / p.1 ≤ 1 / (γ₀ / 2) := one_div_le_one_div_of_le (by positivity) hγlo
        _ = 2 / γ₀ := by field_simp [hγ₀ne]
    have hW : ‖(Q p.1 / 2 : ℂ) - p.2‖ ≤ W := by
      have hQle : Q p.1 / 2 ≤ (γ₀ + 1) / 4 + 2 / γ₀ := by
        unfold Q; rw [div_eq_mul_inv (2 : ℝ)]; linarith only [hγhi, hinv]
      have hQpos : 0 < Q p.1 := by unfold Q; positivity
      have hnormQ : ‖(Q p.1 / 2 : ℂ)‖ = Q p.1 / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQpos]; norm_num
      have hzN : ‖p.2‖ ≤ ‖z₀‖ + 1 := by
        calc ‖p.2‖ = ‖(p.2 - z₀) + z₀‖ := by congr 1; abel
          _ ≤ ‖p.2 - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith only [hzd, hερ, hρ1]
      calc ‖(Q p.1 / 2 : ℂ) - p.2‖ ≤ ‖(Q p.1 / 2 : ℂ)‖ + ‖p.2‖ := norm_sub_le _ _
        _ ≤ W := by rw [hnormQ]; dsimp only [W]; linarith only [hQle, hzN]
    have hQclose : |Q p.1 - Q γ₀| < gap / 8 := by
      simpa [Real.dist_eq] using hQδ (lt_of_lt_of_le (max_lt_iff.1 hpd).1 (by linarith only [hεδ, hδQ]))
    have hzre : |p.2.re - z₀.re| < ρz := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (p.2 - z₀)).trans_lt (lt_of_lt_of_le hzd hερ)
    have hleft : η < p.2.re := by
      have h1 := (abs_lt.1 hzre).1
      have hηl : η ≤ z₀.re / 4 := min_le_left _ _
      have hρl : ρz ≤ z₀.re / 4 := min_le_left _ _
      linarith only [h1, hηl, hρl, hz₀]
    have hright : η < Q p.1 - p.2.re := by
      have h1 := (abs_lt.1 hQclose).1; have h2 := (abs_lt.1 hzre).2
      have hηr : η ≤ gap / 4 := min_le_right _ _
      have hρg : ρz ≤ gap / 8 := (min_le_right _ _).trans (min_le_left _ _)
      dsimp only [gap] at h1 hηr hρg; linarith only [h1, h2, hηr, hρg, hzQ₀]
    have hκle : κ ≤ tailConst p.1 := by
      have hinv' : 1 / (γ₀ + 1) ≤ 1 / p.1 := one_div_le_one_div_of_le hγpos hγhi
      have he1 : Real.exp (-2 * (p.1 / 4)) ≤ Real.exp (-2 * (γ₀ / 2 / 4)) := Real.exp_le_exp.2 (by linarith only [hγlo])
      have he2 : Real.exp (-2 * (1 / p.1)) ≤ Real.exp (-2 * (1 / (γ₀ + 1))) := Real.exp_le_exp.2 (by linarith only [hinv'])
      have hp2 : 0 ≤ (1 - Real.exp (-2 * (1 / (γ₀ + 1)))) / 2 :=
        by linarith [Real.exp_lt_one_iff.2 (show -2 * (1 / (γ₀ + 1)) < 0 by linarith [div_pos one_pos (show 0 < γ₀ + 1 by linarith)])]
      have hp1 : 0 ≤ (1 - Real.exp (-2 * (p.1 / 4))) / 2 :=
        by linarith [Real.exp_lt_one_iff.2 (show -2 * (p.1 / 4) < 0 by linarith)]
      exact mul_le_mul (by linarith only [he1]) (by linarith only [he2]) hp2 hp1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact joint_pointwise_bound hγ₀ hγlo hγhi hW (by dsimp only [C, W]; positivity) le_rfl hκ hκle hη hleft hright ht
  have hCont : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ContinuousAt (fun p : ℝ × ℂ => upsilonLogIntegrand p.1 p.2 t) (γ₀, z₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hDne : (Real.sinh (t * γ₀ / 4) : ℂ) * (Real.sinh (t / γ₀) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (by positivity)).ne')
        (Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 (div_pos ht hγ₀)).ne')
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hw : ContinuousAt (fun p : ℝ × ℂ => (Q p.1 / 2 : ℂ) - p.2) (γ₀, z₀) := by
      unfold Q; fun_prop (disch := assumption)
    have hD : ContinuousAt (fun p : ℝ × ℂ => (Real.sinh (t * p.1 / 4) : ℂ) * (Real.sinh (t / p.1) : ℂ)) (γ₀, z₀) := by
      fun_prop (disch := assumption)
    exact (((hw.pow 2).mul continuousAt_const).sub
      (((Complex.continuous_sinh.continuousAt.comp (hw.mul continuousAt_const)).pow 2).div hD hDne)).div
      continuousAt_const htC
  exact continuousAt_of_dominated hMeas hBound hBint hCont

end DOZZ.Proofs
