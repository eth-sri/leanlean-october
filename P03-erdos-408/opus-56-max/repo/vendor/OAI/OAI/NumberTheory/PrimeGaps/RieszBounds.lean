module

public import OAI.NumberTheory.PrimeGaps.PrincipalGrowth

@[expose] public section

namespace OAI.LargePrimeGaps

open Complex Filter

noncomputable def logRiesz (f) (s : ℂ)  := -deriv f s / f s /(s*(s+1))

lemma near_line_denominator {z w : ℂ} {r } (hz : 1 ≤  z.re) (hr : r ≤ 1/4)
    (hw : w∈Metric.closedBall z r) :
    w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖ := by
  have hd : ‖w-z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (z-w)
  rw [Complex.sub_re,norm_sub_rev] at hre
  have hwre : 3/4 ≤ w.re := by linarith
  have hna : 3/4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  have hnb : 3/4 ≤ ‖w+1‖ := by
    have h := Complex.re_le_norm (w+1)
    simp only [Complex.add_re,Complex.one_re] at h
    linarith
  have ha : |z.im| ≤ ‖w‖+r := by
    have ht := norm_add_le (z-w) w
    rw [sub_add_cancel,norm_sub_rev] at ht
    linarith [Complex.abs_im_le_norm z]
  have hb : |z.im| ≤ ‖w+1‖+r := by
    have ht := norm_add_le (z-w) (w+1)
    rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
    have hi := Complex.abs_im_le_norm (z+1)
    simp only [Complex.add_im,Complex.one_im,add_zero] at hi
    linarith
  refine ⟨by
      intro h
      simp [h] at hwre
      norm_num at hwre,by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith,?_⟩
  have hp := mul_le_mul (by linarith) (show |z.im|+2 ≤ 4*‖w+1‖ by linarith) (by positivity : 0 ≤ |z.im|+2) (by positivity : 0 ≤ 4*‖w‖)
  nlinarith

lemma logRiesz_power_bound {f } {z } {P W c K d } (n)
    (hP : 1 ≤ P) (hW : 0 < W) (hc : 0 < c) (hK : 0 < K) (hd : 0 < d)
    (hd1 : d ≤ 1/4) (hKd : K*d ≤ c/2) (hz : 1 ≤ z.re)
    (hf : ∀ w∈Metric.closedBall z (d/P^2), AnalyticAt ℂ f w)
    (hb : ∀ w∈Metric.closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
    (hl : c*W/P ≤ ‖f z‖) :
    ‖iteratedDeriv n (logRiesz f) z‖ ≤
      n.factorial *(32*K/c)/d^n *P^(2*n+2)/(|z.im|+2)^2 := by
  have hP0 : 0 < P := by linarith
  have hh := by
      have hr : 0 < d / P ^ 2 := (by positivity)
      have hr1 : d / P ^ 2 ≤ 1/4 := (by apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1)
      have hm : 0 < c * W / P := (by positivity)
      have hM : 0 ≤ K * W * P := (by positivity)
      have hMr : K * W * P *(d / P ^ 2) ≤ c * W / P /2 := (by
            calc
              _ = K*d *W/P := by field_simp
              _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hW.le) hP0.le
              _ = _ := by ring)
      have hh := show (∀ w∈Metric.closedBall z (d / P ^ 2),f w≠0) ∧ DiffContOnCl ℂ (logRiesz f) (Metric.ball z (d / P ^ 2)) ∧ ∀ w∈Metric.closedBall z (d / P ^ 2),‖logRiesz f w‖ ≤ 32*(K * W * P)/(c * W / P) /(|z.im|+2)^2 by
          have hlo (w : ℂ) (hw : w∈Metric.closedBall z (d / P ^ 2)) : c * W / P /2 ≤ ‖f w‖ := by
            have hd := Convex.norm_image_sub_le_of_norm_deriv_le
              (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z (d / P ^ 2)) hw (Metric.mem_closedBall_self hr.le)
            have ht := norm_add_le (f z-f w) (f w)
            rw [sub_add_cancel] at ht
            linarith [hd.trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hw) hM)]
          have hne (w : ℂ) (hw : w∈Metric.closedBall z (d / P ^ 2)) : f w≠0 := norm_pos_iff.mp ((by positivity : 0 < c * W / P /2).trans_le (hlo w hw))
          refine ⟨hne,?_,?_⟩
          · apply DifferentiableOn.diffContOnCl
            rw [closure_ball _ hr.ne']
            intro w hw
            obtain ⟨hw0,hw1,_⟩ := near_line_denominator hz hr1 hw
            exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
              (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
          · intro w hw
            obtain ⟨hw0,hw1,hden⟩ := near_line_denominator hz hr1 hw
            simp only [logRiesz,norm_div,norm_neg,norm_mul]
            calc
              _ = ‖deriv f w‖/‖f w‖ *(1/(‖w‖*‖w+1‖)) := by ring
              _  ≤  _ := mul_le_mul (show ‖deriv f w‖/‖f w‖ ≤ 2*(K * W * P)/(c * W / P) by
                  apply (div_le_div₀ hM (hb w hw) (by positivity : 0 < c * W / P /2) (hlo w hw)).trans_eq
                  ring) (show 1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2 by
                  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
                  nlinarith) (by positivity) (by positivity)
              _ = _ := by ring
      exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
        (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
  apply hh.trans_eq
  rw [div_pow,pow_add,pow_mul]
  field_simp

lemma near_strip_geometry {σ t d P η : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2)
    (hP : 1 ≤ P) (hd : 0 ≤ d) (hd1 : d ≤ 1/4) (hdη : d ≤ η/4)
    {w } (hw : w∈Metric.closedBall (σ +I*t) (d/P^2)) :
    1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2) := by
  have hr : d/P^2 ≤ d := div_le_self hd (one_le_pow₀ hP)
  have hdist : ‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2 := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hre := Complex.re_le_norm (σ+I*t -w)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
  have hnorm := norm_add_le (w-(σ+I*t)) (σ+I*t)
  rw [sub_add_cancel] at hnorm
  have hnz := Complex.norm_le_abs_re_add_abs_im (σ+I*t)
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith : 0 ≤ σ)] at hnz
  grind
