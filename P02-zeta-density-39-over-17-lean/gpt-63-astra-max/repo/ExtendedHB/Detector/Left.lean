module
public import MathCollab.Density.DetectorError
public import MathCollab.Density.Stronger.WeightedCriticalMean

@[expose] public section
noncomputable section
open Complex MeasureTheory MathCollab.Density MathCollab.Density.Stronger
namespace Montgomery.RationalMoment.RightDetector

private theorem gamma_bound {σ : ℝ} (hs : 1/2 < σ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a t : ℝ, -(1/2) ≤ a → a ≤ 1/2-σ →
      ‖Complex.Gamma ((a:ℂ)+t*I)‖ ≤ C/(1+|t|)^A := by
  have hd := sub_pos.mpr hs
  let K : ℝ := (A+1).factorial
  have hK : 0 < K := by unfold K; positivity
  refine ⟨12*(Real.exp 1*K)/(σ-1/2),by positivity,?_⟩
  intro a t ha ha'
  let z := (a:ℂ)+t*I
  have hz : σ-1/2 ≤ ‖z‖ := by
    have h := Complex.abs_re_le_norm z
    rw [show z.re = a by simp [z],abs_of_neg (by linarith : a<0)] at h
    linarith
  have h := GammaBounds.norm_Gamma_positive_strip_le_exp (s := a+1) (t := t) (by linarith) (by linarith)
  rw [show GammaBounds.stripPoint (a+1) t = z+1 by unfold z GammaBounds.stripPoint; push_cast; ring,
    Complex.Gamma_add_one z (norm_pos_iff.mp (hd.trans_le hz)),norm_mul] at h
  have hp := (div_le_iff₀ hK).mp (Real.pow_div_factorial_le_exp (1+|t|) (by positivity) (A+1))
  rw [div_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (‖z‖*‖Complex.Gamma z‖)*(1+|t|)^A := by
      rw [← mul_assoc, mul_comm _ (σ-1/2)]
      gcongr
    _ ≤ 12*(1+|t|)*Real.exp (-|t|)*(1+|t|)^A := by gcongr
    _ = 12*Real.exp (-|t|)*(1+|t|)^(A+1) := by rw [pow_succ]; ring
    _ ≤ 12*Real.exp (-|t|)*(Real.exp (1+|t|)*K) := by gcongr
    _ = _ := by rw [Real.exp_add,Real.exp_neg]; field_simp

set_option maxHeartbeats 1000000 in
theorem left_line {σ : ℝ} (hs : 1/2 < σ) {A : ℕ} (hA : 3 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℂ) (X Y : ℝ), σ ≤ ρ.re → ρ.re ≤ 1 → 0 ≤ X → 0 < Y →
      Integrable (fun t : ℝ => detectorKernel ρ X Y (((1/2-ρ.re:ℝ):ℂ)+t*I)) ∧
      ‖detectorIntegral ρ X Y‖ ≤ C*Real.sqrt X*Y^(1/2-ρ.re)*weightedCriticalMean A ρ.im := by
  obtain ⟨C,hC,hg⟩ := gamma_bound hs A
  refine ⟨2*C,by positivity,?_⟩
  intro ρ X Y h h' hx hy
  let a := 1/2-ρ.re
  let z := fun t : ℝ => (a:ℂ)+t*I
  let F := fun t => detectorKernel ρ X Y (z t)
  let B := 2*C*Real.sqrt X*Y^a
  have he (t) : ρ+z t = (1/2:ℂ)+((ρ.im+t:ℝ):ℂ)*I := by apply Complex.ext <;> simp [z,a]
  have hc : Continuous F := by
    unfold F detectorKernel
    refine (((Continuous.cpow continuous_const (by unfold z; fun_prop)
      (fun _ => Or.inl (by simpa using hy))).mul ?_).mul ?_).mul ?_
    · apply continuous_iff_continuousAt.mpr; intro t
      apply (Complex.continuousAt_Gamma _ ?_).comp (by unfold z; fun_prop)
      intro n hn
      have h1 := congrArg Complex.re hn
      simp [z,a] at h1
      rcases n with _ | n <;> norm_num at h1 <;> linarith
    · apply continuous_iff_continuousAt.mpr; intro t
      exact (differentiableAt_zetaMollifier X _).continuousAt.comp (by unfold z; fun_prop)
    · apply continuous_iff_continuousAt.mpr; intro t
      apply (differentiableAt_riemannZeta ?_).continuousAt.comp (by unfold z; fun_prop)
      rw [he]; intro hh; have := congrArg Complex.re hh; norm_num at this
  have hb (t : ℝ) : ‖F t‖ ≤ B*(‖riemannZeta ((1/2:ℂ)+((ρ.im+t:ℝ):ℂ)*I)‖/(1+|t|)^A) := by
    have hm := norm_zetaMollifier_le_two_sqrt (s := ρ+z t) hx (by rw [he]; norm_num)
    have hΓ : ‖Complex.Gamma (z t)‖ ≤ C/(1+|t|)^A := hg a t (by unfold a; linarith) (by unfold a; linarith)
    unfold F detectorKernel
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy,show (z t).re = a by simp [z]]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hΓ (by positivity)) hm (norm_nonneg _) (by positivity)) (norm_nonneg _)) ?_
    rw [he]; unfold B; exact le_of_eq (by ring)
  have hw := (integrable_weightedCriticalMean A hA ρ.im).const_mul B
  refine ⟨hw.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hb),?_⟩
  rw [detectorIntegral,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
  simpa only [integral_const_mul] using! norm_integral_le_of_norm_le hw (Filter.Eventually.of_forall hb)

end Montgomery.RationalMoment.RightDetector
