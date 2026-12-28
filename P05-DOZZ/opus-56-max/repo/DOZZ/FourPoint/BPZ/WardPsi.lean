module

public import DOZZ.FourPoint.BPZ.WardPsiPath
import DOZZ.FourPoint.BPZ.WardDeroot
import DOZZ.FourPoint.BPZ.WardPsiKernel
public import DOZZ.FourPoint.RetainedAnnuliJoint
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.GMC.FieldGaussianCommonScalar

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem bpz_ratio_lipschitz' {a b c L δ ε ε' η : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h1 : |Real.log a - Real.log c| ≤ L * ε) (h2 : |Real.log b - Real.log c| ≤ L * ε')
    (h3 : |Real.log a - Real.log b| ≤ L * η) (hε : ε ≤ δ) (hε' : ε' ≤ δ) :
    |a - b| ≤ L * Real.exp (L * δ) * c * η := by
  have h := bpz_abs_exp_sub_exp_le (Real.log a) (Real.log b)
  rw [Real.exp_log ha, Real.exp_log hb] at h
  have hmax : Real.exp (max (Real.log a) (Real.log b)) ≤ Real.exp (L * δ) * c := by
    rw [← Real.exp_log hc, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    apply max_le
    · have := le_abs_self (Real.log a - Real.log c)
      nlinarith
    · have := le_abs_self (Real.log b - Real.log c)
      nlinarith
  exact (h.trans (mul_le_mul hmax h3 (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem bpz_ratio_lower' {a c L δ ε : ℝ} (hL : 0 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (h1 : |Real.log a - Real.log c| ≤ L * ε) (hε : ε ≤ δ) : Real.exp (-(L * δ)) * c ≤ a := by
  rw [← Real.exp_log ha, ← Real.exp_log hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := neg_abs_le (Real.log a - Real.log c)
  nlinarith

section Ratio

variable {γ r δ : ℝ} {ρ : ℂ → ℝ} {x₀ : ℂ}

/-- The common log-Lipschitz constant of the two kernels on a separated ball. -/
def bpzKernelLip (γ r δ : ℝ) : ℝ := max (γ ^ 2 * Real.exp r) (γ ^ 2 / δ)

theorem bpzKernelLip_nonneg : 0 ≤ bpzKernelLip γ r δ :=
  le_max_of_le_left (by positivity)

theorem bpz_sep_ball (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖) {x : ℂ}
    (hx : x ∈ Metric.ball x₀ δ) {y : ℂ} (hy : ρ y < 1) : δ ≤ ‖x - y‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 := hsep y hy
  have h2 := norm_sub_norm_le (x₀ - y) (x₀ - x)
  rw [show x₀ - y - (x₀ - x) = x - y by ring, norm_sub_rev x₀ x] at h2
  linarith

/-- The cutoff kernel's log-Lipschitz bound with the common constant. -/
theorem bpz_cut_log_le (x x' y : ℂ) :
    |Real.log (bpzCutRootKernel γ r x y) - Real.log (bpzCutRootKernel γ r x' y)| ≤
      bpzKernelLip γ r δ * ‖x - x'‖ :=
  (show |Real.log _ - Real.log (bpzCutRootKernel γ r x' y)| ≤ γ ^ 2 * Real.exp r * ‖x - x'‖ by
      unfold bpzCutRootKernel
      rw [Real.log_exp, Real.log_exp]
      have h := abs_bpzLam_sub_le (w := x - y) r (x' - y)
      rw [show x - y - (x' - y) = x - x' by ring] at h
      rw [show γ ^ 2 * (bpzLam .. + bpzPin ..) - γ ^ 2 * (bpzLam .. + bpzPin ..) =
        γ ^ 2 * (bpzLam .. - bpzLam r (x' - y)) by ring, abs_mul,
        abs_of_nonneg (sq_nonneg γ), mul_assoc]
      gcongr).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The limit kernel's log-Lipschitz bound with the common constant on a separated ball. -/
theorem bpz_lim_log_le (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) {x x' y : ℂ}
    (hxy : δ ≤ ‖x - y‖) (hxy' : δ ≤ ‖x' - y‖) :
    |Real.log (bpzLimRootKernel γ r x y) - Real.log (bpzLimRootKernel γ r x' y)| ≤
      bpzKernelLip γ r δ * ‖x - x'‖ :=
  (show |Real.log (bpzLimRootKernel γ r x y) - Real.log (bpzLimRootKernel γ r x' y)| ≤ γ ^ 2 / δ * ‖x - x'‖ by
      unfold bpzLimRootKernel
      rw [Real.log_exp, Real.log_exp, bpzTruncLog_eq_of_le r (by linarith),
        bpzTruncLog_eq_of_le r (by linarith), show γ ^ 2 * (-Real.log _ + Real.log _) -
          γ ^ 2 * (-Real.log _ + Real.log _) =
          -(γ ^ 2 * (Real.log _ - Real.log ‖x' - y‖)) by ring, abs_neg, abs_mul,
        abs_of_nonneg (sq_nonneg γ)]
      calc _ ≤ γ ^ 2 * (‖x - x'‖ / δ) := by
            gcongr
            exact (CirclePotential.abs_log_sub_log_le hδ hxy hxy').trans (div_le_div_of_nonneg_right (by
                have := abs_norm_sub_norm_le (x - y) (x' - y)
                simp_all) hδ.le)
        _ = _ := by ring).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Ratio

section Integrated

variable {γ r δ : ℝ} {ρ k₁ k₂ : ℂ → ℝ} {m₁ m₂ : Measure ℂ} {x₀ : ℂ}

theorem integrable_bpz_cut_part (hρm : Measurable ρ) (hk₁ : Measurable k₁) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hk₁0 : ∀ y, 0 ≤ k₁ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁) (x : ℂ) :
    Integrable (fun y => ρ y * k₁ y * bpzCutRootKernel γ r x y) m₁ := by
  refine (hI₁.mul_const (Real.exp (γ ^ 2 * r))).mono'
    ((hρm.mul hk₁).mul (continuous_bpzCutRootKernel_snd ..).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hw  := mul_nonneg (hρ0 y) (hk₁0 y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (bpzCutRootKernel_pos ..).le)]
  exact (mul_le_mul_of_nonneg_left (bpzCutRootKernel_le ..) hw).trans_eq (by ring)

theorem integrable_bpz_lim_part (hρm : Measurable ρ) (hk₂ : Measurable k₂) (hρ1 : ∀ y, ρ y ≤ 1)
    (hk₂0 : ∀ y, 0 ≤ k₂ y) (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    {x : ℂ} (hx : x ∈ Metric.ball x₀ δ) :
    Integrable (fun y => (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y) m₂ := by
  refine (hI₂.mul_const ((1 + (1 + (‖x₀‖ + δ)) / δ) ^  γ ^ 2 )).mono'
    (((measurable_const.sub hρm).mul hk₂).mul
      (continuous_bpzLimRootKernel_snd ..).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hw : 0 ≤ (1 - ρ y) * _ := mul_nonneg (by grind) (hk₂0 y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (bpzLimRootKernel_pos ..).le)]
  rcases lt_or_eq_of_le (hρ1 y) with hy | hy
  · exact mul_le_mul_of_nonneg_left (bpzLimRootKernel_le γ r _ _ hδ hδr (by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have := norm_le_norm_add_norm_sub' x x₀
        linarith) (bpz_sep_ball hsep hx hy)) hw
  simp_all

/-- Two-sided comparison and Lipschitz bound of the rooted mixed mass on a separated ball. -/
theorem bpzRootedMixedReal_ratio (hρm : Measurable ρ) (hk₁ : Measurable k₁)
    (hk₂ : Measurable k₂) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∀ y, ρ y ≤ 1) (hk₁0 : ∀ y, 0 ≤ k₁ y)
    (hk₂0 : ∀ y, 0 ≤ k₂ y)
    (hI₁ : Integrable (fun y => ρ y * k₁ y * Real.exp (γ ^ 2 * bpzPin r y)) m₁)
    (hI₂ : Integrable (fun y => (1 - ρ y) * k₂ y) m₂)
    (hδ : 0 < δ) (hδr : Real.exp (-r) ≤ δ) (hsep : ∀ y, ρ y < 1 → 2 * δ ≤ ‖x₀ - y‖)
    {x x' : ℂ} (hx : x ∈ Metric.ball x₀ δ) (hx' : x' ∈ Metric.ball x₀ δ) :
    Real.exp (-(bpzKernelLip γ r δ * δ)) * bpzRootedMixedReal γ r ρ k₁ k₂ x₀ m₁ m₂ ≤
        bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ ∧
      |bpzRootedMixedReal γ r ρ k₁ k₂ x m₁ m₂ - bpzRootedMixedReal γ r ρ k₁ k₂ x' m₁ m₂| ≤
        bpzKernelLip γ r δ * Real.exp (bpzKernelLip γ r δ * δ) *
          bpzRootedMixedReal γ r ρ k₁ k₂ x₀ m₁ m₂ * ‖x - x'‖ := by
  set L := bpzKernelLip .. with hLdef
  have hL : 0 ≤ L := bpzKernelLip_nonneg
  have hx0 : x₀ ∈ _ := Metric.mem_ball_self hδ
  have hdx : ‖x - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le
  have hdx' : ‖x' - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx').le
  have hc :=  integrable_bpz_cut_part hρm hk₁ hρ0 hk₁0 hI₁ (r := r) (γ := γ) 
  have hl w (hw : w ∈ Metric.ball x₀ δ) := integrable_bpz_lim_part (γ := γ) hρm hk₂ hρ1 hk₂0 hI₂ hδ hδr hsep hw
  -- pointwise bounds
  have hcut_lip y : |ρ y * k₁ y * bpzCutRootKernel γ r x y -
      ρ y * k₁ y * bpzCutRootKernel γ r x' y| ≤
        L * Real.exp (L * δ) * (ρ y * k₁ y * bpzCutRootKernel γ r x₀ y) * ‖x - x'‖ := by
    have h := bpz_ratio_lipschitz' hL (bpzCutRootKernel_pos γ r x y)
      (bpzCutRootKernel_pos ..) (bpzCutRootKernel_pos ..)
      (bpz_cut_log_le  ..) (bpz_cut_log_le  ..)
      (bpz_cut_log_le  ..) hdx hdx'
    have hw  := mul_nonneg (hρ0 y) (hk₁0 y)
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    nlinarith
  have hlim_lip y : |(1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y -
      (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x' y| ≤
        L * Real.exp (L * δ) * ((1 - ρ y) * k₂ y * bpzLimRootKernel γ r x₀ y) * ‖x - x'‖ := by
    rcases lt_or_eq_of_le (hρ1 y) with hy | hy
    · have h := bpz_ratio_lipschitz' hL (bpzLimRootKernel_pos γ r x y)
        (bpzLimRootKernel_pos γ r x' y) (bpzLimRootKernel_pos γ r x₀ y)
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx hy) (bpz_sep_ball hsep hx0 hy))
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx' hy) (bpz_sep_ball hsep hx0 hy))
        (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx hy) (bpz_sep_ball hsep hx' hy)) hdx hdx'
      have hw : 0 ≤ (1 - ρ y) * _ := mul_nonneg (by linarith) (hk₂0 y)
      rw [← mul_sub, abs_mul, abs_of_nonneg hw]
      nlinarith
    simp_all
  constructor
  · unfold bpzRootedMixedReal
    rw [mul_add, ← integral_const_mul, ← integral_const_mul]
    exact add_le_add (integral_mono (by fun_prop) (hc x) (by
        intro y
        linarith only [mul_le_mul_of_nonneg_left (bpz_ratio_lower' hL (bpzCutRootKernel_pos γ r x y) (bpzCutRootKernel_pos ..)
                                          (bpz_cut_log_le  ..) hdx) (mul_nonneg (hρ0 y) (hk₁0 y))]))
      (integral_mono (by fun_prop) (by fun_prop) (by
        intro y
        rcases lt_or_eq_of_le (hρ1 y) with hy | hy
        · linarith only [mul_le_mul_of_nonneg_left (bpz_ratio_lower' hL (bpzLimRootKernel_pos γ r x y)
                                            (bpzLimRootKernel_pos γ r x₀ y)
                                            (bpz_lim_log_le hδ hδr (bpz_sep_ball hsep hx hy) (bpz_sep_ball hsep hx0 hy)) hdx) (mul_nonneg (by linarith) (hk₂0 y) : 0 ≤ (1 - ρ y) * k₂ y)]
        simp_all))
  · unfold bpzRootedMixedReal
    rw [show ∀ a b c d : ℝ, a + b - (c + d) =  a - c  + (b - d) by grind,
      ← integral_sub (hc x) (hc x'), ← integral_sub (by fun_prop) (by fun_prop)]
    calc |∫ y,  ρ y * k₁ y * bpzCutRootKernel γ r x y - ρ y * k₁ y * bpzCutRootKernel γ r x' y 
          ∂m₁ + ∫ y,  (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x y -
            (1 - ρ y) * k₂ y * bpzLimRootKernel γ r x' y  ∂m₂| ≤ ∫ y, L * Real.exp (L * δ) * (ρ y * k₁ y * bpzCutRootKernel γ r x₀ y) * ‖x - x'‖ ∂m₁ +
          ∫ y, L * Real.exp (L * δ) * ((1 - ρ y) * k₂ y * bpzLimRootKernel γ r x₀ y) *
            ‖x - x'‖ ∂m₂ := (abs_add_le _ _).trans (by
            gcongr
            · exact (abs_integral_le_integral_abs).trans (integral_mono (by fun_prop)
                (by fun_prop) hcut_lip)
            · exact (abs_integral_le_integral_abs).trans (integral_mono
                (by fun_prop) (by fun_prop) hlim_lip))
      _ = _ := by
          rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul]
          ring

end Integrated

/-- Mean value bound for negative powers. -/
theorem bpz_abs_rpow_neg_sub_le {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 0 ≤ q) :
    |a ^ (-q) - b ^ (-q)| ≤ q *  min a b  ^ (-q - 1) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · grind
  rw [min_eq_left hab]
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope _
    _ h (fun t ht => (Real.continuousAt_rpow_const t (-q) (Or.inl (lt_of_lt_of_le ha ht.1).ne')
                                      ).continuousWithinAt) fun t ht => Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht.1).ne')
  rw [show a ^ (-q) - b ^ (-q) = q * c ^ (-q - 1) * (b - a) by grind, abs_of_nonneg (mul_nonneg (mul_nonneg hq (Real.rpow_nonneg (lt_trans ha hc.1).le _))
    (by positivity)), abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hq
  apply Real.rpow_le_rpow_of_nonpos <;> grind

end DOZZ.Proofs

end
