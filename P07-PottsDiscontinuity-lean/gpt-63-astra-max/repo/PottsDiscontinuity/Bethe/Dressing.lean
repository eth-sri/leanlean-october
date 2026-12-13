module

public import PottsDiscontinuity.Bethe.Quadrature
public import PottsDiscontinuity.Bethe.FourierSech

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.Bethe
open Real MeasureTheory Set Filter Topology
open Complex (I)
open scoped Classical

variable {t : ℝ}

def kernel (t x : ℝ) := (1-t^2) / (1 - 2*t*cos x + t^2)

def avg (t : ℝ) (f : ℝ → ℝ) (a : ℝ) := (2*π)⁻¹ * ∫ x in (-π)..π, kernel t (a-x) * f x

@[simp] lemma phase_norm (x) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_dist (x y t : ℝ) : ‖phase y - (t:ℂ) * phase x‖ ^ 2 = 1 - 2*t*cos (x-y) + t^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply,phase,Complex.exp_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_sin,Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq y + t^2 * Real.sin_sq_add_cos_sq x

lemma kernel_eq (x y t : ℝ) :
    kernel t (x-y) = poissonKernel 0 (t * phase x) (phase y) := by
  simp [kernel,poissonKernel_def,phase_dist,sq_abs]

lemma radial_mem (ht : |t| < 1) (a) : (t:ℂ)*phase a ∈ Metric.ball 0 1 := by
  simpa [Metric.mem_ball] using ht

lemma poisson_log (ht : |t| < 1) (a) : avg t logChord a = Real.log ‖(t:ℂ) * phase a - 1‖ := by
  have h := circleAverage_re_herglotzRieszKernel_mul_log₀ (ρ := 1) (by simp) (radial_mem ht a)
  rw [← poissonKernel_eq_re_herglotzRieszKernel, circle_eq_band] at h
  simpa [avg,kernel_eq,logChord] using h

def series (A : ℝ) (a : ℕ → ℝ) (z : ℂ) := (A:ℂ) + ∑' n : ℕ, (a n : ℂ) * z^(n+1)
def cosTrace (A : ℝ) (a : ℕ → ℝ) (x : ℝ) := (series A a (phase x)).re

structure Decay (t : ℝ) (a : ℕ → ℝ) : Prop where
  pos : 0 < t
  lt : t < 1
  le : ∀ n : ℕ, |a n| ≤ 2*t^(n+1)

variable {a : ℕ → ℝ} {s : ℝ}

private lemma Decay.summable (h : Decay t a) {R : ℝ} (hr : 0 ≤ R) (hrt : t*R < 1) :
    Summable (fun n : ℕ => 2 * (t*R)^(n+1)) := by
  simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
    (summable_geometric_of_lt_one (mul_nonneg h.pos.le hr) hrt).mul_left (2*(t*R))

private lemma Decay.bound (h : Decay t a) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖(a n : ℂ) * z^(n+1)‖ ≤ 2 * (t*R)^(n+1) := by
  have := h.pos
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow,← mul_assoc]
  exact mul_le_mul (h.le n) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by positivity)

lemma Decay.analytic (h : Decay t a) (A : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (series A a) z := by
  obtain ⟨R,hr,hr'⟩ := exists_between (one_lt_inv₀ h.pos |>.mpr h.lt)
  have hs := h.summable (zero_le_one.trans hr.le) (by simpa [h.pos.ne'] using (mul_lt_mul_of_pos_left hr' h.pos))
  have hU : IsOpen {z : ℂ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  have hD := Complex.differentiableOn_tsum_of_summable_norm hs
    (F := fun n : ℕ => fun z : ℂ => (a n : ℂ)*z^(n+1))
    (fun n => (by fun_prop : Differentiable ℂ _).differentiableOn) hU
    (fun n z hz => h.bound (le_of_lt hz) n)
  exact analyticAt_const.add (hD.analyticAt (hU.mem_nhds (lt_of_le_of_lt hz hr)))

lemma Decay.trace (h : Decay t a) (A : ℝ) (x : ℝ) : AnalyticAt ℝ (cosTrace A a) x := by
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp (z * I)) x :=
    (analyticAt_id.mul analyticAt_const).cexp
  exact ((h.analytic A (le_of_eq (phase_norm x))).comp (f := fun z : ℂ => Complex.exp (z * I)) he).re_ofReal

lemma phase_pow_re (n : ℕ) (x : ℝ) : (phase x ^ n).re = Real.cos (n*x) := by
  rw [phase, ← Complex.exp_nat_mul,← mul_assoc,Complex.exp_re]
  simp

lemma Decay.expansion (h : Decay t a) (A : ℝ) (x : ℝ) (hs : |s| ≤ 1) :
    HasSum (fun n : ℕ => a n * s^(n+1) * cos ((↑(n+1:ℕ):ℝ)*x))
      ((series A a (s * phase x)).re - A) := by
  have he : Summable (fun n : ℕ => (a n : ℂ) * (s * phase x)^(n+1)) :=
    Summable.of_norm_bounded (h.summable (show (0:ℝ) ≤ 1 by norm_num) (by simpa using h.lt))
      (h.bound (by simpa using hs))
  convert Complex.hasSum_re he.hasSum using 1
  · funext n
    rw [mul_pow,← mul_assoc,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.re_ofReal_mul,phase_pow_re]
  · simp [series]

lemma Decay.expansion₁ (h : Decay t a) (A : ℝ) (x : ℝ) :
    HasSum (fun n : ℕ => a n * cos ((↑(n+1:ℕ):ℝ)*x)) (cosTrace A a x - A) := by
  simpa [cosTrace] using h.expansion A x (s:=1) (by norm_num)

lemma Decay.avg (h : Decay t a) (A : ℝ) (hs : |s| < 1) (x : ℝ) :
    avg s (cosTrace A a) x = (series A a (s * phase x)).re := by
  let w : ℂ := s * phase x
  let S := Metric.sphere (0:ℂ) 1
  have hw : w ∈ Metric.ball 0 1 := radial_mem hs x
  have ha : DifferentiableOn ℂ (series A a) (Metric.closedBall 0 1) :=
    fun z hz => (h.analytic A (by simpa using hz)).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (poissonKernel 0 w) S := by
    intro z hz
    have hn : z ≠ w := by rintro rfl; simp [S,Metric.mem_ball] at *; linarith
    change ContinuousWithinAt (fun v => poissonKernel 0 w v) S z
    simp_rw [poissonKernel_def,sub_zero]
    fun_prop (disch := simp [sub_ne_zero.mpr hn])
  have hg : DiffContOnCl ℂ (series A a) (Metric.ball 0 1) :=
    ⟨ha.mono Metric.ball_subset_closedBall, ha.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hi := (hc.smul (ha.continuousOn.mono Metric.sphere_subset_closedBall)).circleIntegrable zero_le_one
  have H := Complex.reCLM.circleAverage_comp_comm hi
  rw [hg.circleAverage_poissonKernel_smul hw,circle_eq_band] at H
  simpa [Bethe.avg,cosTrace,kernel_eq,w] using H

lemma Decay.resolve (h : Decay t a) (A : ℝ) (hs : |s| < 1) (x : ℝ) :
    HasSum (fun n : ℕ => (1+s^(n+1))* a n * cos ((↑(n+1:ℕ):ℝ)*x))
      (cosTrace A a x + Bethe.avg s (cosTrace A a) x - 2*A) := by
  rw [h.avg A hs]
  convert (h.expansion₁ A x).add (h.expansion A x hs.le) using 1
  · ext;ring
  · ring

lemma radial_log (ht : |t| < 1) (x : ℝ) :
    HasSum (fun n : ℕ => t^(n+1) / (↑(n+1:ℕ):ℝ) * cos ((↑(n+1:ℕ):ℝ)*x))
      (-Real.log ‖(t:ℂ) * phase x - 1‖) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log' (z := t * phase x) (by simpa))
  rw [Complex.neg_re,Complex.log_re,norm_sub_rev] at h
  convert h using 1
  funext n
  rw [← phase_pow_re,mul_pow,← Complex.ofReal_pow,← Complex.ofReal_natCast,
    ← Complex.ofReal_one,← Complex.ofReal_add,mul_div_right_comm,← Complex.ofReal_div,Complex.re_ofReal_mul]
  push_cast
  rfl

/-- The regular part of the dressed logarithm. We keep the singular `logChord`
separate, so that only exponentially decaying Fourier coefficients occur. -/
def coeff (t : ℝ) (n : ℕ) := -2 * t^(n+1) / (1+t^(n+1)) / (↑(n+1:ℕ):ℝ)

lemma coeff_decay (ht : 0 < t) (ht1 : t < 1) : Decay t (coeff t) := by
  refine ⟨ht,ht1,fun n => ?_⟩
  have h : 1 ≤ (↑(n+1:ℕ):ℝ) := by simp
  simp only [coeff,abs_div,abs_mul,abs_neg]
  rw [abs_of_pos (by positivity),abs_of_pos (by positivity),abs_of_pos (by positivity),abs_of_pos (by positivity)]
  exact (div_le_self (by positivity) h).trans (div_le_self (by positivity) (by simp; positivity))

def dressed (l : ℝ) := cosTrace (l/2) (coeff (exp (-(2*l))))

def weight (l x : ℝ) := dressed l x - logChord x

def regLog (l x : ℝ) := l + log ‖(exp (-(2*l)):ℂ) * phase x - 1‖

variable {l : ℝ}

lemma dressed_decay (hl : 0 < l) : Decay (exp (-(2*l))) (coeff (exp (-(2*l)))) :=
  coeff_decay (exp_pos _) (exp_lt_one_iff.mpr (by linarith))

lemma dressed_analytic (hl : 0 < l) (x) : AnalyticAt ℝ (dressed l) x :=
  (dressed_decay hl).trace _ _

lemma weight_ii (hl : 0 < l) : IntervalIntegrable (weight l) volume (-π) π :=
  ((show Continuous (dressed l) from continuous_iff_continuousAt.mpr
    fun x => (dressed_analytic hl x).continuousAt).intervalIntegrable _ _).sub logChord_ii

lemma kernel_den (ht : |t| < 1) (x : ℝ) : 0 < 1 - 2*t*cos x+t^2 := by
  have h : t*cos x ≤ |t| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
  nlinarith [sq_pos_of_pos (sub_pos.mpr ht),sq_abs t]

lemma kernel_analytic (ht : |t| < 1) (x : ℝ) : AnalyticAt ℝ (kernel t) x :=
  analyticAt_const.div ((analyticAt_const.sub (analyticAt_const.mul Real.analyticAt_cos)).add
    analyticAt_const) (kernel_den ht x).ne'

lemma kernel_cont (ht : |t| < 1) : Continuous (kernel t) :=
  continuous_iff_continuousAt.mpr fun x => (kernel_analytic ht x).continuousAt

/-- `(I+K)⁻¹` applied to the logarithm of the Bethe multiplier, expressed in
rapidity coordinates. This turns sums over the roots directly into a quadrature. -/
theorem dress (hl : 0 < l) (x : ℝ) :
    dressed l x + avg (exp (-(2*l))) (weight l) x = regLog l x := by
  let t := exp (-(2*l))
  have ht : |t| < 1 := by unfold t; rw [abs_of_pos (exp_pos _),exp_lt_one_iff];linarith
  have h := (dressed_decay hl).resolve (l/2) ht x
  have e : dressed l x + avg t (dressed l) x - 2*(l/2) =
      -2 * -log ‖(t:ℂ)*phase x-1‖ := by
    apply h.unique
    convert (radial_log ht x).mul_left (-2) using 1
    funext n
    have : 0 < t := exp_pos _
    unfold coeff
    change (1 + t^(n+1)) * (-2*t^(n+1) / (1+t^(n+1)) / _) * _ = _
    field_simp
  have h1 := poisson_log ht x
  have h2 : avg t (weight l) x = avg t (dressed l) x - avg t logChord x := by
    have hc : Continuous fun y => kernel t (x-y) := (kernel_cont ht).comp (show Continuous (fun y => x-y) by fun_prop)
    simp only [avg, weight, mul_sub]
    rw [intervalIntegral.integral_sub _ (logChord_ii.continuousOn_mul hc.continuousOn)]
    · ring
    · apply Continuous.intervalIntegrable
      exact hc.mul (continuous_iff_continuousAt.mpr (fun x => (dressed_analytic hl x).continuousAt))
  change dressed l x + avg t (weight l) x = l + log ‖(t:ℂ)*phase x-1‖
  linarith

private lemma alt_log : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (-1:ℝ)^i * (1 / (↑(i+1:ℕ):ℝ)))
    atTop (𝓝 (log 2)) := by
  have ha : Antitone (fun i : ℕ => (1:ℝ) / (↑(i+1:ℕ):ℝ)) := by
    intro i j hij
    dsimp; gcongr
  obtain ⟨L,hL⟩ := ha.tendsto_alternating_series_of_tendsto_zero
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hb := (tendsto_tsum_powerSeries_nhdsWithin_lt hL).mul
    (show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds)
  rw [mul_one] at hb
  suffices L = log 2 by rwa [← this]
  apply tendsto_nhds_unique hb
  have hl : Tendsto (fun x : ℝ => log (1+x)) (𝓝[<] 1) (𝓝 (log 2)) := by
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact (show ContinuousAt (fun x : ℝ => log (1+x)) 1 by
      fun_prop (disch := norm_num)).continuousWithinAt
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with y hy (hy' : 0 < y)
  have h := (radial_log (t := y) (by rwa [abs_of_pos hy']) π).neg.tsum_eq
  have eq : ‖(y:ℂ) * phase π - 1‖ = 1+y := by
    rw [phase,Complex.exp_pi_mul_I,show (y:ℂ) * -1 - 1 = -((1+y:ℝ):ℂ) by push_cast;ring]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [neg_neg,eq] at h
  rw [← h,← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [Real.cos_nat_mul_pi,pow_succ,pow_succ]
  ring

private lemma rad_tanh (l : ℝ) (n : ℕ) :
    tanh ((↑(n+1:ℕ):ℝ)*l) = 1 + coeff (exp (-(2*l))) n * (↑(n+1:ℕ):ℝ) := by
  rw [Real.tanh_eq,coeff,← Real.exp_nat_mul,
    show ((↑(n+1:ℕ):ℝ) * -(2*l)) = -((↑(n+1:ℕ):ℝ)*l) + -((↑(n+1:ℕ):ℝ)*l) by ring,
    Real.exp_add,Real.exp_neg]
  generalize h : exp (↑(n+1:ℕ) * l) = a
  have : 0 < a := h ▸ exp_pos _
  field_simp
  ring

lemma weight_pi (hl : 0 < l) : Tendsto (fun n : ℕ => ∑ m ∈ Finset.Icc 1 n,
    (-1 : ℝ)^m / (m:ℝ) * Real.tanh ((m:ℝ)*l)) atTop (𝓝 (weight l π - l/2)) := by
  have he : logChord π = log 2 := by
    rw [logChord,phase,Complex.exp_pi_mul_I, show (-1:ℂ) - 1 = -2 by norm_num,norm_neg];simp
  rw [weight,he,sub_right_comm]
  refine (((dressed_decay hl).expansion₁ (l/2) π).tendsto_sum_nat.sub alt_log).congr' ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← Finset.sum_sub_distrib]
  have eq (g : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 n, g k = ∑ i ∈ Finset.range n, g (i + 1) := by
    induction n with
    | zero => simp
    | succ n ih => simp [Finset.sum_Icc_succ_top, ih, Finset.sum_range_succ]
  rw [eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.cos_nat_mul_pi,rad_tanh,pow_succ]
  field_simp;ring

lemma weight_neg_pi (l : ℝ) : weight l (-π) = weight l π := by
  simp [weight,dressed,logChord,cosTrace,phase,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]

lemma weight_reg_analytic (hl : 0 < l) {x : ℝ} (hx : x ∈ band) (hx' : x ≠ 0) :
    ContinuousWithinAt (weight l) band x := by
  have h : ContinuousWithinAt (fun y => dressed l y - (Real.log y + logSlope y)) band x :=
    ((dressed_analytic hl x).continuousAt.sub
      ((continuousAt_log hx').add (logSlope_analytic x hx).continuousAt)).continuousWithinAt
  exact h.congr (fun y hy => congrArg (dressed l y - ·) (logChord_eq hy))
    (congrArg (dressed l x - ·) (logChord_eq hx))

/-! The limiting density is the Poisson solution with the same multiplier. -/

lemma kernel_series (ht : |t| < 1) (x : ℝ) :
    HasSum (fun n : ℕ => 2 * t^(n+1) * cos ((↑(n+1:ℕ):ℝ)*x)) (kernel t x - 1) := by
  let z := (t:ℂ)*phase x
  have hz : ‖z‖ < 1 := by simpa [z] using ht
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by intro he; rw [← he,norm_one] at hz;exact lt_irrefl _ hz)
  have h := (Complex.hasSum_re ((hasSum_geometric_of_norm_lt_one hz).mul_left z)).mul_left (2:ℝ)
  convert h using 1
  · funext n
    rw [← pow_succ',← phase_pow_re]
    unfold z
    rw [mul_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul,mul_assoc]
  rw [show kernel t x = _ from (show kernel t x = poissonKernel 0 z 1 by simpa [phase,z] using kernel_eq x 0 t),
    poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply,herglotzRieszKernel_def,sub_zero,sub_zero,
    show (1+z)/(1-z) = 1 + 2*(z*(1-z)⁻¹) by field_simp;ring]
  simp

def densityCoeff (t : ℝ) (n : ℕ) := 2*t^(n+1)/(1+(t^2)^(n+1))
def density (t : ℝ) := cosTrace (1/2) (densityCoeff t)

private lemma density_decay (ht : 0 < t) (ht' : t < 1) : Decay t (densityCoeff t) := by
  exact ⟨ht,ht',fun n => by unfold densityCoeff;rw [abs_of_pos (by positivity)]
                            exact div_le_self (by positivity) (by simp;positivity)⟩

lemma density_cont (ht : 0 < t) (ht' : t < 1) : Continuous (density t) :=
  continuous_iff_continuousAt.mpr fun x => ((density_decay ht ht').trace _ x).continuousAt

lemma density_eq (ht : 0 < t) (ht' : t < 1) (x : ℝ) :
    density t x + avg (t^2) (density t) x = kernel t x := by
  have h := (density_decay ht ht').resolve (1/2) (s:=t^2)
    (by rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ ht.le ht' (by decide)) x
  have he : density t x + avg (t^2) (density t) x - 2*(1/2) = kernel t x - 1 := by
    apply h.unique
    convert kernel_series (t:=t) (by simpa [abs_of_pos ht]) x using 1
    funext n
    unfold densityCoeff;field_simp
  linarith

lemma density_cos (hl : 0 < l) (x : ℝ) :
    density (exp (-l)) x = π/(2*l) * ∑' j : ℤ, 1 / cosh (π*(2*π*j+x)/(2*l)) := by
  have h := (density_decay (exp_pos _) (exp_lt_one_iff.mpr (neg_neg_of_pos hl))).expansion₁ (1/2) x
  apply sub_left_injective (b := (1/2:ℝ))
  apply h.unique
  convert periodic_sech_eq_cos_series hl x using 1
  funext n
  have h₁ : (exp (-l) ^ (n+1)) = exp (-(l*(↑(n+1:ℕ):ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1;ring
  rw [densityCoeff,← pow_mul,mul_comm 2 (n+1),pow_mul,h₁,Real.cosh_eq,Real.exp_neg]
  field_simp

lemma density_lower {T : ℝ} (hT : T < 1) :
    ∃ δ > (0:ℝ), δ < 1 ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x ∈ band, 2*δ ≤ density t x := by
  let L := -log (max T (1/16))
  have hL : 0 < L := neg_pos.mpr (log_neg (by positivity) (max_lt hT (by norm_num)))
  let B := π/(2*log 16) * (1 / cosh (π^2 / (2*L)))
  have hb : 0 < log 16 := log_pos (by norm_num)
  have hB : 0 < B := by unfold B;positivity
  refine ⟨min (1/8) (B/2),by positivity, (min_le_left ..).trans_lt (by norm_num), ?_⟩
  intro t ht ht' x hx
  have ht₁ := ht'.trans_lt hT
  by_cases he : t < 1/16
  · have h := (density_decay ht ht₁).expansion₁ (1/2) x
    have hl := (hasSum_geometric_of_lt_one ht.le ht₁).mul_left (-2*t)
    have he := hasSum_le (f := fun n => -2*t*t^n) (g := fun n => densityCoeff t n * cos ((↑(n+1:ℕ):ℝ)*x))
      (by
        intro n
        refine le_trans ?_ (neg_abs_le _)
        rw [abs_mul]
        have hb := mul_le_of_le_one_right (abs_nonneg (densityCoeff t n)) (abs_cos_le_one (↑(n+1:ℕ) * x))
        have hc := (density_decay ht ht₁).le n
        rw [pow_succ] at hc; linarith) hl h
    have : -1/4 ≤ -2*t*(1-t)⁻¹ := by rw [← div_eq_mul_inv]; apply (le_div_iff₀ (by linarith)).mpr;linarith
    unfold density
    linarith [min_le_left (1/8:ℝ) (B/2)]
  let l := -log t
  have h₁ : 0 < l := neg_pos.mpr (log_neg ht ht₁)
  have h₂ : L ≤ l := neg_le_neg (log_le_log ht (ht'.trans (le_max_left ..)))
  have h₃ : l ≤ log 16 := by
    have hh := log_le_log (by norm_num) (le_of_not_gt he)
    simpa [l,one_div, log_inv,neg_le] using hh
  have hr : exp (-l) = t := by simp [l,exp_log ht]
  rw [← hr,density_cos h₁]
  apply le_trans (show 2*min (1/8) (B/2) ≤ B by linarith [min_le_right (1/8:ℝ) (B/2)])
  have hin (j : ℤ) : 0 < 1 / cosh (π*(2*π*j+x)/(2*l)) := by positivity
  have hsum := (summable_sech_periodic h₁ x).le_tsum (0:ℤ) (fun j _ => (hin j).le)
  simp only [Int.cast_zero,mul_zero,zero_add] at hsum
  unfold B
  refine mul_le_mul (by gcongr) (le_trans ?_ hsum) (by positivity) (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  rw [Real.cosh_le_cosh,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by positivity : 0 < 2*l),abs_of_pos (by positivity : 0 < π^2/(2*L)),sq]
  gcongr
  exact abs_le.mpr hx
