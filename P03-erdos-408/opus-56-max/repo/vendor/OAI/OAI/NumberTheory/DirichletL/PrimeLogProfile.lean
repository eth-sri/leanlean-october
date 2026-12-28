module

public import OAI.NumberTheory.DirichletL.CompactProfileFamily

@[expose] public noncomputable section

namespace OAI

open Set Filter MeasureTheory

open scoped ContDiff FourierTransform

namespace SevenEighths.PrimeLogProfile

section
variable (x : ℝ)

def safeInverse  :=
  (1-QuadraticInitialBound.sieveCutoff (4*x))/ x

theorem safeInverse_eq (hx : 1/2≤|x|) : safeInverse x=(x : ℂ)⁻¹ := by
  simp [safeInverse, QuadraticInitialBound.sieveCutoff_apply, by
      apply QuadraticInitialBound.sieveBump.zero_of_le_dist
      change 2≤dist (4*x) 0
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
      norm_num
      linarith]

end

theorem safeInverse_smooth : ContDiff ℝ ∞ safeInverse := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (show safeInverse =ᶠ[nhds 0] fun _ => 0 by
        filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ)<1/4)] with y hy
        have hy' : |y|<1/4 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hy
        simp [safeInverse, QuadraticInitialBound.sieveCutoff_apply, by
            apply QuadraticInitialBound.sieveBump.one_of_mem_closedBall
            change dist (4*y) 0≤1
            rw [dist_zero_right, Real.norm_eq_abs, abs_mul]
            norm_num
            linarith])
  · change ContDiffAt ℝ ∞ (fun y : ℝ => (1-QuadraticInitialBound.sieveCutoff (4*y))/(y : ℂ)) x
    simpa only [div_eq_mul_inv, Pi.inv_apply, Complex.ofRealCLM_apply] using (show ContDiff ℝ ∞ (fun y : ℝ => 1-QuadraticInitialBound.sieveCutoff (4*y)) by fun_prop).contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.inv (Complex.ofReal_ne_zero.mpr hx))

variable (W : ℝ→ℂ)

def profile (A y)  :=
  W y * A * safeInverse (1+A*Real.log y)

theorem profile_support (A) :
    Function.support (profile W A) ⊆ Function.support W := by
  intro y hy hW
  exact hy (by simp [profile,hW])

theorem profile_smooth (a b) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (A) :
    ContDiff ℝ ∞ (profile W A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y=0
  · subst y
    exact contDiffAt_const.congr_of_eventuallyEq (show profile W A =ᶠ[nhds (0 : ℝ)] fun _ => 0 by
        filter_upwards [isOpen_Iio.mem_nhds ha] with y hy
        have hw : W y=0 := by
          by_contra hh
          exact (not_le_of_gt hy) (hWs hh).1
        simp [profile,hw])
  · exact (hW.contDiffAt.mul contDiffAt_const).mul
      (safeInverse_smooth.contDiffAt.comp y
        (contDiffAt_const.add (contDiffAt_const.mul (Real.contDiffAt_log.mpr hy))))

def logFamily (p : ℝ×ℝ) (u)  :=
  Real.exp (-p.2*u) • (W (Real.exp (-u)) * p.1 * safeInverse (1-p.1*u))

theorem logFamily_eq (A σ u) :
    logFamily W (A,σ) u = CubicReflectionKernel.mellinLogFamily (profile W A) σ u := by
  simp only [logFamily, CubicReflectionKernel.mellinLogFamily, profile, Real.log_exp]
  congr 3
  ring

theorem uniform_mellin_decay (a b) (ha : 0<a)
    (hWs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (lo hi : ℝ) (j) :
    ∃ C : ℝ, 0<C ∧ ∀ A ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc lo hi, ∀ t : ℝ,
      (1+|t|)^j*‖mellin (profile W A) ((σ : ℂ)+t*Complex.I)‖≤C := by
  obtain ⟨C,hC,hb⟩ := CompactProfileFamily.compact_family_fourier_weighted_bound
    (logFamily W) (by
        exact (Real.contDiff_exp.comp (contDiff_fst.snd.neg.mul contDiff_snd)).smul
          (((hW.comp (Real.contDiff_exp.comp contDiff_snd.neg)).mul
            (Complex.ofRealCLM.contDiff.comp contDiff_fst.fst)).mul
            (safeInverse_smooth.comp (contDiff_const.sub (contDiff_fst.fst.mul contDiff_snd)))))
    (Icc (-Real.log b) (-Real.log a)) isCompact_Icc
    (by
        intro p
        rw [show logFamily W p = CubicReflectionKernel.mellinLogFamily (profile W p.1) p.2 by
            funext u
            exact logFamily_eq W p.1 p.2 u]
        exact CubicReflectionKernel.mellinLogFamily_support _ a b ha ((profile_support W p.1).trans hWs) _)
    (Icc 0 1 ×ˢ Icc lo hi) (isCompact_Icc.prod isCompact_Icc) j
  refine ⟨(1+2*Real.pi)^j*C,by positivity,?_⟩
  intro A hA σ hσ t
  rw [CubicReflectionKernel.mellin_eq_logFamily_fourier, show CubicReflectionKernel.mellinLogFamily (profile W A) σ = logFamily W (A,σ) by
      funext u
      exact (logFamily_eq W A σ u).symm]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (show 1+|t|≤(1+2*Real.pi)*(1+|t/(2*Real.pi)|) by
          rw [show |t|= 2*Real.pi *|t/(2*Real.pi)| by
              rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
              field_simp]
          nlinarith [Real.pi_pos,abs_nonneg (t/(2*Real.pi))]) j) (norm_nonneg _)
    _ = (1+2*Real.pi)^j*((1+|t/(2*Real.pi)|)^j *
        ‖𝓕 (logFamily W (A,σ)) (t/(2*Real.pi))‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb _ ⟨hA,hσ⟩ _) (by positivity)
