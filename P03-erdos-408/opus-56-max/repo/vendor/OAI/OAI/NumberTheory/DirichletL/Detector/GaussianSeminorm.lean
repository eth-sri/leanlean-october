module

public import OAI.NumberTheory.DirichletL.Detector.GaussianDerivative

@[expose] public noncomputable section

namespace OAI

open scoped ContDiff

namespace SevenEighths.ProbePhysical

section
variable (y : ℝ)

def gaussianFixedWindow  := gaussianAnnulus y/ Real.sqrt y

lemma gaussianFixedWindow_small (hy : y≤1/2) : gaussianFixedWindow y=0 := by
  simp only [gaussianFixedWindow,gaussianAnnulus_small y hy,zero_div]

lemma gaussianFixedWindow_large (hy : 2≤y) : gaussianFixedWindow y=0 := by
  simp only [gaussianFixedWindow,gaussianAnnulus_large y hy,zero_div]

end

lemma gaussianFixedWindow_compact : HasCompactSupport gaussianFixedWindow := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(1/2)) (b:=2))
  intro y hy
  change gaussianFixedWindow y≠0 at hy
  grind [gaussianFixedWindow_small, gaussianFixedWindow_large]

lemma gaussianFixedWindow_contDiff : ContDiff ℝ ∞ gaussianFixedWindow := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : 0<y
  · unfold gaussianFixedWindow
    exact gaussianAnnulus_contDiff.contDiffAt.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (Real.contDiffAt_sqrt hy.ne')).fun_inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (show y< 1/2 by linarith)] with x hx
    exact gaussianFixedWindow_small x hx.le

lemma gaussianProfile_scaled_smooth (r) (hr : 0<r) (y) (hy : 0<y) :
    ContDiffAt ℝ ∞ (fun x =>gaussianMellinProfile (r*x)) y := by
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,←Complex.ofReal_mul,gaussianLog_ofReal] using (((show AnalyticAt ℂ (fun w : ℂ=>gaussianLog ((r:ℂ)*w)) y from (gaussianLog_analytic _ (by simpa using mul_pos hr hy)).comp (analyticAt_const.mul analyticAt_id)).contDiffAt).restrict_scalars ℝ).comp y Complex.ofRealCLM.contDiff.contDiffAt

lemma gaussianDyadicProfile_factor (Z) (j) :
    gaussianDyadicProfile Z j= fun y =>gaussianFixedWindow y*
      gaussianMellinProfile (2 ^j/Z *y) := by
  funext y
  unfold gaussianDyadicProfile gaussianFixedWindow
  grind
