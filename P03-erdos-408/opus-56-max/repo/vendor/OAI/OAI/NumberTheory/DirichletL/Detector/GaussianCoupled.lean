module

public import OAI.NumberTheory.DirichletL.Detector.GaussianLogWindow

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge LocalLogFourier

open scoped ContDiff FourierTransform

namespace SevenEighths.ProbePhysical

def gaussianJointDensity (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport V) (R : ℝ) : SchwartzMap ℝ ℂ :=
  𝓕 (gaussianLogWindow V hV R)

lemma gaussianProfile_positive_smooth : ContDiffOn ℝ ∞ gaussianMellinProfile (Set.Ioi 0) := by
  intro y hy
  have hh := (gaussianProfile_scaled_smooth 1 (by norm_num) y hy).contDiffWithinAt (s:=Set.Ioi 0)
  grind

theorem gaussian_coupled_separation {ι } [Fintype ι]
    (W : ι→ℝ→ℂ) (a y : ι→ℝ) (V : SchwartzMap ℝ ℂ)
    (hV : HasCompactSupport V) (R) (hR : 0<R)
    (hactive : ∏i,W i (y i) ≠0→V (∑i,a i*y i)=1) :
    (∏i,W i (y i))*gaussianMellinProfile (R*Real.exp (∑i,a i*y i))=
      ∫t : ℝ,(∏i,W i (y i)*logPhase t (a i*y i))*gaussianJointDensity V hV R t := by
  have hh := coupled_positive_log_separation W gaussianMellinProfile V R a y hV V.smooth'
    gaussianProfile_positive_smooth hR hactive
  rwa [← show gaussianLogWindow V hV R= positiveLogProfile V gaussianMellinProfile R hV V.smooth' gaussianProfile_positive_smooth hR by
      ext s
      simp only [gaussianLogWindow_apply,positiveLogProfile_apply,gaussianFlow_real R hR]] at hh
