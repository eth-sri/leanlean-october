module

public import OAI.NumberTheory.DirichletL.Detector.GaussianLow
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

def gaussianLog (z)  :=
  (1/(2*Real.pi):ℝ) * Real.pi ^(1/2:ℂ)*Complex.exp (- Complex.log z ^2/4)

lemma gaussianLog_ofReal (y : ℝ) : gaussianLog (y:ℂ)=gaussianMellinProfile y := rfl

lemma gaussianLog_analytic (z) (hz : 0<z.re) : AnalyticAt ℂ gaussianLog z := by
  have hl := analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
  unfold gaussianLog
  fun_prop
