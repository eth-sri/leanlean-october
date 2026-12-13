module

public import OAI.NumberTheory.DirichletL.Inversion.InitialTotalFourier

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialOriginalHeight
open scoped Classical ContDiff
open InverseMoment InverseInitialProfile InverseInitialProfileBounds JointLogSeparation
open CompletedHeight

variable (W:ℝ→ℂ)

theorem child_eq_normTwisted (θ:ℝ):childLogTest W θ=normTwistedSource W θ:=by
  rw [childLogTest_eq_clipped]
  funext x
  simp only [clippedSource,normTwistedSource,one_mul]

theorem child_support (θ:ℝ):
    Function.support (childLogTest W θ)⊆Function.support W:=by
  rw [child_eq_normTwisted]
  exact normTwistedSource_support W θ

variable (a b:ℝ) (ha:0<a) (hs:Function.support W⊆Set.Icc a b) (hW:ContDiff ℝ ∞ W) (θ:ℝ)
include ha hs hW

theorem child_smooth :
    ContDiff ℝ ∞ <| childLogTest W θ:=by
  rw [child_eq_normTwisted]
  apply CanonicalRowCompletion.normTwistedSource_contDiff <;> assumption

theorem logSchwartz_child :
    CubicReflectionKernel.logSchwartz (childLogTest W θ) a b ha
      (child_support W θ |>.trans hs) (child_smooth W a b ha hs hW θ)=
    frequencyTwist (CubicReflectionKernel.logSchwartz W a b ha hs hW) θ:=by
  ext x
  simp only [CubicReflectionKernel.logSchwartz_apply,childLogTest,
    frequencyTwist_apply,Real.log_exp]
  ring

end OAI.SevenEighths.InverseInitialOriginalHeight
