module

public import OAI.NumberTheory.DirichletL.Inversion.InitialTotalFourier

public section

namespace OAI

open scoped ContDiff

namespace SevenEighths.InverseInitialOriginalHeight

open InverseMoment InverseInitialProfile InverseInitialProfileBounds JointLogSeparation CompletedHeight

section
variable (W : ℝ→ℂ)

section
variable (θ : ℝ)

theorem child_eq_normTwisted:childLogTest W θ=normTwistedSource W θ:=by
  rw [childLogTest_eq_clipped]
  funext x
  simp only [clippedSource,normTwistedSource,one_mul]

theorem child_support:
    Function.support (childLogTest W θ)⊆Function.support W:=by
  rw [child_eq_normTwisted]
  exact normTwistedSource_support W θ

end

theorem child_smooth(a b)(ha:0<a)
    (hs:Function.support W⊆Set.Icc a b)(hW:ContDiff ℝ ∞ W)(θ):
    ContDiff ℝ ∞ (childLogTest W θ) :=by
  rw [child_eq_normTwisted]
  exact CanonicalRowCompletion.normTwistedSource_contDiff W a b ha hs hW θ

end

theorem logSchwartz_child (W)(a b)(ha:0<a)
    (hs:Function.support W⊆Set.Icc a b)(hW:ContDiff ℝ ∞ W)(θ):
    CubicReflectionKernel.logSchwartz (childLogTest W θ) a b ha
      ((child_support W θ).trans hs) (child_smooth W a b ha hs hW θ)=
    frequencyTwist (CubicReflectionKernel.logSchwartz W a b ha hs hW) θ :=by
  ext x
  simp only [CubicReflectionKernel.logSchwartz_apply,childLogTest,
    frequencyTwist_apply,Real.log_exp]
  ring
