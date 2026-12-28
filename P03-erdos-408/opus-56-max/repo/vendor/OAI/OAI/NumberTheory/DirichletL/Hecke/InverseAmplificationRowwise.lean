module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationProfiles
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowwiseMarked

@[expose] public noncomputable section

namespace OAI

open Set Filter

open scoped ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeDetectorRowwisePolynomial

def logTest (W : ℝ→ℂ) : ℕ→ℝ→ℂ
  | 0 => W
  | n+1 => logProfile (logTest W n)

variable (W : ℝ→ℂ) (n : ℕ)

theorem logTest_support :
    Function.support (logTest W n)⊆Function.support W := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (show Function.support (logProfile (logTest W n))⊆Function.support (logTest W n) by
      intro x hx hw
      exact hx (by simp [logProfile,hw])).trans ih

theorem logTest_smooth (a b) (ha : 0<a)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (logTest W n) := by
  induction n with
  | zero => exact hW
  | succ n ih => apply contDiff_iff_contDiffAt.mpr
                 intro x
                 by_cases hx : x=0
                 · subst x
                   exact contDiffAt_const.congr_of_eventuallyEq (show logProfile (logTest W n) =ᶠ[nhds (0 : ℝ)] fun _ => 0 by
                       filter_upwards [isOpen_Iio.mem_nhds ha] with y hy
                       have hw : (logTest W n) y=0 := by
                         by_contra hn
                         exact (not_le_of_gt hy) (((logTest_support W n).trans hs) hn).1
                       simp [logProfile,hw])
                 · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
                     (Real.contDiffAt_log.mpr hx)).mul ih.contDiffAt
