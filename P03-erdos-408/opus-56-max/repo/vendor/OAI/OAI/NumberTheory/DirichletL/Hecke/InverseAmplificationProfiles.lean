module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationEndpoint
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationConjugation

@[expose] public noncomputable section

namespace OAI

open Set Filter

open scoped ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeFamily HeckeDyadic

section
variable (W : ℝ→ℂ) (σ freq : ℝ)

def twistProfile (x)  := W x* x ^(-shift σ freq)

theorem twistProfile_support :
    Function.support (twistProfile W σ freq)⊆Function.support W := by
  intro x hx hw
  exact hx (by simp [twistProfile,hw])

end

theorem polynomial_twistProfile (χ) (inv) (W)
    (D σ freq) :
    polynomial χ inv (twistProfile W σ freq) D 0 0=polynomial χ inv W D σ freq := by
  unfold polynomial
  congr 1
  apply tsum_congr
  intro J
  simp [summand,twistProfile,HeckeDyadic.shift,mul_assoc]

theorem twistProfile_smooth (W) (σ freq a b) (ha : 0<a)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (twistProfile W σ freq) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0<x
  · apply ContDiffAt.congr_of_eventuallyEq _ (by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        unfold twistProfile
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ←Complex.ofReal_log hy.le])
    apply hW.contDiffAt.mul
    apply Complex.contDiff_exp.contDiffAt.comp x
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_log.mpr hx.ne')).mul contDiffAt_const
  · have hxa : x<a := by linarith
    exact contDiffAt_const.congr_of_eventuallyEq (show twistProfile W σ freq =ᶠ[nhds x] fun _ => 0 by
        filter_upwards [isOpen_Iio.mem_nhds hxa] with y hy
        have hw : W y=0 := by
          by_contra hn
          exact (not_le_of_gt hy) (hs hn).1
        simp [twistProfile,hw])
