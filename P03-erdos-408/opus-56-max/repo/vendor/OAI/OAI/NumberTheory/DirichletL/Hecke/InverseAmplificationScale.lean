module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationEnergy
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowwisePlain

@[expose] public noncomputable section

namespace OAI

open Set Complex

open scoped ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeFamily HeckeDyadic HeckeDetectorDyadicBridge

def scaleProfile (W) (y : ℝ)  := -W y/2-(y : ℂ)*deriv W y

def scaleSum (χ) (W : ℝ→ℂ) (S) (l : ℝ)  :=
  Complex.exp (- l /2)*∑ J∈S,
    coefficient χ true J*W (J.absNorm *Real.exp (-l))

section
variable (W : ℝ→ℂ)

theorem scaleProfile_continuous (hW : ContDiff ℝ ∞ W) :
    Continuous (scaleProfile W) := by
  have hd := hW.continuous_deriv (by simp)
  unfold scaleProfile
  fun_prop

theorem scaleProfile_support (a b)
    (hs : Function.support W⊆Icc a b) : Function.support (scaleProfile W)⊆Icc a b := by
  intro y hy
  by_contra hn
  have hw : W y=0 := by by_contra hw; exact hn (hs hw)
  have hd : deriv W y=0 := by
    apply deriv_of_notMem_tsupport
    exact fun h => hn ((closure_minimal hs isClosed_Icc) h)
  exact hy (by simp [scaleProfile,hw,hd])

end

theorem scaleSum_continuous (χ) (W) (S)
    (hW : Continuous W) : Continuous (scaleSum χ W S) := by
  unfold scaleSum
  fun_prop

theorem scale_normalization (l) :
    Real.exp l ^(-(1/2 : ℂ))=Complex.exp (- l /2) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos l).ne'),
    ←Complex.ofReal_log (Real.exp_pos l).le,Real.log_exp]
  congr 1
  ring

theorem scaleSum_eq_polynomial (χ) (W) (S)
    (l) (hc : ∀ J, J≠0 → W (J.absNorm /Real.exp l)≠0 → J∈S) :
    scaleSum χ W S l=polynomial χ true W (Real.exp l) 0 0 := by
  rw [polynomial_eq_finite χ true W (Real.exp l) 0 0 S hc,scale_normalization]
  simp only [HeckeDyadic.shift,ofReal_zero,zero_mul,sub_self,neg_zero,Complex.cpow_zero,mul_one]
  unfold scaleSum
  congr 1
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Real.exp_neg,div_eq_mul_inv]
