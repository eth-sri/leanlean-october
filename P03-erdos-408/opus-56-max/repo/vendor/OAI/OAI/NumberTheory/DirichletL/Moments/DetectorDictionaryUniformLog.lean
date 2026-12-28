module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniform
public import OAI.NumberTheory.DirichletL.Moments.Lattice

@[expose] public noncomputable section

namespace OAI

open Set

open scoped SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeInverseAmplification

variable (W : ℝ→ℂ)

def realInterpolatedLog (p : ℝ×ℝ) (x)  :=
  Real.exp (-p.1*x) • W (Real.exp x)

lemma realInterpolatedLog_support (a b) (ha : 0<a)
    (hs : Function.support W⊆Icc a b) (p) :
    Function.support (realInterpolatedLog W p)⊆Icc (-(|Real.log a|+|Real.log b|)) (|Real.log a|+|Real.log b|) := by
  intro x hx
  have hw : W (Real.exp x)≠0 := by intro hw;exact hx (by simp [realInterpolatedLog,hw])
  have hlo : Real.log a≤x := by simpa  using Real.log_le_log ha (hs hw).1
  have hhi : x≤Real.log b := by simpa  using Real.log_le_log (Real.exp_pos x) (hs hw).2
  grind

variable (a b : ℝ) (ha : 0<a) (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)

section
variable (p : ℝ×ℝ)

def realInterpolatedLogSchwartz  :=
  CubicReflectionKernel.logSchwartz (twistProfile W p.1 0) a b ha
    ((twistProfile_support _ _ _).trans hs) (twistProfile_smooth W p.1 0 a b ha hs hW)

lemma realInterpolatedLogSchwartz_apply (x) :
    realInterpolatedLogSchwartz W a b ha hs hW p x=realInterpolatedLog W p x := by
  rw [realInterpolatedLogSchwartz,CubicReflectionKernel.logSchwartz_apply]
  unfold twistProfile realInterpolatedLog
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ←Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp]
  simp only [HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,sub_zero]
  change W _*Complex.exp (x*-p.1)=
    Real.exp (-p.1*x) *W _
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  grind

end

variable (σ t : ℝ)

def interpolatedProfile  :=
  CenteredMomentLattice.normPowerProfile (twistProfile W σ 0) a b ha
    ((twistProfile_support _ _ _).trans hs) (twistProfile_smooth W σ 0 a b ha hs hW) t

lemma interpolatedProfile_apply (x) :
    interpolatedProfile W a b ha hs hW σ t x=twistProfile W σ t x := by
  rw [interpolatedProfile,CenteredMomentLattice.normPowerProfile_apply]
  unfold twistProfile
  by_cases hw : W x=0
  · grind
  · have hx : 0<x := ha.trans_le (hs hw).1
    calc
      _=W x*(x^(Complex.I*t)*x^(-HeckeDyadic.shift σ 0)) := by ring
      _=W x*x^(Complex.I*t-HeckeDyadic.shift σ 0) := by
        rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')];rfl
      _=_ := by congr 2;unfold HeckeDyadic.shift;simp only [Complex.ofReal_zero,zero_mul,sub_zero];ring
