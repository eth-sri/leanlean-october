module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformHeight
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRowwise

@[expose] public noncomputable section

namespace OAI

open Set

open scoped ContDiff

namespace SevenEighths.DetectorDictionaryInverseUniform

open HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorDyadicProfiles HeckeDetectorRowwisePolynomial CenteredMomentDetectorDictionary

lemma logTest_apply (W) (n) (x) :
    logTest W n x= Real.log x ^n*W x := by
  induction n with
  | zero => simp [logTest]
  | succ n ih => simp only [logTest,logProfile,ih,pow_succ];ring

variable (reverse : Bool) (n : ℕ) (V W : ℝ→ℂ)

section
variable (R : ℝ)

def baseProfile  :=
  logTest (orientedProfile reverse (ratioProfile V W R)) n

lemma baseProfile_support :
    Function.support (baseProfile reverse n V W R)⊆Function.support W := by
  apply (logTest_support _ _).trans
  cases reverse
  · exact ratioProfile_support V W R
  · rw [orientedProfile,ite_eq_left rfl,conjugate_profile_support]
    exact ratioProfile_support V W R

lemma baseProfile_smooth (a b)
    (ha : 0<a) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hs : Function.support W⊆Icc a b) : ContDiff ℝ ∞ (baseProfile reverse n V W R) := by
  apply logTest_smooth _ n a b ha
  · cases reverse
    · exact (ratioProfile_support V W R).trans hs
    · rw [orientedProfile,ite_eq_left rfl,conjugate_profile_support]
      exact (ratioProfile_support V W R).trans hs
  · have hv : ContDiff ℝ ∞ (ratioProfile V W R) :=
      (hV.comp (by fun_prop)).mul hW
    cases reverse
    · exact hv
    · exact conjugate_profile_smooth _ hv

end

def inverseLogFamily (p : ℝ×ℝ) (x)  :=
  Real.exp (-p.1*x) • (x ^n*
    (orientedProfile reverse V (p.2*Real.exp x)*orientedProfile reverse W (Real.exp x)))

lemma inverseLogFamily_smooth
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (Function.uncurry (inverseLogFamily reverse n V W)) := by
  unfold inverseLogFamily Function.uncurry
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ=>Real.exp (-p.1.1*p.2))).smul
    (((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow n).mul
      (((show ContDiff ℝ ∞ (orientedProfile reverse V) by
          cases reverse
          · exact hV
          · exact conjugate_profile_smooth _ hV).comp (by fun_prop)).mul ((show ContDiff ℝ ∞ (orientedProfile reverse W) by
          cases reverse
          · exact hW
          · exact conjugate_profile_smooth _ hW).comp (by fun_prop))))

lemma inverseLogFamily_eq (p) (x) :
    inverseLogFamily reverse n V W p x=realInterpolatedLog (baseProfile reverse n V W p.2) p x := by
  unfold inverseLogFamily realInterpolatedLog baseProfile
  rw [logTest_apply,Real.log_exp]
  cases reverse <;> simp [orientedProfile,ratioProfile,map_mul]
