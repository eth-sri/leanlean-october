module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryUniformHeight

@[expose] public noncomputable section

namespace OAI

open Set

open scoped SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles

lemma twistProfile_zero (W) : twistProfile W 0 0=W := by
  funext x
  simp [twistProfile,HeckeDyadic.shift]

variable (reverse : Bool) (n : ℕ)

lemma oriented_detector_log_support :
    Function.support (orientedProfile reverse ((logProfile^[n]) positiveAnnular))⊆Icc (1/4) (9/4) := by
  simpa only [twistProfile_zero] using detector_profile_support reverse n 0 0

lemma oriented_detector_log_smooth :
    ContDiff ℝ ∞ (orientedProfile reverse ((logProfile^[n]) positiveAnnular)) := by
  simpa only [twistProfile_zero] using show ContDiff ℝ ∞ (twistProfile (orientedProfile reverse ((logProfile^[n]) positiveAnnular)) 0 0) by
      apply twistProfile_smooth _ 0 0 (1/4) (9/4) (by norm_num)
      · cases reverse <;> simp only [orientedProfile,ite_true]
        · rw [←logTest_eq_iterate]
          exact (logTest_support positiveAnnular n).trans positiveAnnular_support
        · rw [conjugate_profile_support,←logTest_eq_iterate]
          exact (logTest_support positiveAnnular n).trans positiveAnnular_support
      · have hw := logTest_smooth positiveAnnular n (1/4) (9/4) (by norm_num)
          positiveAnnular_support positiveAnnular_smooth
        rw [logTest_eq_iterate] at hw
        cases reverse
        · exact hw
        · exact conjugate_profile_smooth _ hw

variable (σ t : ℝ)

def detectorSchwartz : 𝓢(ℝ,ℂ) :=
  interpolatedProfile (orientedProfile reverse ((logProfile^[n]) positiveAnnular)) (1/4) (9/4)
    (by norm_num) (oriented_detector_log_support reverse n) (oriented_detector_log_smooth reverse n) σ
      (orientedFrequency reverse t)

lemma detectorSchwartz_apply (x) :
    detectorSchwartz reverse n σ t x=
      twistProfile (orientedProfile reverse ((logProfile^[n]) positiveAnnular)) σ (orientedFrequency reverse t) x :=
  interpolatedProfile_apply _ _ _ _ _ _ _ _ _
