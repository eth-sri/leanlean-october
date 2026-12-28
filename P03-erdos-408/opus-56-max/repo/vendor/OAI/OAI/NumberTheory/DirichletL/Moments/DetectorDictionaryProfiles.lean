module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRowwise
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicCutoff

public section

namespace OAI.SevenEighths.CenteredMomentDetectorDictionary

open HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles

lemma logTest_eq_iterate (W) (n) : logTest W n=(logProfile^[n]) W := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [logTest,Function.iterate_succ_apply',ih]

theorem detector_profile_support (reverse) (n) (σ t) :
    Function.support (twistProfile (orientedProfile reverse ((logProfile^[n]) positiveAnnular)) σ t)
      ⊆Set.Icc (1/4) (9/4) := by
  apply (show Function.support (twistProfile (HeckeDetectorCoefficientTransfer.orientedProfile reverse (OAI.SevenEighths.HeckeDetectorRowwisePolynomial.logProfile^[n] OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular)) σ t) ⊆Function.support (OAI.SevenEighths.HeckeDetectorRowwisePolynomial.logProfile^[n] OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular) by
      apply (twistProfile_support _ _ _).trans
      cases reverse <;> simp only [HeckeDetectorCoefficientTransfer.orientedProfile,ite_true]
      · exact Set.Subset.rfl
      simp).trans
  rw [←logTest_eq_iterate]
  exact (logTest_support positiveAnnular n).trans positiveAnnular_support
