module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationScaleSup

@[expose] public noncomputable section

namespace OAI

open Set

open scoped ContDiff

namespace SevenEighths.CenteredMomentScaleSupremum

open HeckeInverseAmplification (scaleProfile scaleProfile_continuous scaleProfile_support)

variable (W : ℝ→ℂ)

def scaleTest (j : Fin 2)  :=
  if j=0 then W else scaleProfile W

lemma scaleTest_continuous (hW : ContDiff ℝ ∞ W) (j) :
    Continuous (scaleTest W j) := by
  unfold scaleTest
  split
  · exact hW.continuous
  · exact scaleProfile_continuous W hW

lemma scaleTest_support (a b)
    (hs : Function.support W⊆Icc a b) (j) :
    Function.support (scaleTest W j)⊆Icc a b := by
  unfold scaleTest
  split
  · exact hs
  · exact scaleProfile_support W a b hs
