module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseUniformTests
public import OAI.NumberTheory.DirichletL.Hecke.DetectorInverseFiberCount

@[expose] public noncomputable section

namespace OAI

open Set

open scoped SchwartzMap

namespace SevenEighths.DetectorDictionaryInverseUniform

open HeckeInverseAmplification HeckeDetectorProfiles HeckeDetectorDyadicProfiles HeckeDetectorCoefficientTransfer

lemma positiveAnnular_support_sharp : Function.support positiveAnnular⊆Ioo (1/2) 2 := by
  intro x hx
  have hx0 : 0≤x := by linarith [(positiveAnnular_support hx).1]
  simpa using HeckeDetectorPartition.annular_support cutoff cutoff_one cutoff_zero x hx0 0 (by simpa using by rwa [←positiveAnnular_eq x hx0])

variable (scaled reverse : Bool) (n : ℕ) (U tstar r σ t : ℝ)

def inverseSourceSchwartz  :=
  inverseDetectorTest scaled reverse n (U^r/U^tstar) σ t

lemma inverseSourceSchwartz_apply (x) :
    inverseSourceSchwartz scaled reverse n U tstar r σ t x=
      if scaled then scaleProfile (twistProfile
        (logTest (orientedProfile reverse (HeckeDetectorInverseFiberCount.inverseTest U tstar r)) n) σ t) x
      else twistProfile
        (logTest (orientedProfile reverse (HeckeDetectorInverseFiberCount.inverseTest U tstar r)) n) σ t x := by
  simp only [inverseSourceSchwartz,inverseDetectorTest_apply,baseProfile,
    HeckeDetectorInverseFiberCount.inverseTest,inverseProfile_eq_ratio]
