module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainSource
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainSlotProfile
public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceFiber
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawRealRadial

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap ComplexConjugate

namespace SevenEighths.CenteredMomentDetectorPlainFiberSource

open HeckeFamily HeckeInverseAmplification CenteredMomentDetectorPlainSource CenteredMomentSourceMass CenteredMomentUncenteredTerminal HeckeDetectorRawFiber HeckeDetectorCoefficientTransfer HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles CenteredMomentPrimeSlot

variable {M:Ideal O}{H:Subgroup (O⧸M)ˣ}{Label Slot:Type*}

variable {U a ε tstar T allowance:ℝ}{i:ℕ}

section
variable (F : Fiber M H Label Slot U a ε tstar T allowance i)

def plainProfile
    (j)(σ t) :=
  twistProfile (orientedProfile F.reverse ((logProfile^[j]) positiveAnnular)) σ
    (orientedFrequency F.reverse t)

def slotWindow(s)(x) :=
  conj (F.profile s x* x ^(F.external s-1))

def fiberPool(selected:Finset Slot) :=
  completePool (fun s:selected=>primePool M H (F.upper s.val) (U^ F.widths s.val))
    (9/4) (9/4) (U^F.m) (U^F.m)

def fiberCoefficient
    (η:Character)(selected:Finset Slot)(j k:ℕ)(σ t:ℝ):Ideal O→ℂ:=
  finiteColumnCoefficient (fiberPool F selected)
    (uncenteredProfileCoefficient 1 (fun _ =>idealCoeff η.inverse)
      (fun s =>slotWindow F s.val) (fun s =>U^ F.widths s.val)
      (plainProfile F j σ t) (plainProfile F k σ t) (U^F.m) (U^F.m) 1 1 1)

end

def radialMajorant :=
  Classical.choose DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant

lemma radialMajorant_compact : HasCompactSupport radialMajorant :=
  (Classical.choose_spec DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant).1

variable (x : ℝ)

lemma radialMajorant_nonneg:0≤(radialMajorant x).re:=
  (Classical.choose_spec DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant).2.1 x

lemma radialMajorant_one(hx:x∈Set.Icc 0 1):radialMajorant x=1 :=
  (Classical.choose_spec DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant).2.2.2 x hx
