module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionaryRows
public import OAI.NumberTheory.DirichletL.Hecke.DetectorRawFiber

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentDetectorDictionary

open HeckeFamily HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorRawFiber HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles CenteredMomentRetainedEnergy CenteredMomentPrimeSlot ProbeHighRowFamily

variable {M : Ideal O} {H : Subgroup (O⧸M)ˣ} {Label Slot : Type*}
  {U a ε tstar T allowance : ℝ} {i : ℕ}

def detectorPositiveRow (F : Fiber M H Label Slot U a ε tstar T allowance i)
    (η) (selected : Finset Slot) (j k) (σ t) (u : FreeRow)  :=
  positiveSlotRow η rowMaskElement 1 u.val
    (twistProfile (orientedProfile F.reverse ((logProfile^[j]) positiveAnnular)) σ (orientedFrequency F.reverse t))
    (twistProfile (orientedProfile F.reverse ((logProfile^[k]) positiveAnnular)) σ (orientedFrequency F.reverse t))
    (fun s : selected=>primePool M H (F.upper s.val) (U^ F.widths s.val))
    (fun s : selected=>physicalSlotCoefficient η (F.profile s.val) (U^ F.widths s.val) (F.external s.val))
    (fun s : selected=>U^ F.widths s.val) 0 (U^F.m) (U^F.m)
