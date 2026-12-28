module

public import OAI.NumberTheory.DirichletL.Detector.LowSeparated
public import OAI.NumberTheory.DirichletL.Detector.GaussianSubset

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

open ProbeCompleted CanonicalRowCompletion RayFourExpansion CanonicalQuadraticSieve

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable (η : HeckeFamily.Character) (S : Finset Id) (hS : ∀P∈S,P.IsMaximal)

def lowMarkedInverseRow (D) (T t) (σ) (m)  :=
  ∑χ : RayCharacter,correctionCoeff χ*
    InverseMoment.markedCompletedT
      (rowTwist (physicalRayPeriodicBase η S hS σ χ) (calibrationForSet S hS).generator 1 m)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T
      (fun A=>if D∣A then 1 else 0)

lemma lowMarkedInverseRow_eq (hbad : fixedBadPrimes⊆S) (D) (T t) (hT : 0<T)
    (σ) (m) :
    correctedCompletedT S D (physicalRayRowMonoid η (calibrationForSet S hS) σ m)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T=
        lowMarkedInverseRow η S hS D T t σ m :=
  correctedPhysicalRow_eq_periodic_inverse η S hS hbad
      (physicalRayRepresentative σ).val (physicalRayRepresentative σ).property m D (OAI.CompletedHeight.normTwistedSource OAI.SevenEighths.ProbePhysical.gaussianFixedWindow t) (gaussianFixedWindow_twist_compact t) T hT
        (calibrationLowData S hS)
