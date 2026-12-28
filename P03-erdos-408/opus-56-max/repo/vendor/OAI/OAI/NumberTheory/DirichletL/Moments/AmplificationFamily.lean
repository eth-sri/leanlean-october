module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationSourceError
public import OAI.NumberTheory.DirichletL.Moments.SecondChildProfile
public import OAI.NumberTheory.DirichletL.Moments.FirstTailAggregate

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationFamily

open CanonicalRowCompletion RayFourExpansion

local notation "O" => ActualEisensteinCubic.O

def amplificationPhase (p : O) (k) (r : RayRing)  :=
  (QuadraticAllOddCRT.quadraticRaySign (ActualEisensteinCoordinates.residue p)
    (QuadraticGaussRay.residueQuotientFour r):ℂ)^k

theorem amplificationPhase_mk (p u : O) (k) :
    amplificationPhase p k (Ideal.Quotient.mk _ u)=sexticReciprocityPhase p u^k := by
  simp only [amplificationPhase,QuadraticGaussRay.residueQuotientFour_mk,sexticReciprocityPhase]
