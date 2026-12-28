module

public import OAI.NumberTheory.DirichletL.Detector.TupleScaling
public import OAI.NumberTheory.DirichletL.Detector.SourceIntegrable

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

variable {K : ℕ} (η : HeckeFamily.Character) (S : Finset Id) (C : CalibrationData)

def tupleSourceSeries (p : Fin K→O) (x w z)  :=
  ∑J∈(Finset.univ:Finset (Fin K)).powerset,
    (-1)^J.card* elementNorm (∏i∈J,p i) ^(z-w-1)*
      star (HeckeFamily.elementCoeff η (∏i∈Finset.univ\J,p i))*
      elementNorm (∏i∈Finset.univ\J,p i) ^(x+z-1)*
      sourceRowSeries η S C (Ideal.span {∏i∈Finset.univ\J,p i}) x w z

def tupleSourceTripleIntegral (W0 W1) (p : Fin K→O) (X Y Z)  :=
  (1/(2*Real.pi):ℝ) ^3*∫t : HeightSpace,
    sourceMellinWeight W0 W1 X Y Z (3 +t.1.1*Complex.I)
      (3 +t.2*Complex.I) (2 +t.1.2*Complex.I)*
    tupleSourceSeries η S C p (3 +t.1.1*Complex.I)
      (3 +t.2*Complex.I) (2 +t.1.2*Complex.I) ∂heightMeasure
