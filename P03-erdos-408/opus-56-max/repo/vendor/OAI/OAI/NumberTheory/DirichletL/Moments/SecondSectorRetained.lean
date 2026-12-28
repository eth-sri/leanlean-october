module

public import OAI.NumberTheory.DirichletL.Moments.SecondSectorFrequency
public import OAI.NumberTheory.DirichletL.Moments.SecondLocalization

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondSectorRetained

open HeckeFamily CompletedGauss ConcreteTraceCRT EisensteinSchwartzPoisson CenteredMomentSectorLocalization

local notation "O" => ActualEisensteinCubic.O

def physicalKernel (C D : Ideal O) (W : 𝓢(ℝ,ℂ)) (K R)
    (j) (I J : Ideal O)  :=
  K /(Real.sqrt (Ideal.absNorm (C*I)) * Real.sqrt (Ideal.absNorm (D*J))) *
    retainedWeight R (normValue j) *
      paperRadialFourier W (K*‖eisEmbedding j‖^2/
        ‖eisEmbedding (primaryGenerator (C*I)*primaryGenerator (D*J))‖^2)
