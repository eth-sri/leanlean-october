module

public import OAI.NumberTheory.DirichletL.Moments.SecondWholeKernel
public import OAI.NumberTheory.DirichletL.Moments.SectorLocalization

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentSecondTail

open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CompletedGauss CanonicalQuadraticSieve CenteredMomentSectorLocalization CenteredMomentSupportedCorrelation

local notation "O" => ActualEisensteinCubic.O

def secondDiscardedPair (I J : Ideal O) (hI : Supported I) (hJ : Supported J)
    (W : 𝓢(ℝ,ℂ)) (K Tsec Z ξ)  :=
  K /(Real.sqrt (Ideal.absNorm I) * Real.sqrt (Ideal.absNorm J))*
    ∑' h : O, discardedWeight (frequencyRadius Tsec Z ξ) (normValue h) *
      actualCorrelation (primaryGenerator I) (primaryGenerator J)
        ((supported_span_primaryGenerator_iff I).mpr hI) ((supported_span_primaryGenerator_iff J).mpr hJ) (-h)*
      paperRadialFourier W (K*‖eisEmbedding h‖^2/
        ‖eisEmbedding (primaryGenerator I*primaryGenerator J)‖^2)
