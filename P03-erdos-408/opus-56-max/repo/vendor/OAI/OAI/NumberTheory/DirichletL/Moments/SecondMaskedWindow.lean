module

public import OAI.NumberTheory.DirichletL.Moments.SecondReducedEnergy

public section

namespace OAI

open MeasureTheory

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentSecondMaskedWindow

open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss CenteredMomentSecondSectorEnergy CenteredMomentSecondSectorColumns CenteredMomentSecondScaled CenteredMomentHeckeColumnWindow CenteredMomentHeckeWindowEnergy CenteredMomentRestrictedEnergy CenteredMomentRestrictedWindow CenteredMomentRestrictedSource CenteredMomentChildAssembly CenteredMomentSmooth CenteredMomentFirstSectors RayFourExpansion CenteredMomentLogDyadic

local notation "O" => ActualEisensteinCubic.O

variable (η τ : Character) (χ : RayCharacter) (A : O) (C : Ideal O) (hC : Supported C) (hτ : ∀I:Ideal O,Supported I → IsCoprime C I → ∀t:ℝ, heightCoeff τ t I=heightCoeff η t I*idealRowHom A I*rayCharacter χ (primaryGenerator I)) (S : Finset (Ideal O)) (β : Ideal O→ℂ) (L : Ideal O)
include hτ

theorem masked_divisor_coefficient (t)
    (I) :
    divisorCoefficient L (sectorElement C hC.1 S)
      (movingCoefficient A (sectorElement C hC.1 S)
        (fun J =>β (C*J)*heightCoeff η t J)) χ I=
      (if L∣ I then β (C*I) else 0)*heightCoeff τ t I := by
  rw [divisorCoefficient,movingCoefficient,sectorElement_span,
    hτ I (sectorPool_supported C hC.1 S I) ((Finset.mem_filter.mp I.property).2) t]
  dsimp only [sectorElement]
  grind

theorem original_window_from_masked_source (keep)
    (t θ X) (hX : 0<X) (J)
    (Φ) (H) (hH : 0<H)
    (hΦ : ∀z:O,0≤(Φ (‖ConcreteTraceCRT.eisEmbedding z‖^2/H)).re)
    (E) (hE : 0≤E)
    (hsource : ∀v,sourceRestrictedEnergy keep (residualPool C hC.1 S)
      (fun I=>if IsCoprime C I ∧ L∣I then β (C*I) else 0)
      (heightCoeff τ v) Φ H≤E*(1+‖v‖)^(2*J)) :
    restrictedEnergy keep Finset.univ (sectorElement C hC.1 S)
      (fun I=>divisorCoefficient L (sectorElement C hC.1 S)
        (movingCoefficient A (sectorElement C hC.1 S) (fun I=>β (C*I)*heightCoeff η t I)) χ I*
        columnPhase logAnnulus (Real.log (Ideal.absNorm (I:Ideal O) /X)) θ) Φ H≤
      E*heightCost t θ^(2*J) *(∫w:ℝ,(1+‖w‖)^J*
        ‖columnDensity logAnnulus logAnnulus_compact logAnnulus_smooth w‖)^2 := by
  rw [funext (masked_divisor_coefficient η τ χ A C hC hτ S β L t)]
  have hh := restricted_window_energy_from_height keep logAnnulus logAnnulus_compact logAnnulus_smooth J
    Finset.univ (sectorElement C hC.1 S) (sectorElement_supported C hC.1 S)
    (fun I=>if L∣I then β (C*I) else 0)
    τ t θ X hX Φ H hH hΦ E hE ?_
  · simpa only [sectorElement_span] using hh
  intro v
  have hs := hsource v
  rw [← show restrictedEnergy keep Finset.univ (sectorElement C hC.1 S) (divisorCoefficient L (sectorElement C hC.1 S) (movingCoefficient A (sectorElement C hC.1 S) (fun J:sectorPool C hC.1 S=>β (C*J)*heightCoeff η v J)) χ) Φ H= sourceRestrictedEnergy keep (residualPool C hC.1 S) (fun I=>if IsCoprime C I ∧ L∣I then β (C*I) else 0) (heightCoeff τ v) Φ H by
      rw [funext (masked_divisor_coefficient η τ χ A C hC hτ S β L v)]
      unfold restrictedEnergy sourceRestrictedEnergy
      apply tsum_congr
      intro z
      rw [sector_rowPolynomial S (fun I=>(if L∣I then β _ else 0)*heightCoeff τ v I) C hC z]
      grind, funext (masked_divisor_coefficient η τ χ A C hC hτ S β L v)] at hs
  simpa only [sectorElement_span] using hs
