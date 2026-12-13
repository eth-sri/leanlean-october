module

public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger
public import OAI.NumberTheory.DirichletL.Moments.RadicalFamily
public import OAI.NumberTheory.DirichletL.Moments.RestrictedSource
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondSectorChildren
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss
open CenteredMomentHeckeColumnWindow CenteredMomentSecondSectorColumns CenteredMomentSupport
open CenteredMomentSecondScaled CenteredMomentChildAssembly CenteredMomentFixedRay
open CenteredMomentMobiusRegroup RayFourExpansion

theorem sector_correlation_children (η : Character) (t : ℝ)
    (S : EisIdeals) (β : EisIdeal → ℂ) (C D : EisIdeal)
    (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (A₀ : Eis) (rows : Finset Eis) (q : Eis → ℂ) (K : Eis → EisIdeal → EisIdeal → ℂ) :
    let a := sectorElement C hC.1 S
    let b := sectorElement D hD.1 S
    let c := fun I : sectorPool C hC.1 S => β (C*I)*heightCoeff η t I
    let d := fun J : sectorPool D hD.1 S => β (D*J)*heightCoeff η t J
    (∑ z∈rows,q z*∑ I : sectorPool C hC.1 S,∑ J : sectorPool D hD.1 S,
      (if IsCoprime (I:EisIdeal) (J:EisIdeal) then
        idealCorrelation (C*I) (D*J)
          (supported_mul_iff _ _ |>.mpr ⟨hC,sectorPool_supported C hC.1 S I⟩)
          (supported_mul_iff _ _ |>.mpr ⟨hD,sectorPool_supported D hD.1 S J⟩) <| A₀*z
        else 0)*(c I*star (d J))*K z I J)=
      ∑ L∈divisorPool Finset.univ fun J : sectorPool D hD.1 S => (J:EisIdeal),
        (UniqueFactorizationMonoid.moebius L:ℂ)*
          ∑ χ : RayCharacter,∑ ξ : RayCharacter,
            pairCoeff (phaseTable (primaryGenerator C) <| primaryGenerator D) χ ξ*
              ∑ z∈rows,q z*idealCorrelation C D hC hD (A₀*z)*
                ∑ I : sectorPool C hC.1 S,∑ J : sectorPool D hD.1 S,
                  divisorCoefficient L a (movingCoefficient A₀ a c) χ I*idealRowHom z I*
                    star (divisorCoefficient L b (movingCoefficient A₀ b d) (ξ⁻¹) J*idealRowHom (-z) J)*K z I J := by
  dsimp only
  have hb (J : sectorPool D hD.1 S) :
      IsCoprime (primaryGenerator C*primaryGenerator D) <| sectorElement D hD.1 S J := by
    simpa only [mul_comm] using sectorElement_coprime D C hD hC hCD.symm S J
  have he := actual_scaled_row_children rows Finset.univ Finset.univ
    (primaryGenerator C) (primaryGenerator D) A₀
    (sectorElement C hC.1 S) (sectorElement D hD.1 S)
    (supported_span_primaryGenerator_iff C |>.mpr hC) (supported_span_primaryGenerator_iff D |>.mpr hD)
    (sectorElement_supported C hC.1 S) (sectorElement_supported D hD.1 S)
    (primaryGenerator_spec C <| supported_primaryGenerator_ne_zero C hC).2
    (primaryGenerator_spec D <| supported_primaryGenerator_ne_zero D hD).2
    (sectorElement_primary C hC.1 S) (sectorElement_primary D hD.1 S)
    (sectorElement_coprime C D hC hD hCD S) hb q
    (fun I => β (C*I)*heightCoeff η t I) (fun J => β (D*J)*heightCoeff η t J)
    fun z I J => K z I J
  have hcop (I : sectorPool C hC.1 S) (J : sectorPool D hD.1 S) :
      IsCoprime (sectorElement C hC.1 S I) (sectorElement D hD.1 S J) ↔ IsCoprime (I:EisIdeal) (J:EisIdeal) := by
    rw [←Ideal.isCoprime_span_singleton_iff,sectorElement_span,sectorElement_span]
  simp only [hcop,sectorElement_span,show spans (sectorElement D hD.1 S) = fun i => i.val from
    funext (sectorElement_span D hD.1 S)] at he
  simpa only [idealCorrelation,primaryGenerator_mul,sectorElement] using he

end OAI.SevenEighths.CenteredMomentSecondSectorChildren

namespace OAI.SevenEighths.CenteredMomentSecondSectorEnergy
open scoped Classical
open CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentSourceRow
open CenteredMomentSecondSectorColumns CenteredMomentRowNorm CenteredMomentRestrictedDomain
open CenteredMomentLiveDomain CenteredMomentFirstSectors

theorem sector_rowPolynomial (S : EisIdeals) (c : EisIdeal → ℂ)
    (C : EisIdeal) (hC : Supported C) (z : Eis) :
    rowPolynomial Finset.univ (sectorElement C hC.1 S)
      (fun I : sectorPool C hC.1 S => c I) z=
      rowPolynomial Finset.univ (sourceGenerator <| residualPool C hC.1 S)
        (fun I : supportedColumns <| residualPool C hC.1 S => if IsCoprime C (I:EisIdeal) then c I else 0) z := by
  rw [source_rowPolynomial (residualPool C hC.1 S)
    (fun I => if IsCoprime C I then c I else 0) z]
  unfold rowPolynomial
  simp only [sectorElement_span]
  rw [Finset.sum_coe_sort (sectorPool C hC.1 S) fun I => c I*idealRowHom z I,
    sectorPool,Finset.sum_filter,supported_residualPool C hC S]
  apply Finset.sum_congr rfl
  simp

end OAI.SevenEighths.CenteredMomentSecondSectorEnergy

namespace OAI.SevenEighths.CenteredMomentSecondLiveEnergy
open scoped Classical SchwartzMap
open CenteredMomentRestrictedSource CenteredMomentSourceLiveColumn CenteredMomentSourceMass
open CenteredMomentAddedZeroUniform CenteredMomentAmplificationLiveMask
variable {ι : Type*} [Fintype ι]

theorem live_divisor_energy (S : (ι ⊕ Fin 2) → EisIdeals)
    (B : Tuple ι) (hB : ∀ i,B i≠0) (C R L : EisIdeal)
    (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
    (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal)
    (f : EisIdeal → ℂ) (keep : Eis → Prop) (W : 𝒮ℂ) (K : ℝ) :
    sourceRestrictedEnergy keep (finiteColumns <| liveBox S B hB)
      (finiteColumnCoefficient (liveBox S B hB) <| liveProfile B C R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂)
      (fun I => (if L∣I then 1 else 0)*f I) W K=
    sourceRestrictedEnergy keep (finiteColumns <| liveBox S B hB)
      (finiteColumnCoefficient (liveBox S B hB) <| maskedLiveProfile B C R L ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂) f W K := by
  unfold sourceRestrictedEnergy
  congr 1
  funext I
  rw [maskedLiveProfile,column_mask]
  dsimp only [liveProfile]
  ring

end OAI.SevenEighths.CenteredMomentSecondLiveEnergy
