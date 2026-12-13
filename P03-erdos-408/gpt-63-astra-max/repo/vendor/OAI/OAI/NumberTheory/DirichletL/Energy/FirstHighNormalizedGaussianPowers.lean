module

public import OAI.NumberTheory.DirichletL.Energy.FirstGaussianProfileWeights
public import OAI.NumberTheory.DirichletL.Energy.FirstHighFourCoefficients

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstHighNormalizedGaussianPowers
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentPrimeElements CenteredMomentPrimePool CenteredMomentFirstAmplificationChoice
open CenteredMomentFirstScale CenteredMomentCanonicalFirst CenteredMomentSecondHeightFamily
open CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstMixedAllowance
open CenteredMomentFirstAmplifiedFourCoefficients CenteredMomentFirstCommonReferencePower
open CenteredMomentEnergyFirstHighFourCoefficients
local notation "Ray"=>RayFourExpansion.RayCharacter

theorem actual_high_normalized_four_powers
    (M:HeckeIdeal)[NeZero M](Hray:Subgroup (HeckeO⧸M)ˣ)(Sbad:HeckeIdeals)
    (hbad:fixedBadPrimes⊆Sbad)
    (η τ:Character)(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(E:Finset <| CommonIndex C D)
    (K V Z sigma delta reserve paid eps saving Mdecl Mwidth Mcap Mamp primeLoss:ℝ)
    (hK:0<K)(hV:0<V)(hZ:1<Z)(hs:0<sigma)(heps:0≤eps)(hM:0≤Mdecl)
    (hcap:Mdecl≤Mcap)(hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mwidth)(hwidth:Mwidth≤Mdecl)
    (hlow:Real.logb Z V≤Mdecl)(hloss:0≤primeLoss)(hMamp:0≤Mamp)
    (hcard:Z^(sigma/3-primeLoss)≤(primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3)).card)
    (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
    (upper:ℝ)(N:ℕ)(hupper:0≤upper)
    (H:Fin 4→ℝ)(hH:∀j,0≤H j):
    let P:=primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3);
    let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ);
    let K0:=nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z;
    let Kmain:=mainCommonRadius Z (Real.logb Z 𝒩 D) K0
      (Real.logb Z 𝒩 C) sigma delta reserve;
    let Kerror:=fun (p:elementPool P)(i:Fin 3)(_:Ray)=>
      errorCommonRadius Z (Real.logb Z 𝒩 D) K0
        (Real.logb Z 𝒩 C) sigma delta reserve p <| errorIndex i+1;
    let alpha:=CenteredMomentSecondChildPowerBudget.powers eps;
    let amain:=fun j=>H j*mainPowers (τ.modulus.absNorm:ℝ) Z Kmain (sigma/3)
      (Mdecl-M0) paid saving (Mwidth/4-Real.logb Z 𝒩 C) j;
    let aerror:=fun (p:elementPool P)(i:Fin 3)(χ:Ray)(j:Fin 4)=>
      H j*errorPowers p (errorIndex i+1) (τ.modulus.absNorm:ℝ) Z (Kerror p i χ)
        (Mdecl-M0) paid saving (Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z (errorIndex i+1)) j;
    (∑j:Fin 4,normalizedPower upper V 𝒩 C (τ.modulus.absNorm:ℝ) Z
      (allowance C D Z) eps
      (sourceCoefficients P ((Mamp+2*sigma)/(sigma/6)) amain aerror alpha j) N (alpha j))≤
      𝒩 C^eps*∑j:Fin 4,(upper^N)^alpha j*
        (56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))*H j*
          Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j+primeLoss)) := by
  dsimp only
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hc:=norm_pos C hC.1
  have hn:=actual_power_reference_identity
    (primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3)) ((Mamp+2*sigma)/(sigma/6))
    upper V 𝒩 C (τ.modulus.absNorm:ℝ) Z (allowance C D Z) eps N H
    (mainCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P =>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve)
    (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid saving (Mwidth/4-Real.logb Z 𝒩 C)
    (fun p i χ=>errorCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P =>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve p <| errorIndex i+1)
    (fun p i χ=>Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z (errorIndex i+1)) hV hc hq <| zero_lt_one.trans hZ
  have hav:=actual_high_four_coefficients M Hray Sbad hbad η τ C D hC hD hCD E
    K V Z sigma delta reserve paid eps saving Mdecl Mwidth Mcap Mamp primeLoss
    hK hV hZ hs heps hM hcap hactual hwidth hlow hloss hMamp hcard hmod H hH
  dsimp only at hn hav
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [hn j]
  exact mul_le_mul_of_nonneg_left (hav j) (by positivity) |>.trans_eq <| by ring

end OAI.SevenEighths.CenteredMomentEnergyFirstHighNormalizedGaussianPowers
