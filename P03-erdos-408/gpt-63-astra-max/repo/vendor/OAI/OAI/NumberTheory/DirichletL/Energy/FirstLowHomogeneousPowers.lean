module

public import OAI.NumberTheory.DirichletL.Energy.FirstHighNormalizedGaussianPowers
public import OAI.NumberTheory.DirichletL.Energy.FirstNormalizedGaussianPowers

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstHighGaussianUniformPowers
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentPrimeElements CenteredMomentPrimePool CenteredMomentFirstAmplificationChoice
open CenteredMomentCanonicalFirst CenteredMomentSecondHeightFamily
open CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstMixedAllowance
open CenteredMomentFirstAmplifiedFourCoefficients CenteredMomentFirstCommonReferencePower
open CenteredMomentSecondChildPowerBudget
local notation "Ray"=>RayFourExpansion.RayCharacter

lemma finite_power_budget (upper nc Z eps Bcommon deficit primeLoss G F seed:ℝ)
    (N:ℕ)(hupper:1≤upper)(hnc:0≤nc)(hZ:1<Z)(heps:0≤eps)(heps1:eps≤1)
    (hncap:nc≤Z^Bcommon)(hG:0≤G)(_hF:0≤F)(_hseed:0<seed)
    (H srcLoss actualLoss:Fin 4→ℝ)(hH:∀j,0≤H j)
    (hbound:∀j,H j≤F*Z^srcLoss j/seed):
    nc^eps*(∑j:Fin 4,(upper^N)^powers eps j*
      (G*H j*Z^(deficit+actualLoss j+primeLoss)))≤
      upper^N*G*F/seed*Z^(deficit+eps*Bcommon+primeLoss)*
        ∑j:Fin 4,Z^(srcLoss j+actualLoss j):=by
  have hz :=zero_lt_one.trans hZ
  have hncPow:nc^eps≤Z^(eps*Bcommon):=by
    have hh:=Real.rpow_le_rpow hnc hncap heps
    simpa only [←Real.rpow_mul hz.le,mul_comm Bcommon eps] using hh
  have hu:1≤upper^N:=one_le_pow₀ hupper
  have hup (j:Fin 4):(upper^N)^powers eps j≤upper^N:=by
    have hp:powers eps j≤1:=by fin_cases j <;> simp [powers] <;> linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu hp
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hj0:=hH j
  have hu0 :=zero_le_one.trans hupper
  calc
    _≤Z^(eps*Bcommon)*(upper^N*(G*(F*Z^srcLoss j/seed)*Z^(deficit+actualLoss j+primeLoss))):=by
      apply mul_le_mul hncPow _ (by positivity) <| by positivity
      apply mul_le_mul (hup j) _ (by positivity) <| by positivity
      bound
    _=_:=by
      calc
        _=upper^N*G*F/seed*(Z^(eps*Bcommon)*Z^srcLoss j*Z^(deficit+actualLoss j+primeLoss)):=by ring
        _=_:=by
          rw [←Real.rpow_add hz, ←Real.rpow_add hz,
            show eps*Bcommon + srcLoss j + (deficit+actualLoss j+primeLoss) =
            deficit+eps*Bcommon+primeLoss+(srcLoss j+actualLoss j) by ring,
            Real.rpow_add hz]
          ring

theorem actual_high_homogeneous_four_powers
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
    (upper:ℝ)(N:ℕ)(hupper:1≤upper)
    (H:Fin 4→ℝ)(hH:∀j,0≤H j)
    (F seed Bcommon:ℝ)(srcLoss:Fin 4→ℝ)(hF:0≤F)(hseed:0<seed)(heps1:eps≤1)
    (hncap:𝒩 C≤Z^Bcommon)
    (hbound:∀j,H j≤F*Z^srcLoss j/seed):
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
      upper^N*(56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ)))*F/seed*
        Z^(Mdecl-M0+eps*Bcommon+primeLoss)*
        ∑j:Fin 4,Z^(srcLoss j+lossVector sigma delta reserve paid eps Mcap saving j) := by
  have ha:=CenteredMomentEnergyFirstHighNormalizedGaussianPowers.actual_high_normalized_four_powers
    M Hray Sbad hbad η τ C D hC hD hCD E
    K V Z sigma delta reserve paid eps saving Mdecl Mwidth Mcap Mamp primeLoss
    hK hV hZ hs heps hM hcap hactual hwidth hlow hloss hMamp hcard hmod
    upper N (zero_le_one.trans hupper) H hH
  apply ha.trans
  exact finite_power_budget upper 𝒩 C Z eps Bcommon
    (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) primeLoss
    (56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))) F seed N
    hupper (Nat.cast_nonneg _) hZ heps heps1 hncap (by positivity) hF hseed H
    srcLoss (lossVector sigma delta reserve paid eps Mcap saving) hH hbound

end OAI.SevenEighths.CenteredMomentEnergyFirstHighGaussianUniformPowers

namespace OAI.SevenEighths.CenteredMomentEnergyFirstLowHomogeneousPowers
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentPrimeElements CenteredMomentPrimePool CenteredMomentFirstAmplificationChoice
open CenteredMomentCanonicalFirst CenteredMomentSecondHeightFamily
open CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstMixedAllowance
open CenteredMomentFirstAmplifiedFourCoefficients CenteredMomentFirstCommonReferencePower
open CenteredMomentEnergyFirstHighGaussianUniformPowers
local notation "Ray"=>RayFourExpansion.RayCharacter

theorem actual_low_homogeneous_four_powers
    (M:HeckeIdeal)[NeZero M](Hray:Subgroup (HeckeO⧸M)ˣ)(Sbad:HeckeIdeals)
    (hbad:fixedBadPrimes⊆Sbad)
    (η τ:Character)(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(E:Finset <| CommonIndex C D)
    (K V Z sigma delta reserve paid eps saving Mdecl Mcap Mamp primeLoss:ℝ)
    (hK:0<K)(hV:0<V)(hZ:1<Z)(hs:0<sigma)(heps:0≤eps)(hM:0≤Mdecl)
    (hcap:Mdecl≤Mcap)(hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mdecl)
    (hlow:Real.logb Z V≤5*Mdecl/6)(hloss:0≤primeLoss)(hMamp:0≤Mamp)
    (hcard:Z^(sigma/3-primeLoss)≤(primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3)).card)
    (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
    (upper:ℝ)(N:ℕ)(hupper:1≤upper)
    (H:Fin 4→ℝ)(hH:∀j,0≤H j)
    (F seed Bcommon:ℝ)(srcLoss:Fin 4→ℝ)(hF:0≤F)(hseed:0<seed)(heps1:eps≤1)
    (hncap:𝒩 C≤Z^Bcommon)
    (hbound:∀j,H j≤F*Z^srcLoss j/seed)
    (rmain:ℝ)
    (rerror:elementPool (primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3))→Fin 3→Ray→ℝ):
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
      (Mdecl-M0) paid saving rmain j;
    let aerror:=fun (p:elementPool P)(i:Fin 3)(χ:Ray)(j:Fin 4)=>
      H j*errorPowers p (errorIndex i+1) (τ.modulus.absNorm:ℝ) Z (Kerror p i χ)
        (Mdecl-M0) paid saving (rerror p i χ) j;
    (∑j:Fin 4,normalizedPower upper V 𝒩 C (τ.modulus.absNorm:ℝ) Z
      (allowance C D Z) eps
      (sourceCoefficients P ((Mamp+2*sigma)/(sigma/6)) amain aerror alpha j) N (alpha j))≤
      upper^N*(56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ)))*F/seed*
        Z^(Mdecl-M0+eps*Bcommon+primeLoss)*
        ∑j:Fin 4,Z^(srcLoss j+lossVector sigma delta reserve paid eps Mcap saving j) := by
  have ha:=CenteredMomentEnergyFirstNormalizedGaussianPowers.actual_normalized_four_powers
    M Hray Sbad hbad η τ C D hC hD hCD E
    K V Z sigma delta reserve paid eps saving Mdecl Mcap Mamp primeLoss
    hK hV hZ hs heps hM hcap hactual hlow hloss hMamp hcard hmod
    upper N (zero_le_one.trans hupper) H hH rmain rerror
  apply ha.trans
  exact finite_power_budget upper 𝒩 C Z eps Bcommon
    (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) primeLoss
    (56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))) F seed N
    hupper (Nat.cast_nonneg _) hZ heps heps1 hncap (by positivity) hF hseed H
    srcLoss (lossVector sigma delta reserve paid eps Mcap saving) hH hbound

end OAI.SevenEighths.CenteredMomentEnergyFirstLowHomogeneousPowers
