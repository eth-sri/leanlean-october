module

public import OAI.NumberTheory.DirichletL.Energy.FirstHighExceptionalPowers
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedFourCoefficients

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstHighFourCoefficients
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic
open CenteredMomentPrimeElements CenteredMomentPrimePool CenteredMomentFirstAmplificationChoice
open CenteredMomentFirstMixedAllowance CenteredMomentFirstScale CenteredMomentCanonicalFirst
open CenteredMomentSecondHeightFamily CenteredMomentAmplifiedRetainedRadius
open CenteredMomentFirstMixedDiagonal CenteredMomentFirstAmplifiedFourCoefficients
open CenteredMomentEnergyFirstHighExceptionalPowers
local notation "Ray"=>RayFourExpansion.RayCharacter

section
variable (η τ:Character) (C D:HeckeIdeal) (hC:Supported C) (hD:Supported D)
  (hCD:primeSupport C=primeSupport D) (E:Finset <| CommonIndex C D)
  (K V Z sigma delta reserve paid eps saving Mdecl Mwidth Mcap:ℝ) (hK:0<K) (hV:0<V) (hZ:1<Z)
  (hs:0≤sigma) (heps:0≤eps) (_hM:0≤Mdecl) (hcap:Mdecl≤Mcap)
  (hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mwidth) (hwidth:Mwidth≤Mdecl)
  (hlow:Real.logb Z V≤Mdecl)
  (hmod:τ.modulus=η.modulus*⟮fixedBadMask⟯*⟮(72:HeckeO)⟯*
    ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D⟯)
include hC hD hCD hK hV hZ hs heps _hM hcap hactual hwidth hlow hmod

theorem actual_main_high_cores :
    let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ);
    let Kmain:=mainCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve;
    ∀j:Fin 4,Z^(-sigma/3)*mainCores (τ.modulus.absNorm:ℝ) V 𝒩 C Z
      (allowance C D Z) Kmain (sigma/3) (Mdecl-M0) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C) j≤
      Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j) := by
  dsimp only
  have hz :=zero_lt_one.trans hZ
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hc:=norm_pos C hC.1
  have hr:0<mainCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve:=by unfold mainCommonRadius;positivity
  have havg:Z^(-sigma/3)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hZ.le <| by linarith
  have hA:Real.logb Z V≤Mdecl:=by linarith
  have hAcap :=hA.trans hcap
  intro j
  fin_cases j
  · have hh:=main_paid_core (τ.modulus.absNorm:ℝ) V 𝒩 C Z (allowance C D Z)
      (mainCommonRadius Z (Real.logb Z 𝒩 D)
        (nominalLog C D ⟮primeSubsetGenerator (fun P =>P.val) E⟯ K V Z)
        (Real.logb Z 𝒩 C) sigma delta reserve)
      (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C)
      hq hV hc hZ (allowance_nonneg _ _ _) <| by linarith
    simpa [lossVector,neg_div] using hh
  · have ht:Z^(-sigma/3)*mainCores (τ.modulus.absNorm:ℝ) V 𝒩 C Z
        (allowance C D Z) (mainCommonRadius Z (Real.logb Z 𝒩 D)
          (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
          (Real.logb Z 𝒩 C) sigma delta reserve) (sigma/3)
        (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C) 1≤
        Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
          4*sigma/3+5*(delta+reserve)/6):=by
      convert (actual_main_exceptional_uniform_cap η τ C D
          ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ hC hD hCD E rfl
          K V Z 0 sigma delta reserve Mwidth hZ hmod hK hV hactual) using 1 ; dsimp [mainCores,reference] ; ring
    apply ht.trans
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    dsimp [lossVector]
    linarith
  · have hh:=actual_main_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve eps hK hV hZ heps hmod
    apply mul_le_mul_of_nonneg_right havg (by
      dsimp [mainCores,reference];positivity) |>.trans
    rw [one_mul]
    apply hh.trans
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    dsimp [lossVector]
    have he:=mul_le_mul_of_nonneg_left hAcap heps
    linarith
  · have hh:=actual_main_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve 0 hK hV hZ (by norm_num) hmod
    simp only [Real.rpow_zero,mul_one,zero_mul,add_zero] at hh
    have hcore:mainCores (τ.modulus.absNorm:ℝ) V 𝒩 C Z
        (allowance C D Z) (mainCommonRadius Z (Real.logb Z 𝒩 D)
          (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
          (Real.logb Z 𝒩 C) sigma delta reserve) (sigma/3)
        (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C) 3≤
        Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
          2*sigma+delta+reserve)*Z^(-saving):=by
      convert (mul_le_mul_of_nonneg_right hh <| Real.rpow_nonneg hz.le <| -saving) using 1 ; dsimp [mainCores,reference] ; ring
    apply mul_le_mul_of_nonneg_left hcore (Real.rpow_nonneg hz.le <| -sigma/3) |>.trans
    exact le_trans (mul_le_mul_of_nonneg_right havg <| by positivity) <| by
        rw [one_mul,←Real.rpow_add hz]
        apply Real.rpow_le_rpow_of_exponent_le hZ.le
        dsimp [lossVector]
        linarith

theorem actual_error_high_cores
    (M:HeckeIdeal)[NeZero M](H:Subgroup (HeckeO⧸M)ˣ)(Sbad:HeckeIdeals)(hbad:fixedBadPrimes⊆Sbad)
    (p:HeckeO)(hp:p∈elementPool (primePool M H Sbad (1/2) 1 <| Z^(sigma/3)))
    (k:ℕ)(hk:k=1 ∨ k=6 ∨ k=7):
    let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ);
    let Kerror:=errorCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve p k;
    ∀j:Fin 4,errorCores p k (τ.modulus.absNorm:ℝ) V 𝒩 C Z
      (allowance C D Z) Kerror (Mdecl-M0) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z k) j≤
      Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j) := by
  dsimp only
  have hz :=zero_lt_one.trans hZ
  have hq:=norm_pos τ.modulus τ.modulus_ne_bot
  have hc:=norm_pos C hC.1
  have hp0 :=elementPool_data _ (fun Q hQ=>primePool_data M H Sbad hbad _ _ _ Q hQ |>.1)
    (fun Q hQ=>primePool_data M H Sbad hbad _ _ _ Q hQ |>.2) p hp |>.1.ne_zero
  have hr:0<errorCommonRadius Z (Real.logb Z 𝒩 D)
      (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
      (Real.logb Z 𝒩 C) sigma delta reserve p k:=by unfold errorCommonRadius;positivity
  have hA:Real.logb Z V≤Mdecl:=by linarith
  have hAcap :=hA.trans hcap
  intro j
  fin_cases j
  · have hh:=error_paid_core p hp0 k hk (τ.modulus.absNorm:ℝ) V 𝒩 C Z (allowance C D Z)
      (errorCommonRadius Z (Real.logb Z 𝒩 D)
        (nominalLog C D ⟮primeSubsetGenerator (fun P =>P.val) E⟯ K V Z)
        (Real.logb Z 𝒩 C) sigma delta reserve p k)
      (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z k)
      hq hV hc hZ (allowance_nonneg _ _ _) <| by linarith
    exact hh
  · have hh:=actual_error_exceptional_uniform_cap η τ C D
      ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ hC hD hCD E rfl
      K V Z 0 sigma delta reserve Mwidth hZ hmod M H Sbad hbad p hp k hk hK hV hactual
    have ht:errorCores p k (τ.modulus.absNorm:ℝ) V 𝒩 C Z
        (allowance C D Z) (errorCommonRadius Z (Real.logb Z 𝒩 D)
          (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
          (Real.logb Z 𝒩 C) sigma delta reserve p k)
        (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z k) 1≤
        Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
          3*sigma/2+5*(delta+reserve)/6):=by
      convert hh using 1 ; dsimp [errorCores,reference] ; ring
    apply ht.trans
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    dsimp [lossVector]
    linarith
  · apply actual_error_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve eps hK hV hZ heps hmod p hp0 k hk |>.trans
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    dsimp [lossVector]
    have he:=mul_le_mul_of_nonneg_left hAcap heps
    linarith
  · have hh:=actual_error_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve 0 hK hV hZ (by norm_num) hmod p hp0 k hk
    simp only [Real.rpow_zero,mul_one,zero_mul,add_zero] at hh
    have hcore:errorCores p k (τ.modulus.absNorm:ℝ) V 𝒩 C Z
        (allowance C D Z) (errorCommonRadius Z (Real.logb Z 𝒩 D)
          (nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z)
          (Real.logb Z 𝒩 C) sigma delta reserve p k)
        (Mdecl-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))) paid eps saving (Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z k) 3≤
        Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ))+
          sigma+delta+reserve)*Z^(-saving):=by
      convert (mul_le_mul_of_nonneg_right hh <| Real.rpow_nonneg hz.le <| -saving) using 1 ; dsimp [errorCores,reference] ; ring
    apply hcore.trans
    rw [←Real.rpow_add hz]
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    dsimp [lossVector]
    linarith

end

theorem actual_high_four_coefficients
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
    (H:Fin 4→ℝ)(hH:∀j,0≤H j):
    let P:=primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3);
    let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ);
    let K0:=nominalLog C D ⟮primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E⟯ K V Z;
    let main:=mainCores (τ.modulus.absNorm:ℝ) V 𝒩 C Z (allowance C D Z)
      (mainCommonRadius Z (Real.logb Z 𝒩 D) K0 (Real.logb Z 𝒩 C) sigma delta reserve)
      (sigma/3) (Mdecl-M0) paid eps saving <| Mwidth/4-Real.logb Z 𝒩 C;
    let error:=fun (p:elementPool P) (i:Fin 3) (_χ:Ray)=>
      errorCores p (errorIndex i+1) (τ.modulus.absNorm:ℝ) V 𝒩 C Z (allowance C D Z)
        (errorCommonRadius Z (Real.logb Z 𝒩 D) K0 (Real.logb Z 𝒩 C)
          sigma delta reserve p <| errorIndex i+1) (Mdecl-M0) paid eps saving <| Mwidth/4-Real.logb Z 𝒩 C-errorRemoval p Z (errorIndex i+1);
    ∀j,averagedCoefficients P ((Mamp+2*sigma)/(sigma/6)) H main error j≤
      56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))*H j*
        Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j+primeLoss) := by
  dsimp only
  have hne:primePool M Hray Sbad (1/2) 1 (Z^(sigma/3)) |>.Nonempty:=by
    apply Finset.card_pos.mp
    exact_mod_cast Real.rpow_pos_of_pos (zero_lt_one.trans hZ) (sigma/3-primeLoss) |>.trans_le hcard
  have hmain:=actual_main_high_cores η τ C D hC hD hCD E K V Z sigma delta reserve paid eps saving
    Mdecl Mwidth Mcap hK hV hZ hs.le heps hM hcap hactual hwidth hlow hmod
  have herror:=fun (p:elementPool (primePool M Hray Sbad (1/2) 1 <| Z^(sigma/3)))
      (i:Fin 3) (χ:Ray)=>
    actual_error_high_cores η τ C D hC hD hCD E K V Z sigma delta reserve paid eps saving
      Mdecl Mwidth Mcap hK hV hZ hs.le heps hM hcap hactual hwidth hlow hmod
      M Hray Sbad hbad p p.property (errorIndex i+1)
      <| by fin_cases i <;> norm_num [errorIndex]
  exact averaged_coefficients_bound _ hne
    (fun Q hQ=>primePool_data M Hray Sbad hbad _ _ _ Q hQ |>.1)
    (fun Q hQ=>primePool_data M Hray Sbad hbad _ _ _ Q hQ |>.2)
    Z (sigma/3) primeLoss ((Mamp+2*sigma)/(sigma/6)) hZ hloss
    (div_nonneg (by linarith) <| by positivity) hcard H _ _ _ hH
    (by simpa only [neg_div] using hmain) herror

end OAI.SevenEighths.CenteredMomentEnergyFirstHighFourCoefficients
