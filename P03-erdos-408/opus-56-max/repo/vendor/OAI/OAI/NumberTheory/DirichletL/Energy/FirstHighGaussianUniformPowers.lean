module

public import OAI.NumberTheory.DirichletL.Energy.FirstGaussianProfileWeights
public import OAI.NumberTheory.DirichletL.Energy.FirstHighNormalizedGaussianPowers

public section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstHighGaussianUniformPowers

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic CenteredMomentPrimeElements CenteredMomentPrimePool CenteredMomentFirstAmplificationChoice CenteredMomentCanonicalFirst CenteredMomentSecondHeightFamily CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstMixedAllowance CenteredMomentFirstAmplifiedFourCoefficients CenteredMomentFirstCommonReferencePower CenteredMomentSecondChildPowerBudget

local notation "O"=>HeckeFamily.O

local notation "Ray"=>RayFourExpansion.RayCharacter

lemma finite_power_budget (upper nc Z eps Bcommon deficit primeLoss G F seed:ℝ)
    (N)(hupper:1≤upper)(hnc:0≤nc)(hZ:1<Z)(heps:0≤eps)(heps1:eps≤1)
    (hncap:nc≤Z^Bcommon)(hG:0≤G)(_hF:0≤F)(_hseed:0<seed)
    (H srcLoss actualLoss:Fin 4→ℝ)(hH:∀j,0≤H j)
    (hbound:∀j,H j≤F*Z^ srcLoss j /seed):
    nc^eps* ∑j:Fin 4,(upper^N)^ powers eps j *
      (G*H j*Z^(deficit+actualLoss j+primeLoss)) ≤
      upper^N*G*F/seed *Z^(deficit+eps*Bcommon+primeLoss)*
        ∑j:Fin 4,Z^(srcLoss j+actualLoss j) :=by
  have hz := zero_lt_one.trans hZ
  have hncPow:nc^eps≤Z^(eps*Bcommon):=by
    have hh:=Real.rpow_le_rpow hnc hncap heps
    simpa only [←Real.rpow_mul hz.le,mul_comm Bcommon eps] using hh
  have hup (j:Fin 4):(upper^N)^ powers eps j ≤upper^N:=by
    simpa  using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hupper) (show powers eps j≤1 by fin_cases j <;> simp [powers] <;> linarith)
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hj0:=hH j
  calc
    _≤Z^(eps*Bcommon)*(upper^N*(G*(F*Z^ srcLoss j /seed)*Z^(deficit+actualLoss j+primeLoss))):=by
      apply mul_le_mul hncPow _ (by positivity) (by positivity)
      apply mul_le_mul (hup j) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hz.le _)
      exact mul_le_mul_of_nonneg_left (hbound j) hG
    _= upper^N*G*F/seed *Z^(deficit+eps*Bcommon+primeLoss)*Z^(srcLoss j+actualLoss j):=by
      calc
        _= upper^N*G*F/seed *(Z^(eps*Bcommon)*Z^ srcLoss j *Z^(deficit+actualLoss j+primeLoss)):=by ring
        _=_:=by
          rw [←Real.rpow_add hz, ←Real.rpow_add hz, show eps*Bcommon + srcLoss j + (deficit+actualLoss j+primeLoss) =
            deficit+eps*Bcommon+primeLoss +(srcLoss j+actualLoss j) by ring,
            Real.rpow_add hz]
          ring

theorem actual_high_homogeneous_four_powers
    (M)[NeZero M](Hray)(Sbad:Finset (Ideal O))
    (hbad:fixedBadPrimes⊆Sbad)
    (η τ:Character)(C D:Ideal O)(hC:Supported C)(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(E)
    (K V Z sigma delta reserve paid eps saving Mdecl Mwidth Mcap Mamp primeLoss)
    (hK:0<K)(hV:0<V)(hZ:1<Z)(hs:0<sigma)(heps:0≤eps)(hM:0≤Mdecl)
    (hcap:Mdecl≤Mcap)(hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mwidth)(hwidth:Mwidth≤Mdecl)
    (hlow:Real.logb Z V≤Mdecl)(hloss:0≤primeLoss)(hMamp:0≤Mamp)
    (hcard:Z^(sigma/3-primeLoss)≤(primePool M Hray Sbad (1/2) 1 (Z^(sigma/3))).card)
    (hmod:τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span {(72:O)}*
      Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D})
    (upper)(N)(hupper:1≤upper)
    (H:Fin 4→ℝ)(hH:∀j,0≤H j)
    (F seed Bcommon:ℝ)(srcLoss:Fin 4→ℝ)(hF:0≤F)(hseed:0<seed)(heps1:eps≤1)
    (hncap:(C.absNorm:ℝ)≤Z^Bcommon)
    (hbound:∀j,H j≤F*Z^ srcLoss j /seed):
    let P:=primePool M Hray Sbad (1/2) 1 (Z^(sigma/3));
    let M0:=Real.logb Z K+Real.logb Z η.modulus.absNorm ;
    let K0:=nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z;
    let Kmain:=mainCommonRadius Z (Real.logb Z D.absNorm) K0
      (Real.logb Z C.absNorm) sigma delta reserve;
    let Kerror:=fun (p:elementPool P) i _ =>
      errorCommonRadius Z (Real.logb Z D.absNorm) K0
        (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1);
    let alpha:=CenteredMomentSecondChildPowerBudget.powers eps;
    let amain:=fun j=>H j*mainPowers τ.modulus.absNorm Z Kmain (sigma/3)
      (Mdecl-M0) paid saving (Mwidth/4-Real.logb Z C.absNorm) j;
    let aerror:=fun (p:elementPool P) i χ j =>
      H j*errorPowers p (errorIndex i+1) τ.modulus.absNorm Z (Kerror p i χ)
        (Mdecl-M0) paid saving (Mwidth/4-Real.logb Z C.absNorm -errorRemoval p Z (errorIndex i+1)) j;
    ∑j:Fin 4,normalizedPower upper V C.absNorm τ.modulus.absNorm Z
      (allowance C D Z) eps
      (sourceCoefficients P ((Mamp+2*sigma)/(sigma/6)) amain aerror alpha j) N (alpha j) ≤
      upper^N*(56*((Mamp+2*sigma)/(sigma/6)+1872* Fintype.card Ray))*F/seed *
        Z^(Mdecl-M0+eps*Bcommon+primeLoss)*
        ∑j:Fin 4,Z^(srcLoss j+lossVector sigma delta reserve paid eps Mcap saving j) := by
  have ha:=show let P:=primePool M Hray Sbad (1/2) 1 (Z^(sigma/3)); let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let K0:=nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z; let Kmain:=mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve; let Kerror:=fun (p:elementPool P)(i:Fin 3)(_:Ray)=> errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1); let alpha:=CenteredMomentSecondChildPowerBudget.powers eps; let amain:=fun j=>H j*mainPowers (τ.modulus.absNorm:ℝ) Z Kmain (sigma/3) (Mdecl-M0) paid saving (Mwidth/4-Real.logb Z (C.absNorm:ℝ)) j; let aerror:=fun (p:elementPool P)(i:Fin 3)(χ:Ray)(j:Fin 4)=> H j*errorPowers p (errorIndex i+1) (τ.modulus.absNorm:ℝ) Z (Kerror p i χ) (Mdecl-M0) paid saving (Mwidth/4-Real.logb Z (C.absNorm:ℝ)-errorRemoval p Z (errorIndex i+1)) j; ∑j:Fin 4,normalizedPower upper V (C.absNorm:ℝ) (τ.modulus.absNorm:ℝ) Z (allowance C D Z) eps (sourceCoefficients P ((Mamp+2*sigma)/(sigma/6)) amain aerror alpha j) N (alpha j) ≤ (C.absNorm:ℝ)^eps*∑j:Fin 4,(upper^N)^ alpha j * (56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))*H j* Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j+primeLoss)) by
      dsimp only
      have hn:=actual_power_reference_identity
        (primePool M Hray Sbad (1/2) 1 (Z^(sigma/3))) ((Mamp+2*sigma)/(sigma/6))
        upper V C.absNorm τ.modulus.absNorm Z (allowance C D Z) eps N H
        (mainCommonRadius Z (Real.logb Z D.absNorm)
          (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
          (Real.logb Z C.absNorm) sigma delta reserve)
        (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid saving (Mwidth/4-Real.logb Z C.absNorm)
        (fun p i χ=>errorCommonRadius Z (Real.logb Z D.absNorm)
          (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
          (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1))
        (fun p i χ=>Mwidth/4-Real.logb Z C.absNorm-errorRemoval p Z (errorIndex i+1)) hV (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1) (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot) (zero_lt_one.trans hZ)
      have hav:=show let P:=primePool M Hray Sbad (1/2) 1 (Z^(sigma/3)); let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let K0:=nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z; let main:=mainCores (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) (mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve) (sigma/3) (Mdecl-M0) paid eps saving (Mwidth/4-Real.logb Z (C.absNorm:ℝ)); let error:=fun (p:elementPool P) (i:Fin 3) (_χ:Ray)=> errorCores p (errorIndex i+1) (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) (errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1)) (Mdecl-M0) paid eps saving (Mwidth/4-Real.logb Z (C.absNorm:ℝ)-errorRemoval p Z (errorIndex i+1)); ∀j,averagedCoefficients P ((Mamp+2*sigma)/(sigma/6)) H main error j≤ 56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))*H j* Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j+primeLoss) by
          dsimp only
          have hmain:=show let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let Kmain:=mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve; ∀j:Fin 4,Z^(-sigma/3)*mainCores (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) Kmain (sigma/3) (Mdecl-M0) paid eps saving (Mwidth/4-Real.logb Z (C.absNorm:ℝ)) j≤ Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j) by
              dsimp only
              have hz:0<Z:=zero_lt_one.trans hZ
              have hr:0<mainCommonRadius Z (Real.logb Z D.absNorm)
                  (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
                  (Real.logb Z C.absNorm) sigma delta reserve:=by unfold mainCommonRadius;positivity
              have havg:Z^(-sigma/3)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hZ.le (by linarith)
              intro j
              fin_cases j
              · simpa [lossVector,neg_div] using main_paid_core τ.modulus.absNorm V C.absNorm Z (allowance C D Z)
                        (mainCommonRadius Z (Real.logb Z D.absNorm)
                          (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
                          (Real.logb Z C.absNorm) sigma delta reserve)
                        (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (Mwidth/4-Real.logb Z C.absNorm)
                        (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot) hV (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1) hZ (allowance_nonneg _ _ _) (by linarith)
              · apply (show Z^(-sigma/3)*mainCores τ.modulus.absNorm V C.absNorm Z (allowance C D Z) (mainCommonRadius Z (Real.logb Z D.absNorm) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z C.absNorm) sigma delta reserve) (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (Mwidth/4-Real.logb Z C.absNorm) 1≤ Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z η.modulus.absNorm)+ 4*sigma/3+5*(delta+reserve)/6) by
                    convert OAI.SevenEighths.CenteredMomentEnergyFirstHighExceptionalPowers.actual_main_exceptional_uniform_cap η τ C D
                            (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) hC hD hCD E rfl
                            K V Z 0 sigma delta reserve Mwidth hZ hmod hK hV hactual using 1
                    dsimp [mainCores,reference]
                    ring).trans
                apply Real.rpow_le_rpow_of_exponent_le hZ.le
                dsimp [lossVector]
                linarith
              · apply (mul_le_mul_of_nonneg_right havg (by
                    dsimp [mainCores,reference]
                    positivity)).trans
                rw [one_mul]
                apply (OAI.SevenEighths.CenteredMomentFirstMixedDiagonal.actual_main_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve eps hK hV hZ heps hmod).trans
                apply Real.rpow_le_rpow_of_exponent_le hZ.le
                dsimp [lossVector]
                linarith [mul_le_mul_of_nonneg_left ((show Real.logb Z V≤Mdecl by linarith).trans hcap) heps]
              · have hh:=OAI.SevenEighths.CenteredMomentFirstMixedDiagonal.actual_main_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve 0 hK hV hZ (by norm_num) hmod
                simp only [Real.rpow_zero,mul_one,zero_mul,add_zero] at hh
                apply (mul_le_mul_of_nonneg_left (by
                        convert mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hz.le (-saving)) using 1
                        dsimp [mainCores,reference]
                        ring) (Real.rpow_nonneg hz.le (-sigma/3))).trans
                calc
                  _≤_:=mul_le_mul_of_nonneg_right havg (by positivity)
                  _≤_:=by
                    rw [one_mul,←Real.rpow_add hz]
                    apply Real.rpow_le_rpow_of_exponent_le hZ.le
                    dsimp [lossVector]
                    linarith
          exact averaged_coefficients_bound _ (by
              apply Finset.card_pos.mp
              exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) (sigma/3-primeLoss)).trans_le hcard)
            (fun Q hQ=>(primePool_data M Hray Sbad hbad _ _ _ Q hQ).1)
            (fun Q hQ=>(primePool_data M Hray Sbad hbad _ _ _ Q hQ).2)
            Z (sigma/3) primeLoss ((Mamp+2*sigma)/(sigma/6)) hZ hloss
            (div_nonneg (by linarith) (by positivity)) hcard H _ _ _ hH
            (by simpa only [neg_div] using hmain) (fun (p:elementPool (primePool M Hray Sbad (1/2) 1 (Z^(sigma/3))))
                    (i:Fin 3) (χ:Ray)=>
                  show let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let Kerror:=errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1); ∀j:Fin 4,errorCores p (errorIndex i+1) (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) Kerror (Mdecl-M0) paid eps saving (Mwidth/4-Real.logb Z (C.absNorm:ℝ)-errorRemoval p Z (errorIndex i+1)) j≤ Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j) by
                      have hp := p.property
                      have hk : errorIndex i+1 =1 ∨ errorIndex i+1 =6 ∨ errorIndex i+1 =7 := (by fin_cases i <;> norm_num [errorIndex])
                      dsimp only
                      have hz:0<Z:=zero_lt_one.trans hZ
                      have hp0 := (elementPool_data _ (fun Q hQ=>(primePool_data M Hray Sbad hbad _ _ _ Q hQ).1)
                            (fun Q hQ=>(primePool_data M Hray Sbad hbad _ _ _ Q hQ).2) p hp).1.ne_zero
                      intro j
                      fin_cases j
                      · simpa [lossVector] using error_paid_core p hp0 (errorIndex i+1) hk τ.modulus.absNorm V C.absNorm Z (allowance C D Z)
                                (errorCommonRadius Z (Real.logb Z D.absNorm)
                                  (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
                                  (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1))
                                (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (Mwidth/4-Real.logb Z C.absNorm-errorRemoval p Z (errorIndex i+1))
                                (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot) hV (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1) hZ (allowance_nonneg _ _ _) (by linarith)
                      · apply (show errorCores p (errorIndex i+1) τ.modulus.absNorm V C.absNorm Z (allowance C D Z) (errorCommonRadius Z (Real.logb Z D.absNorm) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1)) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (Mwidth/4-Real.logb Z C.absNorm-errorRemoval p Z (errorIndex i+1)) 1≤ Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z η.modulus.absNorm)+ 3*sigma/2+5*(delta+reserve)/6) by
                            convert OAI.SevenEighths.CenteredMomentEnergyFirstHighExceptionalPowers.actual_error_exceptional_uniform_cap η τ C D
                                    (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) hC hD hCD E rfl
                                    K V Z 0 sigma delta reserve Mwidth hZ hmod M Hray Sbad hbad p hp (errorIndex i+1) hk hK hV hactual using 1
                            dsimp [errorCores,reference]
                            ring).trans
                        apply Real.rpow_le_rpow_of_exponent_le hZ.le
                        dsimp [lossVector]
                        linarith
                      · apply (OAI.SevenEighths.CenteredMomentFirstMixedDiagonal.actual_error_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve eps hK hV hZ heps hmod p hp0 (errorIndex i+1) hk).trans
                        apply Real.rpow_le_rpow_of_exponent_le hZ.le
                        dsimp [lossVector]
                        linarith [mul_le_mul_of_nonneg_left ((show Real.logb Z V≤Mdecl by linarith).trans hcap) heps]
                      · have hh:=OAI.SevenEighths.CenteredMomentFirstMixedDiagonal.actual_error_diagonal η τ C D hC hD hCD E K V Z sigma delta reserve 0 hK hV hZ (by norm_num) hmod p hp0 (errorIndex i+1) hk
                        simp only [Real.rpow_zero,mul_one,zero_mul,add_zero] at hh
                        apply (show errorCores p (errorIndex i+1) τ.modulus.absNorm V C.absNorm Z (allowance C D Z) (errorCommonRadius Z (Real.logb Z D.absNorm) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1)) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (Mwidth/4-Real.logb Z C.absNorm-errorRemoval p Z (errorIndex i+1)) 3≤ Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z η.modulus.absNorm)+ sigma+delta+reserve)*Z^(-saving) by
                            convert mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hz.le (-saving)) using 1
                            dsimp [errorCores,reference]
                            ring).trans
                        rw [←Real.rpow_add hz]
                        apply Real.rpow_le_rpow_of_exponent_le hZ.le
                        dsimp [lossVector]
                        linarith)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [hn j]
      exact (mul_le_mul_of_nonneg_left (hav j) (by positivity)).trans_eq (by ring)
  apply ha.trans
  exact finite_power_budget upper C.absNorm Z eps Bcommon
    _ primeLoss
    _ F seed N
    hupper (Nat.cast_nonneg _) hZ heps heps1 hncap (by positivity) hF hseed H
    srcLoss _ hH hbound
