module

public import OAI.NumberTheory.DirichletL.Energy.FirstHighGaussianUniformPowers
public import OAI.NumberTheory.DirichletL.Energy.FirstNormalizedGaussianPowers

public section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstLowHomogeneousPowers

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic CenteredMomentPrimeElements CenteredMomentPrimePool CenteredMomentFirstAmplificationChoice CenteredMomentCanonicalFirst CenteredMomentSecondHeightFamily CenteredMomentAmplifiedRetainedRadius CenteredMomentFirstMixedAllowance CenteredMomentFirstAmplifiedFourCoefficients CenteredMomentFirstCommonReferencePower

local notation "O"=>HeckeFamily.O

local notation "Ray"=>RayFourExpansion.RayCharacter

open CenteredMomentEnergyFirstHighGaussianUniformPowers

theorem actual_low_homogeneous_four_powers
    (M)[NeZero M](Hray)(Sbad:Finset (Ideal O))
    (hbad:fixedBadPrimes⊆Sbad)
    (η τ:Character)(C D:Ideal O)(hC:Supported C)(hD:Supported D)
    (hCD:primeSupport C=primeSupport D)(E)
    (K V Z sigma delta reserve paid eps saving Mdecl Mcap Mamp primeLoss)
    (hK:0<K)(hV:0<V)(hZ:1<Z)(hs:0<sigma)(heps:0≤eps)(hM:0≤Mdecl)
    (hcap:Mdecl≤Mcap)(hactual:Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ)≤Mdecl)
    (hlow:Real.logb Z V≤5*Mdecl/6)(hloss:0≤primeLoss)(hMamp:0≤Mamp)
    (hcard:Z^(sigma/3-primeLoss)≤(primePool M Hray Sbad (1/2) 1 (Z^(sigma/3))).card)
    (hmod:τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span {(72:O)}*
      Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D})
    (upper)(N)(hupper:1≤upper)
    (H:Fin 4→ℝ)(hH:∀j,0≤H j)
    (F seed Bcommon:ℝ)(srcLoss:Fin 4→ℝ)(hF:0≤F)(hseed:0<seed)(heps1:eps≤1)
    (hncap:(C.absNorm:ℝ)≤Z^Bcommon)
    (hbound:∀j,H j≤F*Z^ srcLoss j /seed)
    (rmain)
    (rerror:elementPool (primePool M Hray Sbad (1/2) 1 (Z^(sigma/3)))→Fin 3→Ray→ℝ):
    let P:=primePool M Hray Sbad (1/2) 1 (Z^(sigma/3));
    let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ);
    let K0:=nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z;
    let Kmain:=mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0
      (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve;
    let Kerror:=fun (p:elementPool P)(i:Fin 3)(_:Ray)=>
      errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0
        (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1);
    let alpha:=CenteredMomentSecondChildPowerBudget.powers eps;
    let amain:=fun j=>H j*mainPowers (τ.modulus.absNorm:ℝ) Z Kmain (sigma/3)
      (Mdecl-M0) paid saving rmain j;
    let aerror:=fun (p:elementPool P)(i:Fin 3)(χ:Ray)(j:Fin 4)=>
      H j*errorPowers p (errorIndex i+1) (τ.modulus.absNorm:ℝ) Z (Kerror p i χ)
        (Mdecl-M0) paid saving (rerror p i χ) j;
    ∑j:Fin 4,normalizedPower upper V (C.absNorm:ℝ) (τ.modulus.absNorm:ℝ) Z
      (allowance C D Z) eps
      (sourceCoefficients P ((Mamp+2*sigma)/(sigma/6)) amain aerror alpha j) N (alpha j) ≤
      upper^N*(56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ)))*F/seed *
        Z^(Mdecl-M0+eps*Bcommon+primeLoss)*
        ∑j:Fin 4,Z^(srcLoss j+lossVector sigma delta reserve paid eps Mcap saving j) := by
  have ha:=show let P:=primePool M Hray Sbad (1/2) 1 (Z^(sigma/3)); let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let K0:=nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z; let Kmain:=mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve; let Kerror:=fun (p:elementPool P)(i:Fin 3)(_:Ray)=> errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1); let alpha:=CenteredMomentSecondChildPowerBudget.powers eps; let amain:=fun j=>H j*mainPowers (τ.modulus.absNorm:ℝ) Z Kmain (sigma/3) (Mdecl-M0) paid saving rmain j; let aerror:=fun (p:elementPool P)(i:Fin 3)(χ:Ray)(j:Fin 4)=> H j*errorPowers p (errorIndex i+1) (τ.modulus.absNorm:ℝ) Z (Kerror p i χ) (Mdecl-M0) paid saving (rerror p i χ) j; ∑j:Fin 4,normalizedPower upper V (C.absNorm:ℝ) (τ.modulus.absNorm:ℝ) Z (allowance C D Z) eps (sourceCoefficients P ((Mamp+2*sigma)/(sigma/6)) amain aerror alpha j) N (alpha j) ≤ (C.absNorm:ℝ)^eps*∑j:Fin 4,(upper^N)^ alpha j * (56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))*H j* Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j+primeLoss)) by
      dsimp only
      have hn:=actual_power_reference_identity
        (primePool M Hray Sbad (1/2) 1 (Z^(sigma/3))) ((Mamp+2*sigma)/(sigma/6))
        upper V C.absNorm τ.modulus.absNorm Z (allowance C D Z) eps N H
        (mainCommonRadius Z (Real.logb Z D.absNorm)
          (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
          (Real.logb Z C.absNorm) sigma delta reserve)
        (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid saving rmain
        (fun p i χ=>errorCommonRadius Z (Real.logb Z D.absNorm)
          (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
          (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1))
        rerror hV (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1) (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot) (zero_lt_one.trans hZ)
      have hav:=show let P:=primePool M Hray Sbad (1/2) 1 (Z^(sigma/3)); let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let K0:=nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z; let main:=mainCores (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) (mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve) (sigma/3) (Mdecl-M0) paid eps saving rmain; let error:=fun (p:elementPool P) (i:Fin 3) (χ:Ray)=> errorCores p (errorIndex i+1) (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) (errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) K0 (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1)) (Mdecl-M0) paid eps saving (rerror p i χ); ∀j,averagedCoefficients P ((Mamp+2*sigma)/(sigma/6)) H main error j≤ 56*((Mamp+2*sigma)/(sigma/6)+1872*(Fintype.card Ray:ℝ))*H j* Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j+primeLoss) by
          dsimp only
          have hmain:=show let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let Kmain:=mainCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve; ∀j:Fin 4,Z^(-sigma/3)*mainCores (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) Kmain (sigma/3) (Mdecl-M0) paid eps saving rmain j≤ Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j) by
              dsimp only
              have hz:0<Z:=zero_lt_one.trans hZ
              have hq:=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot
              have hr:0<mainCommonRadius Z (Real.logb Z D.absNorm)
                  (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P=>P.val) E}) K V Z)
                  (Real.logb Z C.absNorm) sigma delta reserve:=by unfold mainCommonRadius;positivity
              have havg:Z^(-sigma/3)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hZ.le (by linarith)
              intro j
              fin_cases j
              · simpa [lossVector,neg_div] using main_paid_core τ.modulus.absNorm V _ Z (allowance C D Z)
                        _
                        (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving rmain
                        hq hV (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1) hZ (allowance_nonneg _ _ _) (by linarith)
              · apply (show Z^(-sigma/3)*mainCores τ.modulus.absNorm V C.absNorm Z (allowance C D Z) (mainCommonRadius Z (Real.logb Z D.absNorm) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z C.absNorm) sigma delta reserve) (sigma/3) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving rmain 1≤ Z^(Real.logb Z V-5*(Real.logb Z K+Real.logb Z η.modulus.absNorm)/6+ 4*sigma/3+5*(delta+reserve)/6) by
                    convert OAI.SevenEighths.CenteredMomentFirstMixedExceptionalLow.actual_main_exceptional_reference η τ C D
                            (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) hC hD hCD E rfl
                            K V Z 0 sigma delta reserve rmain hZ hmod hK hV using 1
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
            Z _ primeLoss _ hZ hloss
            (div_nonneg (by linarith) (by positivity)) hcard H _ _ _ hH
            (by simpa only [neg_div] using hmain) (fun p
                    i χ=>
                  show let M0:=Real.logb Z K+Real.logb Z (η.modulus.absNorm:ℝ); let Kerror:=errorCommonRadius Z (Real.logb Z (D.absNorm:ℝ)) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z (C.absNorm:ℝ)) sigma delta reserve p (errorIndex i+1); ∀j:Fin 4,errorCores p (errorIndex i+1) (τ.modulus.absNorm:ℝ) V (C.absNorm:ℝ) Z (allowance C D Z) Kerror (Mdecl-M0) paid eps saving (rerror p i χ) j≤ Z^(Mdecl-M0+lossVector sigma delta reserve paid eps Mcap saving j) by
                      have hp := p.property
                      have hk : errorIndex i+1 =1 ∨ errorIndex i+1 =6 ∨ errorIndex i+1 =7 := (by fin_cases i <;> norm_num [errorIndex])
                      dsimp only
                      have hz:0<Z:=zero_lt_one.trans hZ
                      have hp0 := (elementPool_data _ (fun Q hQ=>(primePool_data M Hray Sbad hbad _ _ _ Q hQ).1)
                            (fun Q hQ=>(primePool_data M Hray Sbad hbad _ _ _ Q hQ).2) p hp).1.ne_zero
                      intro j
                      fin_cases j
                      · simpa [lossVector] using error_paid_core p hp0 (errorIndex i+1) hk _ V _ Z (allowance C D Z)
                                _
                                (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (rerror p i χ)
                                (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos τ.modulus τ.modulus_ne_bot) hV (OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1) hZ (allowance_nonneg _ _ _) (by linarith)
                      · apply (show errorCores p (errorIndex i+1) τ.modulus.absNorm V C.absNorm Z (allowance C D Z) (errorCommonRadius Z (Real.logb Z D.absNorm) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1)) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (rerror p i χ) 1≤ Z^(Real.logb Z V-5*(Real.logb Z K+Real.logb Z η.modulus.absNorm)/6+ 3*sigma/2+5*(delta+reserve)/6) by
                            convert OAI.SevenEighths.CenteredMomentFirstMixedExceptionalLow.actual_error_exceptional_reference η τ C D
                                    (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) hC hD hCD E rfl
                                    K V Z 0 sigma delta reserve (rerror p i χ) hZ hmod M Hray Sbad hbad p hp (errorIndex i+1) hk hK hV using 1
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
                        apply (show errorCores p (errorIndex i+1) τ.modulus.absNorm V C.absNorm Z (allowance C D Z) (errorCommonRadius Z (Real.logb Z D.absNorm) (nominalLog C D (Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}) K V Z) (Real.logb Z C.absNorm) sigma delta reserve p (errorIndex i+1)) (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) paid eps saving (rerror p i χ) 3≤ Z^(Real.logb Z V-(Real.logb Z K+Real.logb Z η.modulus.absNorm)+ sigma+delta+reserve)*Z^(-saving) by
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
    (Mdecl-(Real.logb Z K+Real.logb Z η.modulus.absNorm)) primeLoss
    (56*((Mamp+2*sigma)/(sigma/6)+1872* Fintype.card Ray)) F seed N
    hupper (Nat.cast_nonneg _) hZ heps heps1 hncap (by positivity) hF hseed H
    srcLoss (lossVector sigma delta reserve paid eps Mcap saving) hH hbound
