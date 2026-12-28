module

public import OAI.NumberTheory.DirichletL.Moments.FirstDivisorCommonBound
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedWindow

public section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentFirstReferenceBlock

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ConcretePrimeRowBridge CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput CenteredMomentFirstPhysicalSource CenteredMomentCanonicalFirst RayFourExpansion CenteredMomentSecondWindowBudget CenteredMomentSectorLocalization CenteredMomentLogDyadic CenteredMomentMobiusRegroup CenteredMomentSecondHeightFamily CenteredMomentOriginalCommonHarmonic CenteredMomentFirstMixedAllowance CenteredMomentFirstWindowBudgets CenteredMomentRankinRadical

local notation "O"=>HeckeFamily.O

theorem actual_reference_block (W) (decay J₁ J₂)
    (B δ:ℝ)(hB:0≤B)(hδ:0<δ):
    ∃Cb:ℝ,0<Cb ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀{ι:Type*}[Fintype ι][DecidableEq ι],∀s:Input ι,∀R seed:Ideal O,
    ∀a₁ a₂:ℝ,0<a₁→0<a₂→
    (∀x,s.W₁ x≠0→a₁≤x)→(∀x,s.W₂ x≠0→a₂≤x)→
    ∀(C D:Ideal O)(hC:Supported C)(hD:Supported D),primeSupport C=primeSupport D→
    ∀E:Finset (CommonIndex C D),∀ξ₁ ξ₂:RayCharacter,
    ∀F:FixedPair s.η C D hC E ξ₁ ξ₂,∀rows:Finset O,∀K:ℝ,0<K→∀n:Fin 4→ℤ,
    sourceRadius s/ D.absNorm ≤Z^B→∀EL ER:Fin 4→ℝ,(∀i,0≤EL i)→(∀i,0≤ER i)→
    let V:=volume s;
    let refL:= F.left.modulus.absNorm *(V/ C.absNorm)^2*Z^ allowance C D Z ;
    let refR:= F.right.modulus.absNorm *(V/ D.absNorm)^2*Z^ allowance D C Z ;
    (∀L∈divisorPool Finset.univ
      (fun b=>Ideal.span {element C D hD.1 (original s R seed).columns b}),
      L.absNorm ≤sourceRadius s/ D.absNorm →Squarefree L→∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy (original s R seed) C hC (fixedPair s.η C D hC E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re≤
        (∑i,refL*EL i)/ L.absNorm *(1+‖v‖)^(2*J₁))→
    (∀L∈divisorPool Finset.univ
      (fun b=>Ideal.span {element C D hD.1 (original s R seed).columns b}),
      L.absNorm ≤sourceRadius s/ D.absNorm →Squarefree L→∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy (original s R seed) D hD (fixedPair s.η C D hC E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile (dyadicScale (n 1))).re≤
        (∑i,refR*ER i)/ L.absNorm *(1+‖v‖)^(2*J₂))→
    (1+dyadicScale (n 0)*dyadicScale (n 1)/(dyadicScale (n 2)*dyadicScale (n 3)))^decay*
      ‖block s.η (fixedBadMask*idealGenerator R) 1 s.t (original s R seed).columns
        (original s R seed).beta C D hC hD E rows W (fun _=>logAnnulus)
        K (dyadicScale (n 0)) (dyadicScale (n 1)) (dyadicScale (n 2)) (dyadicScale (n 3))‖/V≤
      Cb*Z^δ*(‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏i,s.lo i)*a₁*a₂))*
        fixedPresentationCost*K* s.η.modulus.absNorm /(commonRadical C D).absNorm)*
      ∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (EL i)*windowBudget J₂ s.t (ER j) :=by
  obtain ⟨Cb,hCb,hev⟩:=CenteredMomentFirstDivisorCommonBound.actual_supported_annular_harmonic
    W decay J₁ J₂ B δ hB hδ
  refine ⟨Cb,hCb,?_⟩
  filter_upwards [hev] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro ι _ _ s R seed a₁ a₂ ha₁ ha₂ hs₁ hs₂ C D hC hD hCD E ξ₁ ξ₂ F rows K hK n hcap EL ER hEL hER
    V refL refR hleft hright
  have hz:0≤Z:=zero_le_one.trans hZ.1.le
  have hf:0≤fixedPresentationCost:=fixedPresentationCost_pos.le
  have hprodlo:0≤∏i,s.lo i:=Finset.prod_nonneg (fun i _=>(s.lo_pos i).le)
  have hRR:0≤refR:=by positivity
  have hLE := fun i=>mul_nonneg (show 0≤refL by positivity) (hEL i)
  have hRE:∀i:Fin 4,0≤refR*ER i:=fun i=>mul_nonneg hRR (hER i)
  by_cases hn:block s.η (fixedBadMask*idealGenerator R) 1 s.t (original s R seed).columns
      (original s R seed).beta C D hC hD E rows W (fun _=>logAnnulus)
      K (dyadicScale (n 0)) (dyadicScale (n 1)) (dyadicScale (n 2)) (dyadicScale (n 3))=0
  · simp only [hn,norm_zero,mul_zero,zero_div]
    have he:0≤∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (EL i)*windowBudget J₂ s.t (ER j):=
      Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>mul_nonneg
        (windowBudget_nonneg _ _ _) (windowBudget_nonneg _ _ _)))
    positivity
  · have hh:=div_le_div_of_nonneg_right ((hZ.2 s.η (original s R seed) s.t C D hC hD hCD E rows K hK n
        (sourceRadius s) (fun I hI=>(original_column_norm s R seed I (by
            by_contra hn
            linarith [hs₁ 0 hn]) (by
            by_contra hn
            linarith [hs₂ 0 hn]) hI).2)
        hcap (∑i,refL*EL i) (∑i,refR*ER i)
        (Finset.sum_nonneg (fun i _=>hLE i)) (Finset.sum_nonneg (fun i _=>hRE i)) hleft hright).trans (mul_le_mul_of_nonneg_left (show windowBudget J₁ s.t (∑i∈Finset.univ,(fun i=>refL*EL i) i)*windowBudget J₂ s.t (∑j∈Finset.univ,(fun i=>refR*ER i) j)≤ ∑i∈Finset.univ,∑j∈Finset.univ,windowBudget J₁ s.t ((fun i=>refL*EL i) i)*windowBudget J₂ s.t ((fun i=>refR*ER i) j) by
            apply (mul_le_mul (windowBudget_sum Finset.univ (fun i=>refL*EL i) (fun i _=>hLE i) J₁ s.t) (windowBudget_sum Finset.univ (fun i=>refR*ER i) (fun i _=>hRE i) J₂ s.t)
                  (windowBudget_nonneg J₂ s.t _) (Finset.sum_nonneg (fun i _=>windowBudget_nonneg J₁ s.t ((fun i=>refL*EL i) i)))).trans_eq
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]) (by positivity))) (volume_pos s).le
    calc
      _ ≤ _ := hh
      _ = Cb*Z^δ*(‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖/V*
          ∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (refL*EL i)*windowBudget J₂ s.t (refR*ER j)) := by ring
      _ ≤ _ := by convert (mul_le_mul_of_nonneg_left (show let V:=OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData; ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖/V* ∑i:Fin 4,∑j:Fin 4, windowBudget J₁ s.t ((F.left.modulus.absNorm:ℝ)*(V/(C.absNorm:ℝ))^2*Z^ allowance C D Z *EL i)* windowBudget J₂ s.t ((F.right.modulus.absNorm:ℝ)*(V/(D.absNorm:ℝ))^2*Z^ allowance D C Z *ER j) ≤ ‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏i,s.lo i)*a₁*a₂))*fixedPresentationCost*K* (s.η.modulus.absNorm:ℝ)/(commonRadical C D).absNorm * ∑i:Fin 4,∑j:Fin 4,windowBudget J₁ s.t (EL i)*windowBudget J₂ s.t (ER j) by
          have hA := (dyadicScale_pos _)
          have hB := (dyadicScale_pos _)
          have hZ := hZ.1
          dsimp only
          rw [Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mul_sum,Finset.mul_sum]
          apply Finset.sum_le_sum
          intro j hj
          have hqL:0<(F.left.modulus.absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos _ F.left.modulus_ne_bot
          have hCpos:=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1
          have hV:=OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume_pos s.toData
          have hei:=hEL i
          have hh':=mul_le_mul_of_nonneg_right (by
              obtain ⟨hl,hr⟩:=OAI.SevenEighths.CenteredMomentFirstPhysicalSourceSupport.block_reference_lower s.η (fixedBadMask*idealGenerator R) 1 s.t ((original s R seed).columns)
                (CenteredMomentOriginalCommonHarmonic.coefficient s R seed) C D hC hD E rows W (fun _=>logAnnulus)
                K (dyadicScale (n 0)) (dyadicScale (n 1)) (dyadicScale (n 2)) (dyadicScale (n 3)) ((∏i,s.lo i)*a₁*a₂) (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData) (Real.log 4) hA hB
                (fun I hi=>OAI.SevenEighths.CenteredMomentFirstPhysicalSourceSupport.original_column_lower s R seed I a₁ a₂ ha₁.le ha₂.le hs₁ hs₂ hi) (fun _ x hx=>by
                    have hh:=logAnnulus_support hx
                    exact abs_le.mpr ⟨hh.1,hh.2.trans (Real.log_nonneg (by norm_num))⟩) hn
              exact show ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖/ OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData * Real.sqrt ((F.left.modulus.absNorm:ℝ)*(OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData /(C.absNorm:ℝ))^2*Z^ allowance C D Z * EL i * ((F.right.modulus.absNorm:ℝ)*(OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData /(D.absNorm:ℝ))^2*Z^ allowance D C Z * ER j))≤ ‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏ i, s.lo i) * a₁ * a₂))*fixedPresentationCost*K*(s.η.modulus.absNorm:ℝ)/ (commonRadical C D).absNorm*Real.sqrt (EL i * ER j) by
                  have ha := (show 0<(∏i,s.lo i)*a₁*a₂ from mul_pos (mul_pos (Finset.prod_pos (fun i _=>s.lo_pos i)) ha₁) ha₂)
                  have hT := (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume_pos s.toData)
                  have hF:0<fixedPresentationCost:=fixedPresentationCost_pos
                  have hNC:0<(C.absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos C hC.1
                  have hND:0<(D.absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos D hD.1
                  have hNR:0<((Ideal.span {activeConductor C D}).absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.active_norm_pos C D
                  have hP:0<((commonRadical C D).absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos _ (commonRadical_ne_zero C D)
                  have hqL:0<(F.left.modulus.absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos _ F.left.modulus_ne_bot
                  have hqR:0<(F.right.modulus.absNorm:ℝ):=OAI.SevenEighths.CenteredMomentFirstScale.norm_pos _ F.right.modulus_ne_bot
                  have he:0<‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)‖:=
                    norm_pos_iff.mpr (OAI.ConcreteTraceCRT.eisEmbedding_ne_zero (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (OAI.SevenEighths.CenteredMomentFirstCanonicalFamily.subsetGenerator_supported C D hC E)))
                  have hrpos:0<‖OAI.ConcreteTraceCRT.eisEmbedding (activeConductor C D)‖:=
                    norm_pos_iff.mpr (OAI.ConcreteTraceCRT.eisEmbedding_ne_zero (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supported_element_ne_zero _ (OAI.SevenEighths.CenteredMomentFirstCanonicalFamily.activeConductor_supported C D hC)))
                  have haR:=show Real.sqrt ((Ideal.span {activeConductor C D}).absNorm:ℝ)/Real.sqrt (↑(Ideal.absNorm C) * ↑(Ideal.absNorm D))*Z^((allowance C D Z+allowance D C Z)/2)≤1/((commonRadical C D).absNorm:ℝ) by
                      have hh: (allowance C D Z+allowance D C Z)*Real.log Z≤Real.log (↑(Ideal.absNorm C))+Real.log (↑(Ideal.absNorm D))-2*Real.log ((commonRadical C D).absNorm:ℝ)-Real.log ((Ideal.span {activeConductor C D}).absNorm:ℝ):=
                        (le_div_iff₀ (Real.log_pos hZ)).mp (by
                            convert show allowance C D Z+allowance D C Z≤ Real.logb Z (C.absNorm:ℝ)+Real.logb Z (D.absNorm:ℝ)- 2*Real.logb Z ((commonRadical C D).absNorm:ℝ)- Real.logb Z ((Ideal.span {activeConductor C D}).absNorm:ℝ) by
                                have hh:=by
                                    have h := OAI.SevenEighths.CenteredMomentCommonAllowance.actual_common_support_allowance (OAI.SevenEighths.CenteredMomentSecondCanonical.commonPrime C D)
                                      (OAI.SevenEighths.CenteredMomentSecondCanonical.commonPrime_supported C D hC) (leftExponent C D) (rightExponent C D)
                                      (leftExponent_pos C D) (rightExponent_pos C D) Z hZ
                                    rwa [OAI.SevenEighths.CenteredMomentSecondCanonical.left_ideal_product C D hC hCD, OAI.SevenEighths.CenteredMomentSecondCanonical.right_ideal_product C D hC hD hCD,
                                      show ∏ P : CommonIndex C D, Ideal.span {OAI.SevenEighths.CenteredMomentSecondCanonical.commonPrime C D P} = commonRadical C D by
                                          simp_rw [OAI.SevenEighths.CenteredMomentSecondCanonical.commonPrime_span C D hC]
                                          exact OAI.SevenEighths.CenteredMomentFirstCanonicalAllowance.common_ideal_product C D, show ∏ P ∈ OAI.SevenEighths.CenteredMomentActive.activeSupport (Finset.univ : Finset (CommonIndex C D)) (leftExponent C D) (rightExponent C D), Ideal.span {OAI.SevenEighths.CenteredMomentSecondCanonical.commonPrime C D P} = Ideal.span {activeConductor C D} by
                                          simp_rw [OAI.SevenEighths.CenteredMomentSecondCanonical.commonPrime_span C D hC]
                                          exact (OAI.SevenEighths.CenteredMomentFirstCanonicalAllowance.activeConductor_span_product C D).symm] at h
                                simpa only [allowance,OAI.SevenEighths.CenteredMomentFirstMixedRoot.active_span_swap C D] using hh using 1
                            simp only [Real.logb]
                            ring)
                      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
                      simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_sqrt,
                        Real.log_rpow,Real.log_one]
                      nlinarith
                  rw [←OAI.ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,Real.sqrt_sq (norm_nonneg _)] at haR
                  rw [OAI.SevenEighths.CenteredMomentFirstMixedRoot.paired_reference_root _ _ (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData) _ _ Z _ _ (EL i) (ER j) hqL hqR hT hNC hND
                    (zero_lt_one.trans hZ) (hEL i) (hER j)]
                  calc
                    _= ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖* OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData /(C.absNorm*D.absNorm)*
                        Real.sqrt ((F.left.modulus.absNorm:ℝ)*F.right.modulus.absNorm) *
                        (Z^((allowance C D Z+allowance D C Z)/2)*Real.sqrt (EL i * ER j)):=by
                      field_simp
                    _≤_:=
                      mul_le_mul_of_nonneg_right (OAI.SevenEighths.CenteredMomentFirstNonexceptionalPrefactor.scalar_conductor_algebra _ _ K (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData) _ _ _ (Real.exp (Real.log 4)/((∏ i, s.lo i) * a₁ * a₂)) fixedPresentationCost
                            (s.η.modulus.absNorm:ℝ) (F.left.modulus.absNorm:ℝ) (F.right.modulus.absNorm:ℝ)
                            (norm_nonneg _) (norm_nonneg _) hK.le hT (mul_pos hNC hND)
                            (sq_pos_of_pos he) hrpos (by positivity) fixedPresentationCost_pos.le (Nat.cast_nonneg _)
                            hqL.le hqR.le (show ‖scalar C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3))‖* OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData ≤ ‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏ i, s.lo i) * a₁ * a₂))*K*Real.sqrt ((C.absNorm:ℝ)*D.absNorm)/ (‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)‖^2* ‖OAI.ConcreteTraceCRT.eisEmbedding (activeConductor C D)‖) by
                                have hs:=OAI.SevenEighths.CenteredMomentFirstPhysicalSourceSupport.reference_sqrt_lower C.absNorm D.absNorm (dyadicScale (n 2)) (dyadicScale (n 3)) ((∏ i, s.lo i) * a₁ * a₂) (OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData) (Real.log 4)
                                  (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA.le hB.le ha.le hT.le hl hr
                                rw [scalar_norm C D hC E K (dyadicScale (n 2)) (dyadicScale (n 3)) hK hA hB]
                                calc
                                  _= ‖inactiveWeight C D E‖*K/
                                      (‖OAI.ConcreteTraceCRT.eisEmbedding (OAI.ActualEisensteinCubic.primeSubsetGenerator (fun P=>P.val) E)‖^2*
                                        ‖OAI.ConcreteTraceCRT.eisEmbedding (activeConductor C D)‖) *(OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData /(Real.sqrt (dyadicScale (n 2))*Real.sqrt (dyadicScale (n 3)))):=by ring
                                  _≤_:=
                                    mul_le_mul_of_nonneg_left (show OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData /(Real.sqrt (dyadicScale (n 2))*Real.sqrt (dyadicScale (n 3)))≤Real.exp (Real.log 4)*Real.sqrt (C.absNorm*D.absNorm)/((∏ i, s.lo i) * a₁ * a₂) by
                                        apply (div_le_div_iff₀ (by positivity) ha).mpr
                                        linarith) (by positivity)
                                  _=_:=by ring)
                            F.conductor_caps.1 F.conductor_caps.2) (by positivity)
                    _= ‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏ i, s.lo i) * a₁ * a₂))*fixedPresentationCost*K*(s.η.modulus.absNorm:ℝ) *
                        (‖OAI.ConcreteTraceCRT.eisEmbedding (activeConductor C D)‖/Real.sqrt (C.absNorm*D.absNorm) *
                          Z^((allowance C D Z+allowance D C Z)/2))*Real.sqrt (EL i * ER j):=by ring
                    _≤ ‖inactiveWeight C D E‖*(Real.exp (Real.log 4)/((∏ i, s.lo i) * a₁ * a₂))*fixedPresentationCost*K*(s.η.modulus.absNorm:ℝ) *
                        (1/(commonRadical C D).absNorm)*Real.sqrt (EL i * ER j):=by
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haR (by positivity))
                        (Real.sqrt_nonneg _)
                    _=_:=by ring)
            (mul_nonneg (mul_nonneg (pow_nonneg (heightEnvelope_pos s.t).le J₁)
              (profileMoment_nonneg J₁)) (mul_nonneg (pow_nonneg (heightEnvelope_pos s.t).le J₂)
              (profileMoment_nonneg J₂)))
          simp only [Real.sqrt_mul (by positivity : 0≤
            (F.left.modulus.absNorm:ℝ)*(OAI.SevenEighths.CenteredMomentExceptionalAmplitudePair.volume s.toData/C.absNorm)^2*Z^ allowance C D Z *EL i),
            Real.sqrt_mul (hEL i)] at hh'
          unfold windowBudget
          grind) (show 0≤Cb*Z^δ by positivity)) using 1 <;> (try dsimp [refL,refR,V,volume,CenteredMomentExceptionalAmplitudePair.volume]) ; ring
