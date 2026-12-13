module

public import OAI.NumberTheory.DirichletL.Moments.FirstActiveFourier
public import OAI.NumberTheory.DirichletL.Moments.CompleteCommon
public import OAI.NumberTheory.DirichletL.Moments.RestrictedEnergy
public import OAI.NumberTheory.DirichletL.Moments.PrimaryCharacter
public import OAI.NumberTheory.DirichletL.Moments.SourceRow

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCanonicalFirst
open scoped Classical SchwartzMap
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson CanonicalRowCompletion
open CanonicalQuadraticSieve CenteredExceptionalCount CenteredMomentCommonSupport
open CenteredMomentSupportedCorrelation CenteredMomentFirstReduced CenteredMomentActive
open CenteredMomentCompleteCommon UniqueFactorizationMonoid

abbrev CommonIndex (I J : EisIdeal) := {P : EisIdeal // P∈commonSupport I J}

instance commonIndexMaximal (I J : EisIdeal) (P : CommonIndex I J) : P.val.IsMaximal := by
  have hp := prime_of_normalized_factor P.val <| Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1
  exact Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero

section
variable (I J : EisIdeal)

section
variable (P : CommonIndex I J)

def leftExponent := valuation I P.val
def rightExponent := valuation J P.val

end

section
variable (hI : Supported I) (P : CommonIndex I J)
include hI

theorem common_good :
    ConcretePrimeRowBridge.goodLambda ∉ P.val :=
  supported_factors_good I hI P.val (Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1) |>.2.1

theorem common_odd :
    ringChar (Eis ⧸ P.val)≠2 :=
  supported_factors_good I hI P.val (Multiset.mem_toFinset.mp (Finset.mem_inter.mp P.property).1) |>.2.2

end

section
variable (P : CommonIndex I J)

theorem leftExponent_pos : 0<leftExponent I J P :=
  common_valuations_pos I J P.val P.property |>.1

theorem rightExponent_pos : 0<rightExponent I J P :=
  common_valuations_pos I J P.val P.property |>.2

end

theorem commonPart_left_product :
    commonPart I J=∏ P : CommonIndex I J,P.val^leftExponent I J P := Finset.prod_coe_sort (s:=commonSupport I J) (f:=fun P => P^valuation I P) |>.symm

theorem commonPart_right_product :
    commonPart J I=∏ P : CommonIndex I J,P.val^rightExponent I J P := by
  unfold commonPart
  rw [commonSupport_comm J I]
  exact Finset.prod_coe_sort (s:=commonSupport I J) (f:=fun P => P^valuation J P) |>.symm

abbrev ActiveIndex :=
  activeSupport (Finset.univ : Finset (CommonIndex I J)) (leftExponent I J) <| rightExponent I J

def activePrime (P : ActiveIndex I J) : EisIdeal := P.val.val

end

instance activePrimeMaximal (I J : EisIdeal) (P : ActiveIndex I J) : activePrime I J P |>.IsMaximal :=
  commonIndexMaximal I J P.val

variable (I J : EisIdeal)

def activeConductor : Eis := finitePrimeModulus <| activePrime I J

def activeExponent (P : ActiveIndex I J) :=
  netExponent (leftExponent I J P.val) <| rightExponent I J P.val

theorem activeGood (hI : Supported I) (P : ActiveIndex I J) :
    ConcretePrimeRowBridge.goodLambda ∉ activePrime I J P := common_good I J hI P.val

theorem activeCoprime : Pairwise <| Function.onFun IsCoprime <| activePrime I J :=
  activePrimes_pairwise_coprime (fun P : CommonIndex I J => P.val) Subtype.val_injective
    Finset.univ (leftExponent I J) <| rightExponent I J

def activeFunction (hI : Supported I) : Residue (activeConductor I J) → ℂ :=
  principalSexticRow (activePrime I J) (activeCoprime I J) (activeGood I J hI)
    (activeExponent I J) (activeConductor I J) <| span_finitePrimeModulus _

def residualGenerator : Eis := CompletedGauss.primaryGenerator <| residualPart I J

section
variable (hI : Supported I)
include hI

theorem residualGenerator_span :
    ⟮residualGenerator I J⟯=residualPart I J :=
  CompletedGauss.primaryGenerator_spec _ (supported_primaryGenerator_ne_zero _ <| residualPart_supported I J hI) |>.1

theorem residualGenerator_supported :
    Supported ⟮residualGenerator I J⟯ := by
  rw [residualGenerator_span I J hI]
  exact residualPart_supported I J hI

def residualCharacter : MulChar (Residue <| residualGenerator I J) ℂ :=
  supportedModulusCharacter _ <| residualGenerator_supported I J hI

@[simp] theorem residualCharacter_mk (z : Eis) :
    residualCharacter I J hI (Ideal.Quotient.mk _ z)=idealRowHom z (residualPart I J) := by
  rw [residualCharacter,supportedModulusCharacter_mk,residualGenerator_span I J hI]

variable (hJ : Supported J)

theorem original_pair_factor (z : Eis) :
    idealRowHom z I*star (idealRowHom z J)=
      residualCharacter I J hI (Ideal.Quotient.mk _ z)*
        (residualCharacter J I hJ)⁻¹ (Ideal.Quotient.mk _ z)*
        (idealRowHom z (∏ P : CommonIndex I J,P.val^leftExponent I J P)*
          star (idealRowHom z <| ∏ P : CommonIndex I J,P.val^rightExponent I J P)) := by
  let := finite_quotient_span <| supported_element_ne_zero _ <| residualGenerator_supported J I hJ
  rw [← MulChar.star_apply',residualCharacter_mk,residualCharacter_mk,
    ← commonPart_left_product,← commonPart_right_product]
  have hi := congrArg (idealRowHom z) <| reconstruct I J hI.1
  have hj := congrArg (idealRowHom z) <| reconstruct J I hJ.1
  simp only [map_mul] at hi hj
  rw [hi,hj,star_mul]
  ring

variable (W : 𝒮ℂ) (K : ℝ)

def reducedFirstSum : ℂ :=
  ∑ E ∈ principalSupport (Finset.univ : Finset (CommonIndex I J)) (leftExponent I J) (rightExponent I J) |>.powerset,
    let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
    let k := K/‖eisEmbedding e‖^2
    let a := residualGenerator I J
    let b := residualGenerator J I
    let r := activeConductor I J
    (UniqueFactorizationMonoid.moebius <| ∏ P∈E,P.val:ℂ)*
      tripleRow a b r (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) e*
      (((k/‖eisEmbedding <| a*(b*r)‖^2:ℝ):ℂ)*∑' h : Eis,
        tripleFourier a b r (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
          (supported_element_ne_zero _ <| residualGenerator_supported J I hJ) (finitePrimeModulus_ne_zero _)
          (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ (activeFunction I J hI) h*
          paperRadialFourier W (k*‖eisEmbedding h‖^2/‖eisEmbedding <| a*(b*r)‖^2))

theorem canonical_pair_reduced_poisson (hK : 0<K) :
    (∑' z : Eis,idealRowHom z I*star (idealRowHom z J)*W (‖eisEmbedding z‖^2/K))=
      reducedFirstSum I J hI hJ W K := by
  simp_rw [original_pair_factor I J hI hJ]
  exact common_residual_reduced_poisson (fun P : CommonIndex I J => P.val) Subtype.val_injective
    (common_good I J hI) (common_odd I J hI) Finset.univ (leftExponent I J) (rightExponent I J)
    (fun P _ => ne_of_gt <| leftExponent_pos I J P) (fun P _ => ne_of_gt <| rightExponent_pos I J P)
    (residualGenerator I J) (residualGenerator J I)
    (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
    (supported_element_ne_zero _ <| residualGenerator_supported J I hJ)
    (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹ W K hK

end

theorem activeConductor_span_dvd :
    ⟮activeConductor I J⟯ ∣ commonPart I J := by
  rw [activeConductor,span_finitePrimeModulus]
  change (∏ P : ActiveIndex I J,P.val.val) ∣ commonPart I J
  rw [Finset.prod_coe_sort]
  refine Finset.prod_dvd_prod_of_subset _ Finset.univ
    (fun P : CommonIndex I J => P.val) (Finset.subset_univ _) |>.trans ?_
  rw [commonPart_left_product]
  apply Finset.prod_dvd_prod_of_dvd
  intro P hP
  simpa using pow_dvd_pow P.val <| leftExponent_pos I J P

end OAI.SevenEighths.CenteredMomentCanonicalFirst

namespace OAI.SevenEighths.CenteredMomentFirstNormalization
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT CanonicalQuadraticSieve CenteredMomentFourier
open CenteredMomentSupportedCorrelation CenteredMomentFirstReduced CenteredMomentFirstActiveFourier
open CenteredMomentGaussEnergy CenteredMomentPrimitive CenteredMomentFirstPoisson

theorem residueGauss_eq_norm_mul_gaussRow (a : Eis) (ha : Supported ⟮a⟯) (h : Eis) :
    residueGauss a (supported_element_ne_zero a ha) (supportedModulusCharacter a ha) (Ideal.Quotient.mk _ h)=
      (‖eisEmbedding a‖:ℂ)*gaussRow a ha h := by
  have hn := Complex.ofReal_ne_zero.mpr
    <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero a ha
  rw [gaussRow,residueGauss_supported_mk,sqrt_absNorm]
  field_simp

theorem normalized_active_coefficient {ι : Type*} [Fintype ι]
    (P : ι → EisIdeal) [∀ i,P i |>.IsMaximal]
    (hcop : Pairwise <| Function.onFun IsCoprime P)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ P i)
    (hchar : ∀ i,ringChar (Eis ⧸ P i)≠2)
    (j : ι → ℕ) (hj0 : ∀ i,j i≠0) (hj6 : ∀ i,j i<6)
    (a b : Eis) (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (har : IsCoprime a <| b*finitePrimeModulus P) (hbr : IsCoprime b <| finitePrimeModulus P)
    (h : Eis) :
    let r := finitePrimeModulus P
    let G := principalSexticRow P hcop hg j r <| span_finitePrimeModulus P
    tripleFourier a b r (supported_element_ne_zero a ha) (supported_element_ne_zero b hb)
      (finitePrimeModulus_ne_zero P) (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹ G h /
      (‖eisEmbedding <| a*(b*r)‖^2:ℝ) =
      canonicalNormalizedGauss P hcop hg j /
        ((‖eisEmbedding a‖:ℂ)*(‖eisEmbedding b‖:ℂ)*(‖eisEmbedding r‖:ℂ))*
      (CanonicalRowCompletion.idealRowHom (b*r) ⟮a⟯*
        star (CanonicalRowCompletion.idealRowHom (a*r) ⟮b⟯)*finiteSexticRow P hg j (a*b))*
      (star (finiteSexticRow P hg j h)*gaussRow a ha h*star (gaussRow b hb <| -h)) := by
  dsimp only
  let := finite_quotient_span <| supported_element_ne_zero b hb
  have hna := Complex.ofReal_ne_zero.mpr
    <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero a ha
  have hnb := Complex.ofReal_ne_zero.mpr
    <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| supported_element_ne_zero b hb
  have hnr := Complex.ofReal_ne_zero.mpr
    <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero <| finitePrimeModulus_ne_zero P
  rw [tripleFourier_active P hcop hg hchar j hj0 hj6 a b
    (supported_element_ne_zero a ha) (supported_element_ne_zero b hb) har hbr,
    residueGauss_inverse,← map_neg,residueGauss_eq_norm_mul_gaussRow a ha,
    residueGauss_eq_norm_mul_gaussRow b hb,← MulChar.star_apply',
    supportedModulusCharacter_mk,supportedModulusCharacter_mk]
  simp only [canonicalNormalizedGauss,map_mul,norm_mul,star_mul,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_pow,Complex.ofReal_mul]
  field_simp

end OAI.SevenEighths.CenteredMomentFirstNormalization

namespace OAI.SevenEighths.CenteredMomentFirstColumns
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentSupportedCorrelation
open CenteredMomentFixedRay RayFourExpansion

section
variable (e r : Eis) (ρ : Eis → ℂ)

def leftCoefficient (a : Eis) : ℂ :=
  idealRowHom (e*r) ⟮a⟯*ρ a

def rightCoefficient (b : Eis) : ℂ :=
  idealRowHom (e*r) ⟮b⟯*star (ρ b)

end

theorem first_phase_columns (e r a b : Eis) (ρ : Eis → ℂ)
    (hρ : ∀ x y,ρ (x*y)=ρ x*ρ y)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (hpa : ConcretePrimeRowBridge.goodLambda^2∣a-1)
    (hpb : ConcretePrimeRowBridge.goodLambda^2∣b-1) (hab : IsCoprime a b) :
    idealRowHom e ⟮a⟯*star (idealRowHom e ⟮b⟯)*ρ e*
      (idealRowHom (b*r) ⟮a⟯*star (idealRowHom (a*r) ⟮b⟯)*ρ (a*b)) =
      ρ e*sexticReciprocityPhase a b*leftCoefficient e r ρ a*star (rightCoefficient e r ρ b) := by
  let := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero a ha
  let := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero b hb
  let : Fintype <| CenteredMomentCommonSupport.Residue b := Fintype.ofFinite _
  have hp := supported_opposite_phase b a hb ha hpb hpa hab.symm
  rw [sexticReciprocityPhase_symm b a] at hp
  calc
    _ = ρ e*(idealRowHom b ⟮a⟯*star (idealRowHom a ⟮b⟯))*
        leftCoefficient e r ρ a*star (rightCoefficient e r ρ b) := by
      simp only [leftCoefficient,rightCoefficient,idealRowHom_argument_mul,hρ,star_mul,star_star]
      ring
    _ = _ := by rw [hp]

def firstPhaseTable (r s : RayRing) : ℂ :=
  (QuadraticAllOddCRT.quadraticRaySign (QuadraticGaussRay.residueQuotientFour r)
    <| QuadraticGaussRay.residueQuotientFour s:ℂ)

theorem firstPhaseTable_mk (a b : Eis) :
    firstPhaseTable (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b)=sexticReciprocityPhase a b := rfl

theorem firstPhaseTable_expansion (a b : Eis)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯) :
    sexticReciprocityPhase a b=∑ χ : RayCharacter,∑ ξ : RayCharacter,
      pairCoeff firstPhaseTable χ ξ*rayCharacter χ a*rayCharacter ξ b := by
  simpa only [supported_rayMask a ha,supported_rayMask b hb,one_mul,firstPhaseTable_mk] using (pair_phase_expansion firstPhaseTable a b)

theorem firstPhaseTable_mass :
    (∑ χ : RayCharacter,∑ ξ : RayCharacter,‖pairCoeff firstPhaseTable χ ξ‖)≤256 := by
  have hb : ∀ u v : RayRingˣ,‖firstPhaseTable u v‖≤1 := by
    intro u v
    unfold firstPhaseTable QuadraticAllOddCRT.quadraticRaySign
    split_ifs <;> norm_num
  simpa using pairCoeff_sum_norm_le firstPhaseTable 1 hb

def firstExtension (e r : Eis) (ρ : Eis → ℂ) (a b : Eis) : ℂ :=
  ρ e*sexticReciprocityPhase a b*leftCoefficient e r ρ a*star (rightCoefficient e r ρ b)

theorem firstExtension_separated (e r a b : Eis) (ρ : Eis → ℂ)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯) :
    firstExtension e r ρ a b=ρ e*∑ χ : RayCharacter,∑ ξ : RayCharacter,
      pairCoeff firstPhaseTable χ ξ*(leftCoefficient e r ρ a*rayCharacter χ a)*
        star (rightCoefficient e r ρ b*rayCharacter (ξ⁻¹) b) := by
  unfold firstExtension
  rw [firstPhaseTable_expansion a b ha hb]
  simp only [Finset.mul_sum,Finset.sum_mul,star_mul,CenteredMomentChildAssembly.rayCharacter_inverse_star]
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro ξ hξ
  ring

end OAI.SevenEighths.CenteredMomentFirstColumns

namespace OAI.SevenEighths.CenteredMomentFirstFamily
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve
open CenteredMomentPrimaryCharacter CenteredMomentSupportedCorrelation CenteredMomentFixedRay
open CenteredMomentCommonSupport RayFourExpansion

variable (η : Character)

theorem exists_supported_row_presentation (m z : Eis)
    (hm : m≠0) (hz : Supported ⟮z⟯) (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m) :
    ∃ τ : Character,
      τ.modulus=η.modulus*⟮m⟯*⟮(72:Eis)⟯*⟮z⟯ ∧
      ∀ n : Eis,elementCoeff τ n=rowTwist (elementHom η) m 1 z n := by
  let r := CompletedGauss.primaryGenerator ⟮z⟯
  have hr0 := supported_primaryGenerator_ne_zero _ hz
  have hs := CompletedGauss.primaryGenerator_spec ⟮z⟯ hr0
  have hr := hs.1 ▸ hz
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hs.1
  have hx : (1:Eis)^4*z=(u:Eis)*λ₀^0*(2:Eis)^0*r := by
    simpa only [one_pow,pow_zero,mul_one,mul_comm] using hu.symm
  let M := η.modulus*⟮m⟯*⟮(72:Eis)⟯*⟮r⟯
  have hM : M≠⊥ := mul_ne_zero
    (mul_ne_zero (mul_ne_zero η.modulus_ne_bot <| Ideal.span_singleton_eq_bot.not.mpr hm)
      <| Ideal.span_singleton_eq_bot.not.mpr <| by norm_num) <| Ideal.span_singleton_eq_bot.not.mpr hr0
  refine ⟨rowCharacter M hM (rowTwist (elementHom η) m 1 z) (rowTwist_periodic η m 1 z hmLam hm2 u 0 0 r hr hs.2 hx) <| rowTwist_unit η m 1 z,?_,?_⟩
  · change M=_
    dsimp only [M]
    rw [hs.1]
  · intro n
    rw [elementCoeff_rowCharacter]
    split_ifs with hn
    · rfl
    · exact Eq.symm <| not_not.mp fun h => hn <| rowTwist_nonzero_unit η m 1 z n hmLam hm2 u 0 0 r hx h

variable (m e r : Eis)

theorem first_period_contains :
    let M := η.modulus*⟮m⟯*⟮(72:Eis)⟯*⟮e*r⟯
    M≤⟮3*r⟯ ∧ M≤⟮(12:Eis)⟯ := by
  dsimp only
  constructor
  · exact le_trans (by
        rw [mul_assoc]
        exact Ideal.mul_le_right) <| le_of_eq_of_le (Ideal.span_singleton_mul_span_singleton _ _) <| Ideal.span_singleton_le_span_singleton.mpr ⟨24*e,by ring⟩
  · exact Ideal.mul_le_left.trans Ideal.mul_le_right |>.trans
      <| Ideal.span_singleton_le_span_singleton.mpr ⟨6,by norm_num⟩

theorem exists_first_character
    (hm : m≠0) (he : Supported ⟮e⟯) (hr : Supported ⟮r⟯)
    (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m)
    (χ : MulChar (Residue r) ℂ) (ξ : RayCharacter) :
    ∃ τ : Character,
      τ.modulus=η.modulus*⟮m⟯*⟮(72:Eis)⟯*⟮e*r⟯ ∧
      (∀ n : Eis,elementCoeff τ n=
        rowTwist (elementHom η) m 1 (e*r) n*maskedPrimaryHom r χ n*
          elementCoeff (primaryRayCharacter ξ) n) ∧
      ∀ n : Eis,Supported ⟮n⟯ → λ₀^2∣n-1 →
        elementCoeff τ n=elementCoeff η n*coprimalityMask m n*
          idealRowHom (e*r) ⟮n⟯*χ (Ideal.Quotient.mk _ n)*rayCharacter ξ n := by
  obtain ⟨τ₀,hM,hτ⟩ := exists_supported_row_presentation η m (e*r) hm (supported_mul_elements e r he hr) hmLam hm2
  let τ := τ₀.product (primaryCharacter r (supported_element_ne_zero r hr) χ) |>.product <| primaryRayCharacter ξ
  have hp := first_period_contains η m e r
  refine ⟨τ,?_,?_,?_⟩
  · change (τ₀.modulus ⊓ (primaryCharacter r (supported_element_ne_zero r hr) χ).modulus) ⊓
      (primaryRayCharacter ξ).modulus=_
    simp [*]
  · intro n
    rw [show τ=(τ₀.product <| primaryCharacter r (supported_element_ne_zero r hr) χ).product (primaryRayCharacter ξ) from rfl,
      elementCoeff_product,elementCoeff_product,hτ,primaryCharacter_all]
  · intro n hn hpn
    rw [show τ=(τ₀.product <| primaryCharacter r (supported_element_ne_zero r hr) χ).product (primaryRayCharacter ξ) from rfl,
      elementCoeff_product,elementCoeff_product,hτ,primaryCharacter_primary r _ χ n hpn,
      primaryRayCharacter_primary ξ n hn hpn,rowTwist_extract_sixth_mask _ m 1 (e*r) n hn]
    simp only [one_pow,one_mul]
    rfl

end OAI.SevenEighths.CenteredMomentFirstFamily

namespace OAI.SevenEighths.CenteredMomentFirstCanonicalFamily
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge ConcreteTraceCRT CanonicalRowCompletion
open CanonicalQuadraticSieve HeckeFamily CenteredMomentCanonicalFirst CenteredMomentCompleteCommon
open CenteredMomentFirstFamily CenteredMomentFirstColumns CenteredMomentPrimitive
open CenteredMomentCommonSupport RayFourExpansion

theorem supported_of_dvd (A B : EisIdeal) (hB : Supported B) (hd : A∣B) : Supported A := by
  obtain ⟨Q,hQ⟩ := hd
  rw [hQ] at hB
  exact supported_mul_iff A Q |>.mp hB |>.1

section
variable (I J : EisIdeal)

theorem activeConductor_supported (hI : Supported I) :
    Supported ⟮activeConductor I J⟯ :=
  supported_of_dvd _ _ (commonPart_supported I J hI) <| activeConductor_span_dvd I J

theorem subsetGenerator_span_dvd (E : Finset <| CommonIndex I J) :
    ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) E⟯∣commonPart I J := by
  rw [primeSubsetGenerator,span_idealGenerator]
  refine Finset.prod_dvd_prod_of_subset E Finset.univ
    (fun P => P.val) (Finset.subset_univ _) |>.trans ?_
  rw [commonPart_left_product]
  apply Finset.prod_dvd_prod_of_dvd
  intro P hP
  simpa using pow_dvd_pow P.val <| leftExponent_pos I J P

variable (hI : Supported I)
include hI

theorem subsetGenerator_supported (E : Finset <| CommonIndex I J) :
    Supported ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) E⟯ :=
  supported_of_dvd _ _ (commonPart_supported I J hI) <| subsetGenerator_span_dvd I J E

def canonicalActiveCharacter :
    MulChar (Residue <| activeConductor I J) ℂ :=
  primitiveCharacter (activePrime I J) (activeCoprime I J) (activeGood I J hI) <| activeExponent I J

@[simp] theorem canonicalActiveCharacter_mk (n : Eis) :
    canonicalActiveCharacter I J hI (Ideal.Quotient.mk _ n)=
      finiteSexticRow (activePrime I J) (activeGood I J hI) (activeExponent I J) n :=
  primitiveCharacter_mk _ _ _ _ n

end

variable (η : Character) (m : Eis) (hm : m≠0) (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m)
  (I J : EisIdeal) (hI : Supported I) (E : Finset <| CommonIndex I J)

include hm hmLam hm2 in
theorem exists_canonical_first_pair (ξ₁ ξ₂ : RayCharacter) :
    let e := primeSubsetGenerator (fun P : CommonIndex I J => P.val) E
    let r := activeConductor I J
    let ρ := finiteSexticRow (activePrime I J) (activeGood I J hI) <| activeExponent I J
    let M := η.modulus*⟮m⟯*⟮(72:Eis)⟯*⟮e*r⟯
    ∃ τ₁ τ₂ : Character,τ₁.modulus=M ∧ τ₂.modulus=M ∧
      (∀ n : Eis,Supported ⟮n⟯ → goodLambda^2∣n-1 →
        elementCoeff τ₁ n=elementCoeff η n*coprimalityMask m n*leftCoefficient e r ρ n*rayCharacter ξ₁ n) ∧
      (∀ n : Eis,Supported ⟮n⟯ → goodLambda^2∣n-1 →
        elementCoeff τ₂ n=elementCoeff η n*coprimalityMask m n*rightCoefficient e r ρ n*rayCharacter ξ₂ n) := by
  dsimp only
  obtain ⟨τ₁,hM₁,_,h₁⟩ := exists_first_character η m
    (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E) (activeConductor I J) hm
    (subsetGenerator_supported I J hI E) (activeConductor_supported I J hI) hmLam hm2
    (canonicalActiveCharacter I J hI) ξ₁
  obtain ⟨τ₂,hM₂,_,h₂⟩ := exists_first_character η m
    (primeSubsetGenerator (fun P : CommonIndex I J => P.val) E) (activeConductor I J) hm
    (subsetGenerator_supported I J hI E) (activeConductor_supported I J hI) hmLam hm2
    (canonicalActiveCharacter I J hI)⁻¹ ξ₂
  refine ⟨τ₁,τ₂,hM₁,hM₂,?_,?_⟩
  · intro n hn hp
    rw [h₁ n hn hp,canonicalActiveCharacter_mk,leftCoefficient]
    ring
  · intro n hn hp
    let : Finite <| Residue <| activeConductor I J := finite_quotient_span <| finitePrimeModulus_ne_zero <| activePrime I J
    rw [h₂ n hn hp,← MulChar.star_apply',canonicalActiveCharacter_mk,rightCoefficient]
    ring

theorem first_displayed_norm :
    (η.modulus*⟮m⟯*⟮(72:Eis)⟯*
      ⟮primeSubsetGenerator (fun P : CommonIndex I J => P.val) E*activeConductor I J⟯).absNorm =
    η.modulus.absNorm*⟮m⟯.absNorm*⟮(72:Eis)⟯.absNorm*
      ((∏ P∈E,P.val).absNorm*⟮activeConductor I J⟯.absNorm) := by
  rw [← Ideal.span_singleton_mul_span_singleton,primeSubsetGenerator,span_idealGenerator]
  simp only [map_mul]

end OAI.SevenEighths.CenteredMomentFirstCanonicalFamily

namespace OAI.SevenEighths.CenteredMomentFirstIdealFamily
open scoped Classical
open ActualEisensteinCubic ConcretePrimeRowBridge CanonicalRowCompletion CanonicalQuadraticSieve
open HeckeFamily CenteredMomentHeckeExpansion CenteredMomentSourceRow CenteredMomentCanonicalFirst
open CenteredMomentFirstCanonicalFamily CenteredMomentFirstColumns RayFourExpansion

theorem rowWeight_one_primary (η : Character) (m : Eis) (t : ℝ)
    (I : EisIdeal) (hI : Supported I) :
    rowWeight η m 1 1 t I=elementCoeff η (CompletedGauss.primaryGenerator I)*
      coprimalityMask m (CompletedGauss.primaryGenerator I)*(Ideal.absNorm I:ℂ)^(Complex.I*t) := by
  have hn := supported_primaryGenerator_ne_zero I hI
  have hs := primary_span_supported I hI
  have he : idealCoeff η I=elementCoeff η (CompletedGauss.primaryGenerator I) := by
    have hh := idealCoeff_span η hn
    rw [hs] at hh
    exact hh
  have hm : idealRowHom (m^6) I=coprimalityMask m (CompletedGauss.primaryGenerator I) := by
    have hh := idealRowHom_sixth_eq_mask m _ <| hs.symm ▸ hI
    rw [hs] at hh
    exact hh
  change idealCoeff η I*idealRowHom (m^6*(1*1)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=_
  simp [*]

theorem ideal_height_of_primary (η τ : Character) (m : Eis) (F : Eis → ℂ)
    (hτ : ∀ n : Eis,Supported ⟮n⟯ → goodLambda^2∣n-1 →
      elementCoeff τ n=elementCoeff η n*coprimalityMask m n*F n)
    (I : EisIdeal) (hI : Supported I) (t : ℝ) :
    idealCoeff τ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=
      rowWeight η m 1 1 t I*F (CompletedGauss.primaryGenerator I) := by
  have hn := supported_primaryGenerator_ne_zero I hI
  have hs := CompletedGauss.primaryGenerator_spec I hn
  have he := hτ (CompletedGauss.primaryGenerator I) (hs.1.symm ▸ hI) hs.2
  rw [← idealCoeff_span τ hn,hs.1] at he
  rw [he,rowWeight_one_primary η m t I hI]
  ring

theorem exists_first_ideal_pair (η : Character) (m : Eis) (hm : m≠0)
    (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m)
    (C D : EisIdeal) (hC : Supported C) (E : Finset <| CommonIndex C D)
    (ξ₁ ξ₂ : RayCharacter) :
    let e := primeSubsetGenerator (fun P : CommonIndex C D => P.val) E
    let r := activeConductor C D
    let ρ := finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D
    let M := η.modulus*⟮m⟯*⟮(72:Eis)⟯*⟮e*r⟯
    ∃ τ₁ τ₂ : Character,τ₁.modulus=M ∧ τ₂.modulus=M ∧
      (∀ I : EisIdeal,Supported I → ∀ t : ℝ,
        idealCoeff τ₁ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=
          rowWeight η m 1 1 t I*
            (leftCoefficient e r ρ (CompletedGauss.primaryGenerator I)*
              rayCharacter ξ₁ (CompletedGauss.primaryGenerator I))) ∧
      (∀ I : EisIdeal,Supported I → ∀ t : ℝ,
        idealCoeff τ₂ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=
          rowWeight η m 1 1 t I*
            (rightCoefficient e r ρ (CompletedGauss.primaryGenerator I)*
              rayCharacter ξ₂ (CompletedGauss.primaryGenerator I))) := by
  obtain ⟨τ₁,τ₂,hM₁,hM₂,h₁,h₂⟩ := exists_canonical_first_pair η m hm hmLam hm2 C D hC E ξ₁ ξ₂
  refine ⟨τ₁,τ₂,hM₁,hM₂,?_,?_⟩
  · intro I hI t
    apply ideal_height_of_primary η τ₁ m
      (fun n => leftCoefficient (primeSubsetGenerator (fun P => P.val) E)
        (activeConductor C D) (finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D) n*rayCharacter ξ₁ n) _ I hI t
    intro n hn hp
    rw [h₁ n hn hp]
    ring
  · intro I hI t
    apply ideal_height_of_primary η τ₂ m
      (fun n => rightCoefficient (primeSubsetGenerator (fun P => P.val) E)
        (activeConductor C D) (finiteSexticRow (activePrime C D) (activeGood C D hC) <| activeExponent C D) n*rayCharacter ξ₂ n) _ I hI t
    intro n hn hp
    rw [h₂ n hn hp]
    ring

end OAI.SevenEighths.CenteredMomentFirstIdealFamily

namespace OAI.SevenEighths.CenteredMomentHeckeColumnWindow
open scoped Classical SchwartzMap ContDiff FourierTransform
open MeasureTheory FourierBridge HeckeFamily CenteredMomentSmooth CenteredMomentGaussEnergy

section
variable (τ : Character)

def heightCoeff (t : ℝ) (I : EisIdeal) : ℂ :=
  idealCoeff τ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)

variable (I : EisIdeal) (hI : I≠0)
include hI

theorem heightCoeff_add (t v : ℝ) :
    heightCoeff τ (t+v) I=heightCoeff τ t I*(Ideal.absNorm I:ℂ)^(Complex.I*v) := by
  simp only [heightCoeff,Complex.ofReal_add,mul_add,Complex.cpow_add _ _ <| Nat.cast_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI]
  ring

theorem heightCoeff_phase (t θ X : ℝ) (hX : 0<X) :
    heightCoeff τ t I*logPhase θ (-Real.log (𝒩 I/X))=
      logPhase θ (Real.log X)*heightCoeff τ (t-2*Real.pi*θ) I := by
  rw [logPhase_norm_ratio _ X θ (by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI) hX,sub_eq_add_neg,heightCoeff_add τ I hI]
  push_cast
  ring

end

section
variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V)

def rootProfile : 𝒮ℂ :=
  hVc.mul_right (f':=fun u : ℝ => (Real.exp <| -u/2:ℂ)) |>.toSchwartzMap
    <| hVs.mul <| Complex.ofRealCLM.contDiff.comp
      <| Real.contDiff_exp.comp <| contDiff_id.neg.div_const 2

theorem rootProfile_apply (u : ℝ) :
    rootProfile V hVc hVs u=rootWindow V u := by
  change V u*(Real.exp <| -u/2:ℂ)=_
  rw [rootWindow,← Real.exp_half,show -u/2=-(u/2) by ring,Real.exp_neg,
    Complex.ofReal_inv,div_eq_mul_inv]
  ring

def columnDensity : 𝒮ℂ :=
  𝓕 <| rootProfile V hVc hVs

theorem columnDensity_moments (J : ℕ) :
    Integrable fun w : ℝ => (1+‖w‖)^J*‖columnDensity V hVc hVs w‖ :=
  JointLogSeparation.weighted_schwartz_integrable _ J

theorem rootWindow_integral (u : ℝ) :
    rootWindow V u=∫ w : ℝ,logPhase w u*columnDensity V hVc hVs w := by
  rw [← rootProfile_apply V hVc hVs u,schwartz_log_inversion]
  apply integral_congr_ae
  filter_upwards [] with w
  congr 2
  simp only [Real.inner_apply]
  push_cast
  ring

end

theorem phase_combine (w θ u : ℝ) :
    logPhase w u*logPhase θ (-u)=logPhase (θ-w) (-u) := by
  unfold logPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

section
variable (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (τ : Character)
  (I : EisIdeal) (hI : I≠0) (t θ X : ℝ) (hX : 0<X)
include hI hX

theorem height_column_integral :
    heightCoeff τ t I*columnPhase V (Real.log <| 𝒩 I/X) θ=
      ∫ w : ℝ,columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        heightCoeff τ (t+2*Real.pi*(w-θ)) I := by
  rw [columnPhase,rootWindow_integral V hVc hVs,← mul_assoc,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with w
  calc
    _ = columnDensity V hVc hVs w*(heightCoeff τ t I*
      (logPhase w (Real.log <| 𝒩 I/X)*
        logPhase θ (-Real.log (𝒩 I/X)))) := by ring
    _ = _ := by
      rw [phase_combine,heightCoeff_phase τ I hI t (θ-w) X hX,
        show t-2*Real.pi*(θ-w)=t+2*Real.pi*(w-θ) by ring]
      ring

theorem height_column_integrable :
    Integrable fun w : ℝ => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
      heightCoeff τ (t+2*Real.pi*(w-θ)) I := by
  have he (w : ℝ) : logPhase (θ-w) (Real.log X)*heightCoeff τ (t+2*Real.pi*(w-θ)) I=
      heightCoeff τ t I*logPhase (θ-w) (-Real.log (𝒩 I/X)) := by
    rw [heightCoeff_phase τ I hI t (θ-w) X hX]
    congr 2
    ring
  have hfun : (fun w : ℝ => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
      heightCoeff τ (t+2*Real.pi*(w-θ)) I) =
      (fun w : ℝ => columnDensity V hVc hVs w*(heightCoeff τ t I*
        logPhase (θ-w) (-Real.log (𝒩 I/X)))) := by
    funext w
    rw [mul_assoc,he w]
  rw [hfun]
  apply columnDensity V hVc hVs |>.integrable.norm.const_mul ‖heightCoeff τ t I‖ |>.mono'
  · have hp := logPhase_continuous_left (-Real.log (𝒩 I/X)) |>.comp
      (show Continuous (θ-·) from continuous_const.sub continuous_id)
    exact columnDensity V hVc hVs |>.continuous.mul (hp.const_mul _) |>.aestronglyMeasurable
  · filter_upwards [] with w
    simp only [norm_mul,logPhase_norm,mul_one]
    exact le_of_eq <| mul_comm _ _

end

theorem gauss_column_integral {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i,CanonicalQuadraticSieve.Supported ⟮a i⟯)
    (β : α → ℂ) (τ : Character) (t θ X : ℝ) (hX : 0<X)
    (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (z : Eis) :
    gaussPolynomial S a ha (fun i => β i*heightCoeff τ t ⟮a i⟯*
      columnPhase V (Real.log <| 𝒩 ⟮a i⟯/X) θ) z=
      ∫ w : ℝ,columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        gaussPolynomial S a ha (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z := by
  have hi (i : α) : Integrable fun w : ℝ => β i*
      (columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯)*gaussRow (a i) (ha i) z :=
    height_column_integrable V hVc hVs τ _ (ha i).1 t θ X hX |>.const_mul _ |>.mul_const _
  unfold gaussPolynomial
  calc
    _ = ∑ i∈S,∫ w : ℝ,β i*
      (columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
        heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯)*gaussRow (a i) (ha i) z := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_mul_const,integral_const_mul,← height_column_integral V hVc hVs τ _ (ha i).1 t θ X hX]
      ring
    _ = _ := by
      rw [← integral_finsetSum _ fun i _ => hi i]
      apply integral_congr_ae
      filter_upwards [] with w
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end OAI.SevenEighths.CenteredMomentHeckeColumnWindow

namespace OAI.SevenEighths.CenteredMomentHeckeWindowEnergy
open scoped Classical ContDiff
open MeasureTheory CanonicalQuadraticSieve CenteredMomentGaussEnergy
open CenteredMomentHeckeColumnWindow HeckeFamily FourierBridge

theorem finite_weighted_integral_energy {κ : Type*} [Fintype κ]
    (b : ℝ → ℂ) (φ : κ → ℝ → ℂ) (w : ℝ → ℝ) (hw : ∀ t,0<w t)
    (E : ℝ) (hE : 0≤E) (hb : Integrable fun t => w t*‖b t‖)
    (hφ : ∀ k,Integrable fun t => b t*φ k t)
    (hbound : ∀ t,(∑ k,‖φ k t‖^2)≤E*w t^2) :
    (∑ k,‖∫ t : ℝ,b t*φ k t‖^2)≤E*(∫ t : ℝ,w t*‖b t‖)^2 := by
  have hn (t : ℝ) := Complex.ofReal_ne_zero.mpr (hw t).ne'
  have hnorm (t : ℝ) : ‖(w t:ℂ)‖=w t := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| hw t]
  have he (k : κ) (t : ℝ) : (w t:ℂ)*b t*(φ k t/(w t:ℂ))=b t*φ k t := by
    field_simp [hn t]
  have hh := CompletedGauss.finite_integral_energy_bound
    (fun t => (w t:ℂ)*b t) (fun k t => φ k t/(w t:ℂ)) E hE
    (by simpa only [norm_mul,hnorm] using hb)
    (fun k => by simpa only [he] using hφ k) fun t => by
      simp only [norm_div,hnorm,div_pow,← Finset.sum_div]
      exact div_le_iff₀ (sq_pos_of_pos <| hw t) |>.mpr <| hbound t
  simpa only [he,norm_mul,hnorm] using hh

theorem gauss_column_integrable {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i,Supported ⟮a i⟯)
    (β : α → ℂ) (τ : Character) (t θ X : ℝ) (hX : 0<X)
    (V : ℝ → ℂ) (hVc : HasCompactSupport V) (hVs : ContDiff ℝ ∞ V) (z : Eis) :
    Integrable fun w : ℝ => columnDensity V hVc hVs w*logPhase (θ-w) (Real.log X)*
      gaussPolynomial S a ha (fun i => β i*heightCoeff τ (t+2*Real.pi*(w-θ)) ⟮a i⟯) z := by
  have hi (i : α) := height_column_integrable V hVc hVs τ _ (ha i).1 t θ X hX |>.const_mul (β i) |>.mul_const
    <| gaussRow (a i) (ha i) z
  convert integrable_finsetSum S fun i _ => hi i using 1
  funext w
  simp only [gaussPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

def heightCost (t θ : ℝ) : ℝ := (1+‖t‖+2*Real.pi*‖θ‖)*(1+2*Real.pi)

theorem heightCost_pos (t θ : ℝ) : 0<heightCost t θ := by
  unfold heightCost
  positivity

theorem norm_height_shift (t θ w : ℝ) :
    1+‖t+2*Real.pi*(w-θ)‖≤heightCost t θ*(1+‖w‖) := by
  have hπ : 0≤2*Real.pi := by positivity
  have hn := norm_add_le t <| 2*Real.pi*(w-θ)
  rw [norm_mul,Real.norm_of_nonneg hπ] at hn
  have hs := norm_sub_le w θ
  have hr : 1+‖t+2*Real.pi*(w-θ)‖≤1+‖t‖+2*Real.pi*‖θ‖+2*Real.pi*‖w‖ := by
    nlinarith
  have hb : 1≤1+‖t‖+2*Real.pi*‖θ‖ := by
    nlinarith [norm_nonneg t,mul_nonneg hπ (norm_nonneg θ)]
  have hw : 0≤2*Real.pi*‖w‖ := by positivity
  calc
    _ ≤ (1+‖t‖+2*Real.pi*‖θ‖)*(1+2*Real.pi*‖w‖) := by nlinarith
    _ ≤ _ := by
      unfold heightCost
      rw [mul_assoc (1+‖t‖+2*Real.pi*‖θ‖) (1+2*Real.pi) <| 1+‖w‖]
      apply mul_le_mul_of_nonneg_left _ <| le_trans zero_le_one hb
      nlinarith [norm_nonneg w,Real.pi_pos]

end OAI.SevenEighths.CenteredMomentHeckeWindowEnergy
