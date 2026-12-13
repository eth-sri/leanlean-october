module

public import OAI.NumberTheory.DirichletL.Moments.SourceInputFirstSectorTailAggregate
public import OAI.NumberTheory.DirichletL.Moments.SecondCanonicalLedger

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonAllowance
open scoped Classical
open CenteredMomentActive CenteredMomentSecondLedger CanonicalQuadraticSieve

def activeIndicator (c d : ℕ) : ℝ := if netExponent c d ≠ 0 then 1 else 0

theorem netExponent_self (c : ℕ) : netExponent c c = 0 := by
  unfold netExponent
  omega

theorem local_allowance (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    max (3*(c:ℝ)-5*(d:ℝ)-activeIndicator c d) 0 / 6 +
      max (3*(d:ℝ)-5*(c:ℝ)-activeIndicator c d) 0 / 6 ≤
      (c:ℝ)+(d:ℝ)-2-activeIndicator c d := by
  have hc' : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold activeIndicator
  split_ifs with he
  · have hne : c ≠ d := by rintro rfl; exact he <| netExponent_self c
    have hgap : (c:ℝ)+1 ≤ d ∨ (d:ℝ)+1 ≤ c := by
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    grind
  · grind

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem weighted_positive_part (a w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    max (∑ i, a i*w i) 0 ≤ ∑ i, max (a i) 0*w i := by
  apply max_le
  · bound
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) <| hw i

variable (p : ι → Eis) (hp : ∀ i, Supported ⟮p i⟯) (c d : ι → ℕ) (hc : ∀ i, 1 ≤ c i)
  (hd : ∀ i, 1 ≤ d i)
include hc hd

omit [DecidableEq ι] in
theorem weighted_allowance (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    max (3*(∑ i, (c i:ℝ)*w i)-5*(∑ i, (d i:ℝ)*w i)-
      ∑ i, activeIndicator (c i) (d i)*w i) 0/6 +
    max (3*(∑ i, (d i:ℝ)*w i)-5*(∑ i, (c i:ℝ)*w i)-
      ∑ i, activeIndicator (c i) (d i)*w i) 0/6 ≤
      (∑ i, (c i:ℝ)*w i)+(∑ i, (d i:ℝ)*w i)-
        2*(∑ i, w i)-(∑ i, activeIndicator (c i) (d i)*w i) := by
  have h₁ := weighted_positive_part (fun i => 3*(c i:ℝ)-5*(d i:ℝ)-activeIndicator (c i) (d i)) w hw
  have h₂ := weighted_positive_part (fun i => 3*(d i:ℝ)-5*(c i:ℝ)-activeIndicator (c i) (d i)) w hw
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (local_allowance (c i) (d i) (hc i) <| hd i) <| hw i
  simp only [sub_mul, add_mul, div_mul_eq_mul_div, mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
    ] at h₁ h₂ hsum ⊢
  simp only [← Finset.sum_div] at hsum
  linarith

include hp in
omit [DecidableEq ι] in
theorem actual_common_support_allowance (Z : ℝ) (hZ : 1 < Z) :
    let C := Real.logb Z 𝒩 (∏ i, ⟮p i⟯^c i)
    let D := Real.logb Z 𝒩 (∏ i, ⟮p i⟯^d i)
    let P := Real.logb Z 𝒩 (∏ i, ⟮p i⟯)
    let R := Real.logb Z 𝒩 (∏ i ∈ activeSupport Finset.univ c d, ⟮p i⟯)
    max (3*C-5*D-R) 0/6 + max (3*D-5*C-R) 0/6 ≤ C+D-2*P-R := by
  dsimp only
  rw [log_norm_power_product p hp c,log_norm_power_product p hp d,
    log_norm_radical p hp,log_norm_radical p hp]
  simpa only [activeSupport,Finset.sum_filter,activeIndicator,ite_mul,one_mul,zero_mul]
    using weighted_allowance c d hc hd
      (fun i => Real.logb Z 𝒩 ⟮p i⟯)
      fun i => Real.logb_nonneg hZ <| by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr (hp i).1)

end OAI.SevenEighths.CenteredMomentCommonAllowance

namespace OAI.SevenEighths.CenteredMomentFirstCommonTransport
open scoped Classical
open ActualEisensteinCubic CanonicalQuadraticSieve CenteredMomentCanonicalFirst
open CenteredMomentCompleteCommon CenteredMomentActive CenteredMomentFirstSectorEnergy

variable (I J:EisIdeal)

theorem extracted_support :
    commonSupport (commonPart I J) (commonPart J I)=commonSupport I J:=by
  rw [commonSupport,commonPart_support,commonPart_support,commonSupport_comm J I,Finset.inter_self]

def commonEquiv :CommonIndex I J ≃ CommonIndex (commonPart I J) (commonPart J I) where
  toFun P:=⟨P.val,by rw [extracted_support];exact P.property⟩
  invFun P:=⟨P.val,by rw [←extracted_support I J];exact P.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

section
variable (P:CommonIndex I J)

@[simp] theorem commonEquiv_val :
    (commonEquiv I J P).val=P.val:=rfl

@[simp] theorem extracted_left :
    leftExponent (commonPart I J) (commonPart J I) (commonEquiv I J P)=leftExponent I J P:=by
  simp only [leftExponent,commonEquiv_val,commonPart_valuation,ite_eq_left P.property]

@[simp] theorem extracted_right :
    rightExponent (commonPart I J) (commonPart J I) (commonEquiv I J P)=rightExponent I J P:=by
  have hp:P.val∈commonSupport J I:=by rw [commonSupport_comm];exact P.property
  simp only [rightExponent,commonEquiv_val,commonPart_valuation,ite_eq_left hp]

end

def activeEquiv :ActiveIndex I J ≃ ActiveIndex (commonPart I J) (commonPart J I) where
  toFun P:=⟨commonEquiv I J P.val,by
    simpa only [ActiveIndex,CenteredMomentActive.activeSupport,Finset.mem_filter,Finset.mem_univ,true_and,extracted_left,extracted_right]
      using P.property⟩
  invFun P:=⟨commonEquiv I J |>.symm P.val,by
    have hp:=P.property
    have he:commonEquiv I J (commonEquiv I J |>.symm P.val)=P.val:=commonEquiv I J |>.apply_symm_apply _
    rw [←he] at hp
    simpa only [ActiveIndex,CenteredMomentActive.activeSupport,Finset.mem_filter,Finset.mem_univ,true_and,extracted_left,extracted_right]
      using hp⟩
  left_inv P:=by apply Subtype.ext;exact commonEquiv I J |>.symm_apply_apply _
  right_inv P:=by apply Subtype.ext;exact commonEquiv I J |>.apply_symm_apply _

section
variable (P:ActiveIndex I J)

@[simp] theorem activeEquiv_prime :
    activePrime (commonPart I J) (commonPart J I) (activeEquiv I J P)=activePrime I J P:=rfl

@[simp] theorem activeEquiv_exponent :
    activeExponent (commonPart I J) (commonPart J I) (activeEquiv I J P)=activeExponent I J P:=by
  change netExponent (leftExponent _ _ <| commonEquiv I J P.val)
    (rightExponent _ _ <| commonEquiv I J P.val)=_
  rw [extracted_left,extracted_right]
  rfl

end

theorem activeConductor_extracted :
    activeConductor (commonPart I J) (commonPart J I)=activeConductor I J:=by
  unfold activeConductor finitePrimeModulus
  congr 1
  exact Fintype.prod_equiv (activeEquiv I J) _ _ (fun P=>by rw [activeEquiv_prime]) |>.symm

section
variable (hI:Supported I) (z:Eis)

theorem activeRow_extracted :
    finiteSexticRow (activePrime (commonPart I J) <| commonPart J I)
      (activeGood _ _ <| commonPart_supported I J hI)
      (activeExponent (commonPart I J) <| commonPart J I) z=
    finiteSexticRow (activePrime I J) (activeGood I J hI) (activeExponent I J) z:=by
  unfold finiteSexticRow
  apply Fintype.prod_equiv (activeEquiv I J) _ _ ?_ |>.symm
  intro P
  rw [activeEquiv_exponent]
  rfl

theorem activeFunction_mk_extracted :
    activeFunction (commonPart I J) (commonPart J I) (commonPart_supported I J hI)
      (Ideal.Quotient.mk _ z)=activeFunction I J hI (Ideal.Quotient.mk _ z):=by
  exact activeRow_extracted I J hI z

end

variable (E:Finset <| CommonIndex I J)

def mappedSubset :
    Finset <| CommonIndex (commonPart I J) <| commonPart J I:=E.map (commonEquiv I J).toEmbedding

theorem mappedSubset_product :
    (∏P∈mappedSubset I J E,P.val)=∏P∈E,P.val:=by
  simp only [mappedSubset,Finset.prod_map,Equiv.toEmbedding_apply,commonEquiv_val]

theorem mappedSubset_generator :
    primeSubsetGenerator (fun P:CommonIndex (commonPart I J) <| commonPart J I=>P.val)
      (mappedSubset I J E)=primeSubsetGenerator (fun P:CommonIndex I J=>P.val) E:=by
  unfold primeSubsetGenerator
  rw [mappedSubset_product]

theorem mappedSubset_inactive :
    mappedSubset I J E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets (commonPart I J) (commonPart J I) ↔
      E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets I J:=by
  simp only [CenteredMomentFirstDiscardedEnergy.inactiveSubsets,Finset.mem_powerset]
  constructor
  · intro h P hP
    simpa only [Equiv.toEmbedding_apply,principalSupport,Finset.mem_filter,Finset.mem_univ,true_and,extracted_left,extracted_right]
      using (h <| Finset.mem_map.mpr ⟨P,hP,rfl⟩)
  · intro h P hP
    obtain ⟨R,hR,rfl⟩:=Finset.mem_map.mp hP
    simpa only [Equiv.toEmbedding_apply,principalSupport,Finset.mem_filter,Finset.mem_univ,true_and,extracted_left,extracted_right]
      using (h hR)

theorem nominal_extracted (K X:ℝ):
    CenteredMomentFirstScale.firstNominalScale (commonPart I J) (commonPart J I)
      (∏P∈mappedSubset I J E,P.val) K X=
    CenteredMomentFirstScale.firstNominalScale I J (∏P∈E,P.val) K X:=by
  obtain ⟨hc,hd⟩:=fixed_common_parts (commonPart I J) (commonPart J I)
    (commonPart_ne_zero I J) (commonPart_ne_zero J I) <| commonParts_equal_support I J
  unfold CenteredMomentFirstScale.firstNominalScale
  rw [mappedSubset_product,activeConductor_extracted,hc,hd]

end OAI.SevenEighths.CenteredMomentFirstCommonTransport

namespace OAI.SevenEighths.CenteredMomentFirstCommonFourierTransport
open scoped Classical SchwartzMap
open ActualEisensteinCubic CanonicalQuadraticSieve CenteredMomentCanonicalFirst
open CenteredMomentCompleteCommon CenteredMomentFirstReduced CenteredMomentSupportedCorrelation
open CenteredMomentCommonSupport CenteredMomentFirstLocalization CenteredMomentFirstScale
open CenteredMomentSectorLocalization CenteredMomentFirstCommonTransport

theorem quotient_function_heq (r r':Eis)(hr:r'=r)
    (G:Residue r→ℂ)(G':Residue r'→ℂ)
    (hG:∀z:Eis,G' (Ideal.Quotient.mk _ z)=G (Ideal.Quotient.mk _ z)):
    HEq G' G:=by
  subst r'
  apply heq_of_eq
  funext x
  obtain ⟨z,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact hG z

def retainedFourierTerm (a b r:Eis)(ha:a≠0)(hb:b≠0)(hr:r≠0)
    (χa:MulChar (Residue a) ℂ)(χb:MulChar (Residue b) ℂ)(G:Residue r→ℂ)
    (e:Eis)(E:EisIdeal)(W:𝒮ℂ)(K R:ℝ):ℂ:=
  let k:=K/normValue e
  (UniqueFactorizationMonoid.moebius E:ℂ)*tripleRow a b r χa χb G e*
    (((k/normValue (a*(b*r)):ℝ):ℂ)*∑'h:Eis,
      (retainedWeight R <| normValue h:ℂ)*tripleFourier a b r ha hb hr χa χb G h*
        EisensteinSchwartzPoisson.paperRadialFourier W (k/normValue (a*(b*r))*normValue h))

theorem retainedFourierTerm_transport (a b r r':Eis)(ha:a≠0)(hb:b≠0)(hr:r≠0)(hr':r'≠0)
    (χa:MulChar (Residue a) ℂ)(χb:MulChar (Residue b) ℂ)(G:Residue r→ℂ)(G':Residue r'→ℂ)
    (he:r'=r)(hG:∀z:Eis,G' (Ideal.Quotient.mk _ z)=G (Ideal.Quotient.mk _ z))
    (e:Eis)(E:EisIdeal)(W:𝒮ℂ)(K R:ℝ):
    retainedFourierTerm a b r' ha hb hr' χa χb G' e E W K R=
      retainedFourierTerm a b r ha hb hr χa χb G e E W K R:=by
  subst r'
  have hg :=eq_of_heq <| quotient_function_heq r r rfl G G' hG
  subst G'
  rfl

def fixedRetainedTerm (C D:EisIdeal)(hC:Supported C)(a b:Eis)
    (ha:Supported ⟮a⟯)(hb:Supported ⟮b⟯)
    (E:Finset <| CommonIndex C D)(W:𝒮ℂ)(K X Z ξ:ℝ):ℂ:=
  retainedFourierTerm a b (activeConductor C D)
    (supported_element_ne_zero _ ha) (supported_element_ne_zero _ hb) (finitePrimeModulus_ne_zero _)
    (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)⁻¹ (activeFunction C D hC)
    (primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E) (∏P∈E,P.val) W K
    <| frequencyRadius (firstNominalScale C D (∏P∈E,P.val) K X) Z ξ

variable (I J:EisIdeal) (hI:Supported I) (hJ:Supported J)

theorem canonicalRetainedTerm_fixed
    (E:Finset <| CommonIndex I J)(W:𝒮ℂ)(K X Z ξ:ℝ):
    canonicalRetainedTerm I J hI hJ E W K
      (firstNominalScale I J (∏P∈E,P.val) K X) Z ξ=
    fixedRetainedTerm (commonPart I J) (commonPart J I) (commonPart_supported I J hI)
      (residualGenerator I J) (residualGenerator J I)
      (residualGenerator_supported I J hI) (residualGenerator_supported J I hJ)
      (mappedSubset I J E) W K X Z ξ:=by
  unfold fixedRetainedTerm
  rw [nominal_extracted,mappedSubset_generator,mappedSubset_product]
  have hh:=retainedFourierTerm_transport (residualGenerator I J) (residualGenerator J I)
    (activeConductor I J) (activeConductor (commonPart I J) <| commonPart J I)
    (supported_element_ne_zero _ <| residualGenerator_supported I J hI)
    (supported_element_ne_zero _ <| residualGenerator_supported J I hJ)
    (finitePrimeModulus_ne_zero _) (finitePrimeModulus_ne_zero _)
    (residualCharacter I J hI) (residualCharacter J I hJ)⁻¹
    (activeFunction I J hI) (activeFunction (commonPart I J) (commonPart J I) <| commonPart_supported I J hI)
    (activeConductor_extracted I J) (activeFunction_mk_extracted I J hI)
    (primeSubsetGenerator (fun P =>P.val) E) (∏P∈E,P.val) W K
    <| frequencyRadius (firstNominalScale I J (∏P∈E,P.val) K X) Z ξ
  exact hh.symm

theorem canonicalRetainedPair_fixed (W:𝒮ℂ)(K X Z ξ:ℝ):
    CenteredMomentFirstSectorLocalization.retainedPair I J hI hJ W K X Z ξ=
    ∑E∈CenteredMomentFirstDiscardedEnergy.inactiveSubsets (commonPart I J) <| commonPart J I,
      fixedRetainedTerm (commonPart I J) (commonPart J I) (commonPart_supported I J hI)
        (residualGenerator I J) (residualGenerator J I)
        (residualGenerator_supported I J hI) (residualGenerator_supported J I hJ) E W K X Z ξ:=by
  unfold CenteredMomentFirstSectorLocalization.retainedPair
  apply Finset.sum_bij fun E _=>mappedSubset I J E
  · intro E hE
    exact mappedSubset_inactive I J E |>.mpr hE
  · intro E hE F hF he
    exact Equiv.finsetCongr (commonEquiv I J) |>.injective he
  · intro F hF
    obtain ⟨E,he⟩:=Equiv.finsetCongr (commonEquiv I J) |>.surjective F
    change mappedSubset I J E=F at he
    exact ⟨E,mappedSubset_inactive I J E |>.mp <| he.symm ▸ hF,he⟩
  · intro E hE
    apply canonicalRetainedTerm_fixed

end OAI.SevenEighths.CenteredMomentFirstCommonFourierTransport

namespace OAI.SevenEighths.CenteredMomentFirstCanonicalAllowance
open scoped Classical
open ActualEisensteinCubic CanonicalQuadraticSieve CenteredMomentActive
open CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentSecondCanonical
open CenteredMomentRankinRadical CenteredMomentCommonAllowance

section
variable (I J : EisIdeal)

theorem activeConductor_span_product :
    ⟮activeConductor I J⟯ =
      ∏ P ∈ activeSupport (Finset.univ : Finset (CommonIndex I J))
        (leftExponent I J) <| rightExponent I J, P.val := by
  rw [activeConductor, span_finitePrimeModulus]
  apply Finset.prod_coe_sort

theorem active_generator_ideal_product (hI : Supported I) :
    (∏ P ∈ activeSupport (Finset.univ : Finset (CommonIndex I J))
      (leftExponent I J) <| rightExponent I J, ⟮commonPrime I J P⟯) =
      ⟮activeConductor I J⟯ := by
  simp_rw [commonPrime_span I J hI]
  exact activeConductor_span_product I J |>.symm

theorem common_ideal_product :
    (∏ P : CommonIndex I J, P.val) = commonRadical I J := Finset.prod_coe_sort (s := commonSupport I J) (f := fun P : EisIdeal => P)

theorem common_generator_ideal_product (hI : Supported I) :
    (∏ P : CommonIndex I J, ⟮commonPrime I J P⟯) = commonRadical I J := by
  simp_rw [commonPrime_span I J hI]
  exact common_ideal_product I J

end

theorem actual_canonical_common_support_allowance
    (C D : EisIdeal) (hC : Supported C) (hD : Supported D)
    (hCD : CompletedGauss.primeSupport C = CompletedGauss.primeSupport D)
    (Z : ℝ) (hZ : 1 < Z) :
    let c := Real.logb Z 𝒩 C
    let d := Real.logb Z 𝒩 D
    let p := Real.logb Z 𝒩 (commonRadical C D)
    let r := Real.logb Z 𝒩 ⟮activeConductor C D⟯
    max (3*c-5*d-r) 0/6 + max (3*d-5*c-r) 0/6 ≤ c+d-2*p-r := by
  have h := actual_common_support_allowance (commonPrime C D)
    (commonPrime_supported C D hC) (leftExponent C D) (rightExponent C D)
    (leftExponent_pos C D) (rightExponent_pos C D) Z hZ
  rw [left_ideal_product C D hC hCD, right_ideal_product C D hC hD hCD,
    common_generator_ideal_product C D hC, active_generator_ideal_product C D hC] at h
  exact h

theorem activeConductor_span_filter (I J : EisIdeal) :
    ⟮activeConductor I J⟯ =
      ∏ P ∈ commonSupport I J |>.filter fun P =>
        netExponent (CenteredExceptionalCount.valuation I P)
          (CenteredExceptionalCount.valuation J P) ≠ 0, P := by
  rw [activeConductor_span_product]
  simp only [CenteredMomentActive.activeSupport, Finset.prod_filter]
  exact Finset.prod_coe_sort (s := commonSupport I J)
    (f := fun P : EisIdeal => if netExponent (CenteredExceptionalCount.valuation I P)
      (CenteredExceptionalCount.valuation J P) ≠ 0 then P else 1)

end OAI.SevenEighths.CenteredMomentFirstCanonicalAllowance

namespace OAI.SevenEighths.CenteredMomentFirstPhysicalLedger
open scoped Classical
open CenteredMomentFirstScale CenteredMomentCompleteCommon CenteredMomentCanonicalFirst

theorem nominal_log (I J E : EisIdeal) (hE : E≠0)
    (Z H X : ℝ) (hH : 0<H) (hX : 0<X) :
    Real.logb Z (firstNominalScale I J E H X)=
      2*Real.logb Z X-Real.logb Z 𝒩 (commonPart I J)-
        Real.logb Z 𝒩 (commonPart J I)+
        Real.logb Z 𝒩 ⟮activeConductor I J⟯+
        Real.logb Z 𝒩 E-Real.logb Z H := by
  have hc:=norm_pos _ <| commonPart_ne_zero I J
  have hd:=norm_pos _ <| commonPart_ne_zero J I
  have he:=norm_pos E hE
  have hr:=active_norm_pos I J
  unfold firstNominalScale
  rw [Real.logb_div (mul_pos (mul_pos he hr) <| sq_pos_of_pos hX).ne'
      (mul_pos (mul_pos hH hc) hd).ne',
    Real.logb_mul (mul_pos he hr).ne' (sq_pos_of_pos hX).ne',
    Real.logb_mul he.ne' hr.ne',Real.logb_pow,
    Real.logb_mul (mul_pos hH hc).ne' hd.ne',Real.logb_mul hH.ne' hc.ne']
  push_cast
  ring

end OAI.SevenEighths.CenteredMomentFirstPhysicalLedger
