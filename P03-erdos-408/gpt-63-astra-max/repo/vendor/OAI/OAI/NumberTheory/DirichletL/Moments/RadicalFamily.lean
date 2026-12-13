module

public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy
public import OAI.NumberTheory.DirichletL.Moments.SourceProfileMassUniform
public import OAI.NumberTheory.DirichletL.Moments.SecondNonexceptional

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentRadicalFamily
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalRowCompletion CanonicalQuadraticSieve
open CenteredMomentFirstFamily

theorem elementCoeff_power_pos (χ : Character) (e : ℕ) (he : 0<e) (n : Eis) :
    elementCoeff (χ.power e) n=elementCoeff χ n^e := by
  by_cases hn : IsUnit (Ideal.Quotient.mk χ.modulus n)
  · exact elementCoeff_power_of_unit χ e n hn
  · have hz : elementCoeff χ n=0 := MulChar.map_nonunit _ hn
    have hp : elementCoeff (χ.power e) n=0 := MulChar.map_nonunit _ hn
    rw [hp,hz,zero_pow <| Nat.ne_zero_of_lt he]

theorem exists_product_presentation {ι : Type*} (S : Finset ι) (base : Character)
    (χ : ι→Character) (e : ι→ℕ) (he : ∀i∈S,0<e i)
    (M : EisIdeal) (hb : M≤base.modulus) (hχ : ∀i∈S,M≤(χ i).modulus) :
    ∃τ : Character,M≤τ.modulus ∧ ∀n:Eis,
      elementCoeff τ n=elementCoeff base n*∏i∈S,elementCoeff (χ i) n^e i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨base,hb,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨τ,hτ,ht⟩ := ih (fun i hi=>he i <| Finset.mem_insert_of_mem hi)
      fun i hi=>hχ i <| Finset.mem_insert_of_mem hi
    refine ⟨τ.product <| χ a |>.power <| e a,le_inf hτ <| hχ a <| Finset.mem_insert_self _ _,?_⟩
    intro n
    rw [elementCoeff_product,elementCoeff_power_pos _ _ <| he a <| Finset.mem_insert_self _ _,
      ht,Finset.prod_insert ha]
    ring

theorem single_row_on_base (η : Character) (m p n : Eis)
    (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m)
    (hn : rowTwist (elementHom η) m 1 1 n≠0) :
    rowTwist (elementHom <| η.power 0) m 1 p n=idealRowHom p ⟮n⟯ := by
  have hs := rowTwist_nonzero_coprime η m 1 1 n hmLam hm2 hn |>.1
  have hunit := MulChar.apply_ne_zero_iff.mp <| left_ne_zero_of_mul hn
  have hp : elementCoeff (η.power 0) n=1 := by
    rw [elementCoeff_power_of_unit η 0 n hunit,pow_zero]
  have hm : IsCoprime m n := by
    by_contra h
    apply hn
    rw [rowTwist_extract_sixth_mask _ m 1 1 n hs]
    simp [coprimalityMask,h]
  rw [rowTwist_extract_sixth_mask _ m 1 p n hs]
  change elementCoeff (η.power 0) n*coprimalityMask m n*idealRowHom (1^4*p) _=_
  rw [hp,one_pow,one_mul]
  simp [coprimalityMask,hm]

theorem row_product_formula {ι : Type*} (S : Finset ι)
    (η : Character) (m : Eis) (p : ι→Eis) (e : ι→ℕ)
    (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m) (n : Eis) :
    rowTwist (elementHom η) m 1 1 n*
      (∏i∈S,rowTwist (elementHom <| η.power 0) m 1 (p i) n^e i)=
      rowTwist (elementHom η) m 1 (∏i∈S,p i^e i) n := by
  conv_rhs => rw [rowTwist_row_factor]
  by_cases hn : rowTwist (elementHom η) m 1 1 n=0
  · rw [hn,zero_mul,zero_mul]
  have hs := rowTwist_nonzero_coprime η m 1 1 n hmLam hm2 hn |>.1
  congr 1
  simp_rw [single_row_on_base η m _ n hmLam hm2 hn]
  induction S using Finset.induction_on with
  | empty => exact idealRowHom_one_supported ⟮n⟯ hs |>.symm
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,idealRowHom_argument_mul,
      idealRowHom_argument_pow _ _ _ hs,ih]

theorem exists_radical_row_presentation {ι : Type*} [Fintype ι]
    (η : Character) (m : Eis) (hm : m≠0) (hmLam : λ₀∣m) (hm2 : (2:Eis)∣m)
    (p : ι→Eis) (hp : ∀i,Supported ⟮p i⟯)
    (e : ι→ℕ) (he : ∀i,0<e i) :
    ∃τ : Character,
      η.modulus*⟮m⟯*⟮(72:Eis)⟯*(∏i,⟮p i⟯)≤τ.modulus ∧
      τ.modulus.absNorm≤η.modulus.absNorm*⟮m⟯.absNorm*
        ⟮(72:Eis)⟯.absNorm*∏i,⟮p i⟯.absNorm ∧
      ∀n:Eis,elementCoeff τ n=rowTwist (elementHom η) m 1 (∏i,p i^e i) n := by
  obtain ⟨base,hbase,hbasec⟩ := exists_supported_row_presentation η m 1 hm
    CenteredMomentAddedZero.supported_one_element hmLam hm2
  choose χ hχ hc using fun i=>exists_supported_row_presentation (η.power 0) m (p i) hm
    (hp i) hmLam hm2
  let B := η.modulus*⟮m⟯*⟮(72:Eis)⟯
  let M := B*∏i,⟮p i⟯
  have hb : M≤base.modulus := by
    rw [hbase,Ideal.span_singleton_one,←Ideal.one_eq_top,mul_one]
    exact Ideal.mul_le_left
  have hch (i : ι) : M≤(χ i).modulus := by
    rw [hχ i]
    change B*(∏j,⟮p j⟯)≤B*⟮p i⟯
    apply Ideal.dvd_iff_le.mp
    exact mul_dvd_mul_left B <| Finset.dvd_prod_of_mem (spans p) <| Finset.mem_univ i
  obtain ⟨τ,hM,ht⟩ := exists_product_presentation Finset.univ base χ e (fun i _=>he i) M hb
    fun i _=>hch i
  have hMn : M≠0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero η.modulus_ne_bot <| Ideal.span_singleton_eq_bot.not.mpr hm)
      <| Ideal.span_singleton_eq_bot.not.mpr <| by norm_num)
    <| Finset.prod_ne_zero_iff.mpr fun i _=>hp i |>.1
  refine ⟨τ,hM,?_,?_⟩
  · have hn := Nat.le_of_dvd (Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hMn)
      <| map_dvd Ideal.absNorm <| Ideal.dvd_iff_le.mpr hM
    simpa only [M,B,map_mul,map_prod] using hn
  · intro n
    rw [ht,hbasec]
    simp_rw [hc]
    apply row_product_formula <;> assumption

end OAI.SevenEighths.CenteredMomentRadicalFamily

namespace OAI.SevenEighths.CenteredMomentSecondChildProfile
open scoped Classical
open HeckeFamily CenteredMomentChildRows CenteredMomentSourceRow CanonicalQuadraticSieve
open RayFourExpansion

theorem child_ideal_primary (η : Character) (χ : RayCharacter)
    (I : EisIdeal) (hI : Supported I) :
    idealCoeff (childCharacter η χ) I=idealCoeff η I*rayCharacter χ (CompletedGauss.primaryGenerator I) := by
  have hn := supported_primaryGenerator_ne_zero I hI
  have hs := primary_span_supported I hI
  have hc := idealCoeff_span (childCharacter η χ) hn
  have he := idealCoeff_span η hn
  rw [hs] at hc he
  rw [hc,childCharacter_primary η χ _ (by rw [hs];exact hI)
    (CompletedGauss.primaryGenerator_spec I hn).2,←he]

end OAI.SevenEighths.CenteredMomentSecondChildProfile

namespace OAI.SevenEighths.CenteredMomentSecondHeightFamily
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentSourceRow
open CenteredMomentHeckeColumnWindow CenteredMomentHeckeExpansion ConcretePrimeRowBridge
open ActualEisensteinCubic

def fixedBadMask : Eis := goodLambda*2

theorem fixedBadMask_ne_zero : fixedBadMask≠0 :=
  mul_ne_zero PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero <| by norm_num

theorem fixedBadMask_coprime (n : Eis) (hn : Supported ⟮n⟯) :
    IsCoprime fixedBadMask n := by
  have hl := PrimaryIdealUnitReindex.lambda_prime_actual.irreducible.coprime_iff_not_dvd.mpr
    (supported_span_iff n |>.mp hn).1
  have h2 := negative_two_prime.irreducible.coprime_iff_not_dvd.mpr
    <| by simpa only [neg_dvd] using supported_span_iff n |>.mp hn |>.2
  exact hl.mul_left <| h2.of_isCoprime_of_dvd_left ⟨-1,by ring⟩

theorem heightCoeff_eq_fixed_rowWeight (τ : Character) (t : ℝ)
    (I : EisIdeal) (hI : Supported I) :
    heightCoeff τ t I=rowWeight τ fixedBadMask 1 1 t I := by
  have hc : IsCoprime ⟮fixedBadMask⟯ I := by
    rw [←primary_span_supported I hI,Ideal.isCoprime_span_singleton_iff]
    exact fixedBadMask_coprime _ <| supported_span_primaryGenerator_iff I |>.mpr hI
  have hs := idealRowHom_sixth_mask fixedBadMask I hI
  rw [ite_eq_left hc.symm] at hs
  change idealCoeff τ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=
    idealCoeff τ I*idealRowHom (fixedBadMask^6*(1*1)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)
  simp only [mul_one,hs]

end OAI.SevenEighths.CenteredMomentSecondHeightFamily

namespace OAI.SevenEighths.CenteredMomentSecondFamilyTransport
open scoped Classical
open HeckeFamily HeckeRowClosure CanonicalQuadraticSieve CanonicalRowCompletion
open CenteredMomentSecondHeightFamily CenteredMomentChildRows CenteredExceptionalProfile
open RayFourExpansion

variable (η τ : Character) (χ : RayCharacter) (A : Eis)
  (hτ : ∀ n,elementCoeff τ n=rowTwist (elementHom <| childCharacter η χ) fixedBadMask 1 A n)
include hτ

theorem row_presentation_twist (z n : Eis) :
    rowTwist (elementHom τ) fixedBadMask 1 z n=
      rowTwist (elementHom <| childCharacter η χ) fixedBadMask 1 (A*z) n := by
  by_cases hn : Supported ⟮n⟯
  · have hc : coprimalityMask fixedBadMask n=1 := by
      change (if IsCoprime fixedBadMask n then (1:ℂ) else 0)=1
      rw [ite_eq_left <| fixedBadMask_coprime n hn]
    have ht := hτ n
    rw [rowTwist_extract_sixth_mask _ _ _ _ n hn] at ht
    rw [rowTwist_extract_sixth_mask _ _ _ _ n hn,rowTwist_extract_sixth_mask _ _ _ _ n hn]
    change elementCoeff τ n*coprimalityMask fixedBadMask n*idealRowHom (1^4*z) ⟮n⟯=_
    rw [ht,hc]
    simp only [one_pow,one_mul,mul_one,idealRowHom_argument_mul]
    ring
  · have hmLam : ConcretePrimeRowBridge.goodLambda∣fixedBadMask := dvd_mul_right _ _
    have hm2 : (2:Eis)∣fixedBadMask := dvd_mul_left _ _
    exact rowTwist_zero_of_not_supported (elementHom τ) fixedBadMask 1 z n hmLam hm2 hn |>.trans
      (rowTwist_zero_of_not_supported (elementHom <| childCharacter η χ) fixedBadMask 1 (A*z) n hmLam hm2 hn).symm

theorem fixedInducingRow_transport (Q : EisIdeal) (z : Eis) :
    FixedInducingRow τ Q fixedBadMask 1 z ↔
      FixedInducingRow (childCharacter η χ) Q fixedBadMask A z := by
  unfold FixedInducingRow
  simp only [one_mul,row_presentation_twist η τ χ A hτ]

end OAI.SevenEighths.CenteredMomentSecondFamilyTransport
