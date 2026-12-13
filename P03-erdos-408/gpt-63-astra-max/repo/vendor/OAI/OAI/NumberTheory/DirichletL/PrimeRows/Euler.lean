module

public import OAI.NumberTheory.DirichletL.Detector.HighRowsPrime
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRows
public import OAI.NumberTheory.DirichletL.Detector.FixedEuler

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily

section
open scoped Classical
open HeckeFamily HeckeInverseAmplification UniqueFactorizationMonoid

local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K

section
variable (u : FreeRow) (p : O) (hp : Prime p)
include hp

def unitPart : O :=
  Classical.choose ((FiniteMultiplicity.of_prime_left hp u.property.1).exists_eq_pow_mul_and_not_dvd)

theorem unitPart_spec :
    u.val=p^(multiplicity p u.val)*unitPart u p hp ∧ ¬p∣unitPart u p hp :=
  Classical.choose_spec ((FiniteMultiplicity.of_prime_left hp u.property.1).exists_eq_pow_mul_and_not_dvd)

theorem unitPart_coprime : IsCoprime (unitPart u p hp) p :=
  hp.irreducible.coprime_iff_not_dvd.mpr (unitPart_spec u p hp).2 |>.symm

theorem unitPart_ne_zero : unitPart u p hp≠0 := by
  intro he
  have hu := unitPart_spec u p hp |>.1
  rw [he,mul_zero] at hu
  exact u.property.1 hu

theorem multiplicity_lt_six : multiplicity p u.val<6 := by
  let P := ⟮p⟯
  have hP0 := Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hP : Prime P := Ideal.prime_of_isPrime hP0 <| Ideal.isPrime_span_singleton_of_prime hp
  have hb :=
    Ideal.span_singleton_eq_bot.not.mpr <| unitPart_ne_zero u p hp
  have he : (⟮u.val⟯:Ideal O)=P^multiplicity p u.val*⟮unitPart u p hp⟯ := by
    conv_lhs => rw [unitPart_spec u p hp |>.1]
    rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow]
  have hf := u.property.2 P
  rw [he,normalizedFactors_mul (pow_ne_zero _ hP0) hb,normalizedFactors_pow,
    normalizedFactors_irreducible hP.irreducible] at hf
  simp only [normalize_eq,Multiset.count_add,Multiset.count_nsmul,
    Multiset.count_singleton_self,mul_one] at hf
  omega

theorem canonical_decomposition :
    u.val=unitPart u p hp*p^multiplicity p u.val ∧
      IsCoprime (unitPart u p hp) p ∧ multiplicity p u.val<6 := ⟨unitPart_spec u p hp |>.1.trans <| mul_comm _ _,unitPart_coprime u p hp,
    multiplicity_lt_six u p hp⟩

end

theorem idealRowHighLocalFactor_canonical (η : Character) (u : FreeRow) (p : O) (hp : Prime p)
    [(⟮p⟯:Ideal O).IsMaximal]
    (hg : ConcretePrimeRowBridge.goodLambda∉⟮p⟯)
    (hc : ringChar (O ⧸ ⟮p⟯)≠2)
    (hprimary : ConcretePrimeRowBridge.goodLambda^2∣p-1)
    (hs : CanonicalQuadraticSieve.Supported ⟮p⟯) (x w z : ℂ) :
    ProbePhysical.idealRowHighLocalFactor η u.val ⟮p⟯ x w z=
      ∑ e : Fin 2,∑' l,∑' k,∑' m,
        ProbeEuler.sourceRowTerm p hp hg (ProbeRow.targetMonoid η p) (ProbeEuler.actualACube η p)
          (CompletedGauss.actualSextic ⟮p⟯ hg
            <| Ideal.Quotient.mk _ <| unitPart u p hp) x w z (multiplicity p u.val) e.val l k m := by
  conv_lhs => rw [canonical_decomposition u p hp |>.1]
  exact ProbePhysical.idealRowHighLocalFactor_eq_source η p hp hg hc hprimary hs
    (unitPart u p hp) (unitPart_coprime u p hp) (multiplicity p u.val) x w z

end

section
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification HeckeRowClosure CanonicalRowCompletion
open CanonicalQuadraticSieve ProbePhysical

def rowMaskElement : HeckeO := 2*λ₀

theorem rowMaskElement_ne_zero : rowMaskElement≠0 :=
  mul_ne_zero (by norm_num) PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero

def rawRow (u : FreeRow) : Character := Classical.choose
  <| exists_row_character_with_conductor (fixedSourcePrincipal ∅ <| by simp) rowMaskElement 1 u.val
    rowMaskElement_ne_zero one_ne_zero u.property.1 (dvd_mul_left _ _) <| dvd_mul_right _ _

theorem rawRow_coeff (u : FreeRow) (I : HeckeIdeal) :
    idealCoeff (rawRow u) I=idealCoeff (fixedSourcePrincipal ∅ <| by simp) I*
      idealRowHom (rowMaskElement^6*u.val) I := by
  have he := Classical.choose_spec
    (exists_row_character_with_conductor (fixedSourcePrincipal ∅ <| by simp) rowMaskElement 1 u.val
      rowMaskElement_ne_zero one_ne_zero u.property.1 (dvd_mul_left _ _) <| dvd_mul_right _ _) |>.2
  simpa using idealCoeff_eq_row _ (rawRow u) rowMaskElement 1 u.val he I

section
variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
include hS

section
variable (hbad : fixedBadPrimes⊆S) (u : FreeRow) (P : PrimeIdeal) (hP : P.val∉S)
include hbad hP

theorem outside_good_coprime :
    λ₀∉P.val ∧ IsCoprime P.val ⟮rowMaskElement⟯ := by
  let := Ideal.isPrime_of_prime P.property |>.isMaximal P.property.ne_zero
  have hg := prime_good_iff_not_bad P.val |>.mpr fun hh => hP <| hbad hh
  refine ⟨hg.1,?_⟩
  have hc := prime_coprime_fixedProduct S hS P |>.mpr hP
  rw [IsCoprime.prod_right_iff] at hc
  unfold rowMaskElement
  rw [←Ideal.span_singleton_mul_span_singleton]
  exact hc _ (hbad <| by simp [fixedBadPrimes]) |>.mul_right <| hc _ <| hbad <| Finset.mem_insert_self _ _

theorem rawRow_prime_outside :
    idealCoeff (rawRow u) P.val=idealRowHom u.val P.val := by
  let := Ideal.isPrime_of_prime P.property |>.isMaximal P.property.ne_zero
  obtain ⟨hg,hc⟩ := outside_good_coprime S hS hbad P hP
  rw [rawRow_coeff,fixedSourcePrincipal_prime, ite_eq_right <| by simp,one_mul,
    idealRowHom_argument_mul,idealRowHom_prime_sixth_mask rowMaskElement P.val hg,
    ite_eq_left hc,one_mul]

end

def rowCharacter (u : FreeRow) : Character :=
  rawRow u |>.excludePrimes S hS

def sourceRowCoeff (u : FreeRow) : HeckeIdeal→*₀ℂ where
  toFun I := highExclusion S hS I*idealRowHom u.val I
  map_zero' := by rw [idealRowHom u.val |>.map_zero, mul_zero]
  map_one' := by rw [map_one,map_one,mul_one]
  map_mul' I J := by simp only [map_mul]; ring

end

theorem hom_eq_of_primes (f g : HeckeIdeal→*₀ℂ) (h : ∀P : PrimeIdeal,f P.val=g P.val) : f=g := by
  ext I
  by_cases hI : I=0
  · grind
  have hf := congrArg (fun F => F I) <| IdealEuler.primeValueHom_eq f
  have hg := congrArg (fun F => F I) <| IdealEuler.primeValueHom_eq g
  rw [←hf,←hg]
  change (if I=0 then 0 else UniqueFactorizationMonoid.normalizedFactors I |>.map f |>.prod)=
    (if I=0 then 0 else UniqueFactorizationMonoid.normalizedFactors I |>.map g |>.prod)
  rw [ite_eq_right hI,ite_eq_right hI]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  exact h ⟨P,UniqueFactorizationMonoid.prime_of_normalized_factor P hP⟩

variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (hbad : fixedBadPrimes⊆S)
include hbad

theorem rowCharacter_coeff (u : FreeRow) (I : HeckeIdeal) :
    idealCoeff (rowCharacter S hS u) I=highExclusion S hS I*idealRowHom u.val I := by
  have he : idealCoeff (rowCharacter S hS u)=sourceRowCoeff S hS u := by
    apply hom_eq_of_primes
    intro P
    change idealCoeff (rawRow u |>.excludePrimes S hS) P.val=
      highExclusion S hS P.val*idealRowHom u.val P.val
    rw [excludedTarget_prime,highExclusion_prime]
    by_cases hP : P.val∈S
    · simp only [ite_eq_left hP,zero_mul]
    · simp only [ite_eq_right hP,one_mul]
      apply rawRow_prime_outside <;> assumption
  exact congrArg (fun F => F I) he

theorem target_inverseRow_coeff (η : Character) (u : FreeRow) (P : PrimeIdeal) :
    idealCoeff (η.product (rawRow u).inverse |>.excludePrimes S hS) P.val=
      if P.val∈S then 0 else idealCoeff η P.val*starRingEnd ℂ (idealRowHom u.val P.val) := by
  rw [excludedTarget_prime,idealCoeff_product,idealCoeff_inverse_conj]
  by_cases hP : P.val∈S
  · simp only [ite_eq_left hP]
  · rw [ite_eq_right hP,ite_eq_right hP,rawRow_prime_outside S hS hbad u P hP]

end
open scoped Classical ComplexConjugate
open HeckeFamily HeckeInverseAmplification ProbePhysical CanonicalRowCompletion

def targetRow (η : Character) (u : FreeRow) : Character := η.product (rawRow u).inverse

section
variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
  (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (η : Character) (u : FreeRow) (s : ℂ)
  (hs : 1<s.re)
include hbad hs

theorem rowCharacter_hasProd :
    HasProd (fun P : {P : PrimeIdeal // P.val∉S} =>
      (1-idealRowHom u.val P.val.val*CubicEisenstein.fullIdealWeight s P.val.val)⁻¹)
      <| LFunction (rowCharacter S hS u) s := by
  apply LFunction_hasProd_outside (rowCharacter S hS u) S (idealRowHom u.val) _ s hs
  intro P
  rw [rowCharacter_coeff S hS hbad,highExclusion_prime]
  simp

theorem targetRow_hasProd :
    HasProd (fun P : {P : PrimeIdeal // P.val∉S} =>
      (1-idealCoeff η P.val.val*starRingEnd ℂ (idealRowHom u.val P.val.val)*
        CubicEisenstein.fullIdealWeight s P.val.val)⁻¹)
      <| LFunction (targetRow η u |>.excludePrimes S hS) s :=
  LFunction_hasProd_outside _ S (fun P => idealCoeff η P*starRingEnd ℂ (idealRowHom u.val P))
    (target_inverseRow_coeff S hS hbad η u) s hs

end

def localCorrection (η : Character) (u : FreeRow) (P : PrimeIdeal) (x w z : ℂ) : ℂ :=
  idealRowHighLocalFactor η u.val P.val x w z *
    (1-CubicEisenstein.fullIdealWeight (6*z) P.val)*
    (1-idealRowHom u.val P.val*CubicEisenstein.fullIdealWeight w P.val)/
    (1-idealCoeff η P.val*starRingEnd ℂ (idealRowHom u.val P.val)*CubicEisenstein.fullIdealWeight x P.val)

variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
  (hbad : CanonicalQuadraticSieve.fixedBadPrimes⊆S) (η : Character) (u : FreeRow) (x w z : ℂ)

def globalCorrection : ℂ :=
  ∏' P : {P : PrimeIdeal // P.val∉S},localCorrection η u P.val x w z

include hbad in
theorem localCorrection_hasProd (hx : 3/2<x.re) (hw : 2<w.re) (hz : 1/6<z.re) :
    HasProd (fun P : {P : PrimeIdeal // P.val∉S} =>localCorrection η u P.val x w z)
      <| markedIdealHighSeries S 1 η u.val x w z *
        (LFunction (fixedSourcePrincipal S hS) <| 6*z)⁻¹ * (LFunction (rowCharacter S hS u) w)⁻¹ *
          LFunction (targetRow η u |>.excludePrimes S hS) x := by
  have hx1 : 1<x.re := by linarith
  have hw1 : 1<w.re := by linarith
  have hz1 : 1<(6*z).re := by norm_num [Complex.mul_re]; linarith
  have hF := excludedIdealHighSeries_row_hasProd_outside S hS η u.val x w z hx hw hz
  have hZ := fixedSourcePrincipal_hasProd S hS (6*z) hz1 |>.inv₀
    <| LFunction_ne_zero_of_one_lt_re (fixedSourcePrincipal S hS) hz1
  have hW := rowCharacter_hasProd S hS hbad u w hw1 |>.inv₀
    <| LFunction_ne_zero_of_one_lt_re (rowCharacter S hS u) hw1
  have he := hF.mul hZ |>.mul hW |>.mul <| targetRow_hasProd S hS hbad η u x hx1
  simpa only [localCorrection,inv_inv,div_eq_mul_inv] using he

end OAI.SevenEighths.ProbeHighRowFamily
