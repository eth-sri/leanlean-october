module

public import OAI.NumberTheory.DirichletL.Detector.LocalPhysical
public import OAI.NumberTheory.DirichletL.Detector.SixthFrequency
public import OAI.NumberTheory.DirichletL.Moments.Unequal
public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy
public import OAI.NumberTheory.DirichletL.CenteredExceptionalCount
public import OAI.NumberTheory.DirichletL.RayPrimeNormalizer

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplification
open scoped Classical
open ActualEisensteinCubic CompletedGauss CanonicalQuadraticSieve ConcretePrimeRowBridge
open ProbePrimePower ProbePhysical CenteredMomentUnequal

section
variable (p : Eis) (hp : Prime p) [⟮p⟯.IsMaximal]

section
variable (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) (n : ℕ)
include hc

theorem gauss_prime_power_one :
    sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) 1 =
      if n = 0 then primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 else 0 := by
  rw [sexticGauss_prime_power p hp hg]
  have ht := actualSextic_primePowerGauss_at_pow p hp hg hc (n+1) n 0
  simp only [pow_zero] at ht
  rw [ht]
  by_cases hn : n = 0
  · subst n
    norm_num
  grind

theorem gauss_prime_power_six :
    sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) (p^6) =
      if n = 5 then (Ideal.absNorm ⟮p⟯ : ℂ)^5 *
        ((Ideal.absNorm ⟮p⟯ : ℂ)-1)
      else if n = 6 then (Ideal.absNorm ⟮p⟯ : ℂ)^6 *
        primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 else 0 := by
  rw [sexticGauss_prime_power p hp hg,actualSextic_primePowerGauss_at_pow p hp hg hc]
  by_cases hn5 : n = 5
  · subst n
    norm_num
    ring
  · by_cases hn6 : n = 6
    · subst n
      simp only [hn5,show ¬6 ∣ 6+1 by decide,ite_false,ite_true,
        pow_succ (actualSextic ⟮p⟯ hg) 6,actualSextic_pow_eq_one_iff _ hg hc 6 |>.mpr dvd_rfl,one_mul]
    grind

end

theorem gauss_prime_power_unchanged
    (hs : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) (n : ℕ)
    (hn0 : n ≠ 0) (hn5 : n ≠ 5) (hn6 : n ≠ 6) (h : Eis) (hph : ¬p ∣ h) :
    sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) (h*p^6) =
      sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) h := by
  have hcop : IsCoprime h <| p^(n+1) :=
    hp.irreducible.coprime_iff_not_dvd.mpr hph |>.symm.pow_right
  have hsp := supported_power p hs <| n+1
  rw [sexticGauss_unit_scale _ hsp h (p^6) hcop,
    ← mul_one h, sexticGauss_unit_scale _ hsp h 1 hcop,
    gauss_prime_power_six p hp hg hc,gauss_prime_power_one p hp hg hc]
  simp [*]

end

theorem gauss_sixth_frequency (a : Eis) (ha : Supported ⟮a⟯)
    (p h : Eis) (hcop : IsCoprime p a) :
    sexticGauss a (supportedElement_ne_zero a ha) (p^6*h) =
      sexticGauss a (supportedElement_ne_zero a ha) h := by
  rw [sexticGauss_unit_scale a ha (p^6) h hcop.pow_left,
    supported_sixth_value a p ha hcop.symm,inv_one,one_mul]

end OAI.SevenEighths.CenteredMomentAmplification

namespace OAI.SevenEighths.CenteredMomentAmplificationLocal
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT CanonicalRowCompletion
open CanonicalQuadraticSieve ConcretePrimeRowBridge ProbePrimePower ProbePhysical
open CenteredMomentUnequal CenteredMomentAmplification CenteredMomentSupportedCorrelation

def centralLocal (p : Eis) (hp : p ≠ 0) (n : ℕ) (h : Eis) : ℂ :=
  sexticGauss (p^(n+1)) (pow_ne_zero _ hp) h / (Ideal.absNorm ⟮p⟯ : ℂ)^(n+1)

theorem gauss_unit_scale_norm (a : Eis) (ha : Supported ⟮a⟯)
    (b h : Eis) (hcop : IsCoprime b a) :
    ‖sexticGauss a (supportedElement_ne_zero a ha) <| b*h‖ =
      ‖sexticGauss a (supportedElement_ne_zero a ha) h‖ := by
  let := finite_quotient_span <| supportedElement_ne_zero a ha
  let : Fintype <| Eis ⧸ ⟮a⟯ := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := CenteredMomentCommonSupport.isUnit_residue_of_coprime a b hcop.symm
  rw [sexticGauss_unit_scale a ha b h hcop,norm_mul,norm_inv,show ‖idealRowHom b ⟮a⟯‖ = 1 by
    change ‖supportedModulusCharacter a ha <| Ideal.Quotient.mk _ b‖ = 1
    rw [← hu]
    exact FiniteRayExpansion.norm_char_unit _ u,inv_one,one_mul]

variable (p : Eis) (hp : Prime p)

section
variable [⟮p⟯.IsMaximal] (hg : goodLambda ∉ ⟮p⟯)
  (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
include hg hc

theorem primeGauss_actual_norm_sq :
    ‖primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1‖^2 =
      𝒩 ⟮p⟯ := by
  let : Field <| Eis ⧸ ⟮p⟯ := Ideal.Quotient.field _
  let := finite_quotient_span hp.ne_zero
  let : Fintype <| Eis ⧸ ⟮p⟯ := Fintype.ofFinite _
  have hχ : actualSextic ⟮p⟯ hg ≠ 1 := by
    intro he
    have ho := CenteredMomentCanonical.actualSextic_order_six ⟮p⟯ hg hc
    rw [he,orderOf_one] at ho
    norm_num at ho
  have ht : CubicEisenstein.quotientTrace p hp.ne_zero |>.IsPrimitive :=
    GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp.ne_zero
  have he : primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 =
      gaussSum (actualSextic ⟮p⟯ hg) (CubicEisenstein.quotientTrace p hp.ne_zero) := by
    simp [primeGauss,tsum_fintype,gaussSum]
  rw [he,FiniteFieldSieve.primitive_gauss_norm_sq _ _ hχ ht]
  norm_cast
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

theorem centralLocal_six :
    centralLocal p hp.ne_zero 5 (p^6) = 1 - (Ideal.absNorm ⟮p⟯ : ℂ)⁻¹ := by
  rw [centralLocal,gauss_prime_power_six p hp hg hc]
  simp only [ite_true]
  have hn : (Ideal.absNorm ⟮p⟯ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  field_simp
  ring

theorem centralLocal_seven :
    centralLocal p hp.ne_zero 6 (p^6) =
      primeGauss p hp.ne_zero (actualSextic ⟮p⟯ hg) 1 /
        (Ideal.absNorm ⟮p⟯ : ℂ) := by
  rw [centralLocal,gauss_prime_power_six p hp hg hc]
  grind

end

theorem centralLocal_unit_norm (hs : Supported ⟮p⟯)
    (n : ℕ) (h k : Eis) (hph : ¬p ∣ h) :
    ‖centralLocal p hp.ne_zero n <| h*k‖ = ‖centralLocal p hp.ne_zero n k‖ := by
  unfold centralLocal
  rw [norm_div,norm_div,gauss_unit_scale_norm _ (supported_power p hs <| n+1) h k
    ((hp.irreducible.coprime_iff_not_dvd.mpr hph).symm.pow_right)]

variable [⟮p⟯.IsMaximal] (hs : Supported ⟮p⟯)
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) (h : Eis)
  (hph : ¬p ∣ h)
include hs hg hc hph

theorem centralLocal_one_norm_sq :
    ‖centralLocal p hp.ne_zero 0 h‖^2 = (Ideal.absNorm <| Ideal.span {p} : ℝ)⁻¹ := by
  rw [← mul_one h,centralLocal_unit_norm p hp hs 0 h 1 hph,centralLocal,
    gauss_prime_power_one p hp hg hc]
  simp only [ite_true,zero_add,pow_one,norm_div,Complex.norm_natCast,div_pow,
    primeGauss_actual_norm_sq p hp hg hc]
  field_simp

theorem centralLocal_seven_norm_sq :
    ‖centralLocal p hp.ne_zero 6 <| h*p^6‖^2 = (Ideal.absNorm <| Ideal.span {p} : ℝ)⁻¹ := by
  rw [centralLocal_unit_norm p hp hs 6 h (p^6) hph,centralLocal_seven p hp hg hc,
    norm_div,Complex.norm_natCast,div_pow,primeGauss_actual_norm_sq p hp hg hc]
  field_simp

theorem centralLocal_six_norm_sq :
    ‖centralLocal p hp.ne_zero 5 <| h*p^6‖^2 =
      (1 - (Ideal.absNorm <| Ideal.span {p} : ℝ)⁻¹)^2 := by
  rw [centralLocal_unit_norm p hp hs 5 h (p^6) hph,centralLocal_six p hp hg hc,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end OAI.SevenEighths.CenteredMomentAmplificationLocal

namespace OAI.SevenEighths.CenteredMomentAmplificationGlobal
open scoped Classical
open CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSupportedCorrelation
open CenteredMomentUnequal CenteredMomentGaussEnergy CenteredMomentAmplification ProbePhysical

theorem full_column_unchanged (p : Eis) (hp : Prime p) [⟮p⟯.IsMaximal]
    (hs : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) (n : ℕ)
    (hn1 : n ≠ 1) (hn6 : n ≠ 6) (hn7 : n ≠ 7)
    (a : Eis) (ha : Supported ⟮a⟯) (hcop : IsCoprime p a)
    (h : Eis) (hph : ¬p ∣ h) :
    sexticGauss (p^n*a) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) <| supported_element_ne_zero a ha)
      (p^6*h) =
    sexticGauss (p^n*a) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) <| supported_element_ne_zero a ha) h := by
  cases n with
  | zero =>
    simp only [pow_zero,one_mul]
    exact gauss_sixth_frequency a ha p h hcop
  | succ n =>
    rw [sexticGauss_coprime_product _ a (supported_power p hs <| n+1) ha hcop.pow_left,
      sexticGauss_coprime_product _ a (supported_power p hs <| n+1) ha hcop.pow_left,
      gauss_sixth_frequency a ha p h hcop,
      mul_comm (p^6) h,gauss_prime_power_unchanged p hp hs hg hc n
        (by omega) (by omega) (by omega) h hph]

section
variable {α : Type*} (S : Finset α) (a : α → Eis) (ha : ∀ i, Supported ⟮a i⟯)
  (c : α → ℂ)

def amplificationError (ν : α → ℕ) (p : Eis) (k : ℕ) (h : Eis) : ℂ :=
  ∑ i ∈ S, if ν i = k then c i *
    (gaussRow (a i) (ha i) h - gaussRow (a i) (ha i) (p^6*h)) else 0

theorem polynomial_amplification
    (p : Eis) (hp : Prime p) [⟮p⟯.IsMaximal]
    (hs : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (ν : α → ℕ) (r : α → Eis) (hr : ∀ i, Supported ⟮r i⟯)
    (hfactor : ∀ i ∈ S, a i = p^ν i*r i)
    (hcop : ∀ i ∈ S, IsCoprime p (r i)) (h : Eis) (hph : ¬p ∣ h) :
    gaussPolynomial S a ha c h = gaussPolynomial S a ha c (p^6*h) +
      amplificationError S a ha c ν p 1 h + amplificationError S a ha c ν p 6 h +
      amplificationError S a ha c ν p 7 h := by
  simp only [gaussPolynomial,amplificationError,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h1 : ν i = 1
  · grind
  · by_cases h6 : ν i = 6
    · grind
    · by_cases h7 : ν i = 7
      · grind
      · simp only [h1,h6,h7,ite_false,add_zero]
        congr 1
        unfold gaussRow
        congr 1
        simpa only [hfactor i hi] using full_column_unchanged p hp hs hg hc (ν i) h1 h6 h7
          (r i) (hr i) (hcop i hi) h hph |>.symm

end

section
variable (p : Eis) (hp : Prime p) (a : Eis)

section
variable (ha : a ≠ 0)

def primeRemainder : Eis :=
  Classical.choose ((FiniteMultiplicity.of_prime_left hp ha).exists_eq_pow_mul_and_not_dvd)

theorem primeRemainder_spec :
    a = p^(multiplicity p a)*primeRemainder p hp a ha ∧ ¬p ∣ primeRemainder p hp a ha :=
  Classical.choose_spec ((FiniteMultiplicity.of_prime_left hp ha).exists_eq_pow_mul_and_not_dvd)

end

theorem primeRemainder_supported (ha : Supported ⟮a⟯) :
    Supported ⟮primeRemainder p hp a (supported_element_ne_zero a ha)⟯ := by
  have hs := ha
  rw [primeRemainder_spec p hp a (supported_element_ne_zero a ha) |>.1,
    ← Ideal.span_singleton_mul_span_singleton,supported_mul_iff] at hs
  exact hs.2

end

theorem polynomial_amplification_actual {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i, Supported ⟮a i⟯) (c : α → ℂ)
    (p : Eis) (hp : Prime p) [⟮p⟯.IsMaximal]
    (hs : Supported ⟮p⟯) (hg : goodLambda ∉ ⟮p⟯)
    (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2) (h : Eis) (hph : ¬p ∣ h) :
    gaussPolynomial S a ha c h = gaussPolynomial S a ha c (p^6*h) +
      amplificationError S a ha c (fun i => multiplicity p <| a i) p 1 h +
      amplificationError S a ha c (fun i => multiplicity p <| a i) p 6 h +
      amplificationError S a ha c (fun i => multiplicity p <| a i) p 7 h := by
  apply polynomial_amplification S a ha c p hp hs hg hc _
    (fun i => primeRemainder p hp (a i) <| supported_element_ne_zero _ <| ha i)
    fun i => primeRemainder_supported p hp (a i) <| ha i
  · exact fun i _ => primeRemainder_spec p hp (a i) (supported_element_ne_zero _ <| ha i) |>.1
  · exact fun i _ => hp.irreducible.coprime_iff_not_dvd.mpr
      (primeRemainder_spec p hp (a i) <| supported_element_ne_zero _ <| ha i).2
  · exact hph

theorem norm_four_sum_sq (a b c d : ℂ) :
    ‖a+b+c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have hn : ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := le_trans
      (norm_add_le _ _)
      <| le_trans (add_le_add (norm_add_le _ _) le_rfl) <| add_le_add (add_le_add (norm_add_le a b) le_rfl) le_rfl
  have hs := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hn
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]

theorem eligible_pool_average {β : Type*} (P : Finset β) (hP : P.Nonempty)
    (H : ℂ) (A E₁ E₆ E₇ : β → ℂ)
    (hid : ∀ p ∈ P, H = A p + E₁ p + E₆ p + E₇ p) :
    ‖H‖^2 ≤ 4 / (P.card : ℝ) *
      ∑ p ∈ P, (‖A p‖^2 + ‖E₁ p‖^2 + ‖E₆ p‖^2 + ‖E₇ p‖^2) := by
  have hb : (P.card : ℝ)*‖H‖^2 ≤ 4 *
      ∑ p ∈ P, (‖A p‖^2 + ‖E₁ p‖^2 + ‖E₆ p‖^2 + ‖E₇ p‖^2) := by
    have hb := Finset.sum_le_sum (s := P) fun p hp => show ‖H‖^2 ≤
      4*(‖A p‖^2+‖E₁ p‖^2+‖E₆ p‖^2+‖E₇ p‖^2) by
        rw [hid p hp]
        apply norm_four_sum_sq
    simpa only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] using hb
  rw [div_mul_eq_mul_div]
  apply le_div_iff₀ (Nat.cast_pos.mpr hP.card_pos) |>.mpr
  convert hb using 1 ; ring

theorem polynomial_pool_bound {α : Type*} (S : Finset α) (a : α → Eis)
    (ha : ∀ i, Supported ⟮a i⟯) (c : α → ℂ)
    (P : Finset Eis) (hP : P.Nonempty) (hp : ∀ p ∈ P, Prime p)
    (hs : ∀ p ∈ P, Supported ⟮p⟯)
    (hgood : ∀ p ∈ P, goodLambda ∉ ⟮p⟯)
    (hc : ∀ p ∈ P, ringChar (Eis ⧸ ⟮p⟯) ≠ 2)
    (h : Eis) (hph : ∀ p ∈ P, ¬p ∣ h) :
    ‖gaussPolynomial S a ha c h‖^2 ≤ 4 / (P.card : ℝ) *
      ∑ p ∈ P, (‖gaussPolynomial S a ha c <| p^6*h‖^2 +
        ‖amplificationError S a ha c (fun i => multiplicity p <| a i) p 1 h‖^2 +
        ‖amplificationError S a ha c (fun i => multiplicity p <| a i) p 6 h‖^2 +
        ‖amplificationError S a ha c (fun i => multiplicity p <| a i) p 7 h‖^2) := by
  apply eligible_pool_average P hP
  intro p hpP
  let := PrincipalIdealRing.isMaximal_of_irreducible (hp p hpP).irreducible
  exact polynomial_amplification_actual S a ha c p (hp p hpP) (hs p hpP)
    (hgood p hpP) (hc p hpP) h <| hph p hpP

end OAI.SevenEighths.CenteredMomentAmplificationGlobal

namespace OAI.SevenEighths.CenteredMomentAmplificationCount
open scoped Classical
open CenteredExceptionalCount

section
variable (S : EisIdeals) (hP : ∀ P ∈ S, Prime P) (I : EisIdeal) (hI : I ≠ 0)
  (hd : ∀ P ∈ S, P ∣ I)
include hP hd

theorem primeDivisors_product_dvd :
    (∏ P ∈ S, P) ∣ I := by
  apply Finset.prod_dvd_of_coprime _ hd
  intro P hPS Q hQS hPQ
  let := Ideal.isPrime_of_prime (hP P hPS) |>.isMaximal (hP P hPS).ne_zero
  let := Ideal.isPrime_of_prime (hP Q hQS) |>.isMaximal (hP Q hQS).ne_zero
  exact Ideal.isCoprime_of_isMaximal hPQ

include hI in
theorem large_prime_divisor_count (Z ℓ B : ℝ) (hZ : 1 < Z) (hℓ : 0 < ℓ)
    (hlower : ∀ P ∈ S, Z^ℓ ≤ 𝒩 P)
    (hupper : 𝒩 I ≤ Z^B) : (S.card : ℝ) ≤ B/ℓ := by
  have hpow : Z ^ (ℓ * (S.card : ℝ)) ≤ Z^B := le_trans
      (le_of_eq_of_le
        (Real.rpow_mul_natCast (zero_lt_one.trans hZ).le ℓ S.card)
        <| le_of_eq_of_le
          (Finset.prod_const _).symm
          <| Finset.prod_le_prod₀
        (fun _ _ => Real.rpow_nonneg (zero_lt_one.trans hZ).le _) hlower)
      <| le_of_eq_of_le (by simp) <| le_trans (norm_le_of_dvd hI <| primeDivisors_product_dvd S hP I hd) hupper
  have he := Real.rpow_le_rpow_left_iff hZ |>.mp hpow
  apply le_div_iff₀ hℓ |>.mpr
  simpa only [mul_comm] using he

end

theorem indexed_large_prime_divisor_count {α : Type*} (S : Finset α) (P : α → EisIdeal)
    (hinj : Set.InjOn P S) (hp : ∀ i ∈ S, Prime (P i))
    (I : EisIdeal) (hI : I ≠ 0) (hd : ∀ i ∈ S, P i ∣ I)
    (Z ℓ B : ℝ) (hZ : 1 < Z) (hℓ : 0 < ℓ)
    (hlower : ∀ i ∈ S, Z^ℓ ≤ 𝒩 (P i))
    (hupper : 𝒩 I ≤ Z^B) : (S.card : ℝ) ≤ B/ℓ := by
  have hb := large_prime_divisor_count (S.image P) (by
      grind) I hI (by
      grind) Z ℓ B hZ hℓ (by
      grind) hupper
  simpa only [Finset.card_image_of_injOn hinj] using hb

theorem amplified_row_fiber_count (F : Finset (Eis × Eis)) (y : Eis) (hy : y ≠ 0)
    (hprime : ∀ x ∈ F, Prime x.2)
    (hprimary : ∀ x ∈ F, ConcretePrimeRowBridge.goodLambda^2 ∣ x.2-1)
    (hrow : ∀ x ∈ F, x.2^6*x.1 = y)
    (Z ℓ B : ℝ) (hZ : 1 < Z) (hℓ : 0 < ℓ)
    (hlower : ∀ x ∈ F, Z^ℓ ≤ 𝒩 ⟮x.2⟯)
    (hupper : 𝒩 ⟮y⟯ ≤ Z^B) : (F.card : ℝ) ≤ B/ℓ := by
  apply indexed_large_prime_divisor_count F (⟮·.2⟯) ?_
    (fun x hx => CubicEisenstein.gaussPrimeIdeal_prime x.2 <| hprime x hx)
    ⟮y⟯ (Ideal.span_singleton_eq_bot.not.mpr hy) ?_ Z ℓ B hZ hℓ hlower hupper
  · intro x hx z hz heq
    have hp : x.2 = z.2 := by
      rw [← CompletedGauss.primaryGenerator_span x.2 (hprime x hx).ne_zero <| hprimary x hx,
        ← CompletedGauss.primaryGenerator_span z.2 (hprime z hz).ne_zero <| hprimary z hz]
      exact congrArg CompletedGauss.primaryGenerator heq
    have hh : x.1 = z.1 := by
      apply mul_left_cancel₀ <| pow_ne_zero 6 (hprime x hx).ne_zero
      rw [hrow x hx,hp,hrow z hz]
    exact Prod.ext hh hp
  · intro x hx
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_span_singleton,← hrow x hx]
    exact dvd_pow_self x.2 (by decide : 6 ≠ 0) |>.trans <| dvd_mul_right _ _

theorem positive_pushforward_bound {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (g : β → ℝ) (C : ℝ)
    (hg : ∀ y ∈ S.image f, 0 ≤ g y)
    (hf : ∀ y ∈ S.image f, ((S.filter (f · = y)).card : ℝ) ≤ C) :
    (∑ x ∈ S, g (f x)) ≤ C * ∑ y ∈ S.image f, g y := by
  rw [← Finset.sum_fiberwise_of_maps_to fun x hx => Finset.mem_image_of_mem f hx, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  exact le_of_eq_of_le (by
      rw [← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter.mp hx |>.2])
    <| mul_le_mul_of_nonneg_right (hf y hy) <| hg y hy

end OAI.SevenEighths.CenteredMomentAmplificationCount

namespace OAI.SevenEighths.CenteredMomentPrimePool
open scoped Classical Topology ContDiff
open Filter HeckeFamily PNT.AnnularPrimeMass CenteredMomentAmplificationCount

def primePool (M : Ideal O) [NeZero M]
    (H : Subgroup (O ⧸ M)ˣ) (S : Finset <| Ideal O) (a b x : ℝ) : Finset <| Ideal O :=
  annularPrimeIdeals (RayQuotient.identityClass M H) a b x \ S

theorem annular_weighted_card_bound (C : Set <| Ideal O) (S : Finset <| Ideal O)
    (W : ℝ → ℝ) (a b B x : ℝ) (ha : 0 < a) (hab : a ≤ b) (hB : 0 ≤ B)
    (hsupp : Function.support W ⊆ Set.Ioo a b) (hW : ∀ y, W y ≤ B) (hx : 0 < x) :
    weightedPrimeSumDeleted C S W x ≤
      ((annularPrimeIdeals C a b x \ S).card : ℝ) * (B * a ^ᵣ (-5/6)) * x ^ᵣ (-5/6) := by
  rw [weightedPrimeSumDeleted_eq_annular C S W ha hab hsupp hx]
  calc
    _ ≤ ∑ _P ∈ annularPrimeIdeals C a b x \ S, B*(a*x) ^ᵣ (-5/6) := by
      apply Finset.sum_le_sum
      intro P hP
      have hn := norm_bounds_of_mem_annularPrimeIdeals ha.le hab hx (Finset.mem_sdiff.mp hP).1 |>.1
      apply mul_le_mul (hW _) _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hB
      exact Real.rpow_le_rpow_of_nonpos (mul_pos ha hx) (by nlinarith) <| by norm_num
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Real.mul_rpow ha.le hx.le]
      ring

section FixedRay
variable (M : Ideal O) [NeZero M]
variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M ≤ H)
include hH

theorem eventually_primePool_card (S : Finset <| Ideal O) (W : ℝ → ℝ)
    (hW : ContDiff ℝ ∞ W) (hc : HasCompactSupport W) (hp : tsupport W ⊆ Set.Ioi 0)
    (hW0 : ∀ y, 0 ≤ W y) (hWne : W ≠ 0)
    (a b B : ℝ) (ha : 0 < a) (hab : a ≤ b) (hB : 0 < B)
    (hsupp : Function.support W ⊆ Set.Ioo a b) (hbound : ∀ y, W y ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c*x/Real.log x ≤ (primePool M H S a b x).card := by
  obtain ⟨c,hcpos,hlower⟩ := RayPrimeNormalizer.eventually_lower_bound M H hH S W hW hc hp hW0 hWne
  let D := B*a ^ᵣ (-5/6)
  have hD : 0 < D := mul_pos hB <| Real.rpow_pos_of_pos ha _
  refine ⟨c/D,div_pos hcpos hD,?_⟩
  filter_upwards [hlower,eventually_gt_atTop (1 : ℝ)] with x hlow hx
  have hx0 := zero_lt_one.trans hx
  have hu := annular_weighted_card_bound (RayQuotient.identityClass M H) S W a b B x
    ha hab hB.le hsupp hbound hx0
  change weightedPrimeSumDeleted _ S W x ≤ (primePool M H S a b x).card * D * x ^ᵣ (-5/6) at hu
  change c*x ^ᵣ (1/6)/Real.log x ≤ weightedPrimeSumDeleted _ S W x at hlow
  have hpower : x*x ^ᵣ (-5/6) = x ^ᵣ (1/6) := by
    calc
      _ = x^((1 : ℝ)+-5/6) :=
        Eq.trans (by rw [Real.rpow_one]) (Real.rpow_add hx0 _ _).symm
      _ = _ := by norm_num
  have hmul : c*x/Real.log x*x ^ᵣ (-5/6) ≤
      (primePool M H S a b x).card * D*x ^ᵣ (-5/6) := by
    calc
      _ = c*(x*x ^ᵣ (-5/6))/Real.log x := by ring
      _ = _ := by rw [hpower]
      _ ≤ _ := hlow.trans hu
  convert div_le_iff₀ hD |>.mpr <| le_of_mul_le_mul_right hmul <| Real.rpow_pos_of_pos hx0 (-5/6 : ℝ) using 1 ; ring

end FixedRay

variable (P : Finset <| Ideal O)

def eligiblePool (R : Ideal O) : Finset <| Ideal O :=
  P.filter fun Q => ¬Q ∣ R

variable (hp : ∀ Q ∈ P, Prime Q) (R : Ideal O) (hR : R ≠ 0) (Z ℓ B : ℝ) (hZ : 1 < Z) (hℓ : 0 < ℓ)
  (hlower : ∀ Q ∈ P, Z^ℓ ≤ 𝒩 Q) (hupper : 𝒩 R ≤ Z^B)
include hp hR hZ hℓ hlower hupper

theorem eligiblePool_card_lower :
    (P.card : ℝ) - B/ℓ ≤ (eligiblePool P R).card := by
  have hbad := large_prime_divisor_count (P.filter (· ∣ R))
    (fun Q hQ => hp Q (Finset.mem_filter.mp hQ).1) R hR
    (fun Q hQ => Finset.mem_filter.mp hQ |>.2) Z ℓ B hZ hℓ
    (fun Q hQ => hlower Q (Finset.mem_filter.mp hQ).1) hupper
  have he := Finset.card_filter_add_card_filter_not (s := P) (· ∣ R)
  have her : ((P.filter (· ∣ R)).card : ℝ) + (eligiblePool P R).card = P.card := by
    exact_mod_cast he
  linarith

theorem eligiblePool_half (hsize : 2*(B/ℓ) ≤ P.card) :
    (P.card : ℝ)/2 ≤ (eligiblePool P R).card := by
  have h := eligiblePool_card_lower P hp R hR Z ℓ B hZ hℓ hlower hupper
  linarith

end OAI.SevenEighths.CenteredMomentPrimePool
