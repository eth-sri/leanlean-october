module

public import OAI.NumberTheory.DirichletL.Moments.Canonical
public import OAI.NumberTheory.DirichletL.Moments.FullCorrelation
public import OAI.NumberTheory.DirichletL.Moments.Fourier

public section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredMomentUnequal

open CenteredMomentCorrelation CenteredMomentCommonSupport

section

variable {A : Type*} [CommRing A] [IsDomain A]

section
variable (v t k : A) (hv : v ≠ 0)
include hv

theorem divisor_congruence
    (x : Residue (v * t)) (y : Residue v) :
    scaledResidue (v * t) v (v * t * v) rfl x -
      scaledResidue v (v * t) (v * t * v) (mul_comm _ _) y =
      Ideal.Quotient.mk _ (v * k) ↔
      x = scaledResidue v t (v * t) rfl y + Ideal.Quotient.mk _ k := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [scaledResidue_congruence, scaledResidue_mk, ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [show v * t * v = v * (v * t) by ring,
    show v * x - v * t * y - v * k = v * (x - (t * y + k)) by ring]
  exact mul_dvd_mul_iff_left hv

theorem fullCorrelation_divisor_constant
    [Fintype (Residue (v * t))] [Fintype (Residue v)]
    (χu : MulChar (Residue (v * t)) ℂ) (χv : MulChar (Residue v) ℂ)
    (hχ : ∀ y : Residue v,
      χu (scaledResidue v t (v * t) rfl y + Ideal.Quotient.mk _ k) = χu (Ideal.Quotient.mk _ k)) :
    fullModulusCorrelation (v * t) v χu χv (v * k) =
      χu (Ideal.Quotient.mk _ k) * star (∑ y : Residue v, χv y) := by
  rw [show fullModulusCorrelation (v * t) v χu χv (v * k) = ∑ y : Residue v, χu (scaledResidue v t (v * t) rfl y + Ideal.Quotient.mk _ k) * star (χv y) by
      unfold fullModulusCorrelation fullCorrelation
      simp_rw [divisor_congruence v t k hv]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
  simp_rw [hχ]
  rw [← Finset.mul_sum, star_sum]

end

variable (p v t k : A)

omit [IsDomain A] in
theorem divisor_lift_constant (hpt : p ∣ t)
    (χu : MulChar (Residue (v * t)) ℂ) (χ : MulChar (Residue p) ℂ)
    (hχ : ∀ x : A, χu (Ideal.Quotient.mk _ x) = χ (Ideal.Quotient.mk _ x)) :
    ∀ y : Residue v, χu (scaledResidue v t (v * t) rfl y + Ideal.Quotient.mk _ k) =
      χu (Ideal.Quotient.mk _ k) := by
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [scaledResidue_mk, ← map_add, hχ, hχ, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hpt), zero_mul, zero_add]

theorem fullCorrelation_divisor_eq_zero (hv : v ≠ 0)
    (hpv : p ∣ v) (hpt : p ∣ t)
    [Fintype (Residue p)] [Fintype (Residue (v * t))] [Fintype (Residue v)]
    (χu : MulChar (Residue (v * t)) ℂ) (χv : MulChar (Residue v) ℂ)
    (ψu ψv : MulChar (Residue p) ℂ) (hψv : ψv ≠ 1)
    (hu : ∀ x : A, χu (Ideal.Quotient.mk _ x) = ψu (Ideal.Quotient.mk _ x))
    (hv' : ∀ x : A, χv (Ideal.Quotient.mk _ x) = ψv (Ideal.Quotient.mk _ x)) :
    fullModulusCorrelation (v * t) v χu χv (v * k) = 0 := by
  rw [fullCorrelation_divisor_constant v t k hv χu χv
    (divisor_lift_constant p v t k hpt χu ψu hu),
    show ∑ y : Residue v, χv y = 0 by
        let π : Residue v →+* Residue p :=
          Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hpv)
        have he (y : Residue v) : χv y = ψv (π y) := by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact hv' y
        simp_rw [he]
        rw [sum_reduction π (Ideal.Quotient.factor_surjective _) ψv, MulChar.sum_eq_zero_of_ne_one hψv, mul_zero], star_zero, mul_zero]

end

section

open ConcreteTraceCRT CanonicalQuadraticSieve CanonicalRowCompletion CenteredMomentSupportedCorrelation CenteredMomentCanonical CompletedGauss

open ConcretePrimeRowBridge hiding O

local notation "O" => ActualEisensteinCubic.O

variable (p : O)

theorem supported_power (hp : Supported (Ideal.span {p})) (i) :
    Supported (Ideal.span {p ^ i}) := by
  rw [← Ideal.span_singleton_pow]
  exact supported_pow hp i

variable [(Ideal.span {p}).IsMaximal] (hp : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
include hg

theorem supported_power_character_mk
    {i } (hi : 1 ≤ i) (x) :
    supportedModulusCharacter (p ^ i) (supported_power p hp i) (Ideal.Quotient.mk _ x) =
      (actualSextic (Ideal.span {p}) hg ^ i) (Ideal.Quotient.mk _ x) := by
  rw [supportedModulusCharacter_mk, ← Ideal.span_singleton_pow, map_pow,
    idealRowHom_prime x (Ideal.span {p}) hg, MulChar.pow_apply' _ (by omega)]

theorem supported_product_power_character_mk
    {j d } (hj : 1 ≤ j) (x) :
    supportedModulusCharacter (p ^ j * p ^ d)
      (supported_mul_elements _ _ (supported_power p hp j) (supported_power p hp d))
      (Ideal.Quotient.mk _ x) =
      (actualSextic (Ideal.span {p}) hg ^ (j + d)) (Ideal.Quotient.mk _ x) := by
  rw [supportedModulusCharacter_mk, ← pow_add, ← Ideal.span_singleton_pow, map_pow,
    idealRowHom_prime x (Ideal.span {p}) hg, MulChar.pow_apply' _ (by omega)]

theorem unequal_prime_power_zero_of_not_six
    (hchar : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    {j d } (hj : 1 ≤ j) (hd : 1 ≤ d) (hj6 : ¬ 6 ∣ j) (k) :
    actualCorrelation (p ^ j * p ^ d) (p ^ j)
      (supported_mul_elements _ _ (supported_power p hp j) (supported_power p hp d))
      (supported_power p hp j) (p ^ j * k) = 0 := by
  have hp0 := supported_element_ne_zero p hp
  let := finite_quotient_span hp0
  let : Fintype (Residue p) := Fintype.ofFinite _
  let := finite_quotient_span (pow_ne_zero j hp0)
  let : Fintype (Residue (p ^ j)) := Fintype.ofFinite _
  let := finite_quotient_span (mul_ne_zero (pow_ne_zero j hp0) (pow_ne_zero d hp0))
  let : Fintype (Residue (p ^ j * p ^ d)) := Fintype.ofFinite _
  exact fullCorrelation_divisor_eq_zero p _ _ k (pow_ne_zero j hp0)
    (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega))
    _ _
    (actualSextic (Ideal.span {p}) hg ^ (j + d)) _
    (show actualSextic (Ideal.span {p}) hg ^ j ≠ 1 by
        intro h
        apply hj6
        rw [← actualSextic_order_six (Ideal.span {p}) hg hchar]
        exact orderOf_dvd_of_pow_eq_one h) (supported_product_power_character_mk p hp hg hj)
    (supported_power_character_mk p hp hg hj)

theorem unequal_prime_power_norm_le
    {j d } (hj : 1 ≤ j) (hd : 1 ≤ d) (k) :
    ‖actualCorrelation (p ^ j * p ^ d) (p ^ j)
      (supported_mul_elements _ _ (supported_power p hp j) (supported_power p hp d))
      (supported_power p hp j) (p ^ j * k)‖ ≤ Ideal.absNorm (Ideal.span {p}) ^ j := by
  have hp0 := supported_element_ne_zero p hp
  let := finite_quotient_span hp0
  let : Fintype (Residue p) := Fintype.ofFinite _
  let := finite_quotient_span (pow_ne_zero j hp0)
  let : Fintype (Residue (p ^ j)) := Fintype.ofFinite _
  rw [show actualCorrelation (p ^ j * p ^ d) (p ^ j) (supported_mul_elements _ _ (supported_power p hp j) (supported_power p hp d)) (supported_power p hp j) (p ^ j * k) = (actualSextic (Ideal.span {p}) hg ^ (j + d)) (Ideal.Quotient.mk _ k) * star (∑' y : Residue (p ^ j), supportedModulusCharacter (p ^ j) (supported_power p hp j) y) by
      have hp0 := supported_element_ne_zero p hp
      let := finite_quotient_span (pow_ne_zero j hp0)
      let : Fintype (Residue (p ^ j)) := Fintype.ofFinite _
      let := finite_quotient_span (mul_ne_zero (pow_ne_zero j hp0) (pow_ne_zero d hp0))
      let : Fintype (Residue (p ^ j * p ^ d)) := Fintype.ofFinite _
      have h := fullCorrelation_divisor_constant (p ^ j) (p ^ d) k (pow_ne_zero j hp0)
        (supportedModulusCharacter _ (supported_mul_elements _ _ (supported_power p hp j) (supported_power p hp d)))
        (supportedModulusCharacter _ (supported_power p hp j))
        (divisor_lift_constant p (p ^ j) (p ^ d) k (dvd_pow_self p (by omega))
          _ (actualSextic (Ideal.span {p}) hg ^ (j + d))
          (supported_product_power_character_mk p hp hg hj))
      rw [supported_product_power_character_mk p hp hg hj k] at h
      simpa only [actualCorrelation, supportedCorrelation, tsum_fintype] using h, norm_mul, norm_star, tsum_fintype]
  calc
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _)
      (QuadraticInitialBound.norm_finite_character_le_one _ _)
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum
      (fun y _ => QuadraticInitialBound.norm_finite_character_le_one _ _)
    _ = _ := by
      rw [← Nat.cast_pow, ← map_pow Ideal.absNorm,
        Ideal.span_singleton_pow]
      simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
