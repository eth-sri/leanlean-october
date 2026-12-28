module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationLocal
public import OAI.NumberTheory.DirichletL.Moments.GaussEnergy
public import OAI.NumberTheory.DirichletL.Detector.PhysicalCRT

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationGlobal

open CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentSupportedCorrelation CenteredMomentUnequal CenteredMomentGaussEnergy CenteredMomentAmplification ProbePhysical

local notation "O" => ActualEisensteinCubic.O

theorem full_column_unchanged (p : O) (hp : Prime p) [(Ideal.span {p}).IsMaximal]
    (hs : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
    (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2) (n : ℕ)
    (hn1 : n ≠ 1) (hn6 : n ≠ 6) (hn7 : n ≠ 7)
    (a : O) (ha : Supported (Ideal.span {a})) (hcop : IsCoprime p a)
    (h : O) (hph : ¬p ∣ h) :
    sexticGauss (p^n*a) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (supported_element_ne_zero a ha))
      (p^6*h) =
    sexticGauss (p^n*a) (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (supported_element_ne_zero a ha)) h := by
  cases n with
  | zero =>
    simp only [pow_zero,one_mul]
    exact gauss_sixth_frequency a ha p h hcop
  | succ n =>
    rw [sexticGauss_coprime_product _ a (supported_power p hs (n+1)) ha hcop.pow_left,
      sexticGauss_coprime_product _ a (supported_power p hs (n+1)) ha hcop.pow_left,
      gauss_sixth_frequency a ha p h hcop,
      mul_comm (p^6) h, show sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) (h*p^6) = sexticGauss (p^(n+1)) (pow_ne_zero _ hp.ne_zero) h by
          have hcop : IsCoprime h (p^(n+1)) :=
            (hp.irreducible.coprime_iff_not_dvd.mpr hph).symm.pow_right
          have hsp := supported_power p hs (n+1)
          rw [sexticGauss_unit_scale _ hsp h (p^6) hcop,
            ← mul_one h, sexticGauss_unit_scale _ hsp h 1 hcop,
            gauss_prime_power_six p hp hg hc,gauss_prime_power_one p hp hg hc]
          grind]

section
variable {α : Type*} (S : Finset α) (a : α → O) (ha : ∀ i, Supported (Ideal.span {a i})) (c : α → ℂ)

def amplificationError
    (ν : α → ℕ) (p) (k) (h : O)  :=
  ∑ i ∈ S, if ν i = k then c i *
    (gaussRow (a i) (ha i) h - gaussRow (a i) (ha i) (p^6*h)) else 0

theorem polynomial_amplification
    (p : O) (hp : Prime p) [(Ideal.span {p}).IsMaximal]
    (hs : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
    (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (ν) (r : α → O) (hr : ∀ i, Supported (Ideal.span {r i}))
    (hfactor : ∀ i ∈ S, a i = p^ ν i *r i)
    (hcop : ∀ i ∈ S, IsCoprime p (r i)) (h : O) (hph : ¬p ∣ h) :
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
      · congr 1
        unfold gaussRow
        grind [full_column_unchanged]

end

section
variable (p : O) (hp : Prime p) (a : O)

section
variable (ha : a ≠ 0)

def primeRemainder  :=
  Classical.choose ((FiniteMultiplicity.of_prime_left hp ha).exists_eq_pow_mul_and_not_dvd)

theorem primeRemainder_spec :
    a = p^ multiplicity p a *primeRemainder p hp a ha ∧ ¬p ∣ primeRemainder p hp a ha :=
  Classical.choose_spec ((FiniteMultiplicity.of_prime_left hp ha).exists_eq_pow_mul_and_not_dvd)

end

theorem primeRemainder_supported
    (ha : Supported (Ideal.span {a})) :
    Supported (Ideal.span {primeRemainder p hp a (supported_element_ne_zero a ha)}) := by
  have hs := ha
  rw [(primeRemainder_spec p hp a _).1,
    ← Ideal.span_singleton_mul_span_singleton,supported_mul_iff] at hs
  exact hs.2

end

theorem polynomial_amplification_actual {α } (S) (a : α → O)
    (ha : ∀ i, Supported (Ideal.span {a i})) (c : α → ℂ)
    (p : O) (hp : Prime p) [(Ideal.span {p}).IsMaximal]
    (hs : Supported (Ideal.span {p})) (hg : goodLambda ∉ Ideal.span {p})
    (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2) (h : O) (hph : ¬p ∣ h) :
    gaussPolynomial S a ha c h = gaussPolynomial S a ha c (p^6*h) +
      amplificationError S a ha c (fun i => multiplicity p (a i)) p 1 h +
      amplificationError S a ha c (fun i => multiplicity p (a i)) p 6 h +
      amplificationError S a ha c (fun i => multiplicity p (a i)) p 7 h := by
  apply polynomial_amplification S a ha c p hp hs hg hc _
    (fun i => primeRemainder p hp (a i) (supported_element_ne_zero _ (ha i)))
    (fun i => primeRemainder_supported p hp (a i) (ha i))
  · grind [primeRemainder_spec]
  · exact fun i _ => hp.irreducible.coprime_iff_not_dvd.mpr
      (primeRemainder_spec p hp _ _).2
  · exact hph

theorem norm_four_sum_sq (a b c d : ℂ) :
    ‖a+b+c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (show ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ by
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (norm_add_le a b) le_rfl) le_rfl)
  nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]

theorem eligible_pool_average {β } (P) (hP : P.Nonempty)
    (H) (A E₁ E₆ E₇ : β → ℂ)
    (hid : ∀ p ∈ P, H = A p + E₁ p + E₆ p + E₇ p) :
    ‖H‖^2 ≤ 4 / (P.card : ℝ) *
      ∑ p ∈ P, (‖A p‖^2 + ‖E₁ p‖^2 + ‖E₆ p‖^2 + ‖E₇ p‖^2) := by
  have hc : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hb : (P.card : ℝ)*‖H‖^2 ≤ 4 *
      ∑ p ∈ P, (‖A p‖^2 + ‖E₁ p‖^2 + ‖E₆ p‖^2 + ‖E₇ p‖^2) := by
    have hb := Finset.sum_le_sum (s := P) (fun p hp => show ‖H‖^2 ≤
      4*(‖A p‖^2+‖E₁ p‖^2+‖E₆ p‖^2+‖E₇ p‖^2) by
        rw [hid p hp]
        exact norm_four_sum_sq _ _ _ _)
    simpa only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] using hb
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  linarith
