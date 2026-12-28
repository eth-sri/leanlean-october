module

public import OAI.NumberTheory.DirichletL.Hecke.RowNonprincipal
public import OAI.NumberTheory.DirichletL.CenteredExceptionalCount

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.CenteredExceptionalProfile

open UniqueFactorizationMonoid HeckeFamily CanonicalRowCompletion

open ConcretePrimeRowBridge hiding O

open CompletedGauss hiding O

open CenteredExceptionalCount CenteredMomentCanonical

theorem split_at_prime (I P : Ideal O) (hI : I ≠ 0) [P.IsMaximal] :
    ∃ J, I = P ^ valuation I P * J ∧ J ≠ 0 ∧ IsCoprime J P := by
  let S := (normalizedFactors I).toFinset
  let J := ∏ Q ∈ S.erase P, Q ^ valuation I Q
  have hsplit : I = P ^ valuation I P * J := by
    calc
      I = (normalizedFactors I).prod := (Ideal.prod_normalizedFactors_eq_self hI).symm
      _ = ∏ Q ∈ S, Q ^ valuation I Q := Finset.prod_multiset_count _
      _ = P ^ valuation I P * J := by
        by_cases hP : P ∈ S
        · exact (Finset.mul_prod_erase S (fun Q => Q ^ valuation I Q) hP).symm
        · simp only [J, Finset.erase_eq_of_notMem hP, show valuation I P = 0 from Multiset.count_eq_zero.mpr
                  (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero, one_mul]
  refine ⟨J, hsplit, ?_, ?_⟩
  · grind
  · apply IsCoprime.prod_left
    intro Q hQ
    obtain ⟨hQP, hQS⟩ := Finset.mem_erase.mp hQ
    have hp := prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQS)
    let : Q.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    exact (Ideal.isCoprime_of_isMaximal hQP).pow_left

theorem valuation_mod_six_of_unit_agreement (Q K I J P : Ideal O)
    (hK : K ≠ 0) (hI : CanonicalQuadraticSieve.Supported I)
    (hJ : CanonicalQuadraticSieve.Supported J) [P.IsMaximal]
    (hg : λ₀ ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (hQP : IsCoprime Q P)
    (heq : ∀ n, n - 1 ∈ Q → IsCoprime (Ideal.span {n}) K →
      idealRowHom n I = idealRowHom n J) :
    valuation I P % 6 = valuation J P % 6 := by
  obtain ⟨I₀, hsplitI, hI₀, hcI⟩ := split_at_prime I P hI.1
  obtain ⟨J₀, hsplitJ, hJ₀, hcJ⟩ := split_at_prime J P hJ.1
  have hsI : CanonicalQuadraticSieve.Supported I₀ :=
    ((CanonicalQuadraticSieve.supported_mul_iff _ _).mp (hsplitI ▸ hI)).2
  have hsJ : CanonicalQuadraticSieve.Supported J₀ :=
    ((CanonicalQuadraticSieve.supported_mul_iff _ _).mp (hsplitJ ▸ hJ)).2
  have hm := pow_eq_pow_iff_modEq.mp (show actualSextic P hg ^ valuation I P = actualSextic P hg ^ valuation J P by
      apply MulChar.ext
      intro u
      obtain ⟨n, hn, hcK, hnP⟩ := show ∃ n : O, n - 1 ∈ Q * I₀ * J₀ ∧ IsCoprime (Ideal.span {n}) K ∧ Ideal.Quotient.mk P n = (u : O ⧸ P) by
          obtain ⟨J, hsplit, hJ, hJP⟩ := split_at_prime K P hK
          let e := Ideal.quotientInfEquivQuotientProd (Q * I₀ * J₀ * J) P (((hQP.mul_left hcI).mul_left hcJ).mul_left hJP)
          obtain ⟨x, hx⟩ := e.surjective (1, (u : O ⧸ P))
          obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective x
          change (Ideal.Quotient.mk (Q * I₀ * J₀ * J) n, Ideal.Quotient.mk P n) = (1, (u : O ⧸ P)) at hx
          have hnQJ := congrArg Prod.fst hx
          have hnP := congrArg Prod.snd hx
          dsimp only at hnQJ hnP
          have hn : n - 1 ∈ Q * I₀ * J₀ * J := Ideal.Quotient.eq.mp (by simpa using hnQJ)
          refine ⟨n, Ideal.mul_le_left hn, ?_, hnP⟩
          rw [hsplit]
          exact ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp (hnP ▸ u.isUnit)).pow_right.mul_right ((IdealCharacter.isUnit_mk_iff_isCoprime _ _).mp ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (Ideal.mul_le_right hn) ▸ isUnit_one))
      have hval := heq n (Ideal.mul_le_left (Ideal.mul_le_left hn)) hcK
      have hIn : n - 1 ∈ I₀ := Ideal.mul_le_right (Ideal.mul_le_left hn)
      have hJn : n - 1 ∈ J₀ := Ideal.mul_le_right hn
      rw [hsplitI, hsplitJ, map_mul, map_mul, map_pow, map_pow,
        idealRowHom_congr_mod I₀ n 1 hIn, idealRowHom_congr_mod J₀ n 1 hJn,
        idealRowHom_one_supported I₀ hsI, idealRowHom_one_supported J₀ hsJ,
        mul_one, mul_one, idealRowHom_prime n P hg, hnP] at hval
      simpa only [MulChar.pow_apply_coe] using hval)
  rwa [actualSextic_order_six P hg hchar] at hm

section
variable (χ ψ : Character)

def InducedBy  :=
  ∀ I, idealCoeff χ I =
    if IsCoprime I χ.modulus then idealCoeff ψ I else 0

section
variable (h : InducedBy χ ψ)
include h

theorem elementCoeff_eq_of_inducedBy
    (n) (hn : n ≠ 0) (hc : IsCoprime (Ideal.span {n}) χ.modulus) :
    elementCoeff χ n = elementCoeff ψ n := by
  have he := h (Ideal.span {n})
  simp only [hc, ite_true, idealCoeff_span χ hn, idealCoeff_span ψ hn] at he
  exact he

theorem elementCoeff_eq_one_of_inducedBy
    (Q) (hQ : Q ≠ ⊤) (hψ : Q ≤ ψ.modulus)
    (n) (hn : n - 1 ∈ Q) (hc : IsCoprime (Ideal.span {n}) χ.modulus) :
    elementCoeff χ n = 1 := by
  have hn0 : n ≠ 0 := by
    intro hz
    exact hQ ((Ideal.eq_top_iff_one Q).mpr (by simpa [hz] using Q.neg_mem hn))
  rw [elementCoeff_eq_of_inducedBy χ ψ h n hn0 hc]
  change ψ.residue (Ideal.Quotient.mk ψ.modulus n) = 1
  rw [(Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (hψ hn), map_one]

end

end

theorem local_rows_profile (η χ₁ χ₂ ψ₁ ψ₂)
    (h₁ : InducedBy χ₁ ψ₁) (h₂ : InducedBy χ₂ ψ₂)
    (Q K I J P : Ideal O) (hQ : Q ≠ ⊤) (hK : K ≠ 0)
    (hψ₁ : Q ≤ ψ₁.modulus) (hψ₂ : Q ≤ ψ₂.modulus)
    (hI : CanonicalQuadraticSieve.Supported I)
    (hJ : CanonicalQuadraticSieve.Supported J) [P.IsMaximal]
    (hg : λ₀ ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (hQP : IsCoprime Q P)
    (hrow₁ : ∀ n, n - 1 ∈ Q → IsCoprime (Ideal.span {n}) K →
      elementCoeff χ₁ n = elementCoeff η n * idealRowHom n I)
    (hrow₂ : ∀ n, n - 1 ∈ Q → IsCoprime (Ideal.span {n}) K →
      elementCoeff χ₂ n = elementCoeff η n * idealRowHom n J) :
    valuation I P % 6 = valuation J P % 6 := by
  let L := K * η.modulus * χ₁.modulus * χ₂.modulus
  apply valuation_mod_six_of_unit_agreement Q L I J P (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hK η.modulus_ne_bot) χ₁.modulus_ne_bot) χ₂.modulus_ne_bot) hI hJ hg hchar hQP
  intro n hn hc
  obtain ⟨⟨⟨hcK, hcη⟩, hc₁⟩, hc₂⟩ :=
    by
        simpa only [L, IsCoprime.mul_right_iff] using hc
  grind [elementCoeff_eq_one_of_inducedBy]

theorem actual_row_on_fixed_units (η χ) (m f z : O)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (u : Oˣ) (a b) (r : O)
    (hr : CanonicalQuadraticSieve.Supported (Ideal.span {r}))
    (hpr : λ₀ ^ 2 ∣ r - 1)
    (hx : f ^ 4 * z = u * λ₀ ^ a * 2 ^ b * r)
    (hχ : ∀ n, elementCoeff χ n = rowTwist (HeckeRowClosure.elementHom η) m f z n)
    (n : O) (hn : n - 1 ∈ Ideal.span {(72 : O)})
    (hc : IsCoprime (Ideal.span {n}) (Ideal.span {m})) :
    elementCoeff χ n = elementCoeff η n * idealRowHom n (Ideal.span {r}) := by
  rw [hχ n, rowTwist_eq_actualPeriodicRow_primary _ _ _ _ hmLam hm2 u a b r hr hpr hx n ((ActualEisensteinCubic.lambda_sq_dvd_three.trans
            (⟨24, by norm_num⟩)).trans (Ideal.mem_span_singleton.mp hn))]
  change elementCoeff η n * coprimalityMask m n * numeratorBadTwist u a b r hr n *
    idealRowHom n (Ideal.span {r}) = _
  rw [show coprimalityMask m n = 1 by
      change (if IsCoprime m n then 1 else 0) = 1
      simp only [((Ideal.isCoprime_span_singleton_iff _ _).mp hc).symm, ite_true], numeratorBadTwist_periodic u a b r hr n 1 hn, map_one, mul_one, mul_one]

section
variable (x : O)

theorem valuation_span_eq_zero_of_not_mem (P : Ideal O) (hx : x ∉ P) :
    valuation (Ideal.span {x}) P = 0 := by
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ P.zero_mem)
  apply Multiset.count_eq_zero.mpr
  intro hP
  exact hx ((((Ideal.mem_normalizedFactors_iff (Ideal.span_singleton_eq_bot.not.mpr hx0)).mp hP).2) (Ideal.subset_span (by simp)))

theorem valuation_supported_numerator (u : Oˣ) (a b) (r)
    (hr : r ≠ 0) (hx : x = u * λ₀ ^ a * 2 ^ b * r)
    (P : Ideal O) (hg : λ₀ ∉ P) (h2 : (2 : O) ∉ P) :
    valuation (Ideal.span {x}) P = valuation (Ideal.span {r}) P := by
  have hu : Ideal.span {(u : O)} = (1 : Ideal O) := by
    simp
  have hl0 : Ideal.span {λ₀} ≠ (0 : Ideal O) :=
    Ideal.span_singleton_eq_bot.not.mpr PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero
  have h20 : Ideal.span {(2 : O)} ≠ (0 : Ideal O) :=
    by simp
  have hr0 : Ideal.span {r} ≠ (0 : Ideal O) := Ideal.span_singleton_eq_bot.not.mpr hr
  rw [hx]
  simp only [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, hu, one_mul]
  rw [valuation_mul _ _ _ (mul_ne_zero (pow_ne_zero _ hl0) (pow_ne_zero _ h20)) hr0,
    valuation_mul _ _ _ (pow_ne_zero _ hl0) (pow_ne_zero _ h20), valuation_pow, valuation_pow,
    valuation_span_eq_zero_of_not_mem λ₀ P hg, valuation_span_eq_zero_of_not_mem 2 P h2]
  omega

end

theorem valuation_mod_six_cancel_frozen (A I J P : Ideal O)
    (hA : A ≠ 0) (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : valuation (A * I) P % 6 = valuation (A * J) P % 6) :
    valuation I P % 6 = valuation J P % 6 := by
  rw [valuation_mul A I P hA hI, valuation_mul A J P hA hJ] at h
  omega

theorem actual_rows_profile (η χ₁ χ₂ ψ₁ ψ₂)
    (h₁ : InducedBy χ₁ ψ₁) (h₂ : InducedBy χ₂ ψ₂)
    (Q) (hQ : Q ≠ ⊤) (hQ72 : Q ≤ Ideal.span { 72 })
    (hψ₁ : Q ≤ ψ₁.modulus) (hψ₂ : Q ≤ ψ₂.modulus)
    (m f z₁ z₂ : O) (hm : m ≠ 0) (hf : f ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (hχ₁ : ∀ n, elementCoeff χ₁ n = rowTwist (HeckeRowClosure.elementHom η) m f z₁ n)
    (hχ₂ : ∀ n, elementCoeff χ₂ n = rowTwist (HeckeRowClosure.elementHom η) m f z₂ n)
    (P : Ideal O) [P.IsMaximal] (hg : λ₀ ∉ P) (h2 : 2 ∉ P)
    (hQP : IsCoprime Q P) :
    valuation (Ideal.span {z₁}) P % 6 = valuation (Ideal.span {z₂}) P % 6 := by
  obtain ⟨u₁, a₁, b₁, r₁, hr₁, hpr₁, hx₁⟩ :=
    exists_supported_numerator_factorization (f ^ 4 * z₁) (mul_ne_zero (pow_ne_zero _ hf) hz₁)
  obtain ⟨u₂, a₂, b₂, r₂, hr₂, hpr₂, hx₂⟩ :=
    exists_supported_numerator_factorization (f ^ 4 * z₂) (mul_ne_zero (pow_ne_zero _ hf) hz₂)
  have h := by
      apply local_rows_profile η χ₁ χ₂ ψ₁ ψ₂ h₁ h₂ Q (Ideal.span {m})
        (Ideal.span {r₁}) (Ideal.span {r₂}) P hQ (Ideal.span_singleton_eq_bot.not.mpr hm)
        hψ₁ hψ₂ hr₁ hr₂ hg (ActualEisensteinCubic.quotient_char_ne_two_of_two_not_mem P h2) hQP
      · intro n hn hc
        exact actual_row_on_fixed_units η χ₁ m f z₁ hmLam hm2 u₁ a₁ b₁ r₁ hr₁ hpr₁ hx₁ hχ₁ n (hQ72 hn) hc
      · intro n hn hc
        exact actual_row_on_fixed_units η χ₂ m f z₂ hmLam hm2 u₂ a₂ b₂ r₂ hr₂ hpr₂ hx₂ hχ₂ n (hQ72 hn) hc
  rw [← valuation_supported_numerator _ u₁ a₁ b₁ r₁ (Ideal.span_singleton_eq_bot.not.mp hr₁.1) hx₁ P hg h2,
    ← valuation_supported_numerator _ u₂ a₂ b₂ r₂ (Ideal.span_singleton_eq_bot.not.mp hr₂.1) hx₂ P hg h2,
    ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h
  exact valuation_mod_six_cancel_frozen _ _ _ P
    (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ hf))
    (Ideal.span_singleton_eq_bot.not.mpr hz₁) (Ideal.span_singleton_eq_bot.not.mpr hz₂) h

section
variable (η χ ψ : Character) (h : InducedBy χ ψ) (Q : Ideal O)
include h

theorem local_row_valuation_zero (K I P : Ideal O) (hQ : Q ≠ ⊤) (hK : K ≠ 0)
    (hψ : Q ≤ ψ.modulus) (hI : CanonicalQuadraticSieve.Supported I)
    [P.IsMaximal] (hg : λ₀ ∉ P) (hchar : ringChar (O ⧸ P) ≠ 2)
    (hQP : IsCoprime Q P) (hηP : IsCoprime η.modulus P)
    (hrow : ∀ n, n - 1 ∈ Q → IsCoprime (Ideal.span {n}) K →
      elementCoeff χ n = elementCoeff η n * idealRowHom n I) :
    valuation I P % 6 = 0 := by
  rw [← show valuation 1 P % 6 = 0 by simp only [valuation, normalizedFactors_one, Multiset.count_zero, Nat.zero_mod]]
  apply valuation_mod_six_of_unit_agreement _ _ I 1 P
    (mul_ne_zero hK χ.modulus_ne_bot) hI
    (by constructor; exact one_ne_zero; simp only [normalizedFactors_one, Multiset.notMem_zero, false_implies, implies_true]) hg hchar
    (hQP.mul_left hηP)
  intro n hn hc
  obtain ⟨hcK, hcχ⟩ := IsCoprime.mul_right_iff.mp hc
  have hnQ := Ideal.mul_le_left hn
  have hη : elementCoeff η n = 1 := by
    change η.residue (Ideal.Quotient.mk η.modulus n) = 1
    rw [(Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (Ideal.mul_le_right hn), map_one]
  have he := elementCoeff_eq_one_of_inducedBy χ ψ h Q hQ hψ n hnQ hcχ
  grind

theorem actual_row_numerator_valuation_zero (hQ : Q ≠ ⊤) (hQ72 : Q ≤ Ideal.span { 72 }) (hψ : Q ≤ ψ.modulus)
    (m f z : O) (hm : m ≠ 0) (hf : f ≠ 0) (hz : z ≠ 0)
    (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (hχ : ∀ n, elementCoeff χ n = rowTwist (HeckeRowClosure.elementHom η) m f z n)
    (P : Ideal O) [P.IsMaximal] (hg : λ₀ ∉ P) (h2 : 2 ∉ P)
    (hQP : IsCoprime Q P) (hηP : IsCoprime η.modulus P) :
    valuation (Ideal.span {f ^ 4 * z}) P % 6 = 0 := by
  obtain ⟨u, a, b, r, hr, hpr, hx⟩ :=
    exists_supported_numerator_factorization (f ^ 4 * z) (mul_ne_zero (pow_ne_zero _ hf) hz)
  rw [valuation_supported_numerator _ u a b r (Ideal.span_singleton_eq_bot.not.mp hr.1) hx P hg h2]
  apply local_row_valuation_zero η χ ψ h Q (Ideal.span {m}) (Ideal.span {r}) P hQ
    (Ideal.span_singleton_eq_bot.not.mpr hm) hψ hr hg
    (ActualEisensteinCubic.quotient_char_ne_two_of_two_not_mem P h2) hQP hηP
  intro n hn hc
  exact actual_row_on_fixed_units η χ m f z hmLam hm2 u a b r hr hpr hx hχ n (hQ72 hn) hc

end

section
variable (η : Character) (Q : Ideal O)

def FixedInducingRow (m A z : O)  :=
  ∃ χ ψ, FiniteFourier.IsPrimitiveOnIdeals ψ.residue ∧
    InducedBy χ ψ ∧ Q ≤ ψ.modulus ∧
    ∀ n, elementCoeff χ n = rowTwist (HeckeRowClosure.elementHom η) m 1 (A * z) n

section
variable (hQ : Q ≠ ⊤) (hQ72 : Q ≤ Ideal.span {(72 : O)}) (m A z₁ z₂ : O) (hm : m ≠ 0) (hA : A ≠ 0) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m) (h₁ : FixedInducingRow η Q m A z₁) (h₂ : FixedInducingRow η Q m A z₂)
include hQ hQ72 m A hm hA hz₁ hz₂ hmLam hm2 h₁ h₂

theorem fixed_inducing_rows_profile
    (P : Ideal O) [P.IsMaximal] (hg : λ₀ ∉ P) (h2 : 2 ∉ P)
    (hQP : IsCoprime Q P) :
    valuation (Ideal.span {z₁}) P % 6 = valuation (Ideal.span {z₂}) P % 6 := by
  obtain ⟨χ₁, ψ₁, _, hi₁, hψ₁, hχ₁⟩ := h₁
  obtain ⟨χ₂, ψ₂, _, hi₂, hψ₂, hχ₂⟩ := h₂
  have he := actual_rows_profile η χ₁ χ₂ ψ₁ ψ₂ hi₁ hi₂ Q hQ hQ72 hψ₁ hψ₂
    m 1 _ _ hm one_ne_zero (mul_ne_zero hA hz₁) (mul_ne_zero hA hz₂)
    hmLam hm2 hχ₁ hχ₂ P hg h2 hQP
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at he
  exact valuation_mod_six_cancel_frozen _ _ _ P (Ideal.span_singleton_eq_bot.not.mpr hA)
    (Ideal.span_singleton_eq_bot.not.mpr hz₁) (Ideal.span_singleton_eq_bot.not.mpr hz₂) he

theorem fixed_inducing_rows_same_remainder
    (S : Finset (Ideal O))
    (houtside : ∀ P : Ideal O, Prime P → P ∉ S →
      λ₀ ∉ P ∧ (2 : O) ∉ P ∧ IsCoprime Q P)
    (hsector : ∀ P ∈ S, valuation (Ideal.span {z₁}) P % 6 = valuation (Ideal.span {z₂}) P % 6) :
    sixthRemainder (Ideal.span {z₁}) = sixthRemainder (Ideal.span {z₂}) := by
  apply sixthRemainder_eq_of_prime_profile (sixthRemainder_ne_zero _)
  intro P hP
  rw [sixthRemainder_valuation]
  by_cases hPS : P ∈ S
  · grind
  · let : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    grind [fixed_inducing_rows_profile]

end

end

theorem outside_fixed_support (Q : Ideal O) (hQ : Q ≠ 0)
    (hQ72 : Q ≤ Ideal.span {(72 : O)}) (P : Ideal O) (hP : Prime P)
    (hPS : P ∉ (normalizedFactors Q).toFinset) :
    λ₀ ∉ P ∧ (2 : O) ∉ P ∧ IsCoprime Q P := by
  let : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  have hcop : IsCoprime Q P := by
    apply Ideal.coprime_of_no_prime_ge
    intro J hQJ hPJ hJ
    have hPJ' : P = J := (inferInstance : P.IsMaximal).eq_of_le hJ.ne_top hPJ
    apply hPS
    apply Multiset.mem_toFinset.mpr
    apply (Ideal.mem_normalizedFactors_iff hQ).mpr
    grind
  have h72 : 72 ∉ P := by
    intro hh
    have he := Ideal.isCoprime_iff_sup_eq.mp hcop
    rw [sup_eq_right.mpr (hQ72.trans ((Ideal.span_singleton_le_iff_mem _).mpr hh))] at he
    exact hP.ne_one (by grind)
  refine ⟨?_, ?_, hcop⟩
  · intro hh
    obtain ⟨v, hv⟩ := (dvd_pow_self λ₀ (by decide)).trans
          (ActualEisensteinCubic.lambda_sq_dvd_three.trans (show 3 ∣ 72 from ⟨24, by norm_num⟩))
    exact h72 (hv ▸ P.mul_mem_right v hh)
  · intro hh
    obtain ⟨v, hv⟩ := show (2 : O) ∣ 72 from ⟨36, by norm_num⟩
    exact h72 (hv ▸ P.mul_mem_right v hh)

theorem fixed_support_exceptional_count (η) (Q)
    (hQ0 : Q ≠ 0) (hQ : Q ≠ ⊤) (hQ72 : Q ≤ Ideal.span { 72 })
    (m A : O) (hm : m ≠ 0) (hA : A ≠ 0) (hmLam : λ₀ ∣ m) (hm2 : (2 : O) ∣ m)
    (T : Finset O) (hT : ∀ z ∈ T, z ≠ 0)
    (hex : ∀ z ∈ T, FixedInducingRow η Q m A z)
    (D) (hD : Squarefree D)
    (hgood : ∀ P ∈ normalizedFactors D, λ₀ ∉ P ∧ 2 ∉ P ∧
      IsCoprime Q P ∧ IsCoprime η.modulus P ∧ valuation (Ideal.span {A}) P % 6 = 2)
    (Z C M F : ℝ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hDnorm : Z ^ (F / 2) ≤ (Ideal.absNorm D : ℝ))
    (hN : ∀ z ∈ T, (Ideal.absNorm (Ideal.span {z}) : ℝ) ≤ C * Z ^ M) :
    (T.card : ℝ) ≤ 768 * (6 : ℝ) ^ (normalizedFactors Q).toFinset.card *
      C ^ (1 / 6 : ℝ) * Z ^ ((M - 2 * F) / 6) :=
  by
      let Rs := T.image (fun z => sixthRemainder (Ideal.span {z}))
      have hRs : ∀ R ∈ Rs, R ≠ 0 := by
        intro R hR
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hR
        exact sixthRemainder_ne_zero _
      have hcard : (Rs.card : ℝ) ≤ 6 ^ ((UniqueFactorizationMonoid.normalizedFactors Q).toFinset).card := by
        exact_mod_cast by
            let Rs := T.image (fun z => sixthRemainder (Ideal.span {z}))
            let code : Ideal O → (UniqueFactorizationMonoid.normalizedFactors Q).toFinset → Fin 6 :=
              fun R P => ⟨valuation R P.val % 6, Nat.mod_lt _ (by decide)⟩
            simpa  using Finset.card_le_card_of_injOn code (t := Finset.univ)
                  (fun _ _ => Finset.mem_univ _) (by
                      intro R hR R' hR' he
                      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hR
                      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hR'
                      apply fixed_inducing_rows_same_remainder η Q hQ hQ72 m A z z' hm hA (hT z hz) (hT z' hz')
                        hmLam hm2 (hex z hz) (hex z' hz') ((UniqueFactorizationMonoid.normalizedFactors Q).toFinset) (outside_fixed_support Q hQ0 hQ72)
                      intro P hP
                      simpa only [code, sixthRemainder_valuation, Nat.mod_mod] using congrArg (fun f : (UniqueFactorizationMonoid.normalizedFactors Q).toFinset → Fin 6 => (f ⟨P, hP⟩).val) he)
      apply (element_count_power_scale_family T Rs hRs Z C M (2 * F) hZ hC (by
          intro R hR
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hR
          obtain ⟨χ, ψ, _, hi, hψ, hχ⟩ := hex z hz
          calc
            _ = _ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le]
              ring
            _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hZ.le _) hDnorm _
            _ ≤ _ := (show D ^ 4 ∣ sixthRemainder (Ideal.span {z}) ∧ (Ideal.absNorm D : ℝ) ^ 4 ≤ Ideal.absNorm (sixthRemainder (Ideal.span {z})) by
                have hz := (hT z hz)
                have hf : ∀ P ∈ normalizedFactors D, valuation (Ideal.span {z}) P % 6 = 4 := by
                  intro P hP
                  have hp := prime_of_normalized_factor P hP
                  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
                  obtain ⟨hg, h2, hQP, hηP, hA2⟩ := hgood P hP
                  have he := actual_row_numerator_valuation_zero η χ ψ hi Q hQ hQ72 hψ m 1 _
                    hm one_ne_zero (mul_ne_zero hA hz) hmLam hm2 hχ P hg h2 hQP hηP
                  simp only [one_pow, one_mul] at he
                  rw [← Ideal.span_singleton_mul_span_singleton, valuation_mul _ _ _
                    (Ideal.span_singleton_eq_bot.not.mpr hA) (Ideal.span_singleton_eq_bot.not.mpr hz),
                    Nat.add_mod, hA2] at he
                  omega
                exact ⟨forced_fourth_power_dvd _ D hD hf, by
                    simpa only [map_pow, Nat.cast_pow] using
                      norm_le_of_dvd (sixthRemainder_ne_zero (Ideal.span {z})) (forced_fourth_power_dvd (Ideal.span {z}) D hD hf)⟩).2) hT
            (fun z hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩) hN).trans
      gcongr
