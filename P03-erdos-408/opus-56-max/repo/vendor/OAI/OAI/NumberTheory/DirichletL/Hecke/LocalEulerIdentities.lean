module

public import OAI.NumberTheory.DirichletL.Hecke.NormFiberCharacters

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding

open scoped Classical

namespace ShortDraftHeckeBridge

section
variable (n : ℕ)

theorem chiMinusThree_mod_one (h : n % 3 = 1) :
    chiMinusThree n = 1 := by
  have hc : (n : ZMod 3) = 1 := by
    calc
      (n : ZMod 3) = (n % 3 : ℕ) := by simp
      _ = 1 := by rw [h]; simp
  grind

theorem chiMinusThree_mod_two (h : n % 3 = 2) :
    chiMinusThree n = -1 := by
  change ((quadraticChar (ZMod 3) n : ℤ) : ℂ) = -1
  rw [show (n : ZMod 3) = 2 by
      calc
        _ = ((n % 3 : ℕ) : ZMod 3) := by simp
        _ = 2 := by rw [h]; simp]
  change chiMinusThree 2 = -1
  exact chiMinusThree_two

end

private theorem invCharAF_prime_pow_ge_two {q : ℕ}
    (χ : DirichletCharacter ℂ q) {p j } (hp : p.Prime) (hj : 2 ≤ j) :
    invCharAF χ (p ^ j) = 0 := by
  rw [invCharAF_apply χ (pow_ne_zero j hp.ne_zero),
    ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp [show j ≠ 1 by omega]

theorem pairAF_prime_pow_ge_three {q r : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r)
    {p k } (hp : p.Prime) (hk : 3 ≤ k) :
    pairAF χ ψ (p ^ k) = 0 := by
  rw [pairAF, ArithmeticFunction.mul_apply]
  conv_lhs => rw [Nat.sum_divisorsAntidiagonal
    (fun a b => invCharAF χ a * invCharAF ψ b)]
  rw [Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_eq_zero
  intro i hi
  have hdiv : p ^ k / p ^ i = p ^ (k - i) := by
    have heq : k - i + i = k := Nat.sub_add_cancel (by grind)
    calc
      _ = p ^ (k - i) * p ^ i / p ^ i := by grind
      _ = _ := by simp [hp.ne_zero]
  grind [invCharAF_prime_pow_ge_two]

private instance : IsCyclotomicExtension {3} ℚ ActualEisensteinSieve.K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

variable {q p : ℕ}

theorem normFiberCoeff_baseChangeWeight_prime_pow_ge_three {k }
    (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hk : 3 ≤ k) :
    normFiberCoeff (baseChangeWeight χ) (p ^ k) = 0 := by
  classical
  unfold normFiberCoeff
  apply Finset.sum_eq_zero
  intro I hI
  have hI : Ideal.absNorm I = p ^ k := (by simpa using hI)
  by_cases hμ : UniqueFactorizationMonoid.moebius I = 0
  · simp [baseChangeWeight, hμ]
  have hnormdiv := map_dvd Ideal.absNorm (((show Squarefree I by
      by_contra hnsq
      exact hμ (UniqueFactorizationMonoid.moebius_of_not_squarefree hnsq)).dvd_pow_iff_dvd (by omega : k ≠ 0)).mp (by
      rw [Ideal.span_singleton_pow]
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr (by simpa using show ((p ^ k : ℕ) : O) ∈ I by simpa only [hI] using Ideal.absNorm_mem I))))
  rw [hI, Ideal.absNorm_span_natCast, show Module.finrank ℤ O = 2 by
      rw [NumberField.RingOfIntegers.rank ActualEisensteinSieve.K,
        IsCyclotomicExtension.Rat.finrank 3 ActualEisensteinSieve.K]
      decide] at hnormdiv
  have hk2 : k ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hnormdiv
  omega

theorem char_prime_zero_of_dvd_level
    (χ : DirichletCharacter ℂ q) (hp : p.Prime) (hd : p ∣ q) :
    χ p = 0 := by
  simpa using (DirichletCharacter.apply_eq_zero_iff χ p).mpr (by
      intro hc
      exact (hp.coprime_iff_not_dvd.mp (by simpa [Int.isCoprime_iff_nat_coprime] using hc)) hd)

end ShortDraftHeckeBridge

namespace NormSplitArithmetic

theorem eq_parts_of_coprime_square_bounds {a b m n : ℕ}
    (hcop : m.Coprime n) (ha2 : a ∣ m ^ 2) (hb2 : b ∣ n ^ 2)
    (hprod : a * b = m * n) : a = m ∧ b = n := by
  have han := ((Nat.coprime_pow_left_iff (by decide) m n).mpr hcop).coprime_dvd_left ha2
  have hmb : m.Coprime b := ((Nat.coprime_pow_right_iff (by decide) m n).mpr hcop).coprime_dvd_right hb2
  exact ⟨Nat.dvd_antisymm (han.dvd_of_dvd_mul_right ⟨b, hprod.symm⟩) (hmb.dvd_of_dvd_mul_right ⟨n, hprod⟩), Nat.dvd_antisymm (by
      exact (show b.Coprime m by grind).dvd_of_dvd_mul_right ⟨a, by
            grind⟩) (han.symm.dvd_of_dvd_mul_left ⟨m, by grind⟩)⟩

end NormSplitArithmetic

namespace NormFiberCRT

abbrev O := ActualEisensteinSieve.O

abbrev K := ActualEisensteinSieve.K

private instance : IsCyclotomicExtension {3} ℚ K :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

private theorem ring_rank_two : Module.finrank ℤ O = 2 := by
  rw [NumberField.RingOfIntegers.rank K,
    IsCyclotomicExtension.Rat.finrank 3 K]
  decide

variable (I : Ideal O) (m n : ℕ) (hcop : m.Coprime n) (hI : Ideal.absNorm I = m * n)
include hcop hI

theorem ideal_eq_factors :
    I = (I ⊔ Ideal.span {(m : O)}) * (I ⊔ Ideal.span {(n : O)}) := by
  let A : Ideal O := Ideal.span {(m : O)}
  let B : Ideal O := Ideal.span {(n : O)}
  apply le_antisymm
  · rw [Ideal.mul_eq_inf_of_coprime (by
      calc
        _ = _ := by ac_rfl
        _ = ⊤ := by rw [Ideal.isCoprime_iff_sup_eq.mp
                ((Ideal.isCoprime_span_singleton_iff (m : O) (n : O)).mpr (by
                    simpa  using
                      (Nat.Coprime.isCoprime hcop).map (Int.castRingHom O))), sup_top_eq])]
    simp
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left)
      (sup_le Ideal.mul_le_right (by
          change Ideal.span {(m : O)} * Ideal.span {(n : O)} ≤ I
          rw [Ideal.span_singleton_mul_span_singleton]
          exact (Ideal.span_singleton_le_iff_mem I).mpr (by simpa using show ((m * n : ℕ) : O) ∈ I by simpa only [hI] using Ideal.absNorm_mem I)))

theorem ideal_factor_norms :
    Ideal.absNorm (I ⊔ Ideal.span {(m : O)}) = m ∧
      Ideal.absNorm (I ⊔ Ideal.span {(n : O)}) = n := by
  have hAm : Ideal.absNorm (Ideal.span {(m : O)}) = m ^ 2 := by
    rw [Ideal.absNorm_span_natCast, ring_rank_two]
  have hBn : Ideal.absNorm (Ideal.span {(n : O)}) = n ^ 2 := by
    rw [Ideal.absNorm_span_natCast, ring_rank_two]
  have hmdiv : Ideal.absNorm (I ⊔ Ideal.span {(m : O)}) ∣ m ^ 2 := by
    rw [← hAm]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hndiv : Ideal.absNorm (I ⊔ Ideal.span {(n : O)}) ∣ n ^ 2 := by
    rw [← hBn]
    exact Ideal.absNorm_dvd_absNorm_of_le le_sup_right
  have hprod := congrArg Ideal.absNorm (ideal_eq_factors I m n hcop hI)
  grind [NormSplitArithmetic.eq_parts_of_coprime_square_bounds]

end NormFiberCRT

namespace NormFiberMult

abbrev O := ActualEisensteinSieve.O

private theorem ideal_sup_span_norm_left (I J) (m n)
    (hcop : m.Coprime n) (hI : Ideal.absNorm I = m)
    (hJ : Ideal.absNorm J = n) :
    I * J ⊔ Ideal.span {(m : O)} = I := by
  let A : Ideal O := Ideal.span {(m : O)}
  have hnspan : Ideal.span {(n : O)} ≤ J :=
    (Ideal.span_singleton_le_iff_mem _).mpr (by simpa only [hJ] using Ideal.absNorm_mem J)
  apply le_antisymm
  · exact sup_le Ideal.mul_le_left (by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      simpa only [hI] using Ideal.absNorm_mem I)
  · calc
      I = I * (J ⊔ A) := by rw [show J ⊔ A = ⊤ by
          apply top_unique
          calc
            ⊤ = _ := (Ideal.isCoprime_iff_sup_eq.mp
                    ((Ideal.isCoprime_span_singleton_iff (m : O) (n : O)).mpr (by
                        simpa  using
                          (Nat.Coprime.isCoprime hcop).map (Int.castRingHom O)))).symm
            _ ≤ _ := sup_le le_sup_right (hnspan.trans le_sup_left)]; simp
      _ = I * J ⊔ I * A := by rw [Ideal.mul_sup]
      _ ≤ _ := sup_le le_sup_left
        (Ideal.mul_le_right.trans le_sup_right)

end NormFiberMult

namespace ShortDraftHeckeBridge

variable {q : ℕ}

section
variable (χ : DirichletCharacter ℂ q)

theorem normFiberCoeff_baseChangeWeight_one :
    normFiberCoeff (baseChangeWeight χ) 1 = 1 := by
  unfold normFiberCoeff
  rw [show (Ideal.finite_setOfPred_absNorm_eq (S := O) 1).toFinset = {⊤} by simp]
  simp [baseChangeWeight, ← Ideal.one_eq_top]

theorem baseChange_normFiber_isMultiplicative :
    (toArithmeticFunction (normFiberCoeff (baseChangeWeight χ))).IsMultiplicative := by
  constructor
  · simp [toArithmeticFunction, normFiberCoeff_baseChangeWeight_one]
  · intro m n hcop
    by_cases hm : m = 0
    · simp [hm, toArithmeticFunction]
    by_cases hn : n = 0
    · simp [hn, toArithmeticFunction]
    simpa [toArithmeticFunction, hm, hn, mul_ne_zero hm hn] using
      by
          have hweight := (fun I J h => baseChangeWeight_mul_of_coprime_norms χ I J h)
          let F (k : ℕ) : Finset (Ideal OAI.NormFiberMult.O) :=
            (Ideal.finite_setOfPred_absNorm_eq (S := OAI.NormFiberMult.O) k).toFinset
          have hmem (k : ℕ) (I : Ideal OAI.NormFiberMult.O) : I ∈ F k ↔ Ideal.absNorm I = k := by
            simp [F]
          change ∑ K ∈ F (m * n), (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) K =
            (∑ I ∈ F m, (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) I) * ∑ J ∈ F n, (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) J
          calc
            ∑ K ∈ F (m * n), (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) K =
                ∑ p ∈ (F m).product (F n), (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) (p.1 * p.2) := by
              refine Finset.sum_bij'
                (fun K _ => (K ⊔ Ideal.span {(m : OAI.NormFiberMult.O)},
                             K ⊔ Ideal.span {(n : OAI.NormFiberMult.O)}))
                (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
              · intro K hK
                obtain ⟨hm, hn⟩ := NormFiberCRT.ideal_factor_norms K m n hcop ((hmem _ _).mp hK)
                simp [Finset.mem_product, hmem, hm, hn]
              · intro p hp
                have hm : Ideal.absNorm p.1 = m := (hmem _ _).mp (Finset.mem_product.mp hp).1
                have hn : Ideal.absNorm p.2 = n := (hmem _ _).mp (Finset.mem_product.mp hp).2
                exact (hmem _ _).mpr (by grind)
              · intro K hK
                exact (NormFiberCRT.ideal_eq_factors K m n hcop ((hmem _ _).mp hK)).symm
              · intro p hp
                have hm := (hmem _ _).mp (Finset.mem_product.mp hp).1
                have hn := (hmem _ _).mp (Finset.mem_product.mp hp).2
                apply Prod.ext
                · exact OAI.NormFiberMult.ideal_sup_span_norm_left p.1 p.2 m n hcop hm hn
                · simpa only [mul_comm] using
                    OAI.NormFiberMult.ideal_sup_span_norm_left p.2 p.1 n m hcop.symm hn hm
              · intro K hK
                exact congrArg (OAI.ShortDraftHeckeBridge.baseChangeWeight χ)
                  (NormFiberCRT.ideal_eq_factors K m n hcop ((hmem _ _).mp hK))
            _ = ∑ p ∈ (F m).product (F n), (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) p.1 * (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) p.2 := by
              apply Finset.sum_congr rfl
              intro p hp
              have hm : Ideal.absNorm p.1 = m := (hmem _ _).mp (Finset.mem_product.mp hp).1
              have hn : Ideal.absNorm p.2 = n := (hmem _ _).mp (Finset.mem_product.mp hp).2
              grind
            _ = _ := by
              calc
                _ =
                    _ := by
                  exact Finset.sum_product' (F m) (F n) (fun I J => (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) I * (OAI.ShortDraftHeckeBridge.baseChangeWeight χ) J)
                _ = _ := by
                  simp only [← Finset.mul_sum, ← Finset.sum_mul]

end

section
variable {p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime)
include hp

theorem baseChangeChar_prime_apply :
    baseChangeChar χ p = χ p * chiMinusThree p := by
  by_cases hq : p ∣ q
  · rw [show baseChangeChar χ p = 0 by grind [char_prime_zero_of_dvd_level],
      char_prime_zero_of_dvd_level χ hp hq, zero_mul]
  by_cases h3 : p = 3
  · subst p
    rw [baseChangeChar_three, chiMinusThree_three, mul_zero]
  have hn3 : ¬p ∣ 3 := by
    intro hd
    rcases (Nat.dvd_prime (by decide)).1 hd with h1 | h3'
    · exact hp.ne_one h1
    grind
  have hc : IsCoprime (p : ℤ) (q * 3 : ℕ) := by
    simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul] using hp.coprime_iff_not_dvd.mpr (by
          intro hd
          rcases hp.dvd_mul.mp hd with hq' | h3'
          · exact hq hq'
          grind)
  rw [baseChangeChar, MulChar.mul_apply]
  have hχ : χ.changeLevel (Nat.dvd_mul_right q 3) p = χ p := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
      (Nat.dvd_mul_right q 3) hc
  rw [hχ, show chiMinusThree.changeLevel (Nat.dvd_mul_left 3 q) p = chiMinusThree p by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' chiMinusThree
        (Nat.dvd_mul_left 3 q) hc]

theorem normFiberCoeff_eq_pairAF_prime :
    normFiberCoeff (baseChangeWeight χ) p =
      pairAF χ (baseChangeChar χ) p := by
  have hlt : p % 3 < 3 := by omega
  rcases show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega with h0 | h1 | h2
  · have heq : p = 3 := by
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1' | h3
      · norm_num at h1'
      · exact h3.symm
    subst p
    rw [show normFiberCoeff (baseChangeWeight χ) 3 = -χ 3 by
        classical
        let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) 3
        rw [show normFiberCoeff (baseChangeWeight χ) 3 = ∑ I ∈ hf.toFinset, -χ 3 by
            unfold normFiberCoeff
            apply Finset.sum_congr rfl
            intro I hI
            have hnorm : Ideal.absNorm I = 3 := hf.mem_toFinset.mp hI
            have hprime : Prime I :=
              UniqueFactorizationMonoid.irreducible_iff_prime.mp
                (Ideal.irreducible_of_irreducible_absNorm (by
                  rw [hnorm]
                  exact (Nat.irreducible_iff_nat_prime 3).2 (by decide)))
            simpa only [hnorm, Nat.cast_ofNat] using baseChangeWeight_prime χ I hprime]
        simp [show hf.toFinset.card = 1 by
            rw [← Set.ncard_eq_toFinset_card {I : Ideal O | Ideal.absNorm I = 3} hf, norm_three_fiber]
            exact ramified_count],
      pairAF_prime χ (baseChangeChar χ) (by decide),
      baseChangeChar_three χ]
    ring_nf
  · rw [show normFiberCoeff (baseChangeWeight χ) p = -(2 : ℂ) * χ p by
      classical
      let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) p
      rw [show normFiberCoeff (baseChangeWeight χ) p = ∑ I ∈ hf.toFinset, -χ p by
          unfold normFiberCoeff
          apply Finset.sum_congr rfl
          intro I hI
          have hnorm := hf.mem_toFinset.mp hI
          rw [baseChangeWeight_prime χ I (UniqueFactorizationMonoid.irreducible_iff_prime.mp
                (Ideal.irreducible_of_irreducible_absNorm (by
                  rw [hnorm]
                  exact (Nat.irreducible_iff_nat_prime p).2 hp))), hnorm]]
      simp [show hf.toFinset.card = 2 by
          rw [← Set.ncard_eq_toFinset_card {I : Ideal O | Ideal.absNorm I = p} hf, show {I : Ideal O | Ideal.absNorm I = p} = (Ideal.span {(p : ℤ)}).primesOver O by
              ext I
              constructor
              · exact norm_prime_implies_over hp I
              · intro hI
                let : I.IsPrime := hI.1
                let : I.LiesOver (Ideal.span {(p : ℤ)}) := hI.2
                exact absNorm_split hp h1 I]
          exact split_count_of_mod_one hp h1], pairAF_prime χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_one p h1]
    ring
  · rw [show normFiberCoeff (baseChangeWeight χ) p = 0 by
      unfold normFiberCoeff
      simp [norm_p_fiber_inert hp h2], pairAF_prime χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_two p h2]
    ring

theorem normFiberCoeff_eq_pairAF_prime_sq :
    normFiberCoeff (baseChangeWeight χ) (p ^ 2) =
      pairAF χ (baseChangeChar χ) (p ^ 2) := by
  have hlt : p % 3 < 3 := by omega
  rcases show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega with h0 | h1 | h2
  · have heq : p = 3 := by
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1' | h3
      · norm_num at h1'
      · exact h3.symm
    subst p
    rw [show 3 ^ 2 = 9 by norm_num, show normFiberCoeff (baseChangeWeight χ) 9 = 0 by
        classical
        let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) 9
        unfold normFiberCoeff
        apply Finset.sum_eq_zero
        intro I hI
        obtain ⟨P, hP, rfl⟩ := show I ∈ {I : Ideal O | ∃ P : Ideal O, P ∈ (Ideal.span {(3 : ℤ)}).primesOver O ∧ I = P ^ 2} by
            rw [← norm_nine_fiber_ramified]
            exact show Ideal.absNorm I = 9 from hf.mem_toFinset.mp hI
        have  := hP.1
        have  := hP.2
        have hPN := absNorm_ramified P
        rw [baseChangeWeight, UniqueFactorizationMonoid.moebius_of_not_squarefree (by
            intro hsq
            apply show ¬ IsUnit P by
                intro hunit
                rw [Ideal.isUnit_iff.mp hunit, Ideal.absNorm_top] at hPN
                norm_num at hPN
            exact hsq P (by rw [pow_two]))]
        simp,
      show pairAF χ (baseChangeChar χ) 9 = χ _ * baseChangeChar χ (3 : ℕ) by
          simpa  using
            pairAF_prime_sq χ (baseChangeChar χ) (by decide : Nat.Prime 3), baseChangeChar_three χ]
    ring
  · rw [local_split_p_sq χ hp h1, pairAF_prime_sq χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_one p h1]
    grind
  · rw [show normFiberCoeff (baseChangeWeight χ) (p ^ 2) = -χ (p ^ 2) by
      classical
      let hf := Ideal.finite_setOfPred_absNorm_eq (S := O) (p ^ 2)
      rw [show normFiberCoeff (baseChangeWeight χ) (p ^ 2) = ∑ I ∈ hf.toFinset, -χ (p ^ 2) by
          unfold normFiberCoeff
          apply Finset.sum_congr rfl
          intro I hI
          have hover : I ∈ (Ideal.span {(p : ℤ)}).primesOver O := by
            rw [← norm_p_sq_fiber_inert hp h2]
            exact hf.mem_toFinset.mp hI
          have hnorm : Ideal.absNorm I = p ^ 2 := hf.mem_toFinset.mp hI
          let : I.IsPrime := hover.1
          simpa only [hnorm, Nat.cast_pow] using baseChangeWeight_prime χ I (Ideal.prime_of_isPrime (by
                intro hbot
                have : Ideal.absNorm I = 0 := by rw [hbot]; simp
                rw [hnorm] at this
                exact (pow_ne_zero 2 hp.ne_zero) this) inferInstance)]
      simp [show hf.toFinset.card = 1 by
          rw [← Set.ncard_eq_toFinset_card {I : Ideal O | Ideal.absNorm I = p ^ 2} hf, norm_p_sq_fiber_inert hp h2]
          exact inert_count_of_mod_two hp h2], pairAF_prime_sq χ (baseChangeChar χ) hp,
      baseChangeChar_prime_apply χ hp, chiMinusThree_mod_two p h2]
    grind

end

variable (χ : DirichletCharacter ℂ q)

theorem normFiberCoeff_eq_pairInverseCoeff_of_local
    (hprime : ∀ p, p.Prime →
      normFiberCoeff (baseChangeWeight χ) p = pairAF χ (baseChangeChar χ) p)
    (hprimeSq : ∀ p, p.Prime →
      normFiberCoeff (baseChangeWeight χ) (p ^ 2) =
        pairAF χ (baseChangeChar χ) (p ^ 2))
    (n) (hn : n ≠ 0) :
    normFiberCoeff (baseChangeWeight χ) n =
      pairInverseCoeff χ (baseChangeChar χ) n := by
  apply normFiber_eq_pair_of_prime_powers χ (baseChangeChar χ)
    (baseChangeWeight χ) (baseChange_normFiber_isMultiplicative χ) ?_ n hn
  intro p k hp
  by_cases hk0 : k = 0
  · simpa [hk0] using
      (baseChange_normFiber_isMultiplicative χ).map_one.trans
        ((pairAF_mult χ (baseChangeChar χ)).map_one).symm
  by_cases hk1 : k = 1
  · simpa [hk1, toArithmeticFunction, hp.ne_zero] using hprime p hp
  by_cases hk2 : k = 2
  · simpa [hk2, toArithmeticFunction, hp.ne_zero] using hprimeSq p hp
  change (if p ^ k = 0 then 0 else
    normFiberCoeff (baseChangeWeight χ) (p ^ k)) = _
  rw [ite_eq_right (pow_ne_zero k hp.ne_zero)]
  grind [normFiberCoeff_baseChangeWeight_prime_pow_ge_three, pairAF_prime_pow_ge_three]

theorem normFiberCoeff_baseChange_eq_pairInverseCoeff
    (n) (hn : n ≠ 0) :
    normFiberCoeff (baseChangeWeight χ) n =
      pairInverseCoeff χ (baseChangeChar χ) n := by
  grind [normFiberCoeff_eq_pairInverseCoeff_of_local, normFiberCoeff_eq_pairAF_prime, normFiberCoeff_eq_pairAF_prime_sq]
