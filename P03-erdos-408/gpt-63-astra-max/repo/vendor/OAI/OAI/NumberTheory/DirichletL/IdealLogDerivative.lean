module

public import OAI.NumberTheory.DirichletL.IdealEuler
public import PrimeNumberTheoremAnd.Wiener

@[expose] public noncomputable section

namespace OAI.SevenEighths.IdealMangoldt
open ActualEisensteinCubic ArithmeticFunction
open scoped Classical

def primeBase (I : Ideal O) : Ideal O := if h : IsPrimePow I then h.choose else 1

theorem primeBase_spec {I : Ideal O} (hI : IsPrimePow I) :
    Prime (primeBase I) ∧ ∃ k : ℕ, 0 < k ∧ primeBase I ^ k = I := by
  obtain ⟨k, hp, hk, heq⟩ := hI.choose_spec
  simp only [primeBase, hI, dite_true]
  exact ⟨hp, k, hk, heq⟩

theorem primeBase_pow {P : Ideal O} (hP : Prime P) {k : ℕ} (hk : 0 < k) :
    primeBase (P ^ k) = P := by
  obtain ⟨hQ, l, hl, heq⟩ := primeBase_spec ⟨P, k, hP, hk, rfl⟩
  apply associated_iff_eq.mp
  apply hQ.associated_of_dvd hP
  exact hQ.dvd_of_dvd_pow <| heq ▸ dvd_pow_self (primeBase <| P ^ k) hl.ne'

def value (I : Ideal O) : ℝ :=
  if IsPrimePow I then Real.log <| Ideal.absNorm <| primeBase I else 0

@[simp] theorem value_zero : value (0 : Ideal O) = 0 := by
  simp only [value, not_isPrimePow_zero, ite_false]

@[simp] theorem value_one : value (1 : Ideal O) = 0 := by
  simp only [value, not_isPrimePow_one, ite_false]

theorem value_pow {P : Ideal O} (hP : Prime P) {k : ℕ} (hk : 0 < k) :
    value (P ^ k) = Real.log (Ideal.absNorm P) := by
  rw [value, ite_eq_left <| show IsPrimePow (P ^ k) from ⟨P, k, hP, hk, rfl⟩,
    primeBase_pow hP hk]

theorem value_nonneg (I : Ideal O) : 0 ≤ value I := by
  by_cases hI : IsPrimePow I
  · rw [value, ite_eq_left hI]
    positivity
  · simp only [value, hI, ite_false, le_refl]

theorem isPrimePow_absNorm {I : Ideal O} (hI : IsPrimePow I) :
    IsPrimePow <| Ideal.absNorm I := by
  obtain ⟨P, k, hP, hk, rfl⟩ := hI
  let := Ideal.isPrime_of_prime hP |>.isMaximal hP.ne_zero
  obtain ⟨p, n, hn, _, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [map_pow, hnorm, ← pow_mul]
  exact isPrimePow_nat_iff _ |>.mpr ⟨p, n * k, hp, mul_pos hn hk, rfl⟩

theorem value_eq_zero_of_norm_not_primePow {I : Ideal O}
    (hI : ¬IsPrimePow (Ideal.absNorm I)) : value I = 0 := ite_eq_right fun h => hI <| isPrimePow_absNorm h

theorem prime_mem_primesOver_of_dvd_norm {P : Ideal O} (hP : Prime P)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Ideal.absNorm P) :
    P ∈ ⟮(p : ℤ)⟯.primesOver O := by
  obtain ⟨Q, hQ, hQu, hQP⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp P hd
  have heq := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero |>.eq_of_le
    hQ.ne_top (Ideal.dvd_iff_le.mp hQP)
  subst Q
  exact ⟨Ideal.isPrime_of_prime hP, ⟨hQu.symm⟩⟩

theorem primeBase_mem_primesOver {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    {I : Ideal O} (hI : IsPrimePow I) (hn : Ideal.absNorm I = p ^ k) :
    primeBase I ∈ ⟮(p : ℤ)⟯.primesOver O := by
  obtain ⟨hP, l, hl, heq⟩ := primeBase_spec hI
  apply prime_mem_primesOver_of_dvd_norm hP hp
  apply hp.dvd_of_dvd_pow
  have hnorm := congrArg Ideal.absNorm heq
  rw [map_pow, hn] at hnorm
  rw [hnorm]
  exact dvd_pow_self _ hk.ne'

theorem primeBase_injective_on_norm {I J : Ideal O} (hI : IsPrimePow I)
    (hJ : IsPrimePow J) (hn : Ideal.absNorm I = Ideal.absNorm J)
    (hbase : primeBase I = primeBase J) : I = J := by
  obtain ⟨hP, k, hk, hPk⟩ := primeBase_spec hI
  obtain ⟨_, l, hl, hPl⟩ := primeBase_spec hJ
  rw [← hbase] at hPl
  have hkl : k = l := by
    apply Nat.pow_right_injective <| SmoothMobiusCorrection.prime_norm_two_le ⟨_, hP⟩
    have hnI : Ideal.absNorm (primeBase I) ^ k = Ideal.absNorm I := by
      simpa only [map_pow] using congrArg Ideal.absNorm hPk
    have hnJ : Ideal.absNorm (primeBase I) ^ l = Ideal.absNorm J := by
      simpa only [map_pow] using congrArg Ideal.absNorm hPl
    exact hnI.trans <| hn.trans hnJ.symm
  grind

def normFiber (n : ℕ) : Finset <| Ideal O :=
  Ideal.finite_setOfPred_absNorm_eq (S := O) n |>.toFinset

@[simp] theorem mem_normFiber (n : ℕ) (I : Ideal O) : I ∈ normFiber n ↔ Ideal.absNorm I = n :=
  Set.Finite.mem_toFinset _

section
variable (w : Ideal O → ℝ)

def coeff (n : ℕ) : ℝ := ∑ I ∈ normFiber n, w I * value I

theorem coeff_nonneg (hw : ∀ I, 0 ≤ w I) (n : ℕ) :
    0 ≤ coeff w n :=
  Finset.sum_nonneg fun I _ => mul_nonneg (hw I) <| value_nonneg I

theorem coeff_le_unweighted (hw : ∀ I, w I ≤ 1) (n : ℕ) :
    coeff w n ≤ coeff (fun _ => 1) n := by
  apply Finset.sum_le_sum
  intro I hI
  exact mul_le_mul_of_nonneg_right (hw I) <| value_nonneg I

end

theorem coeff_eq_sum_primePowers (n : ℕ) :
    coeff (fun _ => 1) n =
      ∑ I ∈ normFiber n |>.filter IsPrimePow, Real.log (Ideal.absNorm <| primeBase I) := by
  simp only [coeff, one_mul, value, Finset.sum_filter]

theorem coeff_eq_zero_of_not_primePow {n : ℕ} (hn : ¬IsPrimePow n)
    (w : Ideal O → ℝ) : coeff w n = 0 := by
  apply Finset.sum_eq_zero
  intro I hI
  rw [value_eq_zero_of_norm_not_primePow <| by simpa only [mem_normFiber n I |>.mp hI] using hn,
    mul_zero]

section
variable (p : ℕ)

section
variable [Fact p.Prime]

def primesOver : Finset <| Ideal O :=
  IsDedekindDomain.primesOver_finite ⟮(p : ℤ)⟯ O |>.toFinset

@[simp] theorem mem_primesOver (P : Ideal O) :
    P ∈ primesOver p ↔ P ∈ ⟮(p : ℤ)⟯.primesOver O :=
  Set.Finite.mem_toFinset _

theorem primesOver_card :
    (primesOver p).card = (⟮(p : ℤ)⟯.primesOver O).ncard := Set.ncard_eq_toFinset_card _ |>.symm

end

theorem primesOver_log_sum_le [hp : Fact p.Prime] :
    ∑ P ∈ primesOver p, Real.log (Ideal.absNorm P) ≤ 2 * Real.log p := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg <| by exact_mod_cast hp.out.one_lt.le
  by_cases h1 : p % 3 = 1
  · have hv (P : Ideal O) (hP : P ∈ primesOver p) :
        Real.log (Ideal.absNorm P) = Real.log p := by
      have hPP := mem_primesOver p P |>.mp hP
      let : P.IsPrime := hPP.1
      let : P.LiesOver ⟮(p : ℤ)⟯ := hPP.2
      rw [ShortDraftHeckeBridge.absNorm_split hp.out h1 P]
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, primesOver_card,
      ShortDraftHeckeBridge.split_count_of_mod_one hp.out h1]
    norm_num
  by_cases h2 : p % 3 = 2
  · have hv (P : Ideal O) (hP : P ∈ primesOver p) :
        Real.log (Ideal.absNorm P) = 2 * Real.log p := by
      have hPP := mem_primesOver p P |>.mp hP
      let : P.IsPrime := hPP.1
      let : P.LiesOver ⟮(p : ℤ)⟯ := hPP.2
      rw [ShortDraftHeckeBridge.absNorm_inert hp.out h2 P, Nat.cast_pow, Real.log_pow]
      norm_num
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, primesOver_card,
      ShortDraftHeckeBridge.inert_count_of_mod_two hp.out h2]
    norm_num
  have h3 : p = 3 := by
    have h0 : p % 3 = 0 := by have := Nat.mod_lt p (by decide : 0 < 3); omega
    have h := Nat.dvd_prime hp.out |>.mp <| Nat.dvd_of_mod_eq_zero h0
    omega
  subst p
  have hv (P : Ideal O) (hP : P ∈ primesOver 3) :
      Real.log (Ideal.absNorm P) = Real.log 3 := by
    have hPP := mem_primesOver 3 P |>.mp hP
    let : P.IsPrime := hPP.1
    let : P.LiesOver ⟮(3 : ℤ)⟯ := hPP.2
    rw [ShortDraftHeckeBridge.absNorm_ramified P]
    norm_num
  rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, primesOver_card]
  norm_num only [Nat.cast_ofNat]
  rw [ShortDraftHeckeBridge.ramified_count]
  norm_num only [Nat.cast_one, one_mul, Nat.cast_ofNat]
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

theorem coeff_prime_pow_le [hp : Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    coeff (fun _ => 1) (p ^ k) ≤ 2 * Real.log p := by
  rw [coeff_eq_sum_primePowers]
  let S := normFiber (p ^ k) |>.filter IsPrimePow
  have hS (I : Ideal O) (hI : I ∈ S) : IsPrimePow I ∧ Ideal.absNorm I = p ^ k :=
    ⟨Finset.mem_filter.mp hI |>.2, mem_normFiber _ I |>.mp (Finset.mem_filter.mp hI).1⟩
  have hinj : Set.InjOn primeBase (↑S : Set (Ideal O)) := fun I hI J hJ heq => primeBase_injective_on_norm (hS I hI).1 (hS J hJ).1
      (hS I hI |>.2.trans (hS J hJ).2.symm) heq
  have hsub : S.image primeBase ⊆ primesOver p := by
    intro P hP
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hP
    exact mem_primesOver p _ |>.mpr <| primeBase_mem_primesOver hp.out hk (hS I hI).1 (hS I hI).2
  calc
    _ ≤ ∑ P ∈ primesOver p, Real.log (Ideal.absNorm P) :=
      le_of_eq_of_le (Finset.sum_image hinj).symm <| by
      gcongr
    _ ≤ _ := primesOver_log_sum_le p

end

section
variable (w : Ideal O → ℝ)

theorem coeff_le_two_vonMangoldt (hw : ∀ I, w I ≤ 1) (n : ℕ) :
    coeff w n ≤ 2 * vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := isPrimePow_nat_iff n |>.mp hn
    let : Fact p.Prime := ⟨hp⟩
    rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
    exact coeff_le_unweighted w hw _ |>.trans <| coeff_prime_pow_le p hk
  · rw [coeff_eq_zero_of_not_primePow hn, vonMangoldt_eq_zero_iff.mpr hn, mul_zero]

variable (hw0 : ∀ I, 0 ≤ w I) (hw1 : ∀ I, w I ≤ 1)
include hw0 hw1

theorem coeff_chebyshev :
    ∃ C : ℝ, ∀ N : ℕ, cumsum (fun n => ‖(coeff w n : ℂ)‖) N ≤ C * N := by
  obtain ⟨C, hC⟩ := vonMangoldt_cheby
  refine ⟨2 * C, fun N => ?_⟩
  calc
    _ ≤ 2 * (C * N) :=
      le_trans (by
      unfold cumsum
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n hn
      simpa only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| coeff_nonneg w hw0 n, abs_of_nonneg vonMangoldt_nonneg]
        using coeff_le_two_vonMangoldt w hw1 n) <| mul_le_mul_of_nonneg_left (hC N) <| by norm_num
    _ = _ := by ring

theorem coeff_summable_nterm {σ : ℝ} (hσ : 1 < σ) :
    Summable <| nterm (fun n => (coeff w n : ℂ)) σ := by
  have hs : Summable <| nterm (fun n => (vonMangoldt n : ℂ)) σ := by
    simpa only [← nterm_eq_norm_term] using
      @ArithmeticFunction.LSeriesSummable_vonMangoldt (σ : ℂ) (by simpa using hσ) |>.norm
  apply hs.mul_left 2 |>.of_nonneg_of_le
  · intro n
    exact ite_nonneg (by positivity) <| div_nonneg (norm_nonneg _) <| Real.rpow_nonneg (by positivity) _
  · intro n
    by_cases hn : n = 0
    · simp only [nterm, hn, ite_true, mul_zero, le_refl]
    · simp only [nterm, hn, ite_false, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| coeff_nonneg w hw0 n, abs_of_nonneg vonMangoldt_nonneg]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (coeff_le_two_vonMangoldt w hw1 n)
        <| Real.rpow_nonneg (by positivity) _

theorem coeff_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (coeff w n : ℂ)) s := by
  apply Summable.of_norm
  simpa only [norm_term_eq_nterm_re] using coeff_summable_nterm w hw0 hw1 hs

end

variable (C : Set <| Ideal O)

section
variable (n : ℕ)

def classCoeff : ℝ :=
  coeff (fun I => if I ∈ C then 1 else 0) n

theorem classCoeff_nonneg : 0 ≤ classCoeff C n :=
  coeff_nonneg _ (fun _ => by split_ifs <;> norm_num) n

theorem classCoeff_le_two_vonMangoldt :
    classCoeff C n ≤ 2 * vonMangoldt n :=
  coeff_le_two_vonMangoldt _ (fun _ => by split_ifs <;> norm_num) n

end

theorem classCoeff_chebyshev :
    ∃ B : ℝ, ∀ N : ℕ, cumsum (fun n => ‖(classCoeff C n : ℂ)‖) N ≤ B * N :=
  coeff_chebyshev _ (fun _ => by split_ifs <;> norm_num)
    fun _ => by split_ifs <;> norm_num

theorem classCoeff_summable_nterm {σ : ℝ} (hσ : 1 < σ) :
    Summable <| nterm (fun n => (classCoeff C n : ℂ)) σ :=
  coeff_summable_nterm _ (fun _ => by split_ifs <;> norm_num)
    (fun _ => by split_ifs <;> norm_num) hσ

end OAI.SevenEighths.IdealMangoldt

namespace OAI.SevenEighths.IdealLogDerivative
open ActualEisensteinCubic IdealEuler
open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open scoped Classical Topology

section
variable (a : Ideal O →*₀ ℂ)

def coeff (n : ℕ) : ℂ :=
  ShortDraftHeckeBridge.normFiberCoeff (fun I => (IdealMangoldt.value I : ℂ) * a I) n

variable (ha : ∀ I, ‖a I‖ ≤ 1)
include ha

theorem norm_coeff_le (n : ℕ) :
    ‖coeff a n‖ ≤ IdealMangoldt.coeff (fun _ => 1) n := by
  apply norm_sum_le _ _ |>.trans
  apply Finset.sum_le_sum
  intro I hI
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| IdealMangoldt.value_nonneg I, one_mul]
  exact mul_le_of_le_one_right (IdealMangoldt.value_nonneg I) <| ha I

theorem coeff_summable
    (s : ℂ) (hs : 1 < s.re) : LSeriesSummable (coeff a) s := by
  apply Summable.of_norm
  apply IdealMangoldt.coeff_LSeriesSummable (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => le_refl _) hs |>.norm.of_nonneg_of_le fun _ => norm_nonneg _
  intro n
  apply LSeries.norm_term_le
  simpa only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| IdealMangoldt.coeff_nonneg (fun _ => 1) (fun _ => zero_le_one) n]
    using norm_coeff_le a ha n

end

section
variable {B C : Ideal O}

theorem primePow_coprime_factor (h : IsPrimePow <| B * C)
    (hBC : IsRelPrime B C) : B = 1 ∨ C = 1 := by
  obtain ⟨P, k, hP, hk, heq⟩ := h
  obtain ⟨i, hi, hBi⟩ := dvd_prime_pow hP k |>.mp
    <| heq.symm ▸ dvd_mul_right B C
  obtain ⟨j, hj, hCj⟩ := dvd_prime_pow hP k |>.mp
    <| heq.symm ▸ dvd_mul_left C B
  have hB := associated_iff_eq.mp hBi
  have hC := associated_iff_eq.mp hCj
  by_cases hi0 : i = 0
  · simp [*]
  by_cases hj0 : j = 0
  · simp [*]
  exact hP.not_isUnit (hBC (hB ▸ dvd_pow_self P hi0) <| hC ▸ dvd_pow_self P hj0) |>.elim

theorem value_mul_coprime (hBC : IsRelPrime B C) :
    IdealMangoldt.value (B * C) =
      (if C = 1 then IdealMangoldt.value B else 0) +
      (if B = 1 then IdealMangoldt.value C else 0) := by
  by_cases hB : B = 1
  · subst B
    norm_num
  by_cases hC : C = 1
  · simp_all
  simp only [IdealMangoldt.value, show ¬IsPrimePow (B * C) by
    intro h
    exact primePow_coprime_factor h hBC |>.elim hB hC, hB, hC, ite_false, zero_add]

end

theorem idealDivisors_one : idealDivisors (1 : Ideal O) = {1} := by
  ext D
  rw [mem_idealDivisors <| show (1 : Ideal O) ≠ ⊥ from one_ne_zero, Finset.mem_singleton]
  exact isUnit_iff_dvd_one.symm.trans isUnit_iff_eq_one

section
variable (P : Ideal O) (hP : Prime P) (k : ℕ)
include hP

theorem idealDivisors_prime_pow :
    idealDivisors (P ^ k) = (Finset.range <| k + 1).image (P ^ ·) := by
  ext D
  rw [mem_idealDivisors <| show P ^ k ≠ ⊥ from pow_ne_zero k hP.ne_zero, Finset.mem_image]
  constructor
  · intro hD
    obtain ⟨j, hj, hDj⟩ := dvd_prime_pow hP k |>.mp hD
    exact ⟨j, Finset.mem_range.mpr <| by omega, associated_iff_eq.mp hDj |>.symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact pow_dvd_pow P <| by simpa using hj

theorem sum_value_prime_pow :
    (∑ D ∈ idealDivisors <| P ^ k, (IdealMangoldt.value D : ℂ)) =
      k * (Real.log <| Ideal.absNorm P : ℂ) := by
  rw [idealDivisors_prime_pow P hP k, Finset.sum_image]
  · induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, IdealMangoldt.value_pow hP <| Nat.succ_pos k]
      push_cast
      ring
  · exact fun i _ j _ hij => pow_injective_of_not_isUnit hP.not_isUnit hP.ne_zero hij

end

theorem sum_value_mul (B C : Ideal O) (hB : B ≠ 0) (hC : C ≠ 0)
    (hBC : IsRelPrime B C) :
    (∑ D ∈ idealDivisors <| B * C, (IdealMangoldt.value D : ℂ)) =
      (∑ D ∈ idealDivisors B, (IdealMangoldt.value D : ℂ)) +
      ∑ D ∈ idealDivisors C, (IdealMangoldt.value D : ℂ) := by
  have hcop : IsCoprime B C := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply Ideal.isUnit_iff.mp
    exact hBC (Ideal.dvd_iff_le.mpr le_sup_left) <| Ideal.dvd_iff_le.mpr le_sup_right
  rw [QuadraticDivisorSplit.sum_divisors_coprime_product B C hB hC hcop]
  calc
    _ = ∑ D ∈ idealDivisors B, ∑ E ∈ idealDivisors C,
        ((if E = 1 then (IdealMangoldt.value D : ℂ) else 0) +
        (if D = 1 then (IdealMangoldt.value E : ℂ) else 0)) := by
      apply Finset.sum_congr rfl
      intro D hD
      apply Finset.sum_congr rfl
      intro E hE
      rw [value_mul_coprime <| hBC.of_dvd_left (mem_idealDivisors hB |>.mp hD) |>.of_dvd_right
        <| mem_idealDivisors hC |>.mp hE, Complex.ofReal_add]
      split_ifs <;> rfl
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel,
        Finset.sum_ite_eq', ite_eq_left <| mem_idealDivisors hC |>.mpr <| one_dvd _, ite_eq_left <| mem_idealDivisors hB |>.mpr <| one_dvd _, Finset.sum_const_zero]

theorem sum_value_divisors (B : Ideal O) (hB : B ≠ 0) :
    (∑ D ∈ idealDivisors B, (IdealMangoldt.value D : ℂ)) =
      (Real.log <| Ideal.absNorm B : ℂ) := by
  induction B using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact hB rfl |>.elim
  | h1 hunit =>
    rw [isUnit_iff_eq_one.mp hunit, idealDivisors_one, Finset.sum_singleton]
    norm_num
  | hpr k hP =>
    rw [sum_value_prime_pow _ hP k, map_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  | @hcp B C hBC ihB ihC =>
    have hB0 := left_ne_zero_of_mul hB
    have hC0 := right_ne_zero_of_mul hB
    rw [sum_value_mul B C hB0 hC0 hBC, ihB hB0, ihC hC0, map_mul, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hB0))
        <| by exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hC0), Complex.ofReal_add]

theorem value_le_log_norm (B : Ideal O) :
    IdealMangoldt.value B ≤ Real.log (Ideal.absNorm B) := by
  by_cases h : IsPrimePow B
  · obtain ⟨P, k, hP, hk, rfl⟩ := h
    rw [IdealMangoldt.value_pow hP hk, map_pow, Nat.cast_pow, Real.log_pow]
    apply le_mul_of_one_le_left
    · exact Real.log_natCast_nonneg _
    · exact_mod_cast hk
  · rw [IdealMangoldt.value, ite_eq_right h]
    exact Real.log_natCast_nonneg _

section
variable (a : Ideal O →*₀ ℂ)

section
variable (s : ℂ) (B : Ideal O)

theorem weighted_eq_term :
    weighted a s B = LSeries.term (fun _ => a B) s (Ideal.absNorm B) := by
  by_cases hB : B = 0
  · subst B
    norm_num
  · change a B * CubicEisenstein.fullIdealWeight s B = _
    simp only [CubicEisenstein.fullIdealWeight, hB, ite_false,
      LSeries.term_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hB, Complex.cpow_neg, div_eq_mul_inv]

theorem weighted_hasDerivAt :
    HasDerivAt (weighted a · B)
      (-((Real.log <| Ideal.absNorm B : ℂ) * weighted a s B)) s := by
  simp_rw [weighted_eq_term]
  convert LSeries.hasDerivAt_term (fun _ => a B) (Ideal.absNorm B) s using 1
  by_cases hn : Ideal.absNorm B = 0
  · simp only [hn, LSeries.term_zero, mul_zero]
  · simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, Complex.natCast_log,
      mul_div_assoc]

end

variable (ha : ∀ I, ‖a I‖ ≤ 1) (s : ℂ) (hs : 1 < s.re)
include ha hs

theorem log_weighted_hasSum :
    HasSum (fun B : Ideal O => (Real.log <| Ideal.absNorm B : ℂ) * weighted a s B)
      <| -deriv (series a) s := by
  obtain ⟨x, hx, hxs⟩ := exists_between hs
  have hu := weighted_summable_norm a ha (x : ℂ) <| by simpa using hx
  have hd (B : Ideal O) : DifferentiableOn ℂ (weighted a · B) {z : ℂ | x < z.re} :=
    fun z _ => weighted_hasDerivAt a z B |>.differentiableAt.differentiableWithinAt
  have hbound (B : Ideal O) (z : ℂ) (hz : z ∈ {z : ℂ | x < z.re}) :
      ‖weighted a z B‖ ≤ ‖weighted a (x : ℂ) B‖ := by
    simp only [weighted_eq_term]
    exact LSeries.norm_term_le_of_re_le_re _ (by simpa using hz.le) _
  have H := Complex.hasSum_deriv_of_summable_norm hu hd (isOpen_lt continuous_const Complex.continuous_re) hbound hxs
  simp_rw [weighted_hasDerivAt a s _ |>.deriv] at H
  unfold IdealEuler.series
  simpa using H.neg

theorem mangoldt_weighted_summable_norm :
    Summable fun B : Ideal O => ‖(IdealMangoldt.value B : ℂ) * weighted a s B‖ := by
  apply log_weighted_hasSum a ha s hs |>.summable.norm.of_nonneg_of_le fun _ => norm_nonneg _
  intro B
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| IdealMangoldt.value_nonneg B, abs_of_nonneg <| Real.log_natCast_nonneg _]
  exact mul_le_mul_of_nonneg_right (value_le_log_norm B) <| norm_nonneg _

theorem mangoldt_series_eq_LSeries :
    (∑' B : Ideal O, (IdealMangoldt.value B : ℂ) * weighted a s B) = LSeries (coeff a) s := by
  have H := mangoldt_weighted_summable_norm a ha s hs |>.of_norm.hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n => ∑' B : {B : Ideal O // Ideal.absNorm B = n},
    (IdealMangoldt.value B.val : ℂ) * weighted a s B.val) _ at H
  have hf (n : ℕ) : (∑' B : {B : Ideal O // Ideal.absNorm B = n},
      (IdealMangoldt.value B.val : ℂ) * weighted a s B.val) = LSeries.term (coeff a) s n := by
    unfold coeff
    simpa only [weighted, normWeight,
      MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, mul_assoc]
      using SmoothMobiusCorrection.idealDirichlet_fiber
        (fun B => (IdealMangoldt.value B : ℂ) * a B) s n
  simp_rw [hf] at H
  exact H.tsum_eq.symm

end

theorem mulFiber_value_sum (B : Ideal O) (hB : B ≠ 0) :
    (∑' p : CompletedGauss.MulFiber B, (IdealMangoldt.value p.val.1 : ℂ)) =
      (Real.log <| Ideal.absNorm B : ℂ) := by
  let e := CompletedGauss.mulFiberDivisorEquiv B hB
  calc
    _ = ∑ D ∈ idealDivisors B, (IdealMangoldt.value D : ℂ) :=
      Eq.trans (e.tsum_eq fun D => (IdealMangoldt.value D.val : ℂ)) <| by
      rw [tsum_fintype]
      exact Finset.sum_subtype (idealDivisors B) (fun _ => Iff.rfl)
        (fun D => (IdealMangoldt.value D : ℂ)) |>.symm
    _ = _ := sum_value_divisors B hB

variable (a : Ideal O →*₀ ℂ) (ha : ∀ I, ‖a I‖ ≤ 1)
include ha

section
variable (s : ℂ) (hs : 1 < s.re)
include hs

theorem coeff_LSeries_mul_series :
    LSeries (coeff a) s * series a s = -deriv (series a) s := by
  let f := weighted a s
  let F : Ideal O × Ideal O → ℂ := fun p => (IdealMangoldt.value p.1 : ℂ) * f (p.1 * p.2)
  have hF : Summable F := by
    apply mangoldt_weighted_summable_norm a ha s hs |>.mul_norm
      (weighted_summable_norm a ha s hs) |>.of_norm.congr
    intro p
    dsimp only [F, f]
    rw [map_mul]
    ring
  have hfiber (B : Ideal O) : (∑' p : CompletedGauss.MulFiber B, F p.val) =
      (Real.log <| Ideal.absNorm B : ℂ) * f B := by
    by_cases hB : B = 0
    · subst B
      have hz (p : CompletedGauss.MulFiber 0) : F p.val = 0 := by
        simp only [F, p.property, map_zero, mul_zero]
      simp [*]
    · calc
        _ = (∑' p : CompletedGauss.MulFiber B, (IdealMangoldt.value p.val.1 : ℂ)) * f B := by
          rw [← tsum_mul_right]
          exact tsum_congr fun p => by simp only [F, p.property]
        _ = _ := by rw [mulFiber_value_sum B hB]
  have hsum := hF.hasSum.tsum_fiberwise fun p : Ideal O × Ideal O => p.1 * p.2
  change HasSum (∑' p : CompletedGauss.MulFiber ·, F p.val) _ at hsum
  simp_rw [hfiber] at hsum
  exact Eq.trans
    (Eq.trans
      (by
      rw [mangoldt_series_eq_LSeries a ha s hs]
      rfl)
      <| tsum_mul_tsum_of_summable_norm (mangoldt_weighted_summable_norm a ha s hs)
        <| weighted_summable_norm a ha s hs)
    <| Eq.trans
      (by
      apply tsum_congr
      intro p
      simp only [F, map_mul]
      ring)
      <| hsum.unique <| log_weighted_hasSum a ha s hs

theorem coeff_LSeries_eq_neg_logDeriv :
    LSeries (coeff a) s = -deriv (series a) s / series a s := by
  apply eq_div_iff (series_ne_zero a ha s hs) |>.mpr
  exact coeff_LSeries_mul_series a ha s hs

end

theorem coeff_LSeries_eq_neg_logDeriv_of_eq (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, 1 < z.re → F z = series a z)
    (s : ℂ) (hs : 1 < s.re) :
    LSeries (coeff a) s = -deriv F s / F s := by
  have hd : deriv F s = deriv (series a) s := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hs)] with z hz
    exact hF z hz
  rw [hd, hF s hs]
  exact coeff_LSeries_eq_neg_logDeriv a ha s hs

end OAI.SevenEighths.IdealLogDerivative
