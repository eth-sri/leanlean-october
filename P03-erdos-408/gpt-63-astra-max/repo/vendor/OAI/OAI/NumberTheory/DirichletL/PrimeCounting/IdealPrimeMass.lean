module

public import OAI.NumberTheory.DirichletL.IdealLogDerivative

@[expose] public noncomputable section

namespace OAI.SevenEighths.PNT
open Filter
open scoped Topology

theorem cumsum_div_tendsto_zero_of_summable_div {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hzero : f 0 = 0)
    (hsum : Summable fun n => f n / n) :
    Tendsto (fun N : ℕ => cumsum f N / N) atTop <| 𝓝 0 := by
  let F := fun N n => if n < N then f n / N else 0
  have hlim (n : ℕ) : Tendsto (F · n) atTop <| 𝓝 0 := by
    apply tendsto_const_div_atTop_nhds_zero_nat (f n) |>.congr'
    filter_upwards [eventually_gt_atTop n] with N hN
    simp [F, hN]
  have hbound : ∀ N n, ‖F N n‖ ≤ f n / n := by
    intro N n
    by_cases hn : n = 0
    · subst n
      simp [F, hzero]
    by_cases hN : n < N
    · simp only [F, ite_eq_left hN, Real.norm_eq_abs,
        abs_of_nonneg <| div_nonneg (hf n) <| Nat.cast_nonneg N]
      exact div_le_div_of_nonneg_left (hf n)
        (show (0 : ℝ) < n by exact_mod_cast Nat.pos_of_ne_zero hn)
        <| show (n : ℝ) ≤ N by exact_mod_cast hN.le
    · simp only [F, ite_eq_right hN, norm_zero]
      bound
  have h := tendsto_tsum_of_dominated_convergence hsum hlim
    <| Filter.Eventually.of_forall hbound
  have heq (N : ℕ) : (∑' n, F N n) = cumsum f N / N := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn => by
      grind,
      cumsum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    simp [F, Finset.mem_range.mp hn]
  simpa only [heq, tsum_zero] using h

end OAI.SevenEighths.PNT

namespace OAI.SevenEighths.PNT.IdealPrimeMass
open ActualEisensteinCubic ArithmeticFunction Filter SevenEighths.IdealMangoldt
open scoped Classical Topology

section
variable (C : Set <| Ideal O) (n : ℕ)

def primeClassCoeff : ℝ :=
  classCoeff {I | I ∈ C ∧ Prime I} n

def higherClassCoeff : ℝ :=
  classCoeff {I | I ∈ C ∧ ¬Prime I} n

end

theorem value_prime {P : Ideal O} (hP : Prime P) : value P = Real.log (Ideal.absNorm P) := by
  simpa using value_pow hP (k := 1) <| by decide

theorem prime_of_isPrimePow_of_norm_prime {I : Ideal O}
    (hI : IsPrimePow I) (hn : Ideal.absNorm I |>.Prime) : Prime I := by
  obtain ⟨P, k, hP, hk, rfl⟩ := hI
  rw [map_pow] at hn
  rw [hn.eq_one_of_pow, pow_one]
  exact hP

theorem value_eq_zero_of_nonprime_of_norm_prime {I : Ideal O}
    (hI : ¬Prime I) (hn : Ideal.absNorm I |>.Prime) : value I = 0 := by
  apply ite_eq_right
  exact fun hpow => hI <| prime_of_isPrimePow_of_norm_prime hpow hn

section
variable (C : Set <| Ideal O)

section
variable (n : ℕ)

theorem primeClassCoeff_eq_sum_log :
    primeClassCoeff C n =
      ∑ P ∈ normFiber n |>.filter fun P => P ∈ C ∧ Prime P, Real.log (Ideal.absNorm P) := by
  unfold primeClassCoeff classCoeff coeff
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  by_cases h : I ∈ C ∧ Prime I
  · simp [h, value_prime h.2]
  · simp [*]

theorem primeClassCoeff_nonneg : 0 ≤ primeClassCoeff C n :=
  classCoeff_nonneg _ n

theorem higherClassCoeff_nonneg : 0 ≤ higherClassCoeff C n :=
  classCoeff_nonneg _ n

theorem classCoeff_eq_prime_add_higher :
    classCoeff C n = primeClassCoeff C n + higherClassCoeff C n := by
  unfold primeClassCoeff higherClassCoeff classCoeff coeff
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  grind

end

@[simp] theorem higherClassCoeff_zero : higherClassCoeff C 0 = 0 :=
  coeff_eq_zero_of_not_primePow not_isPrimePow_zero _

theorem higherClassCoeff_eq_zero_of_prime {n : ℕ} (hn : n.Prime) :
    higherClassCoeff C n = 0 := by
  apply Finset.sum_eq_zero
  intro I hI
  simp only [Set.mem_ofPred_eq]
  split_ifs with h
  · rw [value_eq_zero_of_nonprime_of_norm_prime h.2
      <| by simpa only [mem_normFiber n I |>.mp hI] using hn, mul_zero]
  · exact zero_mul _

theorem higherClassCoeff_le_nonprime_vonMangoldt (n : ℕ) :
    higherClassCoeff C n ≤ 2 * (if n.Prime then 0 else vonMangoldt n) := by
  by_cases hn : n.Prime
  · rw [higherClassCoeff_eq_zero_of_prime C hn, ite_eq_left hn, mul_zero]
  · rw [ite_eq_right hn]
    exact classCoeff_le_two_vonMangoldt _ n

end

theorem summable_nonprime_vonMangoldt_div :
    Summable fun n : ℕ => (if n.Prime then 0 else vonMangoldt n) / n := by
  simpa only [vonMangoldt.residueClass, Subsingleton.elim (α := ZMod 1) _ 0,
    Set.ofPred_true, Set.indicator_univ] using (vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1))

variable (C : Set <| Ideal O)

theorem higherClassCoeff_summable_div :
    Summable fun n : ℕ => higherClassCoeff C n / n := by
  apply summable_nonprime_vonMangoldt_div.mul_left 2 |>.of_nonneg_of_le
  · intro n
    exact div_nonneg (higherClassCoeff_nonneg C n) <| Nat.cast_nonneg n
  · intro n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (higherClassCoeff_le_nonprime_vonMangoldt C n)
      <| Nat.cast_nonneg n

theorem higherClassCoeff_ratio_tendsto_zero :
    Tendsto (fun N : ℕ => cumsum (higherClassCoeff C) N / N) atTop <| 𝓝 0 :=
  cumsum_div_tendsto_zero_of_summable_div (higherClassCoeff_nonneg C)
    (higherClassCoeff_zero C) <| higherClassCoeff_summable_div C

theorem primeClassCoeff_ratio_tendsto {A : ℝ}
    (h : Tendsto (fun N : ℕ => cumsum (classCoeff C) N / N) atTop <| 𝓝 A) :
    Tendsto (fun N : ℕ => cumsum (primeClassCoeff C) N / N) atTop <| 𝓝 A := by
  have h' := h.sub <| higherClassCoeff_ratio_tendsto_zero C
  have heq (N : ℕ) :
      cumsum (classCoeff C) N / N - cumsum (higherClassCoeff C) N / N =
        cumsum (primeClassCoeff C) N / N := by
    rw [← sub_div]
    congr 1
    simp only [cumsum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    rw [classCoeff_eq_prime_add_higher, add_sub_cancel_right]
  simpa only [heq, sub_zero] using h'

variable (N : ℕ)

def primeIdealsBelow : Finset <| Ideal O :=
  Ideal.finite_setOfPred_absNorm_le (S := O) N |>.toFinset.filter
    fun P => P ∈ C ∧ Prime P ∧ Ideal.absNorm P < N

@[simp] theorem mem_primeIdealsBelow (P : Ideal O) :
    P ∈ primeIdealsBelow C N ↔ P ∈ C ∧ Prime P ∧ Ideal.absNorm P < N := by
  simp only [primeIdealsBelow, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  grind

def primeLogMass : ℝ :=
  ∑ P ∈ primeIdealsBelow C N, Real.log (Ideal.absNorm P)

theorem primeLogMass_eq_cumsum :
    primeLogMass C N = cumsum (primeClassCoeff C) N := by
  rw [primeLogMass, ← Finset.sum_fiberwise_of_maps_to <| by
    intro P hP
    exact Finset.mem_range.mpr (mem_primeIdealsBelow C N P |>.mp hP).2.2]
  unfold cumsum
  apply Finset.sum_congr rfl
  intro n hn
  rw [primeClassCoeff_eq_sum_log]
  apply Finset.sum_congr
  · ext P
    simp only [Finset.mem_filter, mem_primeIdealsBelow, mem_normFiber]
    constructor
    · simp_all
    grind
  simp

end OAI.SevenEighths.PNT.IdealPrimeMass
