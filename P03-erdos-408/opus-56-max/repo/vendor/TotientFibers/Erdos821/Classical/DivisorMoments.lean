module

public import OAI.NumberTheory.PrimeGaps.OrthantIntegrals
public import Erdos821.Blueprint.Classical

@[expose] public section

namespace Erdos821.Classical

/-- The divisor count is submultiplicative. -/
theorem divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  let S := a.primeFactors ∪ b.primeFactors
  rw [Nat.card_divisors (mul_ne_zero ha hb), Nat.card_divisors ha,
    Nat.card_divisors hb, show (a * b).primeFactors = S by simp [S, Nat.primeFactors_mul ha hb]]
  calc
    _ = ∏ p ∈ S, (a.factorization p + b.factorization p + 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.factorization_mul ha hb]
      rfl
    _ ≤ ∏ p ∈ S, (a.factorization p + 1) * (b.factorization p + 1) := by
      apply Finset.prod_le_prod
      grind
    _ = _ := by rw [Finset.prod_mul_distrib, show ∏ p ∈ S, (a.factorization p + 1) = ∏ p ∈ a.primeFactors, (a.factorization p + 1) by
        symm
        apply Finset.prod_subset Finset.subset_union_left
        intro p hp hpA
        have hpz : a.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa  using hpA
        omega, show ∏ p ∈ S, (b.factorization p + 1) = ∏ p ∈ b.primeFactors, (b.factorization p + 1) by
        symm
        apply Finset.prod_subset Finset.subset_union_right
        intro p hp hpB
        have hpz : b.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa  using hpB
        omega]

/-- The generalized divisor function of order `2^k` majorizes the `k`-th
power of the ordinary divisor count. -/
theorem divisorMultiplicity_pow_lower (k n) (hn : 0 < n) :
    n.divisors.card ^ k ≤ OAI.LargePrimeGaps.divisorMultiplicity (2 ^ k) n := by
  induction k generalizing n with
  | zero =>
      simp [OAI.LargePrimeGaps.divisorMultiplicity, hn.ne']
  | succ k ih =>
      let q := 2 ^ k
      rw [show 2 ^ (k + 1) = q + q by omega]
      have hrep (m : ℕ) :
          OAI.LargePrimeGaps.divisorMultiplicity (q + q) m =
            ∑ d ∈ m.divisors,
              OAI.LargePrimeGaps.divisorMultiplicity q d *
                OAI.LargePrimeGaps.divisorMultiplicity q (m / d) := by
        rw [OAI.LargePrimeGaps.divisorMultiplicity, pow_add,
          ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
          (fun a b => (ArithmeticFunction.zeta ^ q) a * (ArithmeticFunction.zeta ^ q) b)]
        rfl
      calc
        _ = n.divisors.card ^ k * n.divisors.card := by
          ring
        _ = ∑ d ∈ n.divisors, n.divisors.card ^ k := by simp [mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro d hd
          have hdvd : d ∣ n := by grind
          have hdp := Nat.pos_of_dvd_of_pos hdvd hn
          have hfac : d * (n / d) = n := Nat.mul_div_cancel' hdvd
          calc
            _ ≤
                _ :=
              Nat.pow_le_pow_left (show n.divisors.card ≤ d.divisors.card * (n / d).divisors.card by grind [divisors_card_mul_le]) k
            _ = d.divisors.card ^ k * (n / d).divisors.card ^ k := by ring
            _ ≤ _ :=
              Nat.mul_le_mul (ih d hdp) (ih _ (Nat.div_pos (Nat.le_of_dvd hn hdvd) hdp))
        _ = _ := (hrep n).symm

/-- The fixed divisor moments have logarithmic reciprocal and counting bounds. -/
def DivisorMoments  :=
  ∀ k : ℕ, ∃ C K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k / n ≤
      K * Real.log (2 * Y) ^ C ∧
    ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ) ^ k ≤
      K * Y * Real.log (2 * Y) ^ C
