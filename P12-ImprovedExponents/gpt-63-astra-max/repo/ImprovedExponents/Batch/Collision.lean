module
public import ImprovedExponents.AllEdges.Task
public import Mathlib.NumberTheory.Chebyshev

/-! Minimize over *all* moduli. Only the proof of the average uses the von Mangoldt
weights; the machine needs neither a primality test nor a sieve. -/
@[expose] public section
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Finset

def bits (n U : ℕ) := Nat.log 2 (3*(U+n)+1) + 10

def weight (x : TriInst) (i c : ℕ) := x.AB.getD i 0 + x.BC.getD (i % x.n * x.n + c) 0 +
  x.AC.getD (i / x.n * x.n + c) 0

def test (p : ℕ) (v : ℤ) : ℕ := if (p:ℤ) ∣ v then 1 else 0

def miss (p : ℕ) (v : ℤ) : ℕ := if p ∈ v.natAbs.divisors then 1 else 0

theorem test_eq (p v) : test p v = test 0 v + miss p v := by
  by_cases h : v = 0 <;> simp [test, miss, h, Nat.mem_divisors, Int.natCast_dvd]

def tally (x : TriInst) (f : ℤ → ℕ) :=
  ∑ i ∈ range (x.n*x.n), ∑ c ∈ range x.n, f (weight x i c)

def best (x : TriInst) (s p : ℕ) :=
  1 ≤ p ∧ p ≤ s ∧ ∀ q, 1 ≤ q → q ≤ s → tally x (test p) ≤ tally x (test q)

open ArithmeticFunction hiding log
open Real

private theorem mass {k : ℕ} (hk : 4 ≤ k) :
    ((2^k : ℕ) : ℝ) * log 2 ≤ 2 * ∑ p ∈ Ioc 0 (2^k), Λ p := by
  have ha : 2*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => omega
  have h := Chebyshev.psi_ge (2^k)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  have ha' : (2:ℝ)*(k+1) ≤ (2^k : ℕ) := by exact_mod_cast ha
  have hl : log ((2^k : ℕ) + 1 : ℝ) ≤ (k+1) * log 2 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_add, ← Real.log_pow]
    apply log_le_log (by positivity)
    push_cast
    rw [pow_succ]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
  linarith [mul_le_mul_of_nonneg_right ha' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

private theorem one_weight {n U s : ℕ} {v : ℤ} (hv : v.natAbs ≤ 3*U) :
    ∑ p ∈ Ioc 0 s, (miss p v:ℝ) * Λ p ≤ bits n U * log 2 := by
  simp [miss, Nat.cast_ite,
    ← sum_filter]
  refine le_trans (b := ∑ p ∈ v.natAbs.divisors, Λ p)
    (sum_le_sum_of_subset_of_nonneg (by simp [subset_iff]) (by simp)) ?_
  rw [vonMangoldt_sum, ← Real.log_pow]
  by_cases h : v.natAbs = 0
  · simp [h]; positivity
  apply log_le_log (by positivity)
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3*(U+n)+1)
  exact_mod_cast (show v.natAbs ≤ 2 ^ bits n U from
    le_trans (by omega : v.natAbs ≤ 2^(Nat.log 2 (3*(U+n)+1)+1))
      (Nat.pow_le_pow_right (by decide) (by unfold bits; omega)))

private theorem best.bound_large {x : TriInst} {μ : Memory} {fr k p : ℕ} (h : best x (2^k) p)
    (hk : 4 ≤ k) (hp : x.Pre μ fr) :
    tally x (miss p) * 2^k ≤ 2 * x.n^3 * bits x.n x.U := by
  have hm (q) (hq : q ∈ Ioc 0 (2^k)) : tally x (miss p) ≤ tally x (miss q) := by
    have := h.2.2 q (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2
    have aux (r) : tally x (test r) = tally x (test 0) + tally x (miss r) := by
      simp [tally, test_eq r, sum_add_distrib]
    grind
  have hsv : ∑ q ∈ Ioc 0 (2^k), (tally x (miss q):ℝ) * Λ q ≤
      x.n^3 * (bits x.n x.U * log 2) := by
    simp [tally, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    refine le_trans (b := ∑ _i ∈ range (x.n*x.n), ∑ _c ∈ range x.n,
      (bits x.n x.U:ℝ) * log 2) (sum_le_sum fun i _ => ?_) ?_
    · rw [sum_comm]
      apply sum_le_sum
      intro c _
      apply one_weight
      have := abs_le.mp (AbsLe.abs_getD_le (by positivity) hp.leAB i)
      have := abs_le.mp (AbsLe.abs_getD_le (by positivity) hp.leBC (i % x.n * x.n + c))
      have := abs_le.mp (AbsLe.abs_getD_le (by positivity) hp.leAC (i / x.n * x.n + c))
      unfold weight
      omega
    · simp; exact le_of_eq (by ring)
  have hlo : (tally x (miss p):ℝ) * ∑ q ∈ Ioc 0 (2^k), Λ q ≤
      x.n^3 * (bits x.n x.U * log 2) := by
    rw [mul_sum]
    exact (sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm _ hq))
      vonMangoldt_nonneg).trans hsv
  have hlog : 0 < log 2 := by positivity
  have ht := mul_le_mul_of_nonneg_left (mass hk) (Nat.cast_nonneg (α := ℝ) (tally x (miss p)))
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast at ht ⊢
  apply le_of_mul_le_mul_right _ hlog
  linarith

theorem best.bound {x : TriInst} {μ : Memory} {fr e p : ℕ} (h : best x (2^(142*e)) p)
    (hp : x.Pre μ fr) :
    tally x (miss p) * 2^(142*e) ≤ 2 * x.n^3 * bits x.n x.U := by
  by_cases he : e = 0
  · have hb : 1 ≤ bits x.n x.U := by unfold bits; omega
    have hc : tally x (miss p) ≤ ∑ _i ∈ range (x.n*x.n), ∑ _c ∈ range x.n, 1 := by
      unfold tally
      gcongr
      unfold miss
      split <;> omega
    simp [he] at *
    nlinarith [Nat.mul_le_mul_left (x.n^3) hb]
  exact best.bound_large h (by omega) hp
end ImprovedExponents.Batch
