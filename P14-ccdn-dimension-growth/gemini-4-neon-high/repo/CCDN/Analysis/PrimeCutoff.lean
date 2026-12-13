/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace CCDN
noncomputable section
open Finset Real
open ArithmeticFunction hiding log

def mertensError : ℝ := log 4 + 4 + 4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)

lemma mertensError_pos : 0 < mertensError := by
  have : 0 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := tsum_nonneg fun _ => by positivity
  unfold mertensError; linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

theorem Mertens.prime_sum_bounded_error {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, log p / p - log x| ≤ mertensError := by
  set I := Ioc 0 ⌊x⌋₊
  set P := I.filter Nat.Prime
  have hx0 : 0 < x := by linarith
  have hlog_eq : ∑ n ∈ I, log n = ∑ d ∈ I, Λ d * ⌊x / d⌋₊ := by
    have h (n : ℕ) : log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
    simp_rw [I, h, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
  have hsum_le : ∑ n ∈ I, log n ≤ x * log x :=
    (sum_le_sum fun _ hn => log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx0.le).mp (mem_Ioc.mp hn).2)).trans <| by
      simp only [sum_const, Nat.card_Ioc, tsub_zero, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (log_nonneg hx)
  have hsum_ge : x * log x - 2 * x ≤ ∑ n ∈ I, log n := by
    let N := ⌊x⌋₊
    have hsum_fac : ∀ k : ℕ, ∑ n ∈ Ioc 0 k, log n = log (k.factorial : ℝ) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_Ioc_succ_top (Nat.zero_le _), ih, Nat.factorial_succ, Nat.cast_mul,
          log_mul (by positivity) (by positivity), add_comm]
    have hlogf := log_le_log (by positivity) (pow_div_factorial_le_exp ((N : ℝ) + 1) (by positivity) (N + 1))
    rw [log_div (by positivity) (by positivity), log_pow, log_exp, Nat.cast_add, Nat.cast_one,
      ← hsum_fac, sum_Ioc_succ_top (Nat.zero_le _), Nat.cast_add, Nat.cast_one] at hlogf
    have := mul_le_mul (show x - 1 ≤ N by linarith [Nat.lt_floor_add_one x])
      (log_le_log hx0 (Nat.lt_floor_add_one x).le) (log_nonneg hx) (by positivity)
    linarith [Nat.floor_le hx0.le, log_le_sub_one_of_pos hx0]
  have hΛ_ge : -2 ≤ ∑ d ∈ I, Λ d / d - log x := by
    suffices x * (log x - 2) ≤ x * ∑ d ∈ I, Λ d / d by nlinarith
    have : ∑ d ∈ I, Λ d * ⌊x / d⌋₊ ≤ x * ∑ d ∈ I, Λ d / d := by
      rw [mul_sum]; refine sum_le_sum fun d _ => ?_
      rw [show x * (Λ d / d) = Λ d * (x / d) by ring]
      gcongr; exact Nat.floor_le (by positivity)
    linarith
  have hΛ_le : ∑ d ∈ I, Λ d / d - log x ≤ log 4 + 4 := by
    suffices x * ∑ d ∈ I, Λ d / d ≤ x * (log x + log 4 + 4) by nlinarith
    have : x * ∑ d ∈ I, Λ d / d ≤ ∑ d ∈ I, Λ d * ⌊x / d⌋₊ + ∑ d ∈ I, Λ d := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_le_sum fun d _ => ?_
      rw [show x * (Λ d / d) = Λ d * (x / d) by ring]
      nlinarith [Nat.lt_floor_add_one (x / d), vonMangoldt_nonneg (n := d)]
    have hpsi : ∑ d ∈ I, Λ d ≤ (log 4 + 4) * x := Chebyshev.psi_le_const_mul_self hx0.le
    linarith
  have hp_le : ∑ p ∈ P, log p / p ≤ ∑ d ∈ I, Λ d / d := by
    rw [sum_filter]; gcongr with p; split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    · have := vonMangoldt_nonneg (n := p); positivity
  have htail_le : ∑ p ∈ P, log p / (p * (p - 1)) ≤ 4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    refine (sum_le_sum (g := fun n : ℕ => 4 * ((1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))) fun p hp => ?_).trans ?_
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have hlogp : log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
        have := log_le_rpow_div (show (0 : ℝ) ≤ p by linarith) (by norm_num : (0 : ℝ) < 1 / 2); linarith
      have hpow : (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ 2 := by
        rw [← rpow_add (by linarith)]; norm_num
      rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hlogp (show (0 : ℝ) ≤ (p : ℝ) ^ (3 / 2 : ℝ) by positivity)]
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_rpow.mpr (by norm_num)).sum_le_tsum P fun _ _ => by positivity) (by norm_num)
  have hΛ_diff : ∑ d ∈ I, Λ d / d ≤ ∑ p ∈ P, log p / p + 4 * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by
    simp only [I, P]
    simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ hx0.le]
    let M := max 1 ⌊log x / log 2⌋₊
    have h1 : ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊,
        ∑ p ∈ (Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊).filter Nat.Prime, log (p ^ k).minFac / (p ^ k : ℕ) ≤
        ∑ k ∈ Icc 1 M, ∑ p ∈ P, log p / (p ^ k : ℕ) := by
      refine (sum_le_sum fun k hk => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (le_max_right _ _))
          fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hr : x ^ (1 / (k : ℝ)) ≤ x := rpow_le_self_of_one_le hx ((div_le_one₀ (by positivity)).mpr (by exact_mod_cast hk1))
      refine (sum_congr rfl fun p hp => by rw [Nat.Prime.pow_minFac (mem_filter.mp hp).2 (by omega)]).le.trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono hr))) fun _ _ _ => by positivity)
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left 1 _)] at h1; simp only [pow_one] at h1
    refine h1.trans (add_le_add le_rfl ?_)
    rw [sum_comm]; refine (sum_le_sum fun p hp => ?_).trans htail_le
    have hp' := (mem_filter.mp hp).2
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp'.one_lt)
    rw [show ∑ k ∈ Ioc 1 M, log p / ((p ^ k : ℕ) : ℝ) = log p * ∑ k ∈ Ico 2 (M + 1), ((p : ℝ)⁻¹) ^ k by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [Nat.cast_pow, div_eq_mul_inv, inv_pow]]
    refine (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hinv) (log_natCast_nonneg p)).trans_eq ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hts : 0 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := tsum_nonneg fun _ => by positivity
  unfold mertensError
  exact abs_le.mpr ⟨by linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)], by linarith⟩

lemma prime_mem_upto_iff {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : p.Prime) :
    p ∈ ((Ioc 0 ⌊t⌋₊).filter Nat.Prime) ↔ (p : ℝ) ≤ t := by
  simp [hp, hp.pos, Nat.le_floor_iff ht]

def primeBlockMass : ℝ := log 4 + 2 * mertensError

lemma primeBlockMass_pos : 0 < primeBlockMass := by
  unfold primeBlockMass; linarith [mertensError_pos, log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

theorem prime_sqrt_tail_le {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hlo : ∀ p ∈ S, L < (p : ℝ)) :
    ∑ p ∈ S, log p / p / sqrt p ≤ 2 * primeBlockMass / sqrt L := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((S.sup id : ℕ) : ℝ) / L) (by norm_num : (1 : ℝ) < 4)
  suffices ∀ n {L : ℝ}, 1 ≤ L → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, L < p) →
      (∀ p ∈ S, (p : ℝ) ≤ 4 ^ n * L) → ∑ p ∈ S, log p / p / sqrt p ≤ 2 * primeBlockMass / sqrt L from
    this n hL S hprime hlo fun p hp =>
      (show (p : ℝ) ≤ (S.sup id : ℕ) by exact_mod_cast le_sup (f := id) hp).trans ((div_lt_iff₀ (by linarith)).mp hn).le
  intro n; induction n with
  | zero =>
    intro L _ S _ hlo hhi
    have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by have := hhi p hp; simp at this; linarith [hlo p hp]
    rw [hS, sum_empty]; exact div_nonneg (mul_nonneg (by norm_num) primeBlockMass_pos.le) (sqrt_nonneg _)
  | succ n ih =>
    intro L hL S hprime hlo hhi
    let A := S.filter fun p : ℕ => (p : ℝ) ≤ 4 * L
    have hA_mass : ∑ p ∈ A, log p / p ≤ primeBlockMass := by
      let T := (Ioc 0 ⌊4 * L⌋₊).filter Nat.Prime; let U := (Ioc 0 ⌊L⌋₊).filter Nat.Prime
      have hUT : U ⊆ T := fun p hp => (prime_mem_upto_iff (by linarith) (mem_filter.mp hp).2).mpr <| by
        linarith [(prime_mem_upto_iff (by linarith) (mem_filter.mp hp).2).mp hp]
      have hAT : A ⊆ T \ U := fun p hp => mem_sdiff.mpr
        ⟨(prime_mem_upto_iff (by linarith) (hprime p (mem_filter.mp hp).1)).mpr (mem_filter.mp hp).2,
         fun hu => not_le_of_gt (hlo p (mem_filter.mp hp).1) ((prime_mem_upto_iff (by linarith) (hprime p (mem_filter.mp hp).1)).mp hu)⟩
      have := sum_le_sum_of_subset_of_nonneg hAT (fun _ _ _ => by positivity : ∀ p ∈ T \ U, p ∉ A → 0 ≤ log p / p)
      have := sum_sdiff hUT (f := fun p : ℕ => log p / p)
      have := (abs_le.mp (Mertens.prime_sum_bounded_error hL)).1
      have hhi' := (abs_le.mp (Mertens.prime_sum_bounded_error (by linarith : 1 ≤ 4 * L))).2
      rw [log_mul (by norm_num) (by linarith)] at hhi'
      dsimp only [primeBlockMass]; linarith
    have hA : ∑ p ∈ A, log p / p / sqrt p ≤ primeBlockMass / sqrt L :=
      (by rw [sum_div]; gcongr with p hp; exact (hlo p (mem_filter.mp hp).1).le : _ ≤ (∑ p ∈ A, log p / p) / sqrt L).trans
        (by gcongr)
    have hB := ih (L := 4 * L) (by linarith) (S \ A) (fun p hp => hprime p (mem_sdiff.mp hp).1)
      (fun p hp => lt_of_not_ge fun hle => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hle⟩))
      (fun p hp => by simpa [pow_succ, mul_assoc] using hhi p (mem_sdiff.mp hp).1)
    have hsplit := sum_sdiff (filter_subset (fun p : ℕ => (p : ℝ) ≤ 4 * L) S) (f := fun p : ℕ => log p / p / sqrt p)
    have h4 : sqrt (4 * L) = 2 * sqrt L := by rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    rw [h4] at hB
    have : sqrt L ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
    have : primeBlockMass / sqrt L + 2 * primeBlockMass / (2 * sqrt L) = 2 * primeBlockMass / sqrt L := by field_simp; ring
    linarith

theorem weighted_prime_sum_lower_cutoff {x L C : ℝ} (hx : 1 ≤ x) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (B : Finset ℕ) (N : ℕ → ℝ)
    (hN : ∀ p ∈ ((Ioc 0 ⌊x⌋₊).filter Nat.Prime) \ B, L < (p : ℝ) → 0 < N p)
    (hupper : ∀ p ∈ ((Ioc 0 ⌊x⌋₊).filter Nat.Prime) \ B, L < (p : ℝ) →
      N p ≤ p + C * sqrt p) :
    log x - log L - 2 * mertensError - ∑ p ∈ B, log p / p -
      C * (2 * primeBlockMass / sqrt L) ≤
      ∑ p ∈ (((Ioc 0 ⌊x⌋₊).filter Nat.Prime) \ B).filter (fun p : ℕ => L < (p : ℝ)),
        log p / N p := by
  classical
  let T := (Ioc 0 ⌊x⌋₊).filter Nat.Prime; let U := (Ioc 0 ⌊L⌋₊).filter Nat.Prime
  let S := (T \ B).filter fun p : ℕ => L < (p : ℝ)
  have hS : S = T \ (B ∪ U) := Finset.ext fun p => by
    by_cases hp : p ∈ T
    · simp [S, U, hp, prime_mem_upto_iff (by linarith : 0 ≤ L) (mem_filter.mp hp).2, not_or]
    · simp [S, hp]
  have := sum_union_inter (s₁ := B) (s₂ := U) (f := fun p : ℕ => log p / p)
  have : 0 ≤ ∑ p ∈ B ∩ U, log p / p := sum_nonneg fun _ _ => by positivity
  have := (abs_le.mp (Mertens.prime_sum_bounded_error hL)).2
  have := (abs_le.mp (Mertens.prime_sum_bounded_error hx)).1
  have := sum_inter_add_sum_sdiff T (B ∪ U) (fun p : ℕ => log p / p)
  have : ∑ p ∈ T ∩ (B ∪ U), log p / p ≤ ∑ p ∈ B ∪ U, log p / p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity
  rw [← hS] at *
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2
  have htail := prime_sqrt_tail_le hL S hprime fun _ hp => (mem_filter.mp hp).2
  have hs : (∑ p ∈ S, log p / p) - C * ∑ p ∈ S, log p / p / sqrt p ≤ ∑ p ∈ S, log p / N p := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_le_sum fun p hp => ?_
    have hm' := mem_filter.mp hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_le
    have hrec : 1 / (p : ℝ) - C / (p * sqrt p) ≤ 1 / (p + C * sqrt p) := by
      rw [le_div_iff₀ (by positivity)]; have : sqrt p ^ 2 = p := sq_sqrt (by linarith)
      field_simp; nlinarith [sq_nonneg C, sqrt_nonneg (p : ℝ)]
    have h1 := mul_le_mul_of_nonneg_left hrec (log_nonneg hp1)
    have h2 : log p * (1 / (p + C * sqrt p)) ≤ log p / N p := by
      rw [mul_one_div]; gcongr; exact hN p hm'.1 hm'.2; exact hupper p hm'.1 hm'.2
    linarith [show log p / p - C * (log p / p / sqrt p) = log p * (1 / p - C / (p * sqrt p)) by ring]
  nlinarith

end
end CCDN
