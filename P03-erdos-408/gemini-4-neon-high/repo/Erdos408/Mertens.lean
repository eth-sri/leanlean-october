module

public import Erdos408.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.Chebyshev

/-!
# Mertens' theorems on intervals

Self-contained elementary proofs of Mertens' first and second theorems and Chebyshev bounds
directly from Mathlib's `Chebyshev` library.
-/

@[expose] public section

namespace Erdos408

open Finset Real ArithmeticFunction Chebyshev

private lemma sum_primesIoc_eq (f : ℕ → ℝ) {y z : ℝ} (hyz : y ≤ z) :
    ∑ p ∈ primesIoc y z, f p =
      ∑ p ∈ Ioc 0 ⌊z⌋₊ with p.Prime, f p - ∑ p ∈ Ioc 0 ⌊y⌋₊ with p.Prime, f p := by
  have h := sum_Ioc_consecutive (fun p ↦ if p.Prime then f p else 0) (Nat.zero_le ⌊y⌋₊)
    (Nat.floor_le_floor hyz)
  simp only [primesIoc, sum_filter] at *
  linarith

private lemma primesIoc_one (x : ℝ) : primesIoc 1 x = (Ioc 0 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [primesIoc, Nat.floor_one, mem_filter, mem_Ioc]
  exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨⟨hp.pos, h⟩, hp⟩, fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨⟨hp.one_lt, h⟩, hp⟩⟩

/-- Telescoping sum over `Ico a b`. -/
private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (f (n + 1) - f n) = f b - f a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hI : Ico a (a + (k + 1)) = insert (a + k) (Ico a (a + k)) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    rw [hI, sum_insert (by simp), ih, show a + (k + 1) = a + k + 1 by omega]; ring

private lemma sum_Ioc_log_eq_log_factorial (n : ℕ) :
    ∑ k ∈ Ioc 0 n, Real.log k = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

/-- Stirling's elementary lower bound `n log n - n ≤ ∑_{k=1}^n log k`. -/
theorem sum_log_ge_sub (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ ∑ k ∈ Ioc 0 n, Real.log k := by
  have hfac : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
    Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hpos : (0 : ℝ) < (n : ℝ) ^ n / (n.factorial : ℝ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hlog := Real.log_le_log hpos hfac
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp,
    ← sum_Ioc_log_eq_log_factorial] at hlog
  linarith

private lemma sum_Ioc_log_eq_sum_vonMangoldt (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  calc ∑ n ∈ Ioc 0 N, Real.log n
      = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, Λ d :=
        sum_congr rfl fun n _ ↦ vonMangoldt_sum.symm
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d else 0 := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
        have hn0 : 0 < n := (mem_Ioc.mp hn).1
        have hnN : n ≤ N := (mem_Ioc.mp hn).2
        exact ⟨fun ⟨hd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hn0, (Nat.le_of_dvd hn0 hd).trans hnN⟩, hd⟩,
          fun ⟨_, hd⟩ ↦ ⟨hd, hn0.ne'⟩⟩
    _ = ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, if d ∣ n then Λ d else 0 := sum_comm
    _ = ∑ d ∈ Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
        refine sum_congr rfl fun d hd ↦ ?_
        have hd0 : 0 < d := (mem_Ioc.mp hd).1
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        have hbij : ((Ioc 0 N).filter (d ∣ ·)) = (Ioc 0 (N / d)).image (d * ·) := by
          ext n
          simp only [mem_filter, mem_Ioc, mem_image]
          constructor
          · rintro ⟨⟨hn0, hnN⟩, k, rfl⟩
            exact ⟨k, ⟨Nat.pos_of_mul_pos_left hn0, (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hnN)⟩, rfl⟩
          · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
            exact ⟨⟨Nat.mul_pos hd0 hk0, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp hkN⟩, dvd_mul_right d k⟩
        rw [hbij, card_image_of_injective _ (mul_right_injective₀ hd0.ne'), Nat.card_Ioc, Nat.sub_zero]

/-- Mertens' estimate for `∑_{d ≤ x} Λ(d) / d = log x + O(1)`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d - Real.log x| ≤ Real.log 4 + 6 := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN1 : x < N + 1 := Nat.lt_floor_add_one x
  have hdiff_ge : 0 ≤ (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - ∑ n ∈ Ioc 0 N, Real.log n := by
    rw [sum_Ioc_log_eq_sum_vonMangoldt, mul_sum, ← sum_sub_distrib]
    refine sum_nonneg fun d hd ↦ ?_
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    have : (N : ℝ) * (Λ d / d) - Λ d * ((N / d : ℕ) : ℝ) = Λ d * ((N : ℝ) / d - (N / d : ℕ)) := by ring
    rw [this]
    exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr hdiv)
  have hdiff_le : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - ∑ n ∈ Ioc 0 N, Real.log n ≤
      (Real.log 4 + 4) * N := by
    have h1 : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / d) - ∑ n ∈ Ioc 0 N, Real.log n ≤
        ∑ d ∈ Ioc 0 N, Λ d := by
      rw [sum_Ioc_log_eq_sum_vonMangoldt, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun d hd ↦ ?_
      have hd0 : 0 < d := (mem_Ioc.mp hd).1
      have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
      have hdiv : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hd0']
        have hlt : N < d * (N / d + 1) := by
          have := Nat.div_add_mod N d; have := Nat.mod_lt N hd0; nlinarith
        have hlt' : (N : ℝ) < d * ((N / d : ℕ) + 1) := by exact_mod_cast hlt
        linarith
      have : (N : ℝ) * (Λ d / d) - Λ d * ((N / d : ℕ) : ℝ) = Λ d * ((N : ℝ) / d - (N / d : ℕ)) := by ring
      rw [this]
      exact mul_le_of_le_one_right vonMangoldt_nonneg hdiv
    have hpsi : ∑ d ∈ Ioc 0 N, Λ d = Chebyshev.psi N := by rw [Chebyshev.psi, Nat.floor_natCast]
    exact h1.trans (hpsi ▸ Chebyshev.psi_le_const_mul_self hNpos.le)
  have hlog_le : ∑ n ∈ Ioc 0 N, Real.log n ≤ (N : ℝ) * Real.log N := by
    calc ∑ n ∈ Ioc 0 N, Real.log n
        ≤ ∑ _n ∈ Ioc 0 N, Real.log N :=
          sum_le_sum fun n hn ↦ Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
            (by exact_mod_cast (mem_Ioc.mp hn).2)
      _ = (N : ℝ) * Real.log N := by simp
  have hlog_ge := sum_log_ge_sub N hN1
  have hN_avg : |∑ d ∈ Ioc 0 N, Λ d / d - Real.log N| ≤ Real.log 4 + 5 := by
    rw [abs_le]
    have hlow : -1 ≤ ∑ d ∈ Ioc 0 N, Λ d / d - Real.log N := by
      have : (N : ℝ) * (Real.log N - 1) ≤ (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / d := by linarith
      nlinarith
    have hup : ∑ d ∈ Ioc 0 N, Λ d / d - Real.log N ≤ Real.log 4 + 4 := by
      have : (N : ℝ) * ∑ d ∈ Ioc 0 N, Λ d / d ≤ (N : ℝ) * (Real.log N + (Real.log 4 + 4)) := by linarith
      nlinarith
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    constructor <;> linarith
  have hlog_xN : 0 ≤ Real.log x - Real.log N ∧ Real.log x - Real.log N ≤ 1 := by
    refine ⟨sub_nonneg.mpr (Real.log_le_log hNpos hNx), ?_⟩
    rw [← Real.log_div (by linarith) hNpos.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
      have hle : x / (N : ℝ) ≤ 2 := by rw [div_le_iff₀ hNpos]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]
      linarith)
  rw [abs_le] at hN_avg ⊢
  constructor <;> linarith

private lemma abel_sum_Ioc (a b : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, a n * b n =
      (∑ k ∈ Ioc 0 N, a k) * b N +
        ∑ n ∈ Ico 1 N, (∑ k ∈ Ioc 0 n, a k) * (b n - b (n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ m =>
      rw [sum_Ioc_succ_top (Nat.zero_le _), ih,
        show Ico 1 (m + 1 + 1) = insert (m + 1) (Ico 1 (m + 1)) from by
          ext k; simp only [mem_Ico, mem_insert]; omega,
        sum_insert (by simp), sum_Ioc_succ_top (Nat.zero_le (m + 1))]
      ring

/-- Mertens' first theorem in prefix form: `|∑_{p ≤ x} log p / p - log x| ≤ C`. -/
theorem sum_log_prime_div_eq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p - Real.log x| ≤ C := by
  set C₁ := Real.log 4 + 6
  obtain ⟨C₂, hC₂⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC₂_nn : 0 ≤ C₂ := by
    have := hC₂ 1
    simp [Chebyshev.psi_eq_zero_of_lt_two, Chebyshev.theta_eq_zero_of_lt_two] at this
    exact this
  have hsum32 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  set S32 := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)
  refine ⟨|C₁| + C₂ * (1 + S32), by positivity, fun x hx ↦ ?_⟩
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.floor_pos.mpr hx
  let a : ℕ → ℝ := fun d ↦ Λ d - if d.Prime then Real.log d else 0
  have ha_nn : ∀ d, 0 ≤ a d := fun d ↦ by
    dsimp [a]; split_ifs with hp
    · rw [vonMangoldt_apply_prime hp, sub_self]
    · rw [sub_zero]; exact vonMangoldt_nonneg
  have ha_sum : ∀ m : ℕ, ∑ d ∈ Ioc 0 m, a d = Chebyshev.psi m - Chebyshev.theta m := fun m ↦ by
    simp only [a, sum_sub_distrib, ← sum_filter, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast]
  have hdiff : ∑ d ∈ Ioc 0 N, Λ d / d - ∑ p ∈ Ioc 0 N with p.Prime, Real.log p / p =
      ∑ d ∈ Ioc 0 N, a d * (d : ℝ)⁻¹ := by
    rw [sum_filter]
    simp only [a, sub_mul, sum_sub_distrib, div_eq_mul_inv, ite_mul, zero_mul]
  have hdiff_nn : 0 ≤ ∑ d ∈ Ioc 0 N, a d * (d : ℝ)⁻¹ :=
    sum_nonneg fun d _ ↦ mul_nonneg (ha_nn d) (by positivity)
  have hdiff_le : ∑ d ∈ Ioc 0 N, a d * (d : ℝ)⁻¹ ≤ C₂ * (1 + S32) := by
    rw [abel_sum_Ioc a (fun n ↦ (n : ℝ)⁻¹) N]
    simp_rw [ha_sum]
    have hterm1 : (Chebyshev.psi N - Chebyshev.theta N) * (N : ℝ)⁻¹ ≤ C₂ := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
      calc (Chebyshev.psi N - Chebyshev.theta N) * (N : ℝ)⁻¹
          ≤ (C₂ * √(N : ℝ)) * (N : ℝ)⁻¹ := by gcongr; exact hC₂ N
        _ ≤ C₂ * 1 := by
            have hsq : √(N : ℝ) ≤ N := by
              nlinarith [Real.sq_sqrt hNpos.le, Real.sqrt_nonneg (N : ℝ),
                show (1 : ℝ) ≤ N by exact_mod_cast hN1]
            rw [mul_assoc]; gcongr
            rw [← div_eq_mul_inv, div_le_one hNpos]; exact hsq
        _ = C₂ := mul_one _
    have hterm2 : ∑ n ∈ Ico 1 N, (Chebyshev.psi n - Chebyshev.theta n) *
        ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ≤ C₂ * S32 := by
      calc ∑ n ∈ Ico 1 N, (Chebyshev.psi n - Chebyshev.theta n) *
            ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
          ≤ ∑ n ∈ Ico 1 N, C₂ * ((1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
            refine sum_le_sum fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
            have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
            have hsub : (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ = 1 / ((n : ℝ) * (n + 1)) := by
              push_cast; field_simp; ring
            calc (Chebyshev.psi n - Chebyshev.theta n) * ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
                ≤ (C₂ * √(n : ℝ)) * (1 / ((n : ℝ) * (n + 1))) := by
                  rw [hsub]; exact mul_le_mul_of_nonneg_right (hC₂ n) (by positivity)
              _ ≤ (C₂ * √(n : ℝ)) * (1 / ((n : ℝ) * n)) := by gcongr; linarith
              _ = C₂ * ((1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
                  have hr : (n : ℝ) ^ ((3 : ℝ) / 2) = n * √(n : ℝ) := by
                    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
                      Real.rpow_one, ← Real.sqrt_eq_rpow]
                  rw [hr]; have hsq := Real.mul_self_sqrt hn0.le; field_simp; nlinarith [hsq]
        _ = C₂ * ∑ n ∈ Ico 1 N, (1 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := (mul_sum _ _ _).symm
        _ ≤ C₂ * S32 := by gcongr; exact hsum32.sum_le_tsum _ fun _ _ ↦ by positivity
    linarith
  have hM := sum_mangoldt_div_eq_log hx
  rw [abs_le] at hM ⊢
  have hC1le : C₁ ≤ |C₁| := le_abs_self C₁
  constructor <;> linarith

/-- Mertens' first theorem on `(y, z]`. -/
theorem mertens_first : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
    |∑ p ∈ primesIoc y z, Real.log p / p - Real.log (z / y)| ≤ E := by
  obtain ⟨c, hc, hE⟩ := sum_log_prime_div_eq
  refine ⟨2 * c, by linarith, fun y z hy hyz ↦ ?_⟩
  rw [sum_primesIoc_eq _ hyz, log_div (by linarith) (by linarith)]
  have hy' := hE y hy
  have hz' := hE z (by linarith)
  rw [abs_le] at *
  constructor <;> linarith

/-- Mertens' second theorem on `(y, z]` via telescoping Abel summation from Mertens' first. -/
theorem mertens_second : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 2 ≤ y → y ≤ z →
    |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤
      E / Real.log y := by
  obtain ⟨C, hC_nn, hM1⟩ := sum_log_prime_div_eq
  refine ⟨4 * C + 8, by linarith, fun y z hy hyz ↦ ?_⟩
  set A := ⌊y⌋₊
  set B := ⌊z⌋₊
  have hA2 : 2 ≤ A := Nat.le_floor hy
  have hAB : A ≤ B := Nat.floor_le_floor hyz
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hAy : (A : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyA1 : y < A + 1 := Nat.lt_floor_add_one y
  have hBz : (B : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hzB1 : z < B + 1 := Nat.lt_floor_add_one z
  have hll_step : ∀ (n : ℕ) (t : ℝ), 2 ≤ n → (n : ℝ) ≤ t → t < n + 1 →
      0 ≤ Real.log (Real.log t) - Real.log (Real.log n) ∧
        Real.log (Real.log t) - Real.log (Real.log n) ≤ 1 / Real.log t := by
    intro n t hn hnt htn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn])
    have hle : Real.log n ≤ Real.log t := Real.log_le_log hn0 hnt
    refine ⟨sub_nonneg.mpr (Real.log_le_log hln hle), ?_⟩
    rw [← Real.log_div hlt.ne' hln.ne']
    have h1 : Real.log (Real.log t / Real.log n) ≤ (Real.log t - Real.log n) / Real.log n := by
      have := Real.log_le_sub_one_of_pos (div_pos hlt hln)
      rwa [show Real.log t / Real.log n - 1 = (Real.log t - Real.log n) / Real.log n by field_simp] at this
    have h2 : Real.log t - Real.log n ≤ 1 / n := by
      rw [← Real.log_div (by linarith) hn0.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos (by linarith) hn0)).trans (by
        rw [sub_le_iff_le_add, div_le_iff₀ hn0]; field_simp; linarith)
    have h3 : (1 / (n : ℝ)) / Real.log n ≤ 1 / Real.log t := by
      rw [div_div, one_div_le_one_div (by positivity) hlt]
      have htn : t ≤ (n : ℝ) ^ 2 := by
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      calc Real.log t ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) htn
        _ = 2 * Real.log n := by rw [Real.log_pow]; ring
        _ ≤ n * Real.log n := by gcongr; exact_mod_cast hn
    exact h1.trans ((div_le_div_of_nonneg_right h2 hln.le).trans h3)
  have hllA := hll_step A y hA2 hAy hyA1
  have hllB := hll_step B z (hA2.trans hAB) hBz hzB1
  have hl_yz : Real.log y ≤ Real.log z := Real.log_le_log (by linarith) hyz
  rcases eq_or_lt_of_le hAB with hEq | hltAB
  · have hemp : primesIoc y z = ∅ := by
      ext p; simp only [primesIoc, mem_filter, mem_Ioc, notMem_empty, iff_false, not_and]; omega
    rw [hemp, sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hly).mpr hl_yz)),
      Real.log_div hlz.ne' hly.ne']
    have hle1 : Real.log (Real.log z) - Real.log (Real.log y) ≤ 1 / Real.log y := by
      have h1 := hllB.2.trans (one_div_le_one_div_of_le hly hl_yz)
      rw [← hEq] at h1; linarith [hllA.1]
    exact hle1.trans (div_le_div_of_nonneg_right (by linarith) hly.le)
  let S : ℕ → ℝ := fun n ↦ ∑ p ∈ Ioc 0 n with p.Prime, Real.log p / p
  let E : ℕ → ℝ := fun n ↦ S n - Real.log n
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ C := fun n hn ↦ by
    have := hM1 n (by exact_mod_cast hn); rwa [Nat.floor_natCast] at this
  have hS_step : ∀ n : ℕ, 1 ≤ n →
      S (n + 1) - S n = if (n + 1).Prime then Real.log (n + 1 : ℕ) / (n + 1 : ℕ) else 0 := fun n _ ↦ by
    simp only [S, sum_filter, sum_Ioc_succ_top (Nat.zero_le _), add_sub_cancel_left]
  have hsum_eq : ∑ p ∈ primesIoc y z, (1 : ℝ) / p =
      S B / Real.log B - S A / Real.log (A + 1 : ℕ) +
        ∑ n ∈ Ico (A + 1) B, S n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) := by
    have hlhs : ∑ p ∈ primesIoc y z, (1 : ℝ) / p =
        ∑ n ∈ Ico A B, (S (n + 1) - S n) / Real.log (n + 1 : ℕ) := by
      rw [primesIoc, sum_filter]
      refine Finset.sum_bij (fun p _ ↦ p - 1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [mem_Ioc] at hp; simp only [mem_Ico]; omega
      · intro p₁ hp₁ p₂ hp₂ h; simp only [mem_Ioc] at hp₁ hp₂; omega
      · intro n hn; simp only [mem_Ico] at hn
        exact ⟨n + 1, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        have hp1 : 1 ≤ p - 1 := by simp only [mem_Ioc] at hp; omega
        have hp_eq : p - 1 + 1 = p := by simp only [mem_Ioc] at hp; omega
        rw [hS_step (p - 1) hp1, hp_eq]
        split_ifs with hpr
        · have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpr.one_lt)).ne'
          field_simp
        · simp
    rw [hlhs]
    have htel_abel : ∀ a b : ℕ, a < b →
        ∑ n ∈ Ico a b, (S (n + 1) - S n) / Real.log (n + 1 : ℕ) =
          S b / Real.log b - S a / Real.log (a + 1 : ℕ) +
            ∑ n ∈ Ico (a + 1) b, S n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) := by
      intro a b hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
      clear hab
      induction k with
      | zero => simp; ring
      | succ k ih =>
        have h1 : Ico a (a + (k + 1) + 1) = insert (a + k + 1) (Ico a (a + k + 1)) := by
          ext n; simp only [mem_Ico, mem_insert]; omega
        have h2 : Ico (a + 1) (a + (k + 1) + 1) = insert (a + k + 1) (Ico (a + 1) (a + k + 1)) := by
          ext n; simp only [mem_Ico, mem_insert]; omega
        rw [h1, sum_insert (by simp), ih, h2, sum_insert (by simp),
          show a + (k + 1) + 1 = a + k + 1 + 1 by omega]; ring
    exact htel_abel A B hltAB
  have hsplit : ∑ p ∈ primesIoc y z, (1 : ℝ) / p =
      (∑ n ∈ Ico A B, (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ)) +
      (E B / Real.log B - E A / Real.log (A + 1 : ℕ) +
        ∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))) := by
    rw [hsum_eq]
    have hmain : (∑ n ∈ Ico A B, (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ)) =
        Real.log B / Real.log B - Real.log A / Real.log (A + 1 : ℕ) +
          ∑ n ∈ Ico (A + 1) B, Real.log n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) := by
      have hA1 : Ico A B = insert A (Ico (A + 1) B) := by
        ext n; simp only [mem_Ico, mem_insert]; omega
      rw [hA1, sum_insert (by simp), div_self hlB.ne']
      have hterm : ∀ n ∈ Ico (A + 1) B,
          (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) =
            Real.log n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) := fun n hn ↦ by
        have hn1 : 1 < n := by simp only [mem_Ico] at hn; omega
        have hln : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn1)).ne'
        have hln1 : Real.log (n + 1 : ℕ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
        field_simp
      rw [sum_congr rfl hterm]
      have hlA1 : Real.log (A + 1 : ℕ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < A + 1 by omega))).ne'
      field_simp
    have hSE : ∀ n, S n = Real.log n + E n := fun n ↦ by simp [E]
    simp_rw [hSE, add_div, add_mul, sum_add_distrib]
    rw [hmain]; ring
  have hlA1 : 0 < Real.log (A + 1 : ℕ) := Real.log_pos (by exact_mod_cast (show 1 < A + 1 by omega))
  have hl_yA1 : Real.log y ≤ Real.log (A + 1 : ℕ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hyA1.le)
  have hE_part : |E B / Real.log B - E A / Real.log (A + 1 : ℕ) +
      ∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))| ≤
      2 * C / Real.log y := by
    have htel : ∑ n ∈ Ico (A + 1) B, (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) =
        1 / Real.log (A + 1 : ℕ) - 1 / Real.log B := by
      have h := sum_Ico_sub_succ (fun n : ℕ ↦ -(1 / Real.log (n : ℝ))) (Nat.succ_le_of_lt hltAB)
      simp only [neg_sub_neg] at h; exact h
    have hsum_le : |∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))| ≤
        C * (1 / Real.log (A + 1 : ℕ) - 1 / Real.log B) := by
      calc |∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))|
          ≤ ∑ n ∈ Ico (A + 1) B, |E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico (A + 1) B, C * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) := by
            refine sum_le_sum fun n hn ↦ ?_
            have hn2 : 2 ≤ n := by simp only [mem_Ico] at hn; omega
            have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            have hmono : Real.log n ≤ Real.log (n + 1 : ℕ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
            have hsub_nn : 0 ≤ 1 / Real.log n - 1 / Real.log (n + 1 : ℕ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hln hmono)
            rw [abs_mul, abs_of_nonneg hsub_nn]
            exact mul_le_mul_of_nonneg_right (hE_bd n (by omega)) hsub_nn
        _ = C * (1 / Real.log (A + 1 : ℕ) - 1 / Real.log B) := by rw [← mul_sum, htel]
    calc |E B / Real.log B - E A / Real.log (A + 1 : ℕ) +
            ∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))|
        ≤ |E B / Real.log B| + |E A / Real.log (A + 1 : ℕ)| +
            |∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ))| := by
          have h1 := abs_add_le (E B / Real.log B - E A / Real.log (A + 1 : ℕ))
            (∑ n ∈ Ico (A + 1) B, E n * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)))
          have h2 := abs_sub (E B / Real.log B) (E A / Real.log (A + 1 : ℕ))
          linarith
      _ ≤ C / Real.log B + C / Real.log (A + 1 : ℕ) +
            C * (1 / Real.log (A + 1 : ℕ) - 1 / Real.log B) := by
          refine add_le_add (add_le_add ?_ ?_) hsum_le
          · rw [abs_div, abs_of_pos hlB]; exact div_le_div_of_nonneg_right (hE_bd B (by omega)) hlB.le
          · rw [abs_div, abs_of_pos hlA1]; exact div_le_div_of_nonneg_right (hE_bd A (by omega)) hlA1.le
      _ = 2 * C / Real.log (A + 1 : ℕ) := by ring
      _ ≤ 2 * C / Real.log y := div_le_div_of_nonneg_left (by linarith) hly hl_yA1
  have hmain_err : |∑ n ∈ Ico A B, (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) -
      (Real.log (Real.log B) - Real.log (Real.log A))| ≤ 1 / Real.log A := by
    have htel_ll : Real.log (Real.log B) - Real.log (Real.log A) =
        ∑ n ∈ Ico A B, (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) :=
      (sum_Ico_sub_succ (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) hAB).symm
    have htel_inv : ∑ n ∈ Ico A B, (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) =
        1 / Real.log A - 1 / Real.log B := by
      have h := sum_Ico_sub_succ (fun n : ℕ ↦ -(1 / Real.log (n : ℝ))) hAB
      simp only [neg_sub_neg] at h; exact h
    rw [htel_ll, ← sum_sub_distrib]
    have hterm_bd : ∀ n ∈ Ico A B,
        0 ≤ (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) -
              (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) ∧
        (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) -
              (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) ≤
            1 / Real.log n - 1 / Real.log (n + 1 : ℕ) := by
      intro n hn
      have hn2 : 2 ≤ n := by simp only [mem_Ico] at hn; omega
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hln1 : 0 < Real.log (n + 1 : ℕ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
      have hdiff_le1 : Real.log (n + 1 : ℕ) - Real.log n ≤ 1 := by
        rw [← Real.log_div (by positivity) hn0.ne']
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
          have hle : ((n + 1 : ℕ) : ℝ) / n ≤ 2 := by
            rw [div_le_iff₀ hn0]; push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]
          linarith)
      have hlo : (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) ≤
          Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hln hln1)
        rw [Real.log_div hln.ne' hln1.ne'] at h
        have : Real.log n / Real.log (n + 1 : ℕ) - 1 =
            -((Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ)) := by field_simp; ring
        linarith
      have hhi : Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n) ≤
          (Real.log (n + 1 : ℕ) - Real.log n) / Real.log n := by
        rw [← Real.log_div hln1.ne' hln.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hln1 hln)
        have : Real.log (n + 1 : ℕ) / Real.log n - 1 =
            (Real.log (n + 1 : ℕ) - Real.log n) / Real.log n := by field_simp
        linarith
      have hln_le : Real.log n ≤ Real.log (n + 1 : ℕ) :=
        Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n)
      refine ⟨sub_nonneg.mpr hlo, ?_⟩
      calc (Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) -
              (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ)
          ≤ (Real.log (n + 1 : ℕ) - Real.log n) / Real.log n -
              (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ) := by linarith
        _ = (Real.log (n + 1 : ℕ) - Real.log n) * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) := by ring
        _ ≤ 1 * (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right hdiff_le1 (sub_nonneg.mpr (one_div_le_one_div_of_le hln hln_le))
        _ = 1 / Real.log n - 1 / Real.log (n + 1 : ℕ) := one_mul _
    rw [← abs_neg, ← sum_neg_distrib]
    simp_rw [neg_sub]
    rw [abs_of_nonneg (sum_nonneg fun n hn ↦ (hterm_bd n hn).1)]
    calc ∑ n ∈ Ico A B, ((Real.log (Real.log (n + 1 : ℕ)) - Real.log (Real.log n)) -
            (Real.log (n + 1 : ℕ) - Real.log n) / Real.log (n + 1 : ℕ))
        ≤ ∑ n ∈ Ico A B, (1 / Real.log n - 1 / Real.log (n + 1 : ℕ)) :=
          sum_le_sum fun n hn ↦ (hterm_bd n hn).2
      _ = 1 / Real.log A - 1 / Real.log B := htel_inv
      _ ≤ 1 / Real.log A := by linarith [one_div_pos.mpr hlB]
  have h1A_le : 1 / Real.log A ≤ 2 / Real.log y := by
    have hyA2 : y ≤ (A : ℝ) ^ 2 := by
      have hA2' : (2 : ℝ) ≤ A := by exact_mod_cast hA2
      nlinarith
    have hly2A : Real.log y ≤ 2 * Real.log A := by
      calc Real.log y ≤ Real.log ((A : ℝ) ^ 2) := Real.log_le_log (by linarith) hyA2
        _ = 2 * Real.log A := by rw [Real.log_pow]; ring
    rw [div_le_div_iff₀ hlA hly]; linarith
  rw [hsplit, Real.log_div hlz.ne' hly.ne']
  have hB_y : Real.log (Real.log z) - Real.log (Real.log B) ≤ 1 / Real.log y :=
    hllB.2.trans (one_div_le_one_div_of_le hly hl_yz)
  rw [abs_le] at hE_part hmain_err ⊢
  have hdiv : (4 * C + 8) / Real.log y = 2 * (2 * C / Real.log y) + 8 * (1 / Real.log y) := by ring
  have h2y : 2 / Real.log y = 2 * (1 / Real.log y) := by ring
  have h2C_nn : 0 ≤ 2 * C / Real.log y := by positivity
  have h1y_nn : 0 ≤ 1 / Real.log y := by positivity
  constructor <;> linarith

/-- Mertens' second theorem in prefix form: `∃ C, ∀ x ≥ 2, |∑_{p ≤ x} 1/p - log log x| ≤ C`. -/
theorem sum_prime_div_eq_log_log :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C := by
  obtain ⟨E, _, hm2⟩ := mertens_second
  refine ⟨1 / 2 + |Real.log (Real.log 2)| + E / Real.log 2, fun x hx ↦ ?_⟩
  have h2 := hm2 2 x le_rfl hx
  have hsplit : ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p =
      (1 : ℝ) / 2 + ∑ p ∈ primesIoc 2 x, (1 : ℝ) / p := by
    rw [sum_primesIoc_eq _ hx]
    have hfl2 : (Ioc 0 ⌊(2 : ℝ)⌋₊).filter Nat.Prime = {2} := by
      rw [show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      ext p; simp only [mem_filter, mem_Ioc, mem_singleton]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ ↦ by have := hp.two_le; omega, fun h ↦ by subst h; exact ⟨by omega, Nat.prime_two⟩⟩
    rw [hfl2, sum_singleton]; push_cast; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.log_div hlx.ne' hl2.ne'] at h2
  rw [hsplit]
  rw [abs_le] at h2 ⊢
  have := abs_le.mp (le_refl |Real.log (Real.log 2)|)
  constructor <;> linarith

/-- Chebyshev's upper bound `π(x) ≪ x / log x`. -/
theorem card_primesIoc_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    ((primesIoc 1 x).card : ℝ) ≤ K * x / Real.log x := by
  have h4 : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
  refine ⟨2 * Real.log 4 + 2, by linarith, fun x hx ↦ ?_⟩
  have hlx : 0 < Real.log x := log_pos (by linarith)
  have hcard : (primesIoc 1 x).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, primesIoc_one]
    congr 1; ext p
    simp only [mem_filter, mem_Ioc, Nat.primesLE, Nat.primesBelow, mem_range]
    exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨h, hp⟩ ↦ ⟨⟨hp.pos, by omega⟩, hp⟩⟩
  have hpi := Chebyshev.pi_le_log4_mul_div (x := x) (by linarith)
  rw [log_sqrt (by linarith)] at hpi
  have hsx : 0 < √x := sqrt_pos.mpr (by linarith)
  have hlog : Real.log x ≤ 2 * √x := by
    have h := log_le_sub_one_of_pos hsx
    rw [log_sqrt (by linarith)] at h; linarith
  have hsqrt : √x ≤ 2 * x / Real.log x := by
    rw [le_div_iff₀ hlx]
    nlinarith [mul_self_sqrt (show 0 ≤ x by linarith)]
  rw [hcard]
  calc (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Real.log 4 * x / (Real.log x / 2) + √x := hpi
    _ ≤ Real.log 4 * x / (Real.log x / 2) + 2 * x / Real.log x := by gcongr
    _ = _ := by field_simp

/-- Chebyshev's upper bound `θ(x) = ∑_{p ≤ x} log p ≤ x log 4`. -/
theorem sum_log_primesIoc_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ primesIoc 1 x, Real.log p ≤ Real.log 4 * x := by
  rw [primesIoc_one]
  exact Chebyshev.theta_le_log4_mul_x hx

/-- For `x ≥ 1` the dyad `(x, 2x]` contains a prime. -/
theorem dyadicPrimes_card_pos {x : ℝ} (hx : 1 ≤ x) : 0 < (dyadicPrimes x).card := by
  have hn : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.mpr hx).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hn
  have h2 : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := by
    apply Nat.le_floor; push_cast; linarith [Nat.floor_le (show 0 ≤ x by linarith)]
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, hle.trans h2⟩, hp⟩⟩

end Erdos408
