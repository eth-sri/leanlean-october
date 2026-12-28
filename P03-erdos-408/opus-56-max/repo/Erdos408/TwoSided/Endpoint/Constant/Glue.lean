module

public import Erdos408.OneSided.Analysis.Divisor
public import Erdos408.TwoSided.Setup

/-!
# Elementary facts for the constant part at high times

Elementary facts used in S19 of `blueprint/two_sided_correlation.md` §6.6.

* The mean value theorem `OneSided.integral_norm_dirichlet_sq_le` holds for any `S ⊆ [1, N]`.
* `∫ |f + g|² ≤ 2 ∫ |f|² + 2 ∫ |g|²`, from Cauchy–Schwarz under the integral (`Setup.lean`).
* The twist `e(hm/k)` depends only on `m mod k`.
* A sum over `(E 0, E I]` is the sum over the consecutive grid intervals `(E i, E (i + 1)]`.
* A smooth `ψ` with `|ψ'| ≤ M` is `M`-Lipschitz; `∫_a^b t^{-2} ≤ 2/c` when `|t| ≥ c`.
-/

public section

namespace Erdos408.TwoSided.ConstHigh

open Finset

section
variable (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (c : ℕ → ℂ)
include hS

/-- A Dirichlet polynomial supported on `S ⊆ [1, N]` as one over `[1, N]`. -/
theorem sum_cpow_eq_sum_Icc_ite
    (t : ℝ) : ∑ n ∈ S, c n * n ^ (t * Complex.I) =
      ∑ n ∈ Icc 1 N, (if n ∈ S then c n else 0) * n ^ (t * Complex.I) := by
  classical
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]

/-- The coefficient norm of a Dirichlet polynomial supported on `S ⊆ [1, N]`. -/
theorem sum_norm_ite_sq :
    ∑ n ∈ Icc 1 N, ‖if n ∈ S then c n else 0‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  have : ∀ n, ‖if n ∈ S then c n else 0‖ ^ 2 = if n ∈ S then ‖c n‖ ^ 2 else 0 := by
    intro n
    split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hS]

/-- PD (2.4) for a Dirichlet polynomial supported on `S ⊆ [1, N]`. -/
theorem integral_norm_sum_cpow_sq_le
    (a b) :
    ∫ t in a..b, ‖∑ n ∈ S, c n * n ^ (t * Complex.I)‖ ^ 2 ≤
      (b - a + 8 * N * (1 + Real.log N)) * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  simp_rw [sum_cpow_eq_sum_Icc_ite N S hS c]
  rw [← sum_norm_ite_sq N S hS c]
  exact OneSided.integral_norm_dirichlet_sq_le N _ a b

end

/-- `∫_a^b |f + g|² ≤ 2 ∫_a^b |f|² + 2 ∫_a^b |g|²`. -/
theorem integral_norm_add_sq_le {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {a b } (hab : a ≤ b) :
    ∫ t in a..b, ‖f t + g t‖ ^ 2 ≤
      2 * (∫ t in a..b, ‖f t‖ ^ 2) + 2 * ∫ t in a..b, ‖g t‖ ^ 2 := by
  simpa [Fin.sum_univ_two, mul_add] using integral_norm_sum_sq_le Finset.univ (fun _ => 1)
        (fun _ _ => norm_one.le) ![f, g] (fun i _ => by fin_cases i <;> simpa) hab

section
variable (h : ℤ) {k : ℕ} (hk : k ≠ 0)
include hk

/-- The twist `e(hm/k)` depends only on `m mod k`. -/
theorem exp_twist_eq_mod (m : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h * (m % k : ℕ) / k : ℝ)) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  obtain ⟨q, hq⟩ : ∃ q, q = m / k := ⟨_, rfl⟩
  have hm : (m : ℝ) = (m % k : ℕ) + k * q := by
    rw [hq]
    exact_mod_cast (Nat.mod_add_div m k).symm
  have hsplit : h * m / k = h * (m % k : ℕ) / k + ((h * q : ℤ) : ℝ) := by
    rw [hm]
    push_cast
    field_simp
  rw [hsplit, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (h * q : ℤ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  grind

/-- The twist `e(hm/k)` at congruent `m ≡ m' (mod k)`. -/
theorem exp_twist_eq_of_modEq {m m' } (hm : m ≡ m' [MOD k]) :
    Complex.exp (2 * Real.pi * Complex.I * (h * m / k : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * (h * m' / k : ℝ)) := by
  rw [exp_twist_eq_mod h hk m, exp_twist_eq_mod h hk m', hm]

end

/-- A sum over `(E 0, E I]` is the sum over the grid intervals `(E i, E (i + 1)]`. -/
theorem sum_Ioc_eq_sum_range {M } [AddCommMonoid M] (E) (hE : Monotone E)
    (f : ℕ → M) (I) :
    ∑ m ∈ Ioc (E 0) (E I), f m = ∑ i ∈ range I, ∑ m ∈ Ioc (E i) (E (i + 1)), f m := by
  induction I with
  | zero => simp
  | succ I ih =>
      rw [Finset.sum_range_succ, ← ih,
        Finset.sum_Ioc_consecutive f (hE (Nat.zero_le I)) (hE (Nat.le_succ I))]
