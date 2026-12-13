module

public import Erdos408.Mertens
public import Erdos408.Extraction.Defs

/-!
# Prime sums for the proxy estimates

Mertens' third theorem in the form `∏_{p ≤ y} (1 - 1/p) ≥ c₃ / log y`, and the
identification of the prime sets `primesIcc 2 y`, `primesIoc 1 y` and
`{p ≤ N prime}` used by the Euler-product bounds.
-/

@[expose] public section

namespace Erdos408.TypeII

open Finset Real

theorem mem_primesIcc {a b : ℝ} {p : ℕ} :
    p ∈ primesIcc a b ↔ p.Prime ∧ ⌈a⌉₊ ≤ p ∧ p ≤ ⌊b⌋₊ := by
  simp only [primesIcc, mem_filter, mem_Icc]
  tauto

/-- The primes up to `y ≥ 0` are `primesIcc 2 y`. -/
theorem primesIcc_two_eq (y : ℝ) : primesIcc 2 y = (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
  ext p
  rw [mem_primesIcc, mem_filter, mem_Ioc]
  have h2 : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
  rw [h2]
  constructor
  · rintro ⟨hp, -, h⟩
    exact ⟨⟨hp.pos, h⟩, hp⟩
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨hp, hp.two_le, h⟩

/-- Mertens' third theorem, lower bound: `∏_{p ≤ y} (1 - 1/p) ≥ c₃ / log y`. -/
theorem mertens_third_lower : ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ y : ℝ, 2 ≤ y →
    c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p) := by
  obtain ⟨C, hC⟩ := sum_prime_div_eq_log_log
  have hsum2 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
    simpa using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  set S2 := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2
  refine ⟨Real.exp (-(|C| + 2 * S2)), Real.exp_pos _, fun y hy => ?_⟩
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  rw [primesIcc_two_eq]
  have hprod_ge : Real.exp (-(∑ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, ((1 : ℝ) / p + 2 * (1 / (p : ℝ) ^ 2)))) ≤
      ∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p) := by
    rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hpos : 0 < 1 - (1 : ℝ) / p := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [inv_le_comm₀ (Real.exp_pos _) hpos, ← one_div]
    have h1 : (1 : ℝ) / (1 - 1 / p) = 1 + (1 / p + 1 / ((p : ℝ) * (p - 1))) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : (1 : ℝ) / ((p : ℝ) * (p - 1)) ≤ 2 * (1 / (p : ℝ) ^ 2) := by
      have : (p : ℝ) / 2 ≤ p - 1 := by linarith
      rw [show 2 * (1 / (p : ℝ) ^ 2) = 1 / ((p : ℝ) * (p / 2)) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hexp := Real.add_one_le_exp (1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2))
    linarith
  have h1 : ∑ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤ Real.log (Real.log y) + |C| := by
    have := (abs_le.mp (hC y hy)).2
    linarith [le_abs_self C]
  have h2 : ∑ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ S2 :=
    hsum2.sum_le_tsum _ fun _ _ ↦ by positivity
  calc Real.exp (-(|C| + 2 * S2)) / Real.log y
      = Real.exp (-(|C| + 2 * S2) - Real.log (Real.log y)) := by
        rw [Real.exp_sub, Real.exp_log hly]
    _ ≤ Real.exp (-(∑ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, ((1 : ℝ) / p + 2 * (1 / (p : ℝ) ^ 2)))) := by
        apply Real.exp_le_exp.mpr
        rw [sum_add_distrib, ← mul_sum]
        linarith
    _ ≤ ∏ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p) := hprod_ge

end Erdos408.TypeII
