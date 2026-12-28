module

public import Erdos821.Blueprint.Classical
public import PrimeNumberTheoremAnd.IEANTN.Mertens

public section

open Filter Real

namespace Erdos821.P1

theorem mertens_proof : Blueprint.MertensEstimates := by
  have e (y) : Blueprint.primesUpTo y = (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := rfl
  refine ⟨by simpa [e] using Mertens.sum_prime_div_eq_log_log, ?_⟩
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  have h := (squeeze_zero_norm' ((eventually_ge_atTop 2).mono hC)
    (tendsto_log_atTop.const_div_atTop C)).rexp.const_mul (rexp (-eulerMascheroniConstant))
  rw [exp_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  have := Mertens.prod_one_minus_div_prime_eq hy
  simp_all [Blueprint.sieveProduct, mul_div_cancel₀, (log_pos hy).ne']
