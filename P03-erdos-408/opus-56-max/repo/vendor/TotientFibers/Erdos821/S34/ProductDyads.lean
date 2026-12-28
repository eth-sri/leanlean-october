module

public import Erdos821.S34.ScaleGrowth
public import Erdos821.S34.CellCount

@[expose] public noncomputable section

namespace Erdos821.S34Core

open Blueprint.Analytic

def dyadIndex (n)  := cell (Real.log 2) n

section
variable (j : ℤ)

def dyadScale  := Real.exp (Real.log 2 * j)

theorem dyadScale_pos : 0 < dyadScale j := Real.exp_pos _

end

theorem product_in_dyad (n) (hn : 0 < n) :
    dyadScale (dyadIndex n) ≤ n ∧ n < 2 * dyadScale (dyadIndex n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · simpa only [dyadScale, Real.exp_log hnR] using Real.exp_le_exp.mpr (show Real.log 2 * dyadIndex n ≤ Real.log n by
      change Real.log 2 * ⌊Real.log n / Real.log 2⌋ ≤ _
      nlinarith [(le_div_iff₀ hlog2).mp (Int.floor_le (Real.log n / Real.log 2))])
  · simpa only [Real.exp_add, Real.exp_log hnR, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      dyadScale, mul_comm] using Real.exp_lt_exp.mpr (show Real.log n < Real.log 2 * dyadIndex n + Real.log 2 by
          change Real.log n < Real.log 2 * ⌊Real.log n / Real.log 2⌋ + Real.log 2
          nlinarith [(div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one (Real.log n / Real.log 2))])
