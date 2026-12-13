module

public import ThreeSumApsp.Sec3.Corollary15_16
public import ThreeSumApsp.TimeClaims.Sec3.Definitions

public section

namespace ThreeSumApsp

theorem one_le_log_add_one_pow (s e : ℕ) : 1 ≤ (Real.log s + 1) ^ e :=
  one_le_pow₀ (le_add_of_nonneg_left (Real.log_natCast_nonneg s))

end ThreeSumApsp
