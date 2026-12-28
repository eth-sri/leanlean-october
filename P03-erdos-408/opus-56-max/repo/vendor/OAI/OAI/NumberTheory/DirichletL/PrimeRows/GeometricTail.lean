module

public import OAI.NumberTheory.DirichletL.PrimeRows.LargeDyad

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

lemma large_geometric_scale (Z ζ δ r : ℝ) (hZ : 0<Z) (n) :
    Z^(53/32 + 13/16 *r)*(Z^(13/16 +ζ)* 2 ^n)^(8/5+δ-r)=
      Z^(53/32 +(13/16 +ζ)*(8/5+δ)-ζ*r)*(2 ^(8/5+δ-r))^n := by
  rw [Real.mul_rpow (Real.rpow_nonneg hZ.le _) (by positivity),←Real.rpow_mul hZ.le, ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num), ←mul_assoc,←Real.rpow_add hZ]
  congr 2
  ring
