module

public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalPhysicalSaving

public section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalCommonSaving

lemma common_weight_bound (Z c d θ B ε δ r)(hZ:1<Z)(hc:1≤c)(hd:1≤d)
    (hθ:0≤θ)(hC:c≤Z^B)(hD:d≤Z^B):
    Z^(2*ε+δ-max (r-min (Real.logb Z c) (Real.logb Z d)) 0)*(c*d)^θ*
      Z^(-(Real.logb Z c+Real.logb Z d)/3)≤
        Z^(2*ε+δ+2*B*θ-2*max r 0/3) :=by
  have hz:0<Z:=zero_lt_one.trans hZ
  have hpow:(c*d)^θ≤Z^(2*B*θ):=by
    calc
      _≤_:=Real.rpow_le_rpow (by positivity)
        (mul_le_mul hC hD (zero_le_one.trans hd) (Real.rpow_nonneg hz.le _)) hθ
      _=_:=by
        rw [←Real.rpow_add hz,←Real.rpow_mul hz.le]
        ring
  have hl:=show 2*max r 0/3≤(Real.logb Z c + Real.logb Z d)/3+max (r-min (Real.logb Z c) (Real.logb Z d)) 0 by
      have hc := (Real.logb_nonneg hZ hc)
      have hd := (Real.logb_nonneg hZ hd)
      grind
  calc
    _≤Z^(2*ε+δ-max (r-min (Real.logb Z c) (Real.logb Z d)) 0)*Z^(2*B*θ)*
      Z^(-(Real.logb Z c+Real.logb Z d)/3):=by gcongr
    _=Z^(2*ε+δ-max (r-min (Real.logb Z c) (Real.logb Z d)) 0 +2*B*θ-
      (Real.logb Z c+Real.logb Z d)/3):=by
      rw [←Real.rpow_add hz,←Real.rpow_add hz]
      ring
    _≤_:=Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)
