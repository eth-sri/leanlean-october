module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalSymmetry
public import OAI.NumberTheory.DirichletL.Moments.SecondExceptionalKernel
public import OAI.NumberTheory.DirichletL.Moments.SecondDivisorSupport
public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalLedger
public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalLedger

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalPhysicalSaving
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentSecondPhysicalLedger
open CenteredMomentCanonicalFirst
universe u
variable {ι:Type u}[Fintype ι][DecidableEq ι]

lemma forcingNorm_ge_one (C D:HeckeIdeal)(hC:Supported C)(U:Finset <| CommonIndex C D) :
    1≤forcingNorm C D U := by
  have hf:0<forcingNorm C D U:=common_product_pos C D hC _
  unfold forcingNorm at hf ⊢
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| by exact_mod_cast ne_of_gt hf

lemma column_cap_ledger (c d r:ℝ)(hc:0≤c)(hd:0≤d) :
    2*max r 0/3≤(c+d)/3+max (r-min c d) 0 := by
  grind

end OAI.SevenEighths.CenteredMomentSecondExceptionalPhysicalSaving

namespace OAI.SevenEighths.CenteredMomentSecondExceptionalCommonSaving
open CenteredMomentSecondExceptionalPhysicalSaving

lemma common_weight_bound (Z c d θ B ε δ r:ℝ)(hZ:1<Z)(hc:1≤c)(hd:1≤d)
    (hθ:0≤θ)(hC:c≤Z^B)(hD:d≤Z^B):
    Z^(2*ε+δ-max (r-min (Real.logb Z c) (Real.logb Z d)) 0)*(c*d)^θ*
      Z^(-(Real.logb Z c+Real.logb Z d)/3)≤
        Z^(2*ε+δ+2*B*θ-2*max r 0/3):=by
  have hz :=zero_lt_one.trans hZ
  have hpow:(c*d)^θ≤Z^(2*B*θ):=le_of_le_of_eq (Real.rpow_le_rpow (mul_nonneg (zero_le_one.trans hc) <| zero_le_one.trans hd)
        (mul_le_mul hC hD (zero_le_one.trans hd) <| Real.rpow_nonneg hz.le _) hθ) <| by
        rw [←Real.rpow_add hz,←Real.rpow_mul hz.le]
        congr 1;ring
  have hl:=column_cap_ledger (Real.logb Z c) (Real.logb Z d) r
    (Real.logb_nonneg hZ hc) <| Real.logb_nonneg hZ hd
  calc
    _≤Z^(2*ε+δ-max (r-min (Real.logb Z c) (Real.logb Z d)) 0)*Z^(2*B*θ)*
      Z^(-(Real.logb Z c+Real.logb Z d)/3):=by gcongr
    _=Z^(2*ε+δ-max (r-min (Real.logb Z c) (Real.logb Z d)) 0+2*B*θ-
      (Real.logb Z c+Real.logb Z d)/3):=by
      rw [←Real.rpow_add hz,←Real.rpow_add hz]
      congr 1;ring
    _≤_:=Real.rpow_le_rpow_of_exponent_le hZ.le <| by linarith

end OAI.SevenEighths.CenteredMomentSecondExceptionalCommonSaving
