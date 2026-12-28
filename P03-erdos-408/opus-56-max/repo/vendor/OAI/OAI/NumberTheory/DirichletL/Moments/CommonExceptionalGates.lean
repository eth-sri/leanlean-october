module

public import OAI.NumberTheory.DirichletL.Moments.CommonLinearSource
public import OAI.NumberTheory.DirichletL.Moments.FixedRowMask

public section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalGates

open ConcretePrimeRowBridge CenteredMomentCommonRadialData CenteredMomentCommonAllocationSum CenteredMomentSecondHeightFamily

local notation "O" => HeckeFamily.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι) (C : Ideal O)

omit [DecidableEq ι] in
theorem extracted_lower(hC:C≠0)(B:actualAllocations s.pools C)
    (j)(Z r X)(hZ:1<Z)(hX:Z^r≤X):
    Z^(r-Real.logb Z (Ideal.absNorm C:ℝ))≤X/Ideal.absNorm (B.val j) :=by
  have hz:=zero_lt_one.trans hZ
  rw [Real.rpow_sub hz,Real.rpow_logb hz hZ.ne' (by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC))]
  exact div_le_div₀ ((Real.rpow_nonneg hz.le r).trans hX) hX (alloc_norm_pos s C B j)
    (by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC))
          (map_dvd Ideal.absNorm ((Finset.dvd_prod_of_mem B.val (Finset.mem_univ j)).trans
              (dvd_of_eq (Finset.mem_filter.mp B.property).2))))

omit [DecidableEq ι] in
theorem common_conductor (R : Ideal O)(B)(z):
    HeckeRowClosure.rowConductorBound (commonData s C R B).η (commonData s C R B).m 1
      ((commonData s C R B).A*z)=
      s.η.modulus.absNorm*(Ideal.span {(fixedBadMask:O)}).absNorm*
        (Ideal.span {(72:O)}).absNorm*(R.absNorm*C.absNorm)*(Ideal.span {z}).absNorm :=by
  simp only [commonData,HeckeRowClosure.rowConductorBound,one_mul,
    ←Ideal.span_singleton_mul_span_singleton,span_idealGenerator,map_mul,Ideal.span_singleton_one,Ideal.absNorm_top,one_pow]
  ring
