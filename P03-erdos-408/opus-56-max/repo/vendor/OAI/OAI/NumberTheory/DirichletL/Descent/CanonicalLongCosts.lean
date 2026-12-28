module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalCompleteState
public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongGeometry

public section

namespace OAI.SevenEighths.InverseMoment

theorem actual_long_uniform_parent_cost (Z ell N V L epsilon Ccoef C A loss)
    (hZ:1≤Z)(hell:ell≤L)(heps:0≤epsilon)(hC:0≤C)(hA:0≤A):
    C*(Ccoef*(Real.exp 1*Z^ell)^epsilon)^2*(1+A)*Z^(N-3*ell +3*ell+V+loss)≤
      C*Ccoef^2*Real.exp (2*epsilon) *(1+A)*Z^(N+V+loss+2*L*epsilon) := by
  have hz := zero_lt_one.trans_le hZ
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show (Ccoef*(Real.exp 1*Z^ell)^epsilon)^2≤ Ccoef^2*Real.exp (2*epsilon)*Z^(2*L*epsilon) by
            have hz := zero_lt_one.trans_le hZ
            rw [show (Ccoef*(Real.exp 1*Z^ell)^epsilon)^2= Ccoef^2*Real.exp (2*epsilon)*Z^(2*ell*epsilon) by
                rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hz.le _),show Real.exp 1 ^epsilon=Real.exp epsilon by simp,
                  ←Real.rpow_mul hz.le,mul_pow,mul_pow,show Real.exp epsilon ^2=Real.exp (2*epsilon) by
                      rw [←Real.exp_nat_mul]
                      norm_num,
                  ←Real.rpow_mul_natCast hz.le]
                ring_nf]
            gcongr) hC) (by linarith:0≤1+A))
        (Real.rpow_nonneg hz.le (N-3*ell +3*ell+V+loss))).trans_eq
  have hpow:Z^(2*L*epsilon)*Z^(N-3*ell +3*ell+V+loss)=Z^(N+V+loss+2*L*epsilon):=by
    rw [←Real.rpow_add hz];ring
  grind
