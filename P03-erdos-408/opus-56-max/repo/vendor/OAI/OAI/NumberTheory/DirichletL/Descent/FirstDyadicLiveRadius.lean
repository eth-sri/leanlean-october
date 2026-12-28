module

public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicCell
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLivePartition

public section

namespace OAI.SevenEighths.InverseMoment

open FirstPassCubeLabels SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[DecidableEq ι]

variable (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]

include hp in
theorem first_dyadic_original_cap (pool)(Q:Finset (ι→₀ℕ))
    (Z M r ell V eta tau Fmax:ℝ)(hZ:1<Z)(hbin:2≤Z^eta)(hM:0≤M)
    (hF:r+3*ell+V≤Fmax)
    (hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤Z^(ell+eta)):
    ∀x∈firstOriginalOuter pool Q,firstDyadicRadius p x.1 x.2.1 x.2.2 Z M r ell V eta tau≤Z^(2*Fmax+15*eta+tau) :=by
  intro x hx
  have hm:=(mem_firstOriginalOuter pool Q x).mp hx
  have hb:=reopenedCubeFamily_cube_norms p Q _ hQ x.1 hm.1
  have hz := zero_lt_one.trans hZ
  have hC:=first_dyadic_bounds Z eta (primeProductNorm p x.2.1) hZ hbin (primeProductNorm_ge_one p hp x.2.1)
  have hj:=first_dyadic_bounds Z eta (‖eisEmbedding (jLabel p x.1.support
    (fun i=>x.1.leftExponent i+x.1.rightExponent i) x.1.leftBit x.1.rightBit)‖^2) hZ hbin
    (EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ (primeProduct_ne_zero p hp _ _))
  have hs:=cube_whole_support_dyad p hp x.1 (Z^(ell+eta)) (Real.rpow_nonneg hz.le _) hb.1 hb.2
  have hde:= (Real.rpow_le_rpow_left_iff hZ).mp ((first_dyadic_bounds Z eta (primeProductNorm p x.2.2) hZ hbin (primeProductNorm_ge_one p hp x.2.2)).2.1.trans (show primeProductNorm p x.2.2≤Z^(firstDyadicExponent Z (primeProductNorm p x.2.1)+2*ell+3*eta) by
      calc
        _≤_:=
          primeProductNorm_mono p hp (Finset.mem_powerset.mp hm.2.2)
        _≤_:=
          (primeProductNorm_union_le_mul p hp _ _).trans
            (mul_le_mul_of_nonneg_left (primeProductNorm_mono p hp (Finset.filter_subset _ _)) (primeProductNorm_pos p hp _).le)
        _≤_:=
          mul_le_mul hC.2.2 hs (primeProductNorm_pos p hp _).le (Real.rpow_nonneg hz.le _)
        _=_:=by
          rw [←Real.rpow_natCast,←Real.rpow_mul hz.le,←Real.rpow_add hz]
          ring))
  unfold firstDyadicRadius firstPhysicalHeight
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  linarith
