module

public import OAI.NumberTheory.DirichletL.Moments.CommonMaskExpansion
public import OAI.NumberTheory.DirichletL.Hecke.DeletionBounds
public import OAI.NumberTheory.DirichletL.Moments.LiveCapacity

public section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionBudget

open CenteredMomentCommonMaskExpansion CenteredMomentReflectionMass CenteredMomentReflectionDeletion UniqueFactorizationMonoid

local notation "O"=>HeckeFamily.O

lemma product_norm_ge_one (D:Finset (Ideal O))(hD:∀I∈D,Prime I):
    (1:ℝ)≤(∏I∈D,I).absNorm:=by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (subset_product_nonzero D hD))

lemma weighted_inverse_sqrt (I)(hI:I≠0)(t:ℝ)(ht:t≤1/2):
    weight I*(I.absNorm:ℝ)^t≤1 :=by
  have hn:(1:ℝ)≤I.absNorm:=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hp:(0:ℝ)<I.absNorm:=zero_lt_one.trans_le hn
  rw [weight,Real.sqrt_eq_rpow,←Real.rpow_neg hp.le,←Real.rpow_add hp]
  exact Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)

variable {α:Type*}

theorem weighted_uniform_mass_subpower (F:Finset α)(b M)(hM:∀i∈F,0≤M i)
    (eps:ℝ)(heps:0<eps):
    ∃C:ℝ,0<C ∧ ∀(R:Finset (Ideal O))(_hR:∀I∈R,Prime I),
      ∀t:ℝ,t≤1/2→
      ∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,
        uniformMajorant R D₁ D₂ J b M*((∏I∈D₂,I).absNorm:ℝ)^t ≤
        C*((∏I∈R,I).absNorm:ℝ)^eps :=by
  obtain ⟨Cc,hCc,hcard⟩:=show ∃C:ℝ,0<C ∧ ∀(R:Finset (Ideal O))(_hR:∀I∈R,Prime I), (R.powerset.card:ℝ)^2≤C*((∏I∈R,I).absNorm:ℝ)^(eps/2) by
      obtain ⟨C,hC,hb⟩:=HeckeDeletionBounds.constant_pow_primeSupport_bound 4 (eps/2) (by norm_num) (by linarith)
      refine ⟨C,hC,?_⟩
      intro R hR
      have hh:=hb (∏I∈R,I) (subset_product_nonzero R hR)
      rw [show IdealMobiusDivisorSum.primeSupport (∏I∈R,I)=R by simp [IdealMobiusDivisorSum.primeSupport,by simpa using normalizedFactors_prod_of_prime (m:=R.val) hR]] at hh
      convert hh using 1
      rw [Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat,←pow_mul, mul_comm R.card 2,pow_mul]
      norm_num
  let delta:=eps/(2*((F.card:ℝ)+1))
  have hd:0<delta:=by positivity
  obtain ⟨Ce,hCe,heuler⟩:=euler_mass_subpower delta hd
  let A:ℝ:=∏i∈F,max 1 (Real.sqrt (max 1 (b i))*M i)
  have hA:0<A:=by positivity
  refine ⟨Cc*A*Ce^F.card,by positivity,?_⟩
  intro R hR t ht
  let N:ℝ:=(∏I∈R,I).absNorm
  have hN:1≤N:=product_norm_ge_one R hR
  have hN0:0<N:=zero_lt_one.trans_le hN
  calc
    _≤_:=
      (show ∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset, uniformMajorant R D₁ D₂ J b M* (∏I∈D₂,I).absNorm ^t ≤ R.powerset.card^2* ∑J∈F.powerset, ∏i∈J, Real.sqrt (max 1 (b i))*M i * ∑I∈R,weight I by
          calc
            _≤∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈F.powerset,
                ∏i∈J, Real.sqrt (max 1 (b i))*M i * ∑I∈R,weight I :=by
              apply Finset.sum_le_sum;intro D₁ hD₁
              apply Finset.sum_le_sum;intro D₂ hD₂
              apply Finset.sum_le_sum;intro J hJ
              have hJF:=Finset.mem_powerset.mp hJ
              have hw₂:=weighted_inverse_sqrt _ (subset_product_nonzero D₂ (fun I hi=>hR I ((Finset.mem_powerset.mp hD₂) hi))) t ht
              unfold uniformMajorant
              calc
                _=_:=by ring
                _≤_:=
                  mul_le_mul_of_nonneg_right
                    ((mul_le_mul (by
                        simpa using weighted_inverse_sqrt _
                          (subset_product_nonzero D₁ (fun I hi=>hR I ((Finset.mem_powerset.mp hD₁) hi))) 0 (by norm_num)) hw₂ (mul_nonneg (weight_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) t))
                      zero_le_one).trans_eq (one_mul 1)) (Finset.prod_nonneg (fun i hi=>mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ((fun i hi=>hM i (hJF hi)) i hi))
                            (Finset.sum_nonneg (fun I _=>weight_nonneg I))))
                _=_:=one_mul _
            _=_:=by simp only [Finset.sum_const,nsmul_eq_mul];ring).trans (mul_le_mul_of_nonneg_left (by
                rw [←Finset.prod_one_add]
                have he:1+∑I∈R,weight I≤∏I∈R,localMass I:=
                  (one_add_sum_weight R).trans (deletion_le_euler R hR)
                have hp (i:α)(hi:i∈F):1+ Real.sqrt (max 1 (b i))*M i * ∑I∈R,weight I ≤
                    max 1 (Real.sqrt (max 1 (b i))*M i)* ∏I∈R,localMass I :=by
                  have h1:=le_max_left 1 (Real.sqrt (max 1 (b i))*M i)
                  have h2:=le_max_right 1 (Real.sqrt (max 1 (b i))*M i)
                  have hs:0≤∑I∈R,weight I:=Finset.sum_nonneg (fun I _=>weight_nonneg I)
                  nlinarith
                calc
                  _≤_:=
                    Finset.prod_le_prod₀ (fun i hi=>add_nonneg zero_le_one
                      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hM i hi))
                        (Finset.sum_nonneg (fun I _=>weight_nonneg I)))) hp
                  _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const]) (sq_nonneg _))
    _≤ Cc*N^(eps/2) *(A*(Ce^F.card*N^(eps/2))):=
      mul_le_mul (hcard R hR) (mul_le_mul_of_nonneg_left (by
          calc
            _≤_:=pow_le_pow_left₀
              (Finset.prod_nonneg (fun I hi=>localMass_nonneg I (hR I hi))) (heuler R hR) _
            _=_:=by rw [mul_pow,←Real.rpow_mul_natCast hN0.le]
            _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by
              rw [div_mul_eq_mul_div]
              apply (div_le_iff₀ (by positivity)).mpr
              nlinarith)) (by positivity)) hA.le)
        (mul_nonneg hA.le (pow_nonneg (Finset.prod_nonneg (fun I hi=>localMass_nonneg I (hR I hi))) _))
        (by positivity)
    _= Cc*A*Ce^F.card *N^eps:=by
      rw [show Cc*N^(eps/2) *(A*(Ce^F.card*N^(eps/2)))=
        Cc*A*Ce^F.card *(N^(eps/2)*N^(eps/2)) by ring,←Real.rpow_add hN0]
      congr 2
      ring
