module

public import OAI.NumberTheory.DirichletL.GaussSum.MellinSupport
public import OAI.NumberTheory.DirichletL.GaussSum.FiniteTranslations

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped Classical

section

open CubicJacobiGlobal

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def lowRamifiedTransform (F:Eis→ℂ) (h:Eis) :ℂ :=
  3*F (9*h)+∑u:Eisˣ,∑k:Fin 5,ramifiedRawWeight h u k.val*
    F (h*(9*(u.val*lambda^(k.val+2))))

lemma principalArithmeticResidue_low (a r:Fin 3) (n:Eis) (hn:lambda^2∣n-1) :
    principalArithmeticResidue (lowRamifiedFrequency a r*n)=
      (∑u:Eisˣ,∑k:Fin 5,ramifiedRawWeight (lowRamifiedFrequency a r*n) u k.val*
        unramifiedGaussResidue (lowRamifiedFrequency a r*n *(9*(u.val*lambda^(k.val+2)))))/
          ((9*Real.sqrt 3/2:ℝ):ℂ) := by
  let h:=lowRamifiedFrequency a r*n
  have hh:h≠0:=mul_ne_zero (lowRamifiedFrequency_ne_zero a r) (primary_ne_zero n hn)
  let N:=max (ramifiedFrequencyBound h+1) 5
  rw [principalArithmeticResidue_eq_sum h hh N (le_max_left _ _)]
  apply congrArg (fun z:ℂ=>z/(9*Real.sqrt 3/2:ℝ))
  apply Finset.sum_congr rfl
  intro u hu
  change ∑k∈Finset.range N,principalResidueTerm h u k =
    ∑k:Fin 5,principalResidueTerm h u k.val
  rw [Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
  intro k hk hk5
  simp only [principalResidueTerm,h,lowRamifiedFrequency_primary_vanish a r n hn u k
        (by grind),mul_zero,zero_mul]

lemma sourceRayPhase_of_three_dvd (h:Eis) (hh: 3 ∣h) :
    ShortDraftTrace.breveE (cuspFrequency h)=1 := by
  obtain ⟨z,rfl⟩:=hh
  rw [show cuspFrequency (3*z)=eisEmbedding z/eisLam by
      simp only [cuspFrequency,map_mul,map_ofNat]
      ring]
  exact breveE_embedding_div_traceLambda z

section
variable (a r : Fin 3)

lemma lowRamifiedFrequency_three_dvd : 3 ∣lowRamifiedFrequency a r := by
  simpa only [lowRamifiedFrequency,←ramifiedOmegaUnit_val,←Units.val_pow_eq_pow_val] using
    ramifiedElement_level (ramifiedOmegaUnit^a.val) (r.val+2) (by omega)

theorem lowRamifiedTransform_actual (n) (hn:lambda^2∣n-1) :
    lowRamifiedTransform unramifiedGaussResidue (lowRamifiedFrequency a r*n)=
      4* (9*Real.sqrt 3/2:ℝ) *sourceArithmeticResidue (lowRamifiedFrequency a r*n) := by
  rw [sourceArithmeticResidue,ite_eq_left (sourceRayPhase_of_three_dvd _
    (dvd_mul_of_dvd_left (lowRamifiedFrequency_three_dvd a r) n)),
    principalArithmeticResidue_low a r n hn]
  unfold lowRamifiedTransform
  field_simp [show 9*Real.sqrt 3/2 ≠0 by simp]
  ; ring

end

lemma lowRamifiedTransform_sub (F G) (h:Eis) :
    lowRamifiedTransform (fun x=>F x-G x) h=
      lowRamifiedTransform F h-lowRamifiedTransform G h := by
  simp only [lowRamifiedTransform,mul_sub,Finset.sum_sub_distrib]
  ring

lemma ramifiedRawWeight_frequency_cube (h p:Eis) (hp:lambda^2∣p-1) (u) (k) :
    ramifiedRawWeight (h*p^3) u k=ramifiedRawWeight h u k := by
  rw [ramifiedRawWeight,ramifiedRawWeight,arithmeticResidueSum_frequency_cube h _ p
    (ramifiedElement_ne_zero u (k+2)) (ramifiedElement_level u (k+2) (by omega)) hp
    (ramified_primary_coprime u (k+2) p hp).of_mul_left_right]

lemma lowRamifiedTransform_cube_comp (F) (h p:Eis) (hp:lambda^2∣p-1) :
    lowRamifiedTransform (fun x=>F (x*p^3)) h=lowRamifiedTransform F (h*p^3) := by
  simp only [lowRamifiedTransform,ramifiedRawWeight_frequency_cube h p hp]
  have he:9*h*p^3=9*(h*p^3):=by ring
  grind

theorem lowRamifiedTransform_cube_difference (p) (hp:Prime p) (hpp:lambda^2∣p-1)
    (a r) (n) (hn:lambda^2∣n-1) :
    lowRamifiedTransform (fun x=>unramifiedGaussResidue (x*p^3)-unramifiedGaussResidue x)
      (lowRamifiedFrequency a r*n)=0 := by
  rw [lowRamifiedTransform_sub,lowRamifiedTransform_cube_comp _ _ p hpp, mul_assoc,lowRamifiedTransform_actual a r _ (primary_mul n (p^3) hn (primary_pow_congruence p hpp 3)),
    lowRamifiedTransform_actual a r n hn, ←mul_assoc,sourceArithmeticResidue_prime_cube p hp hpp _
    (mul_ne_zero (lowRamifiedFrequency_ne_zero a r) (primary_ne_zero n hn)),sub_self]

end

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

section
variable (F : Eis→ℂ) (hneg : ∀x,F (-x)=F x) (hpow : ∀x m,F (x*lambda^m)=F (x*lambda^(m%3))) (n : Eis)
include hneg hpow

lemma ramifiedFunction_reduce (u:Eisˣ) (m) :
    ∃j k:Fin 3,F (n*((u:Eis)*lambda^m))=F (n*omega^j.val*lambda^k.val) := by
  obtain ⟨j,hj|hj⟩:=unit_eq_sign_omega u
  · refine ⟨j,⟨m%3,Nat.mod_lt _ (by decide)⟩,?_⟩
    grind
  · refine ⟨j,⟨m%3,Nat.mod_lt _ (by decide)⟩,?_⟩
    grind

lemma ramifiedFunction_family_bound (M)
    (hM:∀j k:Fin 3,‖F (n*omega^j.val*lambda^k.val)‖≤M) (u:Eisˣ) (m) :
    ‖F (n*((u:Eis)*lambda^m))‖≤M := by
  obtain ⟨j,k,hjk⟩:=ramifiedFunction_reduce F hneg hpow n u m
  grind

end

lemma ramifiedNine_eq : 9 =omega*lambda^4 := by
  have hw:omega^2=-omega-1:=by linear_combination ramified_omega_relation
  have hl:lambda^2=-3*omega:=by
    change (omega-1)^2=-3*omega
    linear_combination hw
  grind

lemma lowRamified_inner_family (a r) (n) (u) (k) :
    lowRamifiedFrequency a r*n *(9*(u.val*lambda^(k+2)))=
      n*(↑(ramifiedOmegaUnit^(a.val+1)*u) *lambda^(r.val+k+8)) := by
  simp only [lowRamifiedFrequency,ramifiedNine_eq,Units.val_mul,Units.val_pow_eq_pow_val,
    ramifiedOmegaUnit_val]
  grind

lemma lowRamifiedLeading (F:Eis→ℂ)
    (hpow:∀x m,F (x*lambda^m)=F (x*lambda^(m%3))) (n:Eis) (j k:Fin 3) :
    F (9*(lowRamifiedFrequency ⟨(j.val+2)%3,Nat.mod_lt _ (by decide)⟩ k*n))=
      F (n*omega^j.val*lambda^k.val) := by
  have ho:omega^((j.val+2)%3+1)=omega^j.val:=by
    fin_cases j <;> norm_num [omega_primitive.pow_eq_one]
  have he:9*(lowRamifiedFrequency ⟨(j.val+2)%3,Nat.mod_lt _ (by decide)⟩ k*n)=
      (n*omega^j.val)*lambda^(k.val+6):=by
    simp only [lowRamifiedFrequency,ramifiedNine_eq]
    grind
  grind

lemma lowRamified_remainder_bound (F:Eis→ℂ) (hneg:∀x,F (-x)=F x)
    (hpow:∀x m,F (x*lambda^m)=F (x*lambda^(m%3))) (n:Eis) (hn:lambda^2∣n-1)
    (M:ℝ) (hM0:0≤M) (hM:∀j k:Fin 3,‖F (n*omega^j.val*lambda^k.val)‖≤M)
    (a r:Fin 3) :
    ‖∑u:Eisˣ,∑k:Fin 5,ramifiedRawWeight (lowRamifiedFrequency a r*n) u k.val*
      F (lowRamifiedFrequency a r*n *(9*(u.val*lambda^(k.val+2))))‖≤ 5/3 *M := by
  calc
    _≤_:=by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u hu=>norm_sum_le _ _))
    _≤∑u:Eisˣ,∑k:Fin 5,‖ramifiedRawWeight (lowRamifiedFrequency a r*n) u k.val‖*M:=by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,lowRamified_inner_family]
      exact mul_le_mul_of_nonneg_left (ramifiedFunction_family_bound F hneg hpow n M hM _ _) (norm_nonneg _)
    _=(∑u:Eisˣ,∑k:Fin 5,‖ramifiedRawWeight (lowRamifiedFrequency a r*n) u k.val‖)*M:=by
      simp only [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (lowRamifiedRawWeight_sum a r n hn) hM0

theorem lowRamifiedTransform_injective (F) (hneg:∀x,F (-x)=F x)
    (hpow:∀x m,F (x*lambda^m)=F (x*lambda^(m%3))) (n) (hn:lambda^2∣n-1)
    (hz:∀a r,lowRamifiedTransform F (lowRamifiedFrequency a r*n)=0) :
    ∀j k:Fin 3,F (n*omega^j.val*lambda^k.val)=0 := by
  obtain ⟨i,hi,himax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 3×Fin 3))
    (fun i=>‖F (n*omega^i.1.val*lambda^i.2.val)‖) Finset.univ_nonempty
  let M:=‖F (n*omega^i.1.val*lambda^i.2.val)‖
  have hM:∀j k:Fin 3,‖F (n*omega^j.val*lambda^k.val)‖≤M:=by
    intro j k
    exact himax (j,k) (Finset.mem_univ _)
  let a:Fin 3:=⟨(i.1.val+2)%3,Nat.mod_lt _ (by decide)⟩
  have he:=hz a i.2
  unfold lowRamifiedTransform at he
  rw [lowRamifiedLeading F hpow n i.1 i.2] at he
  have hnorm:3*M≤ 5/3 *M:=by
    have hh:=congrArg norm (show 3*F (n*omega^i.1.val*lambda^i.2.val)= - ∑u:Eisˣ,∑k:Fin 5,ramifiedRawWeight (lowRamifiedFrequency a i.2*n) u k.val* F _ by linear_combination he)
    rw [norm_mul,Complex.norm_ofNat,norm_neg] at hh
    exact hh.le.trans (lowRamified_remainder_bound F hneg hpow n hn M (norm_nonneg _) hM a i.2)
  intro j k
  exact norm_eq_zero.mp (le_antisymm (show M=0 by
      have hm0:0≤M:=norm_nonneg _
      nlinarith ▸ hM j k) (norm_nonneg _))

section

open CompletedGauss

lemma exists_primary_unit_lambda_factor (h:Eis) (hh:h≠0) :
    ∃n:Eis,∃u:Eisˣ,∃m:ℕ,lambda^2∣n-1 ∧ h=n*(u *lambda^m) := by
  obtain ⟨⟨m,J⟩,hm⟩:=lambdaFactorMap_bijective.2
    ⟨Ideal.span {h},Ideal.span_singleton_eq_bot.not.mpr hh⟩
  obtain ⟨u,hu⟩:=Ideal.span_singleton_eq_span_singleton.mp (show Ideal.span {lambda^m*primaryGenerator J.val}=Ideal.span {h} by rw [lambdaFactor_generator_span,show ramifiedIdeal^m*J.val=Ideal.span {h} from congrArg Subtype.val hm])
  refine ⟨primaryGenerator J.val,u,m,(primaryGenerator_spec J.val J.property).2,?_⟩
  linear_combination -hu

theorem unramifiedGaussResidue_prime_cube (p) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:Eis) :
    unramifiedGaussResidue (h*p^3)=unramifiedGaussResidue h := by
  by_cases hh:h=0
  · grind
  obtain ⟨n,u,m,hn,hfactor⟩:=exists_primary_unit_lambda_factor h hh
  let F:Eis→ℂ:=fun x=>unramifiedGaussResidue (x*p^3)-unramifiedGaussResidue x
  have hneg:∀x,F (-x)=F x:=by
    intro x
    dsimp only [F]
    rw [neg_mul,unramifiedGaussResidue_neg,unramifiedGaussResidue_neg]
  have hpow:∀x k,F (x*lambda^k)=F (x*lambda^(k%3)):=by
    intro x k
    exact congrArg₂ (fun a b=>a-b) (by
        rw [show x*lambda^k *p^3= x*p^3 *lambda^k by ring,
          show x*lambda^(k%3) *p^3= x*p^3 *lambda^(k%3) by ring]
        exact unramifiedGaussResidue_lambda_pow (x*p^3) k) (unramifiedGaussResidue_lambda_pow x k)
  have hz:∀j k:Fin 3,F _=0:=
    lowRamifiedTransform_injective F hneg hpow n hn
      (fun a r=>lowRamifiedTransform_cube_difference p hp hpp a r n hn)
  obtain ⟨j,k,hjk⟩:=ramifiedFunction_reduce F hneg hpow n u m
  grind

end

section
variable (p : Eis) (hp : Prime p) (hprimary : lambda^2∣p-1) (h : Eis)
include hp hprimary

lemma unramifiedGaussResidue_prime_pow_mod (_hh:h≠0) (n) :
    unramifiedGaussResidue (h*p^n)=unramifiedGaussResidue (h*p^(n%3)) := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n<3
    · grind
    · have he:h*p^n= h*p^(n-3) *p^3:=by rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
      grind [unramifiedGaussResidue_prime_cube]

section
variable (hph : ¬p∣h)
include hph

theorem unramifiedGaussResidue_prime_square :
    unramifiedGaussResidue (h*p^2)=0 := by
  have he:=unramifiedGaussResidue_square_cube p hp hprimary h hph
  rw [show h*p^5= h*p^2 *p^3 by ring,
    unramifiedGaussResidue_prime_cube p hp hprimary _] at he
  have hq:(Ideal.absNorm (Ideal.span {p}):ℂ)≠0:=Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))
  grind

theorem unramifiedGaussResidue_prime_factor :
    unramifiedGaussResidue (h*p)=
      Ideal.absNorm (Ideal.span {p}) ^(-(2/3:ℂ))*
        primeCubicGauss p hp hprimary 2 h*unramifiedGaussResidue h := by
  have hh:h≠0:=fun he=>hph (he▸dvd_zero p)
  have hrec:=unramifiedGaussResidue_prime_recurrence p hp hprimary h hph
  rw [unramifiedGaussResidue_prime_cube p hp hprimary h] at hrec
  have hrel:(Ideal.absNorm (Ideal.span {p}):ℂ)^(-(4/3:ℂ))*
      primeCubicGauss p hp hprimary 1 h*unramifiedGaussResidue (h*p)=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*unramifiedGaussResidue h:=by
    linear_combination hrec
  have hG:=primeCubicGauss_one_mul_two p hp hprimary h hph
  let q:ℂ:=(Ideal.absNorm (Ideal.span {p}):ℂ)
  have hq:q≠0:=Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))
  have hpower:q^(-(2/3:ℂ))*q^(-(4/3:ℂ))*q^2=1:=by
    rw [←Complex.cpow_add _ _ hq,←Complex.cpow_natCast q 2,
      ←Complex.cpow_add _ _ hq]
    norm_num
  calc
    _=
        q^(-(2/3:ℂ))*q^(-(4/3:ℂ))*q^2 *unramifiedGaussResidue (h*p):=by grind
    _=q^(-(2/3:ℂ))*q*primeCubicGauss p hp hprimary 2 h*
        (q^(-(4/3:ℂ))*primeCubicGauss p hp hprimary 1 h*unramifiedGaussResidue (h*p)):=by
      grind
    _=q^(-(2/3:ℂ))*q*primeCubicGauss p hp hprimary 2 h*(q⁻¹*unramifiedGaussResidue h):=by grind
    _=_:=by
      grind

theorem unramifiedGaussResidue_prime_power_table (n) :
    unramifiedGaussResidue (h*p^n)=
      if n%3=0 then unramifiedGaussResidue h
      else if n%3=1 then
        Ideal.absNorm (Ideal.span {p}) ^(-(2/3:ℂ))*
          primeCubicGauss p hp hprimary 2 h*unramifiedGaussResidue h
      else 0 := by
  rw [unramifiedGaussResidue_prime_pow_mod p hp hprimary h (fun he=>hph (he▸dvd_zero p)) n]
  split_ifs with h0 h1
  · simp only [h0,pow_zero,mul_one]
  · simp only [h1,pow_one]
    exact unramifiedGaussResidue_prime_factor p hp hprimary h hph
  grind [unramifiedGaussResidue_prime_square]

end

end

section

section

open CompletedGauss

def thetaFrequencyScale  := 1/(3 *eisLam)

def thetaBesselScale  := ‖thetaFrequencyScale‖

def thetaDerivativeScalar  :=
  -2*Real.pi*Complex.I *star thetaFrequencyScale*infinityCoefficientScalar

lemma thetaFrequencyScale_ne_zero : thetaFrequencyScale≠0 := one_div_ne_zero (mul_ne_zero (by norm_num) eisLam_ne_zero)

lemma thetaBesselScale_pos : 0<thetaBesselScale := norm_pos_iff.mpr thetaFrequencyScale_ne_zero

lemma thetaBesselScale_eq : thetaBesselScale=1/Real.sqrt 27 := by
  have hl : ‖eisLam‖^2=3 := by
    have h := congrArg norm TraceLambdaPhase.eisLam_sq
    norm_num only [norm_pow,norm_neg,Complex.norm_ofNat] at h
    exact h
  rw [thetaBesselScale,thetaFrequencyScale,norm_div,norm_one,show ‖3*eisLam‖=Real.sqrt 27 by
      rw [norm_mul,Complex.norm_ofNat]
      nlinarith [Real.sq_sqrt (show 0≤27 by norm_num),
        Real.sqrt_nonneg 27,norm_nonneg eisLam]]

lemma thetaDerivativeScalar_ne_zero : thetaDerivativeScalar≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (star_ne_zero.mpr thetaFrequencyScale_ne_zero)) infinityCoefficientScalar_ne_zero

lemma cuspFrequency_eq_thetaFrequencyScale (h : Eis) :
    cuspFrequency h=thetaFrequencyScale*eisEmbedding h := by
  unfold cuspFrequency thetaFrequencyScale
  ring

lemma completedCoefficient_mul_length (Ψ) (I J)
    (hI : primaryGenerator I.val≠0) (hJ : primaryGenerator J.val≠0)
    (hsq : Squarefree I.val) :
    completedMellinCoefficient Ψ (I,J)* completedMellinLength (I,J) =
      star (eisEmbedding (primaryGenerator I.val* primaryGenerator J.val ^3))*
        ‖eisEmbedding (primaryGenerator J.val)‖ *gaussTwo I.val hI*
        Ψ (primaryGenerator I.val)* Ψ (primaryGenerator J.val) ^3 := by
  have hi0 : (‖eisEmbedding (primaryGenerator I.val)‖:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hI))
  have hj0 : (‖eisEmbedding (primaryGenerator J.val)‖:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hJ))
  rw [completedMellinCoefficient,columnWeight_eq Ψ I.val hsq hI, show cubeWeight Ψ J.val=star (FiniteGaussPhase.angularFactor (primaryGenerator J.val))^3*
    Ψ _^3/ Ideal.absNorm J.val from rfl]
  simp only [FiniteGaussPhase.angularFactor,completedMellinLength,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    ←primaryGenerator_norm I.val hI,show Ideal.absNorm I.val =(‖eisEmbedding (primaryGenerator I.val)‖:ℂ)^2 by exact_mod_cast (primaryGenerator_norm_sq I.val hI).symm,show Ideal.absNorm J.val =(‖eisEmbedding (primaryGenerator J.val)‖:ℂ)^2 by exact_mod_cast (primaryGenerator_norm_sq J.val hJ).symm,map_mul,map_pow,star_mul,star_pow,
    Complex.star_def,map_div₀,Complex.conj_ofReal]
  grind

lemma thetaPair_frequency_norm (I J)
    (hI : primaryGenerator I.val≠0) (hJ : primaryGenerator J.val≠0) :
    ‖cuspFrequency (primaryGenerator I.val* primaryGenerator J.val ^3)‖=
      thetaBesselScale*Real.sqrt (completedMellinLength (I,J)) := by
  rw [cuspFrequency_eq_thetaFrequencyScale,norm_mul,map_mul,map_pow,norm_mul,norm_pow, show completedMellinLength (I,J)= (‖eisEmbedding (primaryGenerator I.val)‖*‖eisEmbedding (primaryGenerator J.val)‖^3)^2 by
      rw [completedMellinLength,←primaryGenerator_norm_sq I.val hI,←primaryGenerator_norm_sq J.val hJ]
      ring,Real.sqrt_sq (by positivity)]
  rfl

lemma thetaPair_derivative_coefficient (Ψ) (I J)
    (hI : primaryGenerator I.val≠0) (hJ : primaryGenerator J.val≠0)
    (hsq : Squarefree I.val) :
    -2*Real.pi*Complex.I*star (cuspFrequency (primaryGenerator I.val* primaryGenerator J.val ^3)) *
      fixedThetaTwist Ψ (primaryGenerator I.val* primaryGenerator J.val ^3)*
        star (sourceResidualFourierCoefficient (primaryGenerator I.val* primaryGenerator J.val ^3))=
      thetaDerivativeScalar*(completedMellinCoefficient Ψ (I,J)* completedMellinLength (I,J)) := by
  have he' := congrArg (fun z=>infinityCoefficientScalar*z) (fixedThetaTwist_infinity_coefficient Ψ I.val J.val hI hJ hsq)
  simp only [←mul_assoc,mul_inv_cancel₀ infinityCoefficientScalar_ne_zero,one_mul] at he'
  rw [completedCoefficient_mul_length Ψ I J hI hJ hsq,cuspFrequency_eq_thetaFrequencyScale,star_mul]
  unfold thetaDerivativeScalar
  grind

end

open CompletedGauss

variable (Ψ : Eis→*ℂ)

def thetaTwistedSource (c : Eis) (hc : c≠0)
    [Fintype (Eis⧸Ideal.span {c})] (v : ℝ) (hv : 0<v) (z)  :=
  traceTwistedConjugateSource c hc (fixedThetaQuotient Ψ c) v hv z

theorem thetaTwistedSource_wirtingerBar_eq_completedBesselProfile (Q) (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c) (hc : c≠0) [Fintype (Eis⧸Ideal.span {c})]
    (hcQ : Ideal.span {c}≤Ideal.span { 9 }*Q) (v) (hv : 0<v) :
    horizontalWirtingerBar (thetaTwistedSource Ψ c hc v hv) 0=
      thetaDerivativeScalar*completedBesselProfile Ψ thetaBesselScale v := by
  change horizontalWirtingerBar (traceTwistedConjugateSource c hc (fixedThetaQuotient Ψ c) v hv) 0 = _
  rw [traceTwistedConjugateSource_wirtingerBar_zero]
  simp only [fixedThetaQuotient_mk Ψ Q hΨ c hcQ]
  let w : Eis→ℂ := fun h=> -2*Real.pi*Complex.I*star (cuspFrequency h) *
    fixedThetaTwist Ψ h*v*schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)
  calc
    _ = _ := by
      grind
    _ = _ :=
      sourceFourier_tsum_primary_pairs w (by
          intro h hwh
          by_contra hh
          exact hwh (by simp only [w,fixedThetaTwist_not_primary Ψ h hh,mul_zero,zero_mul]))
    _ = _ := by
      rw [completedBesselProfile_primary_pairs,←tsum_mul_left]
      apply tsum_congr
      intro p
      let ip := primaryCubePairToMellinIndex p
      have he := thetaPair_derivative_coefficient Ψ ip.1 ip.2 p.1.property.2 p.2.property p.1.property.1
      have hn := thetaPair_frequency_norm ip.1 ip.2 p.1.property.2 p.2.property
      change -2*Real.pi*Complex.I*star (cuspFrequency (primaryGenerator ip.1.val* primaryGenerator ip.2.val ^3)) *
          fixedThetaTwist Ψ (primaryGenerator ip.1.val* primaryGenerator ip.2.val ^3)*v*
          schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency (primaryGenerator ip.1.val* primaryGenerator ip.2.val ^3)‖*v)*
          star (sourceResidualFourierCoefficient (primaryGenerator ip.1.val* primaryGenerator ip.2.val ^3)) =
        thetaDerivativeScalar*(completedMellinCoefficient Ψ ip* completedMellinLength ip *v*
          schlafliBesselK (1/3) (4*Real.pi*thetaBesselScale*Real.sqrt (completedMellinLength ip)*v))
      grind

end

open CompletedGauss

section
variable {ι : Type*} [Fintype ι]

lemma horizontalWirtingerBar_finite_sum
    (f : ι→ℂ→ℂ) (weight : ι→ℂ) (z : ℂ)
    (h1 : ∀i,DifferentiableAt ℝ (fun t:ℝ=>f i (z+(t:ℂ))) 0)
    (hI : ∀i,DifferentiableAt ℝ (fun t:ℝ=>f i (z+(t:ℂ)*Complex.I)) 0) :
    horizontalWirtingerBar (fun w=>∑i,weight i*f i w) z=
      ∑i,weight i*horizontalWirtingerBar (f i) z := by
  unfold horizontalWirtingerBar
  rw [deriv_fun_sum (fun i hi=>(h1 i).const_mul (weight i)),
    deriv_fun_sum (fun i hi=>(hI i).const_mul (weight i))]
  simp only [deriv_const_mul_field,Finset.mul_sum,←Finset.sum_add_distrib]
  grind

lemma finiteConjugateSource_wirtingerBar_sum
    (shift weight : ι→ℂ) (v) (hv : 0<v) :
    horizontalWirtingerBar (finiteConjugateSource shift weight v hv) 0=
      ∑i,weight i*cuspBarProfile cubicSourceConjugateFunction (shift i) v := by
  have hd (i : ι) (direction : ℂ) : DifferentiableAt ℝ
      (fun t:ℝ=>cubicSourceConjugateFunction (upperPoint ((t:ℂ)*direction +shift i) v hv)) 0 := by
    have he : (fun t:ℝ=>cubicSourceConjugateFunction (upperPoint ((t:ℂ)*direction +shift i) v hv))=
        fun t:ℝ=>star (sourceBesselCoefficients.fullFunction (3*Real.pi *constantArithmeticResidue)
          (upperPoint (shift i+(t:ℂ)*direction) v hv)) := by
      funext t
      simp only [cubicSourceConjugateFunction,cubicSourceResidualFunction_eq_bessel,sourceBesselFunction,add_comm]
    rw [he]
    exact (sourceBesselCoefficients.fullFunction_horizontal_hasDerivAt _ v hv (shift i) direction 0).differentiableAt.star
  rw [show finiteConjugateSource shift weight v hv=
    fun w=>∑i,weight i*cubicSourceConjugateFunction (upperPoint (w+shift i) v hv) from rfl, horizontalWirtingerBar_finite_sum _ weight 0
    (fun i=>by simpa  using hd i 1)
    (fun i=>by simpa  using hd i Complex.I)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [cuspBarProfile_positive _ _ _ hv]
  apply congrArg (fun z => weight i * z)
  exact horizontalWirtingerBar_translate (fun z=>cubicSourceConjugateFunction (upperPoint z v hv)) (shift i)

end

variable (Ψ : Eis→*ℂ)

def thetaTwistedCuspProfile (c : Eis) (hc : c≠0)
    [Fintype (Eis⧸Ideal.span {c})] (v)  :=
  ∑h:Eis⧸Ideal.span {c},finiteAdditiveFourierCoeff (quotientTrace c hc)
    (fixedThetaQuotient Ψ c) h*cuspBarProfile cubicSourceConjugateFunction (thetaFourierTranslation c h) v

theorem thetaTwistedCuspProfile_eq_completedBesselProfile (Q) (hΨ : CanonicalCoefficientClass.FactorsModulo Q Ψ)
    (c) (hc : c≠0) [Fintype (Eis⧸Ideal.span {c})]
    (hcQ : Ideal.span {c}≤Ideal.span { 9 }*Q) (v) (hv : 0<v) :
    thetaTwistedCuspProfile Ψ c hc v=thetaDerivativeScalar*completedBesselProfile Ψ thetaBesselScale v := by
  rw [←thetaTwistedSource_wirtingerBar_eq_completedBesselProfile Ψ Q hΨ c hc hcQ v hv]
  exact (finiteConjugateSource_wirtingerBar_sum _
    _ v hv).symm
