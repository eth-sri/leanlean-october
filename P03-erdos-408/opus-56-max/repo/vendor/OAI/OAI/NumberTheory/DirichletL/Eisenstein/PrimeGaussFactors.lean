module

public import OAI.NumberTheory.DirichletL.Eisenstein.PrimeRecurrence

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar AddChar Filter Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped Classical

section
variable (p : Eis) (hp : Prime p) (hprimary : lambda^2∣p-1)
include hp hprimary

section
variable (h : Eis)

section
variable (hph : ¬p∣h)
include hph

theorem unramifiedGaussResidue_square_cube :
    unramifiedGaussResidue (h*p^5)=
      (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*unramifiedGaussResidue (h*p^2) := by
  let A:ℂ→ℂ:=fun s=>1+(Ideal.absNorm (Ideal.span {p}):ℂ)^3*
    ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-s))^3
  have hA (s:ℂ):AnalyticAt ℂ A s:=analyticAt_const.add
    (analyticAt_const.mul ((gaussPrimeWeight_analytic p hp s).pow 3))
  have he:=unramifiedGaussResidue_of_initial_relation (h*p^5) (h*p^2) 0 A (fun _=>0)
    (fun s _=>hA s) (fun _ _=>analyticAt_const) (hA _).continuousAt continuousAt_const
    (fun s hs _=>by simpa only [A,zero_mul,add_zero] using
      (by
          have hs : 2<s.re := (by linarith)
          have he:=unramifiedCubicGaussSeries_cube_step p hp hprimary s hs h hph 2
          rw [← show unramifiedCubicGaussSeries s (h*p^2)= (1-(Ideal.absNorm (Ideal.span {p}):ℂ)^2* ((Ideal.absNorm (Ideal.span {p}):ℂ)^(-s))^3)* unramifiedPrimeDeletedSeries p s (h*p^2) by
              have he:=unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph 2
              simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
                cubicUnitGaussSum_one,mul_one,one_mul,show cubicUnitGaussSum (h*p^2) p=0 by
                    rw [cubicUnitGaussSum_frequency_dvd _ p hp.ne_zero
                      ((dvd_pow_self p (by decide)).trans (dvd_mul_left (p^2) h))]
                    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 0,show cubicUnitGaussSum (h*p^2) (p^2)=0 by
                    rw [cubicUnitGaussSum_frequency_dvd _ (p^2) (pow_ne_zero _ hp.ne_zero) (dvd_mul_left (p^2) h)]
                    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 1,show cubicUnitGaussSum (h*p^2) (p^3)= -(Ideal.absNorm (Ideal.span {p}):ℂ)^2 by
                    have hh:=cubicUnitGaussSum_prime_power_lift p hp hprimary 2 h
                    rw [show primeCubicGauss p hp hprimary 3 h=-1 by
                        let:(Ideal.span {p}).IsMaximal:=
                          PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
                        let:Field (Eis⧸Ideal.span {p}):=Ideal.Quotient.field _
                        let:Fintype (Eis⧸Ideal.span {p}):=Fintype.ofFinite _
                        rw [primeCubicGauss_eq_gaussSum,(primeCubicMulChar_pow_eq_one p hp hprimary 3).mpr (dvd_refl 3)]
                        exact gaussSum_one_left (GeneralPrimitiveTrace.eisTraceModChar_breveE_primitive p hp.ne_zero (by
                            intro hh
                            exact hph (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hh))))] at hh
                    simpa only [mul_comm (p^2) h,mul_neg_one] using hh,mul_zero,zero_mul,add_zero] at he
              rw [unramifiedPrimeDeletedSeries_cube_shift p hp] at he
              grind] at he
          grind))
  dsimp only [A] at he
  rw [gaussPrimeWeight_center p hp] at he
  grind

lemma principalResidueTerm_square_cube (u) (n) :
    principalResidueTerm (h*p^5) u n=
      (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*principalResidueTerm (h*p^2) u n := by
  let c:=u.val*lambda^(n+2)
  have hA:=arithmeticResidueSum_frequency_cube (h*p^2) c p
    (ramifiedElement_ne_zero u (n+2)) (ramifiedElement_level u (n+2) (by omega)) hprimary
    (ramified_primary_coprime u (n+2) p hprimary).of_mul_left_right
  rw [show h*p^2 *p^3=h*p^5 by ring] at hA
  change _*arithmeticResidueSum (h*p^5) c*unramifiedGaussResidue (h*p^5 *(9*c))=_
  rw [hA,show h*p^5 *(9*c)= h*(9*c) *p^5 by ring,
    unramifiedGaussResidue_square_cube p hp hprimary _ (ramified_prime_frequency_not_dvd h p hp hprimary hph u (n+2))]
  change _=(1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*
    ((3^(n+2):ℕ)^(-(4/3))*arithmeticResidueSum (h*p^2) c*
      unramifiedGaussResidue (h*p^2 *(9*c)))
  grind

end

lemma sourceArithmeticResidue_prime_pow_mod (hh:h≠0) (n) :
    sourceArithmeticResidue (h*p^n)=sourceArithmeticResidue (h*p^(n%3)) := by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n<3
    · grind
    · rw [show h*p^n= h*p^(n-3) *p^3 by rw [mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)],sourceArithmeticResidue_prime_cube p hp hprimary _ (mul_ne_zero hh (pow_ne_zero _ hp.ne_zero)),
        ih (n-3) (by omega)]
      grind

section
variable (hph : ¬p∣h)
include hph

theorem sourceArithmeticResidue_prime_square :
    sourceArithmeticResidue (h*p^2)=0 := by
  have he:=show sourceArithmeticResidue (h*p^5)= (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*sourceArithmeticResidue (h*p^2) by
      simp only [sourceArithmeticResidue,show ShortDraftTrace.breveE (cuspFrequency (h*p^5))= ShortDraftTrace.breveE (cuspFrequency (h*p^2)) by
          rw [show h*p^5= h*p^2 *p *p *p by ring, sourceRayPhase_mul_primary _ p hprimary,sourceRayPhase_mul_primary _ p hprimary,
            sourceRayPhase_mul_primary _ p hprimary]]
      split_ifs
      · rw [show principalArithmeticResidue (h*p^5)= (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*principalArithmeticResidue (h*p^2) by
          have hh:h≠0:=fun he=>hph (he▸dvd_zero p)
          let N:=max (ramifiedFrequencyBound (h*p^5)+1) (ramifiedFrequencyBound (h*p^2)+1)
          rw [principalArithmeticResidue_eq_sum (h*p^5) (mul_ne_zero hh (pow_ne_zero _ hp.ne_zero)) N (le_max_left _ _),
            principalArithmeticResidue_eq_sum (h*p^2) (mul_ne_zero hh (pow_ne_zero _ hp.ne_zero)) N (le_max_right _ _)]
          simp_rw [principalResidueTerm_square_cube p hp hprimary h hph,←Finset.mul_sum]
          ring,
          show 9*(h*p^5)= 9*h *p^5 by ring,
          unramifiedGaussResidue_square_cube p hp hprimary (9*h) (by
              simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using ramified_prime_frequency_not_dvd h p hp hprimary hph (1:Eisˣ) 0),
          show 9*(h*p^2)= 9*h *p^2 by ring]
        ring
      · ring
  rw [show h*p^5= h*p^2 *p^3 by ring,
    sourceArithmeticResidue_prime_cube p hp hprimary _ (mul_ne_zero (show h≠0 from fun he=>hph (he▸dvd_zero p)) (pow_ne_zero _ hp.ne_zero))] at he
  have hq:(Ideal.absNorm (Ideal.span {p}):ℂ)≠0:=Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))
  grind

theorem sourceArithmeticResidue_prime_factor :
    sourceArithmeticResidue (h*p)=
      Ideal.absNorm (Ideal.span {p}) ^(-(2/3:ℂ))*
        primeCubicGauss p hp hprimary 2 (9*h)*sourceArithmeticResidue h := by
  have hrec:=show sourceArithmeticResidue (h*p^3)= (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*sourceArithmeticResidue h- (Ideal.absNorm (Ideal.span {p}):ℂ)^(-(4/3:ℂ))*primeCubicGauss p hp hprimary 1 (9*h)* sourceArithmeticResidue (h*p) by
      have hm:ShortDraftTrace.breveE (cuspFrequency (h*p^3))=
          ShortDraftTrace.breveE (cuspFrequency h):=by
        rw [show h*p^3= h*p *p *p by ring]
        grind [sourceRayPhase_mul_primary]
      simp only [sourceArithmeticResidue,hm,sourceRayPhase_mul_primary h p hprimary]
      split_ifs with hh
      · rw [show principalArithmeticResidue (h*p^3)= (1+(Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹)*principalArithmeticResidue h- (Ideal.absNorm (Ideal.span {p}):ℂ)^(-(4/3:ℂ))*primeCubicGauss p hp hprimary 1 (9*h)* principalArithmeticResidue (h*p) by
          have hh:h≠0:=fun he=>hph (he▸dvd_zero p)
          let N:=max (ramifiedFrequencyBound (h*p^3)+1)
            (max (ramifiedFrequencyBound h+1) (ramifiedFrequencyBound (h*p)+1))
          rw [principalArithmeticResidue_eq_sum (h*p^3) (mul_ne_zero hh (pow_ne_zero _ hp.ne_zero)) N (le_max_left _ _),
            principalArithmeticResidue_eq_sum h hh N (le_trans (le_max_left _ _) (le_max_right _ _)),
            principalArithmeticResidue_eq_sum (h*p) (mul_ne_zero hh hp.ne_zero) N
              (le_trans (le_max_right _ _) (le_max_right _ _))]
          simp_rw [principalResidueTerm_prime_recurrence p hp hprimary h hph,
            Finset.sum_sub_distrib,←Finset.mul_sum]
          ring,
          show 9*(h*p^3)= 9*h *p^3 by ring,
          unramifiedGaussResidue_prime_recurrence p hp hprimary (9*h) (by
              simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using ramified_prime_frequency_not_dvd h p hp hprimary hph 1 0),
          show 9*(h*p)= 9*h *p by ring]
        ring
      · ring
  rw [sourceArithmeticResidue_prime_cube p hp hprimary h (fun he=>hph (he▸dvd_zero p))] at hrec
  have hrel:(Ideal.absNorm (Ideal.span {p}):ℂ)^(-(4/3:ℂ))*
      primeCubicGauss p hp hprimary 1 (9*h)*sourceArithmeticResidue (h*p)=
      (Ideal.absNorm (Ideal.span {p}):ℂ)⁻¹*sourceArithmeticResidue h:=by
    linear_combination hrec
  have hG:=primeCubicGauss_one_mul_two p hp hprimary (9*h) (by
      simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using ramified_prime_frequency_not_dvd h p hp hprimary hph (1:Eisˣ) 0)
  let q:ℂ:=(Ideal.absNorm (Ideal.span {p}):ℂ)
  have hq:q≠0:=Nat.cast_ne_zero.mpr
    (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero))
  have hpower:q^(-(2/3:ℂ))*q^(-(4/3:ℂ))*q^2=1:=by
    rw [←Complex.cpow_add _ _ hq,←Complex.cpow_natCast q 2,
      ←Complex.cpow_add _ _ hq]
    norm_num
  calc
    _=
        q^(-(2/3:ℂ))*q^(-(4/3:ℂ))*q^2 *sourceArithmeticResidue (h*p):=by grind
    _=q^(-(2/3:ℂ))*q*primeCubicGauss p hp hprimary 2 (9*h)*
        (q^(-(4/3:ℂ))*primeCubicGauss p hp hprimary 1 (9*h)*sourceArithmeticResidue (h*p)):=by
      grind
    _=q^(-(2/3:ℂ))*q*primeCubicGauss p hp hprimary 2 (9*h)*(q⁻¹*sourceArithmeticResidue h):=by grind
    _=_:=by
      grind

theorem sourceArithmeticResidue_prime_power_table (n) :
    sourceArithmeticResidue (h*p^n)=
      if n%3=0 then sourceArithmeticResidue h
      else if n%3=1 then
        Ideal.absNorm (Ideal.span {p}) ^(-(2/3:ℂ))*
          primeCubicGauss p hp hprimary 2 (9*h)*sourceArithmeticResidue h
      else 0 := by
  rw [sourceArithmeticResidue_prime_pow_mod p hp hprimary h (fun he=>hph (he▸dvd_zero p)) n]
  split_ifs with h0 h1
  · simp only [h0,pow_zero,mul_one]
  · simp only [h1,pow_one]
    exact sourceArithmeticResidue_prime_factor p hp hprimary h hph
  grind [sourceArithmeticResidue_prime_square]

end

end

lemma primeCubicMulChar_inverse :
    (primeCubicMulChar p hp hprimary)⁻¹=primeCubicMulChar p hp hprimary^2 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [←pow_succ'] using primeCubicMulChar_cube p hp hprimary

lemma primeCubicGauss_two_eq_star (h:Eis) :
    primeCubicGauss p hp hprimary 2 h=star (primeCubicGauss p hp hprimary 1 h) := by
  let:(Ideal.span {p}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let:Field (Eis⧸Ideal.span {p}):=Ideal.Quotient.field _
  let:Fintype (Eis⧸Ideal.span {p}):=Fintype.ofFinite _
  rw [primeCubicGauss_eq_gaussSum,primeCubicGauss_eq_gaussSum,pow_one,star_gaussSum_eq,
    primeCubicMulChar_inverse]
  have he:=mul_gaussSum_inv_eq_gaussSum
    (primeCubicMulChar p hp hprimary^2) ((quotientTrace p hp.ne_zero).mulShift (Ideal.Quotient.mk _ h))
  have hm:(primeCubicMulChar p hp hprimary^2) (-1)=1:=by
    rw [MulChar.pow_apply' _ (by decide),←map_pow]
    norm_num
  grind

end

lemma cubicBesselNormalizer_mul (h p:Eis) :
    cubicBesselNormalizer (h*p)= ‖eisEmbedding p‖ ^(1/3:ℂ)*cubicBesselNormalizer h := by
  have hfreq:‖cuspFrequency (h*p)‖=‖cuspFrequency h‖*‖eisEmbedding p‖:=by
    rw [cuspFrequency_mul_right,norm_mul]
  unfold cubicBesselNormalizer
  rw [show (2*Real.pi*‖cuspFrequency (h*p)‖:ℂ)= ‖eisEmbedding p‖ *(2*Real.pi*‖cuspFrequency h‖:ℝ) by
      rw [hfreq]
      push_cast
      ring,Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (by positivity)]
  push_cast
  ring

section
variable (p : Eis)

lemma prime_normalizer_powers (hp:p≠0) :
    ‖eisEmbedding p‖ ^(1/3:ℂ)* Ideal.absNorm (Ideal.span {p}) ^(-(2/3:ℂ))=
      (‖eisEmbedding p‖:ℂ)⁻¹ := by
  have hr := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp))
  rw [←Complex.ofReal_natCast,←eisEmbedding_norm_sq_eq_absNorm_span,pow_two,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _),
    ←mul_assoc,←Complex.cpow_add _ _ hr,←Complex.cpow_add _ _ hr]
  convert Complex.cpow_neg_one (‖eisEmbedding p‖) using 1 ; ring

theorem sourceResidualFourierCoefficient_prime_factor (hp:Prime p)
    (hprimary:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) :
    sourceResidualFourierCoefficient (h*p)=
      primeCubicGauss p hp hprimary 2 (9*h)/ ‖eisEmbedding p‖ *sourceResidualFourierCoefficient h := by
  rw [sourceResidualFourierCoefficient,cubicBesselNormalizer_mul,
    sourceArithmeticResidue_prime_factor p hp hprimary h hph,sourceResidualFourierCoefficient]
  calc
    _= (‖eisEmbedding p‖:ℂ)^(1/3:ℂ)*(Ideal.absNorm (Ideal.span {p}):ℂ)^(-(2/3:ℂ)) *
      primeCubicGauss p hp hprimary 2 (9*h)*(cubicBesselNormalizer h*sourceArithmeticResidue h):=by ring
    _=_:=by rw [prime_normalizer_powers p hp.ne_zero];ring

end

section

open CubicJacobiGlobal

def normalizedCubicUnitGauss (n)  :=
  cubicUnitGaussSum 1 n/ ‖eisEmbedding n‖

@[simp] lemma normalizedCubicUnitGauss_one : normalizedCubicUnitGauss 1=1 := by
  simp [normalizedCubicUnitGauss]

section
variable (a b : Eis)

lemma cubicSymbol_star_mul (hb:lambda^2∣b-1) (hab:IsCoprime a b) :
    star (eisEmbedding (symbol a b))*eisEmbedding (symbol a b)=1 := by
  rw [mul_comm]
  simpa only [Complex.star_def,Complex.normSq_eq_norm_sq,show ‖eisEmbedding (symbol a b)‖=1 by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3≠0)).mp
      simpa  using congrArg norm (show eisEmbedding (symbol a b) ^3=1 by rw [←map_pow,symbol_cube_of_isCoprime a b hb hab,map_one]),one_pow,Complex.ofReal_one] using
    Complex.mul_conj (eisEmbedding (symbol a b))

lemma normalizedCubicUnitGauss_coprime_product (ha:a≠0) (hb:b≠0)
    (hap:lambda^2∣a-1) (hbp:lambda^2∣b-1) (hab:IsCoprime a b) :
    star (normalizedCubicUnitGauss (a*b))=
      eisEmbedding (symbol a b)*star (normalizedCubicUnitGauss a)*star (normalizedCubicUnitGauss b) := by
  have hG:=cubicUnitGaussSum_coprime_product 1 a b ha hb hap hbp hab
  have ht:=cubicUnitGaussSum_frequency_twist 1 b a hb hbp hab.symm
  have hs:=congrArg star (show eisEmbedding (symbol a b)*normalizedCubicUnitGauss (a*b)= normalizedCubicUnitGauss a*normalizedCubicUnitGauss b by
      unfold normalizedCubicUnitGauss
      rw [hG,map_mul,norm_mul,Complex.ofReal_mul]
      grind)
  simp only [star_mul] at hs
  grind [cubicSymbol_star_mul]

end

lemma sourceResidualFourierCoefficient_prime_normalized (p) (hp:Prime p)
    (hprimary:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) :
    sourceResidualFourierCoefficient (h*p)=
      eisEmbedding (symbol (9*h) p)*star (normalizedCubicUnitGauss p)*sourceResidualFourierCoefficient h := by
  rw [sourceResidualFourierCoefficient_prime_factor p hp hprimary h hph,
    show primeCubicGauss p hp hprimary 2 (9 * h)=eisEmbedding (symbol (9 * h) p)*primeCubicGauss p hp hprimary 2 1 by
        have hcop:IsCoprime p (9 * h):=hp.coprime_iff_not_dvd.mpr (by
              simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using ramified_prime_frequency_not_dvd h p hp hprimary hph (1:Eisˣ) 0)
        have he:=cubicUnitGaussSum_frequency_twist (1:Eis) p (9 * h) hp.ne_zero hprimary hcop
        simp only [one_mul,←primeCubicGauss_one_eq p hp hprimary] at he
        have hs: eisEmbedding (symbol (9 * h) p) ^3=1:=by
          rw [←map_pow,symbol_cube_of_isCoprime (9 * h) p hprimary hcop.symm,map_one]
        have hstar:star (eisEmbedding (symbol (9 * h) p))*eisEmbedding (symbol (9 * h) p)=1:=by
          rw [mul_comm]
          simpa only [Complex.star_def,Complex.normSq_eq_norm_sq,by
              have hn:=congrArg norm hs
              simp only [norm_pow,norm_one] at hn
              exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 3≠0)).mp (by simpa using hn),one_pow,Complex.ofReal_one] using Complex.mul_conj (eisEmbedding (symbol (9 * h) p))
        have hconj:=congrArg star he
        simp only [star_mul,←primeCubicGauss_two_eq_star] at hconj
        grind,primeCubicGauss_two_eq_star,
    normalizedCubicUnitGauss,←primeCubicGauss_one_eq p hp hprimary,
    star_div₀,Complex.star_def,Complex.conj_ofReal]
  ring

section
variable {ι : Type*} (s : Finset ι) (p : ι→Eis)

lemma primary_finset_product
    (hp:∀i∈s,lambda^2∣p i-1) : lambda^2∣ ∏i∈s,p i -1 := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi]
    exact primary_mul _ _ (hp i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>hp j (Finset.mem_insert_of_mem hj)))

theorem sourceResidualFourierCoefficient_prime_product (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j))
    (h:Eis) (hph:∀i∈s,¬p i∣h) :
    sourceResidualFourierCoefficient (h* ∏i∈s,p i)=
      eisEmbedding (symbol (9*h) (∏i∈s,p i))*
        star (normalizedCubicUnitGauss (∏i∈s,p i))*sourceResidualFourierCoefficient h := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    have hpi:=hp i (Finset.mem_insert_self _ _)
    have hpri:=hprimary i (Finset.mem_insert_self _ _)
    have hps:∀j∈s,Prime (p j):=by grind
    have hprs:∀j∈s,lambda^2∣p j-1:=by grind
    have hcpi:IsCoprime (p i) (∏j∈s,p j):=IsCoprime.prod_right (fun j hj=>
      hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (by intro he;subst j;exact hi hj))
    have hbs: ∏j∈s,p j ≠0:=Finset.prod_ne_zero_iff.mpr (fun j hj=>(hps j hj).ne_zero)
    have hpb:¬p i∣h* ∏j∈s,p j :=by
      intro hd
      rcases hpi.dvd_mul.mp hd with hd|hd
      · grind
      · exact hpi.not_isUnit (hcpi.isUnit_of_dvd hd)
    rw [Finset.prod_insert hi,show h*(p i* ∏j∈s,p j)= h*(∏j∈s,p j) *p i by ring,
      sourceResidualFourierCoefficient_prime_normalized (p i) hpi hpri _ hpb,ih hps hprs (fun j hj k hk hjk=>hpair j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)
            (fun j hj=>hph j (Finset.mem_insert_of_mem hj)), mul_comm (p i) (∏j∈s,p j),
      normalizedCubicUnitGauss_coprime_product _ _ hbs hpi.ne_zero
        (primary_finset_product s p hprs) hpri hcpi.symm,
      symbol_mul_denominator,map_mul, show 9*(h* ∏j∈s,p j)= 9*h * ∏j∈s,p j by ring,
      symbol_mul_numerator _ _ (p i) hpri,map_mul]
    ring

end

lemma symbol_nine_eq_paperLambda (n) (hn:lambda^2∣n-1) :
    symbol 9 n=symbol ramifiedTraceLambda n := by
  rw [show 9=ramifiedTraceLambda^4 by
      rw [show 4=2*2 from rfl,pow_mul,ramifiedTraceLambda_square]
      norm_num,symbol_pow_numerator _ _ hn,show 4=3+1 from rfl,pow_add,
    symbol_cube_of_isCoprime _ _ hn (ramified_character_coprime 0 1 _ n (Or.inl (by simp)) hn),pow_one,one_mul]

end

theorem sourceResidualFourierCoefficient_primary_cube (b) (hb:b≠0)
    (hbprimary:lambda^2∣b-1) (h:Eis) (hh:h≠0) :
    sourceResidualFourierCoefficient (h*b^3)=
      ‖eisEmbedding b‖ *sourceResidualFourierCoefficient h := by
  rw [sourceResidualFourierCoefficient,cubicBesselNormalizer_mul_cube h b hb,
    show sourceArithmeticResidue (h*b^3)=sourceArithmeticResidue h by
        obtain ⟨s,hs,hpr⟩:=exists_primary_prime_factorization b hb hbprimary
        rw [←hs]
        clear hs hb hbprimary b
        induction s using Multiset.induction_on generalizing h with
        | empty=>simp
        | @cons p s ih=>
          have hp:=hpr p (Multiset.mem_cons_self _ _)
          have hs:∀q∈s,Prime q∧lambda^2∣q-1:=by grind
          rw [Multiset.prod_cons,show h*(p*s.prod)^3= h*s.prod^3 *p^3 by ring,
            sourceArithmeticResidue_prime_cube p hp.1 hp.2 _ (mul_ne_zero hh (pow_ne_zero _ (by
                intro hz
                exact (hs 0 (Multiset.prod_eq_zero_iff.mp hz)).1.ne_zero rfl)))]
          grind,sourceResidualFourierCoefficient]
  ring

open CubicJacobiGlobal CompletedGauss

lemma cubicSymbol_zero_of_not_coprime (n) (hn:n≠0) (hprimary:lambda^2∣n-1)
    (x) (hnot:¬IsCoprime n x) : symbol x n=0 := by
  obtain ⟨s,hs,hp⟩:=exists_primary_prime_factorization n hn hprimary
  rw [←hs] at hnot ⊢
  clear hs hn hprimary n
  induction s using Multiset.induction_on with
  | empty=>exact False.elim (hnot (by simpa using isCoprime_one_left))
  | @cons p s ih=>
    have hprime:=hp p (Multiset.mem_cons_self _ _)
    have hrest:∀q∈s,Prime q∧lambda^2∣q-1:=by grind
    rw [Multiset.prod_cons,symbol_mul_denominator]
    by_cases hc:IsCoprime p x
    · have hnc:¬IsCoprime s.prod x:=fun h=>hnot (by simpa using hc.mul_left h)
      grind
    · rw [show symbol x p=0 by
        have hp := hprime.1
        have hprimary := hprime.2
        let:(Ideal.span {p}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
        rw [symbol_prime p hp hprimary,primeValue_eq _ (primary_maximal_divisor_good p hprimary _ (Ideal.subset_span (by simp))),
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hprime.1.irreducible.dvd_iff_not_isCoprime.mpr hc)),MulChar.map_zero],zero_mul]

lemma cubicRow_eq_idealSymbol (I:Ideal Eis) (hI:primaryGenerator I≠0)
    (hsq:Squarefree I) (a:Eis) :
    cubicRow I hI (Ideal.Quotient.mk I a)=eisEmbedding (idealSymbol I a) := by
  rw [cubicRow_mk]
  simp_rw [canonicalSextic_pow_two,MulChar.ringHomComp_apply,←primeValue_eq]
  rw [←Finset.prod_subtype (primeSupport I) (fun _=>Iff.rfl)
    (fun P=>eisEmbedding (primeValue P a)),←map_prod]
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hnodup: (UniqueFactorizationMonoid.normalizedFactors I).Nodup:=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0).mp hsq
  congr 1
  rw [idealSymbol,ite_eq_right hI0]
  change ((primeSupport I).val.map (fun P=>primeValue P a)).prod =_
  have hv:(primeSupport I).val=UniqueFactorizationMonoid.normalizedFactors I:=by
    simpa only [primeSupport, Multiset.toFinset_val] using hnodup.dedup
  grind

lemma cubicUnitGaussSum_full (n) (hn:n≠0) (hprimary:lambda^2∣n-1) (h:Eis) :
    cubicUnitGaussSum h n=
      ∑'x:Eis⧸Ideal.span {n},eisEmbedding (symbol (GaussianShiftedPartition.representative n x) n)*
        quotientTrace n hn (Ideal.Quotient.mk _ h*x) := by
  let f: Eis⧸Ideal.span {n} →ℂ:=fun x=>
    eisEmbedding (symbol (GaussianShiftedPartition.representative n x) n)*
      quotientTrace n hn (Ideal.Quotient.mk _ h*x)
  rw [←tsum_subtype_eq_of_support_subset (by
      intro x hx
      by_contra hnot
      change ¬IsUnit x at hnot
      exact hx (by simp only [f,cubicSymbol_zero_of_not_coprime n hn hprimary _ (by
          intro hc
          apply hnot
          have hh:=(isUnit_quotient_span_iff n (GaussianShiftedPartition.representative n x)).mpr hc
          simpa only [GaussianShiftedPartition.representative_spec] using hh),map_zero,zero_mul]))]
  unfold cubicUnitGaussSum
  apply tsum_congr
  intro x
  rw [←GaussianShiftedPartition.representative_spec n x.val,quotientTrace_mk_product]
  simp only [GaussianShiftedPartition.representative_spec]
