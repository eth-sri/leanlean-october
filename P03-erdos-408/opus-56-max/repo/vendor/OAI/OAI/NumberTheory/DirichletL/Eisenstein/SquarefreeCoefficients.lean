module

public import OAI.NumberTheory.DirichletL.Eisenstein.PrimeGaussFactors

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Finset Complex ActualEisensteinCubic ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

section

section

open CubicJacobiGlobal CompletedGauss

section
variable (I : Ideal Eis)

lemma primaryGenerator_squarefree_support (hI:primaryGenerator I≠0)
    (hsq:Squarefree I) : primaryGenerator I=∏P∈primeSupport I,primaryPrime P := by
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hn: (UniqueFactorizationMonoid.normalizedFactors I).Nodup:=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hI0).mp hsq
  have hv:(primeSupport I).val=UniqueFactorizationMonoid.normalizedFactors I:=by
    simpa only [primeSupport, Multiset.toFinset_val] using hn.dedup
  unfold primaryGenerator
  rw [ite_eq_right hI0]
  change _=((primeSupport I).val.map primaryPrime).prod
  grind

lemma primaryPrime_isPrime_of_mem (P : Ideal Eis) (hI:primaryGenerator I≠0)
    (hP:P∈primeSupport I) : Prime (primaryPrime P) := by
  have hp0:=primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP)
  have hs:=primaryPrime_spec P hp0
  let:P.IsMaximal:=hs.1
  apply (Ideal.span_singleton_prime hp0).mp
  rw [hs.2.2.1]
  infer_instance

lemma primaryPrime_support_coprime (hI:primaryGenerator I≠0)
    (P:Ideal Eis) (hP:P∈primeSupport I) (Q:Ideal Eis) (hQ:Q∈primeSupport I) (hne:P≠Q) :
    IsCoprime (primaryPrime P) (primaryPrime Q) := by
  have hp:=primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))
  have hq:=primaryPrime_spec Q (primaryPrime_factor_ne_zero I Q hI (Multiset.mem_toFinset.mp hQ))
  let:P.IsMaximal:=hp.1
  let:Q.IsMaximal:=hq.1
  apply (Ideal.isCoprime_span_singleton_iff _ _).mp
  rw [hp.2.2.1,hq.2.2.1]
  exact Ideal.isCoprime_of_isMaximal hne

end

def infinityCoefficientScalar  := star (sourceResidualFourierCoefficient 1)

theorem infinityCoefficient_squarefree_cube (I J:Ideal Eis)
    (hI:primaryGenerator I≠0) (hJ:primaryGenerator J≠0) (hsq:Squarefree I) :
    star (sourceResidualFourierCoefficient (primaryGenerator I* primaryGenerator J ^3))=
      infinityCoefficientScalar* ‖eisEmbedding (primaryGenerator J)‖ *
        star (eisEmbedding (symbol ramifiedTraceLambda (primaryGenerator I)))*gaussTwo I hI := by
  rw [sourceResidualFourierCoefficient_primary_cube _ hJ (primaryGenerator_spec J hJ).2 _ hI,
    star_mul, show star (sourceResidualFourierCoefficient (primaryGenerator I))= infinityCoefficientScalar* star (eisEmbedding (symbol ramifiedTraceLambda (primaryGenerator I)))*gaussTwo I hI by
        have he:=show star (sourceResidualFourierCoefficient (∏i∈ primeSupport I,primaryPrime i))= star (sourceResidualFourierCoefficient 1)* star (eisEmbedding (symbol ramifiedTraceLambda (∏i∈ primeSupport I,primaryPrime i)))* normalizedCubicUnitGauss (∏i∈ primeSupport I,primaryPrime i) by
            have hp := (fun P hP=>primaryPrime_isPrime_of_mem I P hI hP)
            have hprimary : ∀i∈ primeSupport I,lambda^2∣primaryPrime i-1 := (by
                  intro P hP
                  exact (primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2)
            have he:=sourceResidualFourierCoefficient_prime_product (primeSupport I) primaryPrime hp hprimary (primaryPrime_support_coprime I hI) 1
              (fun i hi=>fun hd=>(hp i hi).not_isUnit (isUnit_of_dvd_one hd))
            simp only [one_mul,mul_one] at he
            rw [symbol_nine_eq_paperLambda _ (primary_finset_product (primeSupport I) primaryPrime hprimary)] at he
            rw [he,star_mul,star_mul,star_star]
            ring
        rwa [←primaryGenerator_squarefree_support I hI hsq, show normalizedCubicUnitGauss (primaryGenerator I)=gaussTwo I hI by
            let n:=primaryGenerator I
            let:Finite (Eis⧸Ideal.span {n}):=finite_quotient_span hI
            let:Fintype (Eis⧸Ideal.span {n}):=Fintype.ofFinite _
            let e:=Ideal.quotEquivOfEq (primaryGenerator_spec I hI).1
            rw [normalizedCubicUnitGauss,cubicUnitGaussSum_full _ hI (primaryGenerator_spec I hI).2 1,
              tsum_fintype]
            change (∑x:Eis⧸Ideal.span {n},eisEmbedding (symbol (GaussianShiftedPartition.representative n x) n)*
              quotientTrace n hI (Ideal.Quotient.mk _ 1*x))/ ‖eisEmbedding n‖ =
              (∑x:Eis⧸Ideal.span {n},cubicRow I hI (e x)*quotientTrace n hI x)/ ‖eisEmbedding n‖
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
            rw [Ideal.quotEquivOfEq_mk,cubicRow_eq_idealSymbol I hI hsq, symbol_congr (gaussRep_mk_congr n a),show symbol a n=idealSymbol I a by
                unfold symbol
                rw [(primaryGenerator_spec I hI).1],map_one,one_mul]] at he]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

end

open CubicJacobiGlobal CompletedGauss

section
variable (I : Ideal Eis)

def thetaSquarefreePart  :=
  ∏P∈(primeSupport I).filter (fun P=>(normalizedFactors I).count P%3=1),P

def thetaCubePart : Ideal Eis :=
  ∏P∈primeSupport I,P^((normalizedFactors I).count P/3)

lemma thetaSquarefreePart_squarefree : Squarefree (thetaSquarefreePart I) := by
  apply IdealMobiusDivisorSum.squarefree_support_product
  exact Finset.filter_subset _ _

lemma thetaParts_mul_cube (hI:I≠0)
    (he:∀P∈normalizedFactors I,(normalizedFactors I).count P%3≠2) :
    thetaSquarefreePart I*thetaCubePart I^3=I := by
  rw [thetaSquarefreePart,Finset.prod_filter,thetaCubePart,←Finset.prod_pow,←Finset.prod_mul_distrib]
  calc
    _=_:=by
      apply Finset.prod_congr rfl
      intro P hP
      have hp:=he P (Multiset.mem_toFinset.mp hP)
      have hm:(normalizedFactors I).count P%3=0 ∨ (normalizedFactors I).count P%3=1:=by omega
      rcases hm with hm|hm
      · rw [ite_eq_right (by omega),one_mul,←pow_mul]
        congr 1
        omega
      · rw [ite_eq_left hm,←pow_mul,←pow_succ']
        congr 1
        omega
    _=_:=(Finset.prod_multiset_count (normalizedFactors I)).symm
    _=I:=Ideal.prod_normalizedFactors_eq_self hI

theorem sourceFourier_squarefree_cube_support
    (hI:primaryGenerator I≠0) (hS:sourceResidualFourierCoefficient (primaryGenerator I)≠0) :
    ∃A B:Ideal Eis,Squarefree A ∧ primaryGenerator A≠0 ∧ primaryGenerator B≠0 ∧ A*B^3=I := by
  have hs:sourceArithmeticResidue (primaryGenerator I)≠0:=by
    intro hz
    exact hS (by rw [sourceResidualFourierCoefficient,hz,mul_zero])
  exact ⟨thetaSquarefreePart I,thetaCubePart I,
    by
        have he:=thetaParts_mul_cube I (primaryGenerator_ne_zero_ideal I hI)
          (fun P hP=>by
              have hI0:=primaryGenerator_ne_zero_ideal I hI
              have hprime:=prime_of_normalized_factor P hP
              let p:=primaryPrime P
              have hp0 := primaryPrime_factor_ne_zero I P hI hP
              have hps:=primaryPrime_spec P hp0
              obtain ⟨J,hJ,hnot⟩:=(FiniteMultiplicity.of_prime_left hprime hI0).exists_eq_pow_mul_and_not_dvd
              have hgen:primaryGenerator I=p^ multiplicity P I *primaryGenerator J:=by
                calc
                  _=_:=congrArg primaryGenerator hJ
                  _=_:=by
                    rw [primaryGenerator_mul,primaryGenerator_pow]
                    have he:primaryGenerator P=p:=by
                      rw [←hps.2.2.1,primaryGenerator_span p hp0 hps.2.2.2]
                    grind
              have hgJ:primaryGenerator J≠0:=by
                grind
              have hcount:=multiplicity_eq_count_normalizedFactors hprime.irreducible hI0
              rw [normalize_normalized_factor P hP] at hcount
              intro hc
              apply hs
              rw [hgen,mul_comm,sourceArithmeticResidue_prime_power_table p (primaryPrime_isPrime_of_mem I P hI (Multiset.mem_toFinset.mpr hP)) hps.2.2.2 _ (by
                  intro hd
                  apply hnot
                  rwa [Ideal.dvd_iff_le,←hps.2.2.1,←(primaryGenerator_spec J hgJ).1,
                    Ideal.span_singleton_le_span_singleton]),
                show multiplicity P I %3=2 by omega]
              norm_num)
        have hgen:primaryGenerator I=
            primaryGenerator (thetaSquarefreePart I)* primaryGenerator (thetaCubePart I) ^3:=by
          calc
            _=_:=congrArg primaryGenerator he.symm
            _=_:=by rw [primaryGenerator_mul,primaryGenerator_pow]
        grind [thetaSquarefreePart_squarefree]⟩

end

theorem sourceFourier_primary_zero_of_base_zero (hC:infinityCoefficientScalar=0)
    (n) (hprimary:lambda^2∣n-1) : sourceResidualFourierCoefficient n=0 := by
  have hn:n≠0:=primary_ne_zero n hprimary
  let I:Ideal Eis:=Ideal.span {n}
  have hgen:primaryGenerator I=n:=primaryGenerator_span n hn hprimary
  have hI:primaryGenerator I≠0:=by grind
  by_contra hT
  obtain ⟨A,B,hA,hAg,hBg,hAB⟩:=sourceFourier_squarefree_cube_support I hI (show sourceResidualFourierCoefficient (primaryGenerator I)≠0 by grind)
  have he:=infinityCoefficient_squarefree_cube A B hAg hBg hA
  rw [show primaryGenerator A* primaryGenerator B ^3=n by
      have he:=congrArg primaryGenerator hAB
      simpa only [primaryGenerator_mul,primaryGenerator_pow,hgen] using he,hC,zero_mul,zero_mul,zero_mul] at he
  exact hT (star_eq_zero.mp he)

end

section
variable (h : Eis)

lemma unramifiedGaussResidue_eq_of_initial_eq (k)
    (he:∀s,4<s.re→0<s.im→
      unramifiedCubicGaussSeries s h=unramifiedCubicGaussSeries s k) :
    unramifiedGaussResidue h=unramifiedGaussResidue k := by
  have hh:=unramifiedGaussResidue_of_initial_relation h k 0 (fun _=>1) (fun _=>0)
    (fun _ _=>analyticAt_const) (fun _ _=>analyticAt_const)
    continuousAt_const continuousAt_const (fun s hs hi=>by grind)
  grind

theorem unramifiedGaussResidue_neg :
    unramifiedGaussResidue (-h)=unramifiedGaussResidue h :=
  unramifiedGaussResidue_eq_of_initial_eq _ _ (fun s _ _=>unramifiedCubicGaussSeries_neg s h)

theorem unramifiedGaussResidue_lambda_pow (n) :
    unramifiedGaussResidue (h*lambda^n)=
      unramifiedGaussResidue (h*lambda^(n%3)) :=
  unramifiedGaussResidue_eq_of_initial_eq _ _ (fun s _ _=>unramifiedCubicGaussSeries_lambda_pow s h n)

end

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

section
variable (h : Eis)

def ramifiedResidueFamilyMass  :=
  ∑a:Fin 3×Fin 3,‖unramifiedGaussResidue (h*omega^a.1.val*lambda^a.2.val)‖

lemma ramifiedResidueFamilyMass_nonneg : 0≤ramifiedResidueFamilyMass h :=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)

lemma unramifiedGaussResidue_family_norm_le (j k:Fin 3) :
    ‖unramifiedGaussResidue (h*omega^j.val*lambda^k.val)‖≤ramifiedResidueFamilyMass h := by
  unfold ramifiedResidueFamilyMass
  exact Finset.single_le_sum (a:=(j,k)) (s:=Finset.univ)
    (f:=fun a:Fin 3×Fin 3=>‖unramifiedGaussResidue (h*omega^a.1.val*lambda^a.2.val)‖)
    (fun _ _=>norm_nonneg _) (Finset.mem_univ (j,k))

lemma unramifiedGaussResidue_nine_norm_le (u:Eisˣ) (n) :
    ‖unramifiedGaussResidue (h*(9*((u:Eis)*lambda^n)))‖≤ramifiedResidueFamilyMass h := by
  obtain ⟨j,k,hjk⟩:=show ∃j k:Fin 3,unramifiedGaussResidue (h*(9*((u:Eis)*lambda^n)))= unramifiedGaussResidue (h*omega^j.val*lambda^k.val) by
      obtain ⟨j,k,hjk⟩:=show ∃j k:Fin 3,∀s:ℂ, unramifiedCubicGaussSeries s (h*(9*((u:Eis)*lambda^n)))= unramifiedCubicGaussSeries s (h*omega^j.val*lambda^k.val) by
          have hl:lambda^2=-3*omega:=by
            have hw:omega^2=-omega-1:=by
              have hz:omega^2+omega+1=0:=(mul_eq_zero.mp (by linear_combination omega_primitive.pow_eq_one)).resolve_left (sub_ne_zero.mpr (omega_primitive.ne_one (by decide)))
              linear_combination hz
            change (omega-1)^2=-3*omega
            linear_combination hw
          let ζ:=IsCyclotomicExtension.zeta_spec 3 ℚ K
          let η:Eisˣ:=(ζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
          obtain ⟨j,hj⟩:=unit_eq_sign_omega (η*u)
          refine ⟨j,⟨(n+4)%3,Nat.mod_lt _ (by decide)⟩,?_⟩
          intro s
          rw [show h*(9*(u*lambda^n))= h*(η*u:Eisˣ) *lambda^(n+4) by
              rw [show 9=omega*lambda^4 by
                  calc
                    _=9*omega^3:=by rw [omega_primitive.pow_eq_one];ring
                    _=omega* (-3*omega)^2 :=by ring
                    _=omega* (lambda^2)^2 :=by grind
                    _=omega*lambda^4:=by ring,Units.val_mul,show η=omega from rfl,pow_add]
              ring,unramifiedCubicGaussSeries_lambda_pow]
          rcases hj with hj|hj
          · grind
          · rw [hj]
            simpa  using
              unramifiedCubicGaussSeries_neg s _
      exact ⟨j,k,unramifiedGaussResidue_eq_of_initial_eq _ _ (fun s _ _=>hjk s)⟩
  rw [hjk]
  exact unramifiedGaussResidue_family_norm_le h j k

end

lemma unramifiedGaussResidue_unit_lambda_norm_le (u:Eisˣ) (n) :
    ‖unramifiedGaussResidue ((u:Eis)*lambda^n)‖≤ramifiedResidueFamilyMass 1 := by
  obtain ⟨j,k,hjk⟩:=show ∃j k:Fin 3,unramifiedGaussResidue ((u:Eis)*lambda^n)= unramifiedGaussResidue (omega^j.val*lambda^k.val) by
      obtain ⟨j,hj⟩:=unit_eq_sign_omega u
      refine ⟨j,⟨n%3,Nat.mod_lt _ (by decide)⟩,?_⟩
      rcases hj with hj|hj
      · rw [hj,unramifiedGaussResidue_lambda_pow]
      · rw [hj,neg_mul,unramifiedGaussResidue_neg,unramifiedGaussResidue_lambda_pow]
  rw [hjk]
  simpa  using unramifiedGaussResidue_family_norm_le 1 j k

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def ramifiedDecayRatio  := (3:ℝ)^(-(1/3:ℝ))

lemma ramifiedDecayRatio_pos : 0<ramifiedDecayRatio :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma ramifiedDecayRatio_lt_one : ramifiedDecayRatio<1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

lemma explicitRamifiedCoefficient_norm_le (h:Eis) (u) (n) :
    ‖explicitRamifiedCoefficient h u n‖≤(3^n:ℕ) := by
  unfold explicitRamifiedCoefficient
  split_ifs with hd
  · dsimp only
    split_ifs <;> simp [residueAdditive,breveE_norm]
  · simp

lemma ramifiedWeight_norm_scalar (n) :
    ‖((3^n:ℕ):ℂ)^(-(4/3:ℂ))‖*(3^n:ℕ)=ramifiedDecayRatio^n := by
  have ha:0<(3:ℝ)^n:=by positivity
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [show ‖((3:ℂ)^n)^(-(4/3:ℂ))‖=((3:ℝ)^n)^(-(4/3:ℝ)) by
      have he:=Complex.norm_cpow_eq_rpow_re_of_pos ha (-(4/3:ℂ))
      rw [show (-(4/3:ℂ)).re=-(4/3:ℝ) by norm_num] at he
      simpa  using he]
  calc
    _=
        ((3:ℝ)^n)^(-(4/3:ℝ))*((3:ℝ)^n)^(1:ℝ):=by simp
    _=((3:ℝ)^n)^(-(1/3:ℝ)):=by
      rw [←Real.rpow_add ha]
      congr 1
      norm_num
    _=(3:ℝ)^((n:ℝ)* -(1/3:ℝ)):=(Real.rpow_natCast_mul (by norm_num) n _).symm
    _=(3:ℝ)^(-(1/3) *(n:ℝ)):=by ring
    _=ramifiedDecayRatio^n:=by
      rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
      rfl

local instance : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

def ramifiedSourceFamilyConstant  :=
  (6*ramifiedDecayRatio^2/(1-ramifiedDecayRatio)+3)/(4*(9*Real.sqrt 3/2))

lemma ramifiedSourceFamilyConstant_nonneg : 0≤ramifiedSourceFamilyConstant := by
  have ht:0<1-ramifiedDecayRatio:=sub_pos.mpr ramifiedDecayRatio_lt_one
  unfold ramifiedSourceFamilyConstant
  positivity

theorem sourceArithmeticResidue_nine_family_bound (h:Eis) (hh:h≠0) :
    ‖sourceArithmeticResidue h‖≤ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass h := by
  refine (show ‖sourceArithmeticResidue h‖≤ (∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i (4/3)‖ +3)* ramifiedResidueFamilyMass h/(4*(9*Real.sqrt 3/2)) by
      have hM:=ramifiedResidueFamilyMass_nonneg h
      have hden:0<4*(9*Real.sqrt 3/2):=by positivity
      rw [show sourceArithmeticResidue h= if ShortDraftTrace.breveE (cuspFrequency h)=1 then (∑i:PrincipalRamifiedIndex h,principalRamifiedWeight h i (4/3)* unramifiedGaussResidue (principalRamifiedIndex h i) + 3*unramifiedGaussResidue (9*h))/(4*((9*Real.sqrt 3/2:ℝ):ℂ)) else 0 by
          rw [sourceArithmeticResidue,principalArithmeticResidue_eq_ramified_table h hh]
          ring]
      split_ifs with hphase
      · rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (show 0<(9*Real.sqrt 3/2:ℝ) by positivity)]
        apply div_le_div_of_nonneg_right _ hden.le
        calc
          _≤‖∑i:PrincipalRamifiedIndex h,principalRamifiedWeight h i (4/3)*
              unramifiedGaussResidue (principalRamifiedIndex h i)‖+
              ‖(3:ℂ)*unramifiedGaussResidue (9*h)‖:=norm_add_le _ _
          _≤(∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i (4/3)‖)*
              ramifiedResidueFamilyMass h+3*ramifiedResidueFamilyMass h:=by
            apply add_le_add
            · calc
                _≤∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i (4/3)*
                    unramifiedGaussResidue (principalRamifiedIndex h i)‖:=norm_sum_le _ _
                _≤∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i (4/3)‖*
                    ramifiedResidueFamilyMass h:=by
                  apply Finset.sum_le_sum
                  intro i hi
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left
                    (unramifiedGaussResidue_nine_norm_le h i.1 (i.2.val+2)) (norm_nonneg _)
                _=_:=by rw [Finset.sum_mul]
            · rw [norm_mul,Complex.norm_ofNat]
              have hb:=unramifiedGaussResidue_nine_norm_le h (1:Eisˣ) 0
              simp only [Units.val_one,pow_zero,mul_one] at hb
              simpa only [mul_comm 9 h] using mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ)≤3)
          _=_:=by ring
      · rw [norm_zero]
        positivity).trans ?_
  calc
    _≤_:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (show ∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i (4/3)‖ +3≤ 6*ramifiedDecayRatio^2/(1-ramifiedDecayRatio)+3 by linarith [(show ∑i:PrincipalRamifiedIndex h,‖principalRamifiedWeight h i (4/3)‖ ≤ 6*ramifiedDecayRatio^2/(1-ramifiedDecayRatio) by
          have ht0:=ramifiedDecayRatio_pos.le
          have ht1:=ramifiedDecayRatio_lt_one
          calc
            _≤_:=
              Finset.sum_le_sum (fun i _=>show ‖principalRamifiedWeight h i (4/3)‖≤ramifiedDecayRatio^(i.2.val+2) by
                  unfold principalRamifiedWeight
                  rw [norm_mul]
                  calc
                    _≤_:=
                      mul_le_mul_of_nonneg_left (explicitRamifiedCoefficient_norm_le h i.1 _) (norm_nonneg _)
                    _=_:=ramifiedWeight_norm_scalar _)
            _=6* ∑n:Fin (ramifiedFrequencyBound h+1),ramifiedDecayRatio^(n.val+2) :=by
              rw [Fintype.sum_prod_type]
              simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
              have hc:Fintype.card Eisˣ=6:=by
                simpa  using PrimaryIdealUnitReindex.card_units_eq_six
              rw [hc]
              norm_num
            _≤_:=mul_le_mul_of_nonneg_left (show ∑n:Fin (ramifiedFrequencyBound h+1),ramifiedDecayRatio^(n.val+2) ≤ ramifiedDecayRatio^2/(1-ramifiedDecayRatio) by
                rw [Fin.sum_univ_eq_sum_range (fun n:ℕ=>ramifiedDecayRatio^(n+2))]
                simp_rw [pow_add,mul_comm _ (ramifiedDecayRatio^2)]
                rw [←Finset.mul_sum]
                have hs: ∑n∈Finset.range (ramifiedFrequencyBound h+1),ramifiedDecayRatio^n ≤
                    (1-ramifiedDecayRatio)⁻¹:=by
                  rw [←tsum_geometric_of_lt_one ht0 ht1]
                  exact (summable_geometric_of_lt_one ht0 ht1).sum_le_tsum _ (fun n _=>pow_nonneg ht0 n)
                simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hs (sq_nonneg ramifiedDecayRatio)) (by norm_num)
            _=_:=by ring)]) (ramifiedResidueFamilyMass_nonneg h)) (by positivity)
    _=ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass h:=by
      unfold ramifiedSourceFamilyConstant
      ring

open CubicKubota CubicJacobiGlobal

open scoped MatrixGroups

def extraPeriodWitness : levelThree := by
  let M:SL(2,Eis):=⟨!![1+3*omega,3*omega^2;-3,1-3*omega],by
    rw [Matrix.det_fin_two_of]
    ring⟩
  refine ⟨M,levelThree_of_entries M ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨omega,by change 1+3*omega-1=3*omega;ring⟩
  · exact ⟨omega^2,by change 3*omega^2-0=3*omega^2;ring⟩
  · exact ⟨-1,by change -3-(0:Eis)=3*(-1);ring⟩
  · exact ⟨-omega,by change 1-3*omega-1=3*(-omega);ring⟩

def rationalLowerMinusThree : SL(2,ℤ):=⟨!![1,0;-3,1],by simp⟩

lemma extraPeriodWitness_factor :
    integralComplexMatrix extraPeriodWitness =
      complexTranslation (-eisEmbedding omega)*
        integralComplexMatrix (rationalEmbedding rationalLowerMinusThree)*
        complexTranslation (eisEmbedding omega) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, integralComplexMatrix_apply,
    rationalEmbedding, Matrix.SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;>
    simp [extraPeriodWitness, rationalLowerMinusThree, complexTranslation, map_ofNat] <;> ring

lemma extraPeriodWitness_character : complexCharacter extraPeriodWitness=eisEmbedding omega := by
  change eisEmbedding (symbol (-3) (1+3*omega))=eisEmbedding omega
  apply congrArg eisEmbedding
  rw [symbol_neg_numerator _ _ (lambda_sq_dvd_three.trans ⟨omega,by ring⟩)]
  have he:=ramified_symbol_at_omega (- ramifiedOmegaUnit^2) 2 2
    (Or.inr (by simp only [Units.val_neg,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]))
  rw [show (- ramifiedOmegaUnit^2 :Eisˣ)*lambda^2=3 by
      simp only [Units.val_neg,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val]
      rw [show lambda^2=-3*omega by
          change (omega-1)^2=-3*omega
          linear_combination ramified_omega_relation]
      calc
        _=3*omega^3:=by ring
        _=3:=by rw [omega_primitive.pow_eq_one];ring] at he
  exact he.trans (by
      calc
        _=omega^3*omega:=by ring
        _=omega:=by rw [omega_primitive.pow_eq_one,one_mul])

lemma extraPeriodWitness_character_ne_one : complexCharacter extraPeriodWitness≠1 := by
  rw [extraPeriodWitness_character]
  intro he
  exact omega_primitive.ne_one (by decide) (eisEmbedding_injective (by grind))

theorem cubicSource_not_eisenstein_periodic :
    ¬ ∀a:Eis,∀w:HyperbolicSpace,
      cubicSourceResidualFunction (complexTranslation (eisEmbedding a) • w)=
        cubicSourceResidualFunction w := by
  intro hperiod
  apply cubicSourceResidualFunction_ne_zero
  funext w
  have hneg (u:HyperbolicSpace):
      cubicSourceResidualFunction (complexTranslation (-eisEmbedding omega) • u)=
        cubicSourceResidualFunction u:=by
    simpa only [map_neg] using hperiod (-omega) u
  have hchar:=cubicSourceResidualFunction_automorphy (sourceLevelInclusion extraPeriodWitness) w
  change cubicSourceResidualFunction (integralComplexMatrix extraPeriodWitness • w)=
    levelTwoComplexCharacter ⟨extraPeriodWitness,levelThree_le_levelTwo extraPeriodWitness.property⟩*
      cubicSourceResidualFunction w at hchar
  rw [levelTwoComplexCharacter_restrict] at hchar
  change cubicSourceResidualFunction (integralComplexMatrix extraPeriodWitness • w)=
    complexCharacter extraPeriodWitness*cubicSourceResidualFunction w at hchar
  rw [show cubicSourceResidualFunction (integralComplexMatrix extraPeriodWitness • w)=cubicSourceResidualFunction w by
      rw [extraPeriodWitness_factor,mul_smul,mul_smul,hneg,
        cubicSourceResidualFunction_rational_invariant,hperiod]] at hchar
  exact (mul_eq_zero.mp (by linear_combination -hchar)).resolve_left (sub_ne_zero.mpr extraPeriodWitness_character_ne_one)
