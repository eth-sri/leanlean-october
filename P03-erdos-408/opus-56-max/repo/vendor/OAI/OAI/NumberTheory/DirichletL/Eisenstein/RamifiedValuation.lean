module

public import OAI.NumberTheory.DirichletL.Eisenstein.EntireMellinProfile

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped Classical

section

section

open CubicJacobiGlobal CompletedGauss

lemma ramifiedFunction_valuation_ne_two (F:Eis→ℂ)
    (hzero:∀(p:Eis),Prime p→lambda^2∣p-1→∀h:Eis,¬p∣h→∀k:ℕ,k%3=2→F (h*p^k)=0)
    (I P:Ideal Eis) (hI:primaryGenerator I≠0) (hP:P∈normalizedFactors I)
    (u:Eisˣ) (m) (hF:F (u.val*lambda^m *primaryGenerator I)≠0) :
    (normalizedFactors I).count P%3≠2 := by
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hprime:=prime_of_normalized_factor P hP
  let p:=primaryPrime P
  have hp0 := primaryPrime_factor_ne_zero I P hI hP
  have hps:=primaryPrime_spec P hp0
  have hp := primaryPrime_isPrime_of_mem I P hI (Multiset.mem_toFinset.mpr hP)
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
  have hpd:¬p∣primaryGenerator J:=by
    intro hd
    apply hnot
    rwa [Ideal.dvd_iff_le,←hps.2.2.1,←(primaryGenerator_spec J hgJ).1,
      Ideal.span_singleton_le_span_singleton]
  have hbase:¬p∣ u.val*lambda^m *primaryGenerator J:=by
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact hp.not_isUnit (((ramified_primary_coprime u m p hps.2.2.2).of_mul_left_right).symm.isUnit_of_dvd hd)
    grind
  have hcount:=multiplicity_eq_count_normalizedFactors hprime.irreducible hI0
  rw [normalize_normalized_factor P hP] at hcount
  intro hc
  have hm: multiplicity P I %3=2:=by omega
  apply hF
  rw [hgen,show u.val*lambda^m *(p^ multiplicity P I *primaryGenerator J)=
    u.val*lambda^m *primaryGenerator J *p^ multiplicity P I by ring]
  grind

theorem ramifiedBesselValue_squarefree_cube_support (side) (h:Eis) (hh:h≠0)
    (hB:ramifiedBesselValue side h≠0) :
    ∃(u:Eisˣ) (m:ℕ) (I J:Ideal Eis),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h= u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3 := by
  obtain ⟨n,u,m,hn,he⟩:=exists_primary_unit_lambda_factor h hh
  let T:Ideal Eis:=Ideal.span {n}
  have hT:primaryGenerator T=n:=primaryGenerator_span n (primary_ne_zero n hn) hn
  have hT0:primaryGenerator T≠0:=by grind
  have hparts:=thetaParts_mul_cube T (primaryGenerator_ne_zero_ideal T hT0) (by
      intro P hP
      exact ramifiedFunction_valuation_ne_two _
        (fun p hp hpp h hph k hk=>show ramifiedBesselValue side (h*p^k)=0 by
            unfold ramifiedBesselValue
            split_ifs with hf
            · have hr:ramifiedArithmeticResidue side (h*p^k) hf=0:=by
                unfold ramifiedArithmeticResidue
                apply Finset.sum_eq_zero
                intro i hi
                rw [ramifiedSixIndex_multiplier, ←mul_assoc,unramifiedGaussResidue_prime_power_table p hp hpp _ (by
                    intro hd
                    rcases hp.dvd_mul.mp hd with hd|hd
                    · exact hp.not_isUnit (((ramified_primary_coprime (ramifiedSixUnit side i) (ramifiedSixPower i) p hpp).of_mul_left_right).symm.isUnit_of_dvd hd)
                    grind),hk]
                norm_num
              grind
            · rfl)
        T P hT0 hP u m (by grind))
  have hgen:primaryGenerator T=primaryGenerator (thetaSquarefreePart T)*
      primaryGenerator (thetaCubePart T) ^3:=by
    calc
      _=_:=congrArg primaryGenerator hparts.symm
      _=_:=by rw [primaryGenerator_mul,primaryGenerator_pow]
  refine ⟨u,m,thetaSquarefreePart T,thetaCubePart T,thetaSquarefreePart_squarefree T,by grind,by grind,?_⟩
  grind

end

lemma onceCuspScale_not_three_dvd (t) : ¬ 3 ∣onceCuspScale t := by
  rintro ⟨z,hz⟩
  have he:=congrArg (fun x=>Ideal.absNorm (Ideal.span {x})) hz
  rw [show Ideal.absNorm (Ideal.span {onceCuspScale t})=3 by simpa  using onceCusp_q_absNorm t 0,←Ideal.span_singleton_mul_span_singleton,map_mul,three_absNorm] at he
  omega

theorem ramifiedBesselValue_exact_lambda_valuation (side) (h:Eis)
    (hb:ramifiedBesselValue side h≠0) : lambda∣h ∧ ¬lambda^2∣h := by
  have hf:(3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit side):=by
    by_contra hnot
    exact hb (by simp only [ramifiedBesselValue,dite_eq_right hnot])
  constructor
  · simpa only [sub_add_cancel] using dvd_add (((dvd_pow_self lambda (by decide)).trans lambda_sq_dvd_three).trans hf)
      (show lambda∣onceCuspScale (ramifiedCuspScaleUnit side) by
          refine ⟨ramifiedCuspScaleUnit side *traceRamifiedUnit,?_⟩
          rw [onceCuspScale,trace_eq_ramifiedUnit]
          ring)
  · intro h2
    exact onceCuspScale_not_three_dvd _ (by
        convert dvd_sub (three_dvd_lambda_sq.trans h2) hf using 1
        ring)

section

open CompletedGauss

lemma sourceResidualFourierCoefficient_prime_norm (p) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) :
    ‖sourceResidualFourierCoefficient (h*p)‖=‖sourceResidualFourierCoefficient h‖ := by
  rw [sourceResidualFourierCoefficient_prime_factor p hp hpp h hph,norm_mul,norm_div,
    primeCubicGauss_two_norm p hp hpp (9*h) (by
        simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using ramified_prime_frequency_not_dvd h p hp hpp hph (1:Eisˣ) 0),Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (eisEmbedding_ne_zero hp.ne_zero)),one_mul]

theorem sourceResidualFourierCoefficient_prime_product_norm {ι }
    (s) (p:ι→Eis) (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j))
    (h:Eis) (hph:∀i∈s,¬p i∣h) :
    ‖sourceResidualFourierCoefficient (h* ∏i∈s,p i)‖=‖sourceResidualFourierCoefficient h‖ := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    have hpi:=hp i (Finset.mem_insert_self _ _)
    have hpri:=hprimary i (Finset.mem_insert_self _ _)
    have hps:∀j∈s,Prime (p j):=by grind
    have hprs:∀j∈s,lambda^2∣p j-1:=by grind
    rw [Finset.prod_insert hi,show h*(p i* ∏j∈s,p j)= h*(∏j∈s,p j) *p i by ring,
      sourceResidualFourierCoefficient_prime_norm _ hpi hpri _ (by
          intro hd
          rcases hpi.dvd_mul.mp hd with hd|hd
          · grind
          · exact hpi.not_isUnit ((IsCoprime.prod_right (fun j hj=>
                hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (by intro he;subst j;exact hi hj))).isUnit_of_dvd hd))]
    grind

theorem three_cusp_coefficients_squarefree_cube_bound :
    ∃C:ℝ,0<C ∧ ∀(I J:Ideal Eis),primaryGenerator I≠0→primaryGenerator J≠0→
      Squarefree I→∀(u:Eisˣ) (m:ℕ),
      ‖sourceResidualFourierCoefficient (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)‖≤
        C* 3 ^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ ∧
      ∀side:Bool,‖ramifiedBesselValue side (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)‖≤
        C* 3 ^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ := by
  obtain ⟨Cs,hCs,hs⟩:=show ∃C:ℝ,0<C ∧ ∀(I J:Ideal Eis),primaryGenerator I≠0→primaryGenerator J≠0→ Squarefree I→∀(u:Eisˣ) (m:ℕ), ‖sourceResidualFourierCoefficient (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)‖≤ C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ by
      let C:ℝ:=‖cubicBesselNormalizer 1‖*(9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1)
      have hC:0≤C:=by exact mul_nonneg (norm_nonneg _) (mul_nonneg
        (mul_nonneg (by norm_num) ramifiedSourceFamilyConstant_nonneg) (ramifiedResidueFamilyMass_nonneg _))
      refine ⟨1+C,by positivity,?_⟩
      intro I J hI hJ hsq u m
      rw [show ‖sourceResidualFourierCoefficient (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)‖= ‖eisEmbedding (primaryGenerator J)‖*‖sourceResidualFourierCoefficient (u.val*lambda^m)‖ by
          rw [sourceResidualFourierCoefficient_primary_cube _ hJ (primaryGenerator_spec J hJ).2 _
            (mul_ne_zero (ramifiedElement_ne_zero u m) hI),norm_mul,
            Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
          congr 1
          rw [primaryGenerator_squarefree_support I hI hsq]
          apply sourceResidualFourierCoefficient_prime_product_norm
          · exact fun P hP=>primaryPrime_isPrime_of_mem I P hI hP
          · exact fun P hP=>(primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2
          · exact primaryPrime_support_coprime I hI
          · intro P hP hd
            exact (primaryPrime_isPrime_of_mem I P hI hP).not_isUnit (((ramified_primary_coprime u m _ ((primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI (Multiset.mem_toFinset.mp hP))).2.2.2)).of_mul_left_right).symm.isUnit_of_dvd hd)]
      have he:=mul_le_mul_of_nonneg_left (show ‖sourceResidualFourierCoefficient (u.val*lambda^m)‖≤ ‖cubicBesselNormalizer 1‖*(9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1) * (3:ℝ)^((m:ℝ)/6) by
          rw [sourceResidualFourierCoefficient,norm_mul,show ‖cubicBesselNormalizer (u.val*lambda^m)‖= ‖cubicBesselNormalizer 1‖*3^((m:ℝ)/6) by simpa only [one_mul] using cubicBesselNormalizer_ramified_mul_norm 1 u m]
          exact (mul_le_mul_of_nonneg_left (show ‖sourceArithmeticResidue ((u:Eis)*lambda^m)‖≤ 9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1 by
              refine (sourceArithmeticResidue_nine_family_bound _ (ramifiedElement_ne_zero u m)).trans ?_
              linarith [mul_le_mul_of_nonneg_left (show ramifiedResidueFamilyMass ((u:Eis)*lambda^m)≤9*ramifiedResidueFamilyMass 1 by
                  calc
                    _≤∑a:Fin 3×Fin 3,ramifiedResidueFamilyMass 1:=by
                      apply Finset.sum_le_sum
                      intro a ha
                      let v:Eisˣ:=u*ramifiedOmegaUnit^a.1.val
                      rw [show u*lambda^m *omega^a.1.val*lambda^a.2.val= v*lambda^(m+a.2.val) by
                          simp only [v,Units.val_mul,Units.val_pow_eq_pow_val,ramifiedOmegaUnit_val,pow_add]
                          ring]
                      exact unramifiedGaussResidue_unit_lambda_norm_le v _
                    _=_:=by simp) ramifiedSourceFamilyConstant_nonneg])
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by norm_num) (m/6)))).trans_eq (by ring))
        (norm_nonneg (eisEmbedding (primaryGenerator J)))
      have hz:0≤3^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
      linarith
  obtain ⟨Cr,hCr,hr⟩:=show ∃C:ℝ,0<C ∧ ∀(side:Bool) (I J:Ideal Eis), primaryGenerator I≠0→primaryGenerator J≠0→Squarefree I→∀(u:Eisˣ) (m:ℕ), ‖ramifiedBesselValue side (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)‖≤ C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ by
      let V:ℂ:=((9*Real.sqrt 3/2:ℝ):ℂ)
      let A:ℝ:=‖(3:ℂ)^(2/3:ℂ)‖*‖V⁻¹‖
      let B:ℝ:=unramifiedCoefficientBaseBound*(3:ℝ)^(1/2:ℝ)
      have hA:0≤A:=by positivity
      have hB:0≤B:=mul_nonneg unramifiedCoefficientBaseBound_nonneg (Real.rpow_nonneg (by norm_num) _)
      refine ⟨1+6*A*B,by positivity,?_⟩
      intro side I J hI hJ hsq u m
      let h:= u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3
      let D:ℝ:=B*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖
      have hD:0≤D:=by positivity
      unfold ramifiedBesselValue
      split_ifs with hf
      · have hs:‖cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf‖≤6*D:=by
          have he:cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf=
              ∑i:RamifiedSixBranch,ramifiedSixWeight side h hf i (4/3)*
                (cubicBesselNormalizer h*unramifiedGaussResidue (ramifiedSixIndex side h hf i)):=by
            rw [ramifiedArithmeticResidue,Finset.mul_sum]
            ring
          rw [he]
          calc
            _≤∑i:RamifiedSixBranch,‖ramifiedSixWeight side h hf i (4/3)*
                (cubicBesselNormalizer h*unramifiedGaussResidue (ramifiedSixIndex side h hf i))‖:=norm_sum_le _ _
            _≤∑i:RamifiedSixBranch,D:=by
              apply Finset.sum_le_sum
              intro i hi
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_right (show ‖ramifiedSixWeight side h hf i (4/3)‖≤1 by
                  rcases i with i|i
                  · norm_num [ramifiedSixWeight,norm_mul,breveE_norm]
                  rcases i with i|i
                  · norm_num [ramifiedSixWeight,norm_mul,breveE_norm]
                  rcases i with i|i
                  · norm_num [ramifiedSixWeight,norm_mul,breveE_norm]
                  · unfold ramifiedSixWeight
                    dsimp only
                    split_ifs
                    · simp only [norm_mul,breveE_norm,mul_one]
                      norm_num only [norm_inv,norm_div,norm_one,Complex.norm_ofNat]
                      have hw:=ramifiedWeight_norm_scalar 1
                      norm_num only [pow_one,Nat.cast_ofNat] at hw
                      linarith [ramifiedDecayRatio_lt_one.le]
                    · simp) (norm_nonneg _)).trans
                (by simpa only [one_mul,D,B,h] using (show ‖cubicBesselNormalizer (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3)* unramifiedGaussResidue (ramifiedSixIndex side (u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3) hf i)‖≤ unramifiedCoefficientBaseBound*(3:ℝ)^(1/2:ℝ) *(3:ℝ)^((m:ℝ)/6)* ‖eisEmbedding (primaryGenerator J)‖ by
                    let h:= u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3
                    let idx:=ramifiedSixIndex side h hf i
                    have hcle:‖cubicBesselNormalizer h‖≤‖cubicBesselNormalizer idx‖:=by
                      rw [show ‖cubicBesselNormalizer idx‖= ‖cubicBesselNormalizer h‖*3^((ramifiedSixPower i:ℝ)/6) by
                          dsimp only [idx]
                          rw [ramifiedSixIndex_multiplier,mul_comm]
                          exact cubicBesselNormalizer_ramified_mul_norm h _ (ramifiedSixPower i)]
                      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_rpow (by norm_num) (by positivity))
                    have hexp:(ramifiedSixPower i+m:ℕ)/6≤(m:ℝ)/6+1/2:=by
                      have hr:(ramifiedSixPower i:ℝ)≤3:=by exact_mod_cast (show 2≤ramifiedSixPower i ∧ ramifiedSixPower i≤3 by
                          rcases i with i|i
                          · norm_num [ramifiedSixPower]
                          rcases i with i|i
                          · norm_num [ramifiedSixPower]
                          rcases i with i|i <;> norm_num [ramifiedSixPower]).2
                      push_cast
                      linarith
                    calc
                      _≤‖unramifiedResidualCoefficient idx‖:=by
                        rw [unramifiedResidualCoefficient,norm_mul,norm_mul]
                        gcongr
                      _≤_:= by
                              dsimp only [idx,h]
                              rw [ramifiedSixIndex_squarefree_cube]
                              exact unramifiedResidualCoefficient_squarefree_cube_bound I J hI hJ hsq
                                (ramifiedSixUnit side i*u) (ramifiedSixPower i+m)
                      _≤_:=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 3^(((ramifiedSixPower i+m:ℕ):ℝ)/6)≤ (3:ℝ)^((m:ℝ)/6)*(3:ℝ)^(1/2:ℝ) by
                            rw [←Real.rpow_add (by norm_num : (0:ℝ)<3)]
                            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) unramifiedCoefficientBaseBound_nonneg)
                          (norm_nonneg _)
                      _=_:=by ring))
            _=6*D:=by simp
        have he:‖3^(2/3:ℂ)*cubicBesselNormalizer h*ramifiedArithmeticResidue side h hf/V‖≤A*(6*D):=by
          rw [div_eq_mul_inv,mul_assoc ((3:ℂ)^(2/3:ℂ)),norm_mul,norm_mul]
          nlinarith
        refine he.trans ?_
        have hnonneg:0≤(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
        nlinarith
      · rw [norm_zero]
        positivity
  refine ⟨Cs+Cr,by positivity,?_⟩
  intro I J hI hJ hsq u m
  have hz:0≤3^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
  constructor
  · exact (hs I J hI hJ hsq u m).trans (by nlinarith)
  · intro side
    exact (hr side I J hI hJ hsq u m).trans (by nlinarith)

end

open CubicJacobiGlobal CompletedGauss

theorem sourceResidualFourierCoefficient_full_squarefree_cube_support (h:Eis) (hh:h≠0)
    (hB:sourceResidualFourierCoefficient h≠0) :
    ∃(u:Eisˣ) (m:ℕ) (I J:Ideal Eis),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h= u.val*lambda^m *primaryGenerator I* primaryGenerator J ^3 := by
  obtain ⟨n,u,m,hn,he⟩:=exists_primary_unit_lambda_factor h hh
  let T:Ideal Eis:=Ideal.span {n}
  have hT:primaryGenerator T=n:=primaryGenerator_span n (primary_ne_zero n hn) hn
  have hT0:primaryGenerator T≠0:=by grind
  have hparts:=thetaParts_mul_cube T (primaryGenerator_ne_zero_ideal T hT0) (by
      intro P hP
      exact ramifiedFunction_valuation_ne_two _
        (fun p hp hpp h hph k hk=>show sourceResidualFourierCoefficient (h*p^k)=0 by
            rw [sourceResidualFourierCoefficient,sourceArithmeticResidue_prime_power_table p hp hpp h hph k,hk]
            norm_num)
        T P hT0 hP u m (by grind))
  have hgen:primaryGenerator T=primaryGenerator (thetaSquarefreePart T)*
      primaryGenerator (thetaCubePart T) ^3:=by
    calc
      _=_:=congrArg primaryGenerator hparts.symm
      _=_:=by rw [primaryGenerator_mul,primaryGenerator_pow]
  refine ⟨u,m,thetaSquarefreePart T,thetaCubePart T,thetaSquarefreePart_squarefree T,by grind,by grind,?_⟩
  grind

end

section

open CompletedGauss

open PrimaryIdealUnitReindex (GoodIdeal)

abbrev ThetaPrimaryCubePair :=
  {I:Ideal Eis // Squarefree I ∧ primaryGenerator I≠0} ×
  {J:Ideal Eis // primaryGenerator J≠0}

def thetaPrimaryProduct (p : ThetaPrimaryCubePair) : GoodIdeal :=
  ⟨p.1.val*p.2.val^3,by
    rw [primaryGenerator_mul,primaryGenerator_pow]
    exact mul_ne_zero p.1.property.2 (pow_ne_zero 3 p.2.property)⟩

lemma thetaPrimaryProduct_injective : Function.Injective thetaPrimaryProduct := by
  intro p q he
  have h := squarefree_cube_decomposition_unique
    (primaryGenerator_ne_zero_ideal _ p.2.property)
    (primaryGenerator_ne_zero_ideal _ q.2.property) p.1.property.1 q.1.property.1 (congrArg Subtype.val he)
  grind

abbrev ThetaFullIndex := Eisˣ × ℕ × ThetaPrimaryCubePair

section
variable (p : ThetaFullIndex)

def thetaFullFrequency  :=
  p.1.val*lambda^p.2.1 *primaryGenerator p.2.2.1.val*
    primaryGenerator p.2.2.2.val ^3

lemma thetaFullFrequency_product :
    thetaFullFrequency p=p.1.val*(lambda^p.2.1*primaryGenerator (thetaPrimaryProduct p.2.2).val) := by
  simp only [thetaFullFrequency,thetaPrimaryProduct,primaryGenerator_mul,primaryGenerator_pow]
  ring

lemma thetaFullFrequency_ne_zero : thetaFullFrequency p≠0 := by
  rw [thetaFullFrequency_product]
  exact mul_ne_zero p.1.ne_zero
    (mul_ne_zero (pow_ne_zero _ PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
      (thetaPrimaryProduct p.2.2).property)

lemma thetaFullFrequency_span :
    Ideal.span {thetaFullFrequency p}=ramifiedIdeal^p.2.1*(thetaPrimaryProduct p.2.2).val := by
  rw [thetaFullFrequency_product,Ideal.span_singleton_mul_left_unit p.1.isUnit,
    lambdaFactor_generator_span]

end

theorem thetaFullFrequency_injective : Function.Injective thetaFullFrequency := by
  rintro ⟨u,m,p⟩ ⟨v,n,q⟩ he
  have hs := congrArg (fun x:Eis=>Ideal.span {x}) he
  rw [thetaFullFrequency_span,thetaFullFrequency_span] at hs
  have hmap : lambdaFactorMap (m,thetaPrimaryProduct p)=lambdaFactorMap (n,thetaPrimaryProduct q) :=
    Subtype.ext hs
  have hij := lambdaFactorMap_bijective.1 hmap
  have hmn : m=n := congrArg Prod.fst hij
  have hpq : p=q := thetaPrimaryProduct_injective (congrArg Prod.snd hij)
  subst n
  subst q
  have huv : u=v := by
    apply Units.ext
    have hh : lambda^m*primaryGenerator (thetaPrimaryProduct p).val≠0 :=
      mul_ne_zero (pow_ne_zero _ PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
        (thetaPrimaryProduct p).property
    apply mul_right_cancel₀ hh
    simpa only [thetaFullFrequency_product] using he
  subst v
  rfl

end

section

open CubicKubota EisensteinCuspModThree

open scoped MatrixGroups

structure SourceCuspDatum where
  gamma : levelTwo
  index : Fin 3
  lower_ne_zero :
    (integralComplexMatrix (gamma:SL(2,Eis))*integralComplexMatrix (cuspRepresentative index)) 1 0≠0

namespace SourceCuspDatum

variable (d : SourceCuspDatum)

def matrix  :=
  integralComplexMatrix d.gamma *integralComplexMatrix (cuspRepresentative d.index)

def point  := d.matrix 0 0/d.matrix 1 0

def dualPoint  := -d.matrix 1 1/d.matrix 1 0

def heightScale  := ‖d.matrix 1 0‖^2

def multiplier  := -star (levelTwoComplexCharacter d.gamma)/ d.matrix 1 0 ^2

lemma heightScale_pos : 0<d.heightScale :=
  sq_pos_of_pos (norm_pos_iff.mpr d.lower_ne_zero)

end SourceCuspDatum

lemma exists_sourceCuspDatum (a c : Eis) (hc : c≠0) :
    ∃d:SourceCuspDatum,d.point=eisEmbedding a/eisEmbedding c := by
  obtain ⟨M,hMc,hratio⟩:=exists_integral_matrix_cusp_ratio a c hc
  obtain ⟨G,j,T,hT,_,_,hM⟩:=three_cusp_decomposition M
  let g:SL(2,ℂ):=integralComplexMatrix G*integralComplexMatrix (cuspRepresentative j)
  have he:integralComplexMatrix M=g*integralComplexMatrix T:=by
    grind
  obtain ⟨hg,hr⟩:=upper_triangular_right_cusp_ratio g (integralComplexMatrix T) (by rw [integralComplexMatrix_apply,hT,map_zero]) (by
      rw [←he,integralComplexMatrix_apply]
      exact eisEmbedding_ne_zero hMc)
  refine ⟨⟨G,j,hg⟩,?_⟩
  change g 0 0/g 1 0=_
  rwa [←hr,←he]

section
variable (a c : Eis) (hc : c≠0)

def rationalSourceCusp  :=
  (exists_sourceCuspDatum a c hc).choose

lemma rationalSourceCusp_point :
    (rationalSourceCusp a c hc).point=eisEmbedding a/eisEmbedding c :=
  (exists_sourceCuspDatum a c hc).choose_spec

end

def sourceCuspZFamily (j) (z)  :=
  cuspZProfile (fun w=>cubicSourceConjugateFunction (integralComplexMatrix (cuspRepresentative j) • w)) z

theorem SourceCuspDatum.reflection (d : SourceCuspDatum) (v) (hv : 0<v) :
    cuspBarProfile cubicSourceConjugateFunction d.point v=
      d.multiplier/(v:ℂ)^2*sourceCuspZFamily d.index d.dualPoint ((d.heightScale*v)⁻¹) := by
  have he:=cuspBarProfile_conjugate_reflection_levelTwo d.gamma d.matrix
    (integralComplexMatrix (cuspRepresentative d.index)) rfl d.lower_ne_zero v hv
  rwa [reflectedCuspProfile_eq_inv_square] at he

variable (c : Eis) (hc : c≠0) (h : Eis⧸Ideal.span {c})

def finiteTwistCusp  :=
  rationalSourceCusp (-3*Quotient.out h) c hc

lemma finiteTwistCusp_point :
    (finiteTwistCusp c hc h).point=thetaFourierTranslation c h := by
  rw [finiteTwistCusp,rationalSourceCusp_point,thetaFourierTranslation,TraceLambdaPhase.eisLam_sq]
  simp only [map_mul,map_neg,map_ofNat]

end

lemma horizontalPhaseMultiplier_scaled_bar (freq) (r : ℝ) :
    1/2 *(horizontalPhaseMultiplier freq (1/ r)+
      Complex.I*horizontalPhaseMultiplier freq (Complex.I/ r))=
      2*Real.pi*Complex.I*star freq/ r := by
  simp only [horizontalPhaseMultiplier,star_mul,
    Complex.star_def,map_div₀,map_one,Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq,Complex.I_pow_three]
  ; ring

namespace SubexponentialBesselCoefficients

lemma scaled_fullFunction_horizontal_hasDerivAt (coeff : SubexponentialBesselCoefficients)
    (constant) (r : ℝ) (hr : 0<r) (v : ℝ) (hv : 0<v) (z direction) :
    HasDerivAt (fun t:ℝ=>coeff.fullFunction constant
      (upperPoint ((z+(t:ℂ)*direction)/(r:ℂ)) (v/r) (div_pos hv hr)))
      (∑'h:Eis,coeff.directionalTerm h (v/r) (z/(r:ℂ)) (direction/(r:ℂ))) 0 := by
  have h:=coeff.fullFunction_horizontal_hasDerivAt constant (v/r) (div_pos hv hr)
    (z/r) (direction/r) 0
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  grind

variable (coeff : SubexponentialBesselCoefficients)

lemma scaled_fullFunction_wirtingerBar
    (constant) (r : ℝ) (hr : 0<r) (v : ℝ) (hv : 0<v) (z) :
    horizontalWirtingerBar (fun w=>coeff.fullFunction constant
      (upperPoint (w/ r) (v/r) (div_pos hv hr))) z=
      ∑'h:Eis, 2*Real.pi*Complex.I*star (cuspFrequency h)/ r *coeff.term h (v/r,z/ r) := by
  have h1:=(coeff.scaled_fullFunction_horizontal_hasDerivAt constant r hr v hv z 1).deriv
  simp only [mul_one] at h1
  rw [horizontalWirtingerBar,h1,(coeff.scaled_fullFunction_horizontal_hasDerivAt constant r hr v hv z Complex.I).deriv, ←tsum_mul_left,←(coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/r) (1/r)).tsum_add ((coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/r) (Complex.I/r)).mul_left Complex.I),←tsum_mul_left]
  apply tsum_congr
  intro h
  unfold directionalTerm
  grind [horizontalPhaseMultiplier_scaled_bar]

def scaledConjugateZTerm
    (r v) (z) (h : Eis)  :=
  -2*Real.pi*Complex.I*cuspFrequency h/ r *star (coeff.term h (v/r,z/ r))

theorem scaledConjugate_wirtingerZ
    (constant) (r : ℝ) (hr : 0<r) (v : ℝ) (hv : 0<v) (z) :
    horizontalWirtingerZ (fun w=>star (coeff.fullFunction constant
      (upperPoint (w/(r:ℂ)) (v/r) (div_pos hv hr)))) z=
      ∑'h:Eis,coeff.scaledConjugateZTerm r v z h := by
  rw [horizontalWirtingerZ_star,coeff.scaled_fullFunction_wirtingerBar constant r hr v hv z,tsum_star]
  apply tsum_congr
  intro h
  unfold scaledConjugateZTerm
  simp

lemma scaledConjugateZTerm_zero
    (r v) (z) : coeff.scaledConjugateZTerm r v z 0=0 := by
  simp only [scaledConjugateZTerm,cuspFrequency,map_zero,zero_div,mul_zero,zero_mul]

lemma scaledConjugateZTerm_bessel
    (r) (hr : 0<r) (v) (hv : 0<v) (z) (h : Eis) (hh : h≠0) :
    coeff.scaledConjugateZTerm r v z h=
      -2*Real.pi*Complex.I*cuspFrequency h/ r *star (coeff.value h)* (v/r:ℝ) *
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*(v/r))*
          ShortDraftTrace.breveE (-cuspFrequency h*(z/ r)) := by
  rw [scaledConjugateZTerm,coeff.term_bessel h hh (v/r) (div_pos hv hr) (z/r), schlafliBesselK_cubic_real _ (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (norm_pos_iff.mpr (cuspFrequency_ne_zero h hh))) (div_pos hv hr))]
  simp only [star_mul,breveE_star,Complex.star_def,Complex.conj_ofReal,neg_mul]
  ring
