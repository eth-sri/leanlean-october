module

public import OAI.NumberTheory.DirichletL.Eisenstein.EntireMellinProfile

@[expose] public noncomputable section

namespace OAI.CubicEisenstein
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open UniqueFactorizationMonoid
open scoped ContDiff

section
open scoped MatrixGroups

section
open CubicJacobiGlobal CompletedGauss

lemma ramifiedFunction_valuation_ne_two (F:Eis→ℂ)
    (hzero:∀(p:Eis),Prime p→lambda^2∣p-1→∀h:Eis,¬p∣h→∀k:ℕ,k%3=2→F (h*p^k)=0)
    (I P:EisIdeal) (hI:primaryGenerator I≠0) (hP:P∈normalizedFactors I)
    (u:Eisˣ) (m:ℕ) (hF:F (u.val*lambda^m*primaryGenerator I)≠0) :
    (normalizedFactors I).count P%3≠2 := by
  have hI0:=primaryGenerator_ne_zero_ideal I hI
  have hprime:=prime_of_normalized_factor P hP
  let p:=primaryPrime P
  have hp0 :=primaryPrime_factor_ne_zero I P hI hP
  have hps:=primaryPrime_spec P hp0
  have hp :=primaryPrime_isPrime_of_mem I P hI <| Multiset.mem_toFinset.mpr hP
  obtain ⟨J,hJ,hnot⟩:=FiniteMultiplicity.of_prime_left hprime hI0 |>.exists_eq_pow_mul_and_not_dvd
  have hgen:primaryGenerator I=p^multiplicity P I*primaryGenerator J:=Eq.trans (congrArg primaryGenerator hJ) <| by
        rw [primaryGenerator_mul,primaryGenerator_pow]
        rw [show primaryGenerator P=p by
          rw [←hps.2.2.1,primaryGenerator_span p hp0 hps.2.2.2]]
  have hgJ:primaryGenerator J≠0:=fun hz => hI <| by rw [hgen,hz,mul_zero]
  have hpd:¬p∣primaryGenerator J:=by
    intro hd
    apply hnot
    rw [Ideal.dvd_iff_le,←hps.2.2.1,←primaryGenerator_spec J hgJ |>.1,
      Ideal.span_singleton_le_span_singleton]
    exact hd
  have hbase:¬p∣u.val*lambda^m*primaryGenerator J:=by
    intro hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact hp.not_isUnit <| (ramified_primary_coprime u m p hps.2.2.2 |>.of_mul_left_right).symm.isUnit_of_dvd hd
    · exact hpd hd
  have hcount:=multiplicity_eq_count_normalizedFactors hprime.irreducible hI0
  rw [normalize_normalized_factor P hP] at hcount
  intro hc
  apply hF
  rw [hgen,show u.val*lambda^m*(p^multiplicity P I*primaryGenerator J)=
    u.val*lambda^m*primaryGenerator J*p^multiplicity P I by ring]
  exact hzero p hp hps.2.2.2 _ hbase _ <| by rwa [hcount]

theorem ramifiedBesselValue_squarefree_cube_support (side:Bool) (h:Eis) (hh:h≠0)
    (hB:ramifiedBesselValue side h≠0) :
    ∃(u:Eisˣ) (m:ℕ) (I J:EisIdeal),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=(u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3 := by
  obtain ⟨n,u,m,hn,he⟩:=exists_primary_unit_lambda_factor h hh
  let T :=⟮n⟯
  have hT :=primaryGenerator_span n (primary_ne_zero n hn) hn
  have hT0:primaryGenerator T≠0:=by rw [hT]; exact primary_ne_zero n hn
  have hFT:ramifiedBesselValue side ((u.val*lambda^m)*primaryGenerator T)≠0:=by
    rw [hT,mul_comm]
    rwa [←he]
  have hparts:=thetaParts_mul_cube T (primaryGenerator_ne_zero_ideal T hT0) <| by
    intro P hP
    exact ramifiedFunction_valuation_ne_two (ramifiedBesselValue side)
      (fun p hp hpp h hph k hk=>ramifiedBesselValue_prime_power_vanish side p hp hpp h hph k hk)
      T P hT0 hP u m hFT
  have hgen:primaryGenerator T=primaryGenerator (thetaSquarefreePart T)*
      (primaryGenerator <| thetaCubePart T)^3:=Eq.trans (congrArg primaryGenerator hparts.symm) <| by rw [primaryGenerator_mul,primaryGenerator_pow]
  have hA:primaryGenerator (thetaSquarefreePart T)≠0:=fun hz => hT0 <| by rw [hgen,hz,zero_mul]
  have hC:primaryGenerator (thetaCubePart T)≠0:=fun hz => hT0 <| by simp [*]
  refine ⟨u,m,thetaSquarefreePart T,thetaCubePart T,thetaSquarefreePart_squarefree T,hA,hC,?_⟩
  rw [he,←hT,hgen]
  ring

end

section
open CubicJacobiGlobal CompletedGauss

lemma onceCuspScale_not_three_dvd (t:Eisˣ) : ¬(3:Eis)∣onceCuspScale t := by
  rintro ⟨z,hz⟩
  have hq:Ideal.absNorm ⟮onceCuspScale t⟯=3:=by
    simpa only [Fin.val_zero,pow_zero,mul_one] using onceCusp_q_absNorm t 0
  have he:=congrArg (fun x =>Ideal.absNorm ⟮x⟯) hz
  rw [hq,←Ideal.span_singleton_mul_span_singleton,map_mul,three_absNorm] at he
  omega

lemma onceCuspScale_lambda_dvd (t:Eisˣ) : lambda∣onceCuspScale t := by
  refine ⟨(t:Eis)*(traceRamifiedUnit:Eis),?_⟩
  rw [onceCuspScale,trace_eq_ramifiedUnit]
  ring

theorem ramifiedBesselValue_exact_lambda_valuation (side:Bool) (h:Eis)
    (hb:ramifiedBesselValue side h≠0) : lambda∣h ∧ ¬lambda^2∣h := by
  have hf:(3:Eis)∣h-onceCuspScale (ramifiedCuspScaleUnit side):=by
    by_contra hnot
    exact hb <| by simp only [ramifiedBesselValue,dite_eq_right hnot]
  have hl3 :=
    dvd_pow_self lambda (by decide : (2:ℕ)≠0) |>.trans lambda_sq_dvd_three
  constructor
  · have hd:=hl3.trans hf
    simpa using dvd_add hd
      <| onceCuspScale_lambda_dvd <| ramifiedCuspScaleUnit side
  · intro h2
    have h3 :=three_dvd_lambda_sq.trans h2
    exact onceCuspScale_not_three_dvd _ <| by
      convert dvd_sub h3 hf using 1 ; ring

end

section
open CubicJacobiGlobal CompletedGauss

lemma sourceResidualFourierCoefficient_prime_norm (p:Eis) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) :
    ‖sourceResidualFourierCoefficient <| h*p‖=‖sourceResidualFourierCoefficient h‖ := by
  have hp9:¬p∣9*h:=by
    simpa only [Units.val_one,pow_zero,one_mul,mul_one,mul_comm 9 h] using (ramified_prime_frequency_not_dvd h p hp hpp hph (1:Eisˣ) 0)
  rw [sourceResidualFourierCoefficient_prime_factor p hp hpp h hph,norm_mul,norm_div,
    primeCubicGauss_two_norm p hp hpp (9*h) hp9,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg <| norm_nonneg _,
    div_self <| norm_ne_zero_iff.mpr <| eisEmbedding_ne_zero hp.ne_zero,one_mul]

theorem sourceResidualFourierCoefficient_prime_product_norm {ι:Type*}
    (s:Finset ι) (p:ι→Eis) (hp:∀i∈s,Prime (p i))
    (hprimary:∀i∈s,lambda^2∣p i-1)
    (hpair:∀i∈s,∀j∈s,i≠j→IsCoprime (p i) (p j))
    (h:Eis) (hph:∀i∈s,¬p i∣h) :
    ‖sourceResidualFourierCoefficient <| h*(∏i∈s,p i)‖=‖sourceResidualFourierCoefficient h‖ := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    have hpi:=hp i <| Finset.mem_insert_self _ _
    have hpri:=hprimary i <| Finset.mem_insert_self _ _
    have hps :=fun j hj=>hp j <| Finset.mem_insert_of_mem hj
    have hprs :=fun j hj=>hprimary j <| Finset.mem_insert_of_mem hj
    have hpb:¬p i∣h*(∏j∈s,p j):=by
      intro hd
      rcases hpi.dvd_mul.mp hd with hd|hd
      · exact hph i (Finset.mem_insert_self _ _) hd
      · exact hpi.not_isUnit <| IsCoprime.prod_right (fun j hj=>
        hpair i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) <| by intro he;subst j;exact hi hj) |>.isUnit_of_dvd hd
    rw [Finset.prod_insert hi,show h*(p i*(∏j∈s,p j))=h*(∏j∈s,p j)*p i by ring,
      sourceResidualFourierCoefficient_prime_norm (p i) hpi hpri _ hpb]
    grind

lemma sourceResidualFourierCoefficient_ramified_bound (u:Eisˣ) (m:ℕ) :
    ‖sourceResidualFourierCoefficient <| u.val*lambda^m‖≤
      ‖cubicBesselNormalizer 1‖*(9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1)*
        (3:ℝ)^((m:ℝ)/6) := by
  rw [sourceResidualFourierCoefficient,norm_mul,show ‖cubicBesselNormalizer <| u.val*lambda^m‖=
      ‖cubicBesselNormalizer 1‖*(3:ℝ)^((m:ℝ)/6) by
    simpa only [one_mul] using cubicBesselNormalizer_ramified_mul_norm 1 u m]
  exact mul_le_mul_of_nonneg_left (sourceArithmeticResidue_unit_lambda_bound u m)
    (mul_nonneg (norm_nonneg _) <| Real.rpow_nonneg (show (0:ℝ)≤3 by norm_num) <| (m:ℝ)/6) |>.trans_eq <| by ring

lemma sourceResidualFourierCoefficient_squarefree_cube_norm (I J:EisIdeal)
    (hI:primaryGenerator I≠0) (hJ:primaryGenerator J≠0) (hsq:Squarefree I)
    (u:Eisˣ) (m:ℕ) :
    ‖sourceResidualFourierCoefficient <| u.val*lambda^m*primaryGenerator I*primaryGenerator J^3‖=
      ‖eisEmbedding <| primaryGenerator J‖*‖sourceResidualFourierCoefficient <| u.val*lambda^m‖ := by
  rw [sourceResidualFourierCoefficient_primary_cube _ hJ (primaryGenerator_spec J hJ).2 _
    <| mul_ne_zero (ramifiedElement_ne_zero u m) hI,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| norm_nonneg _]
  congr 1
  rw [primaryGenerator_squarefree_support I hI hsq]
  apply sourceResidualFourierCoefficient_prime_product_norm
  · exact fun P hP=>primaryPrime_isPrime_of_mem I P hI hP
  · exact fun P hP=>primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI <| Multiset.mem_toFinset.mp hP) |>.2.2.2
  · exact primaryPrime_support_coprime I hI
  · intro P hP hd
    have hp:=primaryPrime_isPrime_of_mem I P hI hP
    have hpp :=
      primaryPrime_spec P (primaryPrime_factor_ne_zero I P hI <| Multiset.mem_toFinset.mp hP) |>.2.2.2
    exact hp.not_isUnit <| ramified_primary_coprime u m _ hpp |>.of_mul_left_right.symm.isUnit_of_dvd hd

theorem sourceResidualFourierCoefficient_squarefree_cube_bound :
    ∃C:ℝ,0<C ∧ ∀(I J:EisIdeal),primaryGenerator I≠0→primaryGenerator J≠0→
      Squarefree I→∀(u:Eisˣ) (m:ℕ),
      ‖sourceResidualFourierCoefficient (u.val*lambda^m*primaryGenerator I*primaryGenerator J^3)‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖ := by
  let C :=‖cubicBesselNormalizer 1‖*(9*ramifiedSourceFamilyConstant*ramifiedResidueFamilyMass 1)
  have hC:0≤C:=by dsimp only [C]; exact mul_nonneg (norm_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) ramifiedSourceFamilyConstant_nonneg) (ramifiedResidueFamilyMass_nonneg _))
  refine ⟨1+C,by positivity,?_⟩
  intro I J hI hJ hsq u m
  rw [sourceResidualFourierCoefficient_squarefree_cube_norm I J hI hJ hsq u m]
  have he:=mul_le_mul_of_nonneg_left (sourceResidualFourierCoefficient_ramified_bound u m)
    (norm_nonneg (eisEmbedding (primaryGenerator J)))
  have hz:0≤(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding (primaryGenerator J)‖:=by positivity
  nlinarith

theorem three_cusp_coefficients_squarefree_cube_bound :
    ∃C:ℝ,0<C ∧ ∀(I J:EisIdeal),primaryGenerator I≠0→primaryGenerator J≠0→
      Squarefree I→∀(u:Eisˣ) (m:ℕ),
      ‖sourceResidualFourierCoefficient <| u.val*lambda^m*primaryGenerator I*primaryGenerator J^3‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding <| primaryGenerator J‖ ∧
      ∀side:Bool,‖ramifiedBesselValue side <| u.val*lambda^m*primaryGenerator I*primaryGenerator J^3‖≤
        C*(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding <| primaryGenerator J‖ := by
  obtain ⟨Cs,hCs,hs⟩:=sourceResidualFourierCoefficient_squarefree_cube_bound
  obtain ⟨Cr,hCr,hr⟩:=ramifiedBesselValue_squarefree_cube_bound
  refine ⟨Cs+Cr,by positivity,?_⟩
  intro I J hI hJ hsq u m
  have hz:0≤(3:ℝ)^((m:ℝ)/6)*‖eisEmbedding <| primaryGenerator J‖:=by positivity
  constructor
  · exact hs I J hI hJ hsq u m |>.trans <| by nlinarith
  · intro side
    exact hr side I J hI hJ hsq u m |>.trans <| by nlinarith

end
open CubicJacobiGlobal CompletedGauss

lemma sourceResidualFourierCoefficient_prime_power_vanish (p:Eis) (hp:Prime p)
    (hpp:lambda^2∣p-1) (h:Eis) (hph:¬p∣h) (k:ℕ) (hk:k%3=2) :
    sourceResidualFourierCoefficient (h*p^k)=0 := by
  rw [sourceResidualFourierCoefficient,sourceArithmeticResidue_prime_power_table p hp hpp h hph k,hk]
  norm_num

theorem sourceResidualFourierCoefficient_full_squarefree_cube_support (h:Eis) (hh:h≠0)
    (hB:sourceResidualFourierCoefficient h≠0) :
    ∃(u:Eisˣ) (m:ℕ) (I J:EisIdeal),Squarefree I ∧
      primaryGenerator I≠0 ∧ primaryGenerator J≠0 ∧
      h=(u.val*lambda^m)*primaryGenerator I*(primaryGenerator J)^3 := by
  obtain ⟨n,u,m,hn,he⟩:=exists_primary_unit_lambda_factor h hh
  let T :=⟮n⟯
  have hT :=primaryGenerator_span n (primary_ne_zero n hn) hn
  have hT0:primaryGenerator T≠0:=by rw [hT]; exact primary_ne_zero n hn
  have hv:∀P∈normalizedFactors T,(normalizedFactors T).count P%3≠2:=fun P hP => ramifiedFunction_valuation_ne_two (sourceResidualFourierCoefficient)
      sourceResidualFourierCoefficient_prime_power_vanish
      T P hT0 hP u m <| by
        rw [hT,mul_comm]
        rwa [←he]
  have hgen:primaryGenerator T=primaryGenerator (thetaSquarefreePart T)*
      (primaryGenerator <| thetaCubePart T)^3:=Eq.trans (congrArg primaryGenerator (thetaParts_mul_cube T (primaryGenerator_ne_zero_ideal T hT0) hv).symm) <| by rw [primaryGenerator_mul,primaryGenerator_pow]
  have hA:primaryGenerator (thetaSquarefreePart T)≠0:=fun hz => hT0 <| by rw [hgen,hz,zero_mul]
  have hC:primaryGenerator (thetaCubePart T)≠0:=fun hz => hT0 <| by simp [*]
  refine ⟨u,m,thetaSquarefreePart T,thetaCubePart T,thetaSquarefreePart_squarefree T,hA,hC,?_⟩
  rw [he,←hT,hgen]
  ring

end

section
open CompletedGauss
open PrimaryIdealUnitReindex (GoodIdeal)

abbrev ThetaPrimaryCubePair :=
  {I:EisIdeal // Squarefree I ∧ primaryGenerator I≠0} ×
  {J:EisIdeal // primaryGenerator J≠0}

def thetaPrimaryProduct (p : ThetaPrimaryCubePair) : GoodIdeal :=
  ⟨p.1.val*p.2.val^3,by
    rw [primaryGenerator_mul,primaryGenerator_pow]
    exact mul_ne_zero p.1.property.2 <| pow_ne_zero 3 p.2.property⟩

lemma thetaPrimaryProduct_injective : Function.Injective thetaPrimaryProduct := by
  intro p q he
  have h := squarefree_cube_decomposition_unique
    (primaryGenerator_ne_zero_ideal _ p.2.property)
    (primaryGenerator_ne_zero_ideal _ q.2.property) p.1.property.1 q.1.property.1 <| congrArg Subtype.val he
  grind

abbrev ThetaFullIndex := Eisˣ × ℕ × ThetaPrimaryCubePair

section
variable (p : ThetaFullIndex)

def thetaFullFrequency : Eis :=
  p.1.val*lambda^p.2.1*primaryGenerator p.2.2.1.val*
    primaryGenerator p.2.2.2.val^3

lemma thetaFullFrequency_product :
    thetaFullFrequency p=p.1.val*(lambda^p.2.1*primaryGenerator (thetaPrimaryProduct p.2.2).val) := by
  simp only [thetaFullFrequency,thetaPrimaryProduct,primaryGenerator_mul,primaryGenerator_pow]
  ring

lemma thetaFullFrequency_ne_zero : thetaFullFrequency p≠0 := by
  rw [thetaFullFrequency_product]
  exact mul_ne_zero p.1.ne_zero
    <| mul_ne_zero (pow_ne_zero _ PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero)
      (thetaPrimaryProduct p.2.2).property

lemma thetaFullFrequency_span :
    ⟮thetaFullFrequency p⟯=ramifiedIdeal^p.2.1*(thetaPrimaryProduct p.2.2).val := by
  rw [thetaFullFrequency_product,Ideal.span_singleton_mul_left_unit p.1.isUnit,
    lambdaFactor_generator_span]

end

theorem thetaFullFrequency_injective : Function.Injective thetaFullFrequency := by
  rintro ⟨u,m,p⟩ ⟨v,n,q⟩ he
  have hs := congrArg (fun x:Eis=>⟮x⟯) he
  rw [thetaFullFrequency_span,thetaFullFrequency_span] at hs
  have hmap : lambdaFactorMap (m,thetaPrimaryProduct p)=lambdaFactorMap (n,thetaPrimaryProduct q) :=
    Subtype.ext hs
  have hij := lambdaFactorMap_bijective.1 hmap
  have hmn : m=n := congrArg Prod.fst hij
  have hpq : p=q := thetaPrimaryProduct_injective <| congrArg Prod.snd hij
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
open scoped MatrixGroups
open CubicKubota EisensteinCuspModThree

structure SourceCuspDatum where
  gamma : levelTwo
  index : Fin 3
  lower_ne_zero :
    (integralComplexMatrix (gamma:SL(2,Eis))*integralComplexMatrix (cuspRepresentative index)) 1 0≠0

namespace SourceCuspDatum

variable (d : SourceCuspDatum)

def matrix : SL(2,ℂ) :=
  integralComplexMatrix (d.gamma:SL(2,Eis))*integralComplexMatrix (cuspRepresentative d.index)

def point : ℂ := d.matrix 0 0/d.matrix 1 0
def dualPoint : ℂ := -d.matrix 1 1/d.matrix 1 0
def heightScale : ℝ := ‖d.matrix 1 0‖^2
def multiplier : ℂ := -star (levelTwoComplexCharacter d.gamma)/d.matrix 1 0^2

lemma heightScale_pos : 0<d.heightScale :=
  sq_pos_of_pos <| norm_pos_iff.mpr d.lower_ne_zero

end SourceCuspDatum

section
variable (a c : Eis) (hc : c≠0)
include hc

lemma exists_sourceCuspDatum :
    ∃d:SourceCuspDatum,d.point=eisEmbedding a/eisEmbedding c := by
  obtain ⟨M,hMc,hratio⟩:=exists_integral_matrix_cusp_ratio a c hc
  obtain ⟨G,j,T,hT,_,_,hM⟩:=three_cusp_decomposition M
  let g :=integralComplexMatrix (G:SL(2,Eis))*integralComplexMatrix (cuspRepresentative j)
  have he:integralComplexMatrix M=g*integralComplexMatrix T:=by
    rw [hM,map_mul,map_mul]
  have ht:integralComplexMatrix T 1 0=0:=by rw [integralComplexMatrix_apply,hT,map_zero]
  obtain ⟨hg,hr⟩:=upper_triangular_right_cusp_ratio g (integralComplexMatrix T) ht <| by
    rw [←he,integralComplexMatrix_apply]
    exact eisEmbedding_ne_zero hMc
  refine ⟨⟨G,j,hg⟩,?_⟩
  change g 0 0/g 1 0=_
  rw [←hr,←he]
  exact hratio

def rationalSourceCusp : SourceCuspDatum :=
  exists_sourceCuspDatum a c hc |>.choose

lemma rationalSourceCusp_point :
    (rationalSourceCusp a c hc).point=eisEmbedding a/eisEmbedding c :=
  exists_sourceCuspDatum a c hc |>.choose_spec

end

def sourceCuspZFamily (j : Fin 3) (z : ℂ) : ℝ→ℂ :=
  cuspZProfile (fun w=>cubicSourceConjugateFunction <| integralComplexMatrix (cuspRepresentative j) • w) z

theorem SourceCuspDatum.reflection (d : SourceCuspDatum) (v : ℝ) (hv : 0<v) :
    cuspBarProfile cubicSourceConjugateFunction d.point v=
      d.multiplier/(v:ℂ)^2*sourceCuspZFamily d.index d.dualPoint ((d.heightScale*v)⁻¹) := by
  have he:=cuspBarProfile_conjugate_reflection_levelTwo d.gamma d.matrix
    (integralComplexMatrix <| cuspRepresentative d.index) rfl d.lower_ne_zero v hv
  rw [reflectedCuspProfile_eq_inv_square] at he
  exact he

variable (c : Eis) (hc : c≠0) (h : Eis⧸⟮c⟯)

def finiteTwistCusp : SourceCuspDatum :=
  rationalSourceCusp (-3*Quotient.out h) c hc

lemma finiteTwistCusp_point :
    (finiteTwistCusp c hc h).point=thetaFourierTranslation c h := by
  rw [finiteTwistCusp,rationalSourceCusp_point,thetaFourierTranslation,TraceLambdaPhase.eisLam_sq]
  simp only [map_mul,map_neg,map_ofNat]

end

lemma horizontalPhaseMultiplier_scaled_bar (freq : ℂ) (r : ℝ) :
    (1/2:ℂ)*(horizontalPhaseMultiplier freq (1/(r:ℂ))+
      Complex.I*horizontalPhaseMultiplier freq (Complex.I/(r:ℂ)))=
      2*Real.pi*Complex.I*star freq/(r:ℂ) := by
  simp only [horizontalPhaseMultiplier,star_mul,
    Complex.star_def,map_div₀,map_one,Complex.conj_ofReal,Complex.conj_I]
  ring_nf
  norm_num [Complex.I_sq,Complex.I_pow_three]
  ; ring

namespace SubexponentialBesselCoefficients

variable (coeff : SubexponentialBesselCoefficients)

section
variable (constant : ℂ) (r : ℝ) (hr : 0<r) (v : ℝ) (hv : 0<v)

lemma scaled_fullFunction_horizontal_hasDerivAt (z direction : ℂ) :
    HasDerivAt (fun t:ℝ=>coeff.fullFunction constant
      <| upperPoint ((z+(t:ℂ)*direction)/(r:ℂ)) (v/r) <| div_pos hv hr)
      (∑'h:Eis,coeff.directionalTerm h (v/r) (z/(r:ℂ)) (direction/(r:ℂ))) 0 := by
  have h:=coeff.fullFunction_horizontal_hasDerivAt constant (v/r) (div_pos hv hr)
    (z/(r:ℂ)) (direction/(r:ℂ)) 0
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  convert h using 1
  funext t
  congr 2
  ring

lemma scaled_fullFunction_wirtingerBar (z : ℂ) :
    horizontalWirtingerBar (fun w=>coeff.fullFunction constant
      <| upperPoint (w/(r:ℂ)) (v/r) <| div_pos hv hr) z=
      ∑'h:Eis,2*Real.pi*Complex.I*star (cuspFrequency h)/(r:ℂ)*coeff.term h (v/r,z/(r:ℂ)) := by
  have h1:=coeff.scaled_fullFunction_horizontal_hasDerivAt constant r hr v hv z 1 |>.deriv
  have hI:=coeff.scaled_fullFunction_horizontal_hasDerivAt constant r hr v hv z Complex.I |>.deriv
  simp only [mul_one] at h1
  rw [horizontalWirtingerBar,h1,hI]
  have hs1:=coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/(r:ℂ)) <| 1/(r:ℂ)
  rw [←tsum_mul_left,←hs1.tsum_add <| coeff.directionalTerm_summable (v/r) (div_pos hv hr) (z/(r:ℂ)) (Complex.I/(r:ℂ)) |>.mul_left Complex.I,←tsum_mul_left]
  apply tsum_congr
  intro h
  unfold directionalTerm
  linear_combination coeff.term h (v/r,z/(r:ℂ))*horizontalPhaseMultiplier_scaled_bar (cuspFrequency h) r

end

def scaledConjugateZTerm (r v : ℝ) (z : ℂ) (h : Eis) : ℂ :=
  -2*Real.pi*Complex.I*cuspFrequency h/(r:ℂ)*star (coeff.term h (v/r,z/(r:ℂ)))

theorem scaledConjugate_wirtingerZ
    (constant : ℂ) (r : ℝ) (hr : 0<r) (v : ℝ) (hv : 0<v) (z : ℂ) :
    horizontalWirtingerZ (fun w=>star <| coeff.fullFunction constant
      <| upperPoint (w/(r:ℂ)) (v/r) <| div_pos hv hr) z=
      ∑'h:Eis,coeff.scaledConjugateZTerm r v z h := by
  rw [horizontalWirtingerZ_star,coeff.scaled_fullFunction_wirtingerBar constant r hr v hv z,tsum_star]
  apply tsum_congr
  intro h
  unfold scaledConjugateZTerm
  simp

lemma scaledConjugateZTerm_zero
    (r v : ℝ) (z : ℂ) : coeff.scaledConjugateZTerm r v z 0=0 := by
  simp only [scaledConjugateZTerm,cuspFrequency,map_zero,zero_div,mul_zero,zero_mul]

lemma scaledConjugateZTerm_bessel
    (r : ℝ) (hr : 0<r) (v : ℝ) (hv : 0<v) (z : ℂ) (h : Eis) (hh : h≠0) :
    coeff.scaledConjugateZTerm r v z h=
      -2*Real.pi*Complex.I*cuspFrequency h/(r:ℂ)*star (coeff.value h)*((v/r:ℝ):ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*(v/r))*
          ShortDraftTrace.breveE (-cuspFrequency h*(z/(r:ℂ))) := by
  rw [scaledConjugateZTerm,coeff.term_bessel h hh (v/r) (div_pos hv hr) <| z/(r:ℂ)]
  rw [schlafliBesselK_cubic_real _ <| mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      <| norm_pos_iff.mpr <| cuspFrequency_ne_zero h hh) <| div_pos hv hr]
  simp only [star_mul,breveE_star,Complex.star_def,Complex.conj_ofReal,neg_mul]
  ring

end SubexponentialBesselCoefficients

end OAI.CubicEisenstein

namespace OAI
open MeasureTheory
open scoped Topology
open Complex
open scoped Classical
open ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace CubicEisenstein

section
open scoped MatrixGroups
open EisensteinCuspModThree

section
variable (j : Fin 3)

def sourceCuspCoefficients : SubexponentialBesselCoefficients :=
  ![sourceBesselCoefficients,ramifiedBesselCoefficients false,ramifiedBesselCoefficients true] j

def sourceCuspScale : ℝ := ![1,3,3] j
def sourceCuspBesselConstant : ℂ := ![3*Real.pi*constantArithmeticResidue,0,0] j

lemma sourceCuspScale_pos : 0<sourceCuspScale j := by
  fin_cases j <;> norm_num [sourceCuspScale]

end

lemma ramifiedSource_scaled_fullFunction (side : Bool) (v : ℝ) (hv : 0<v) (z : ℂ) :
    ramifiedSourceFunction (ramifiedCuspRoot side:Eis) (upperPoint z v hv)=
      (ramifiedBesselCoefficients side).fullFunction 0
        (upperPoint (z/3) (v/3) <| by positivity) := by
  rw [ramifiedSource_eq_series]
  simp only [SubexponentialBesselCoefficients.fullFunction,zero_mul,zero_add,
    SubexponentialBesselCoefficients.function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]

variable (j : Fin 3)

theorem sourceCusp_bessel_expansion (v : ℝ) (hv : 0<v) (z : ℂ) :
    cubicSourceResidualFunction (integralComplexMatrix (cuspRepresentative j) • upperPoint z v hv)=
      (sourceCuspCoefficients j).fullFunction (sourceCuspBesselConstant j)
        (upperPoint (z/(sourceCuspScale j:ℂ)) (v/sourceCuspScale j)
          <| div_pos hv <| sourceCuspScale_pos j) := by
  fin_cases j
  · simpa [sourceCuspCoefficients,sourceCuspBesselConstant,sourceCuspScale,cuspRepresentative,cuspParameter,
      lowerCuspMatrix_zero,sourceBesselFunction] using congrFun cubicSourceResidualFunction_eq_bessel <| upperPoint z v hv
  · exact ramifiedSource_scaled_fullFunction false v hv z
  · exact ramifiedSource_scaled_fullFunction true v hv z

variable (z : ℂ) (v : ℝ)

def sourceCuspZTerm (h : Eis) : ℂ :=
  sourceCuspCoefficients j |>.scaledConjugateZTerm (sourceCuspScale j) v z h

theorem sourceCuspZFamily_series (hv : 0<v) :
    sourceCuspZFamily j z v=∑'h:Eis,sourceCuspZTerm j z v h := by
  rw [sourceCuspZFamily,cuspZProfile_positive _ _ _ hv]
  have he : (fun w=>cubicSourceConjugateFunction <| integralComplexMatrix (cuspRepresentative j) • upperPoint w v hv)=
      fun w=>star <| sourceCuspCoefficients j |>.fullFunction (sourceCuspBesselConstant j)
        <| upperPoint (w/(sourceCuspScale j:ℂ)) (v/sourceCuspScale j) <| div_pos hv <| sourceCuspScale_pos j := by
    funext w
    exact congrArg star <| sourceCusp_bessel_expansion j v hv w
  rw [he]
  exact sourceCuspCoefficients j |>.scaledConjugate_wirtingerZ (sourceCuspBesselConstant j)
    (sourceCuspScale j) (sourceCuspScale_pos j) v hv z

lemma sourceCuspZTerm_zero : sourceCuspZTerm j z v 0=0 :=
  sourceCuspCoefficients j |>.scaledConjugateZTerm_zero _ _ _

lemma sourceCuspZTerm_bessel (hv : 0<v)
    (h : Eis) (hh : h≠0) :
    sourceCuspZTerm j z v h=
      -2*Real.pi*Complex.I*cuspFrequency h/(sourceCuspScale j:ℂ)*
        star (sourceCuspCoefficients j |>.value h)*((v/sourceCuspScale j:ℝ):ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*(v/sourceCuspScale j))*
          ShortDraftTrace.breveE (-cuspFrequency h*(z/(sourceCuspScale j:ℂ))) :=
  sourceCuspCoefficients j |>.scaledConjugateZTerm_bessel _ (sourceCuspScale_pos j) v hv z h hh

end

def sourceCuspRadialLength (h : Eis) : ℝ := if h=0 then 1 else ‖eisEmbedding h‖^2

section
variable (j : Fin 3)

def sourceCuspRadialScale : ℝ := thetaBesselScale/sourceCuspScale j

def sourceCuspRadialBaseCoefficient (h : Eis) : ℂ :=
  -2*Real.pi*Complex.I*cuspFrequency h*star (sourceCuspCoefficients j |>.value h)/
    ((sourceCuspScale j:ℂ)^2*(sourceCuspRadialLength h:ℂ))

def sourceCuspRadialCoefficient (z : ℂ) (h : Eis) : ℂ :=
  sourceCuspRadialBaseCoefficient j h*
    ShortDraftTrace.breveE (-cuspFrequency h*(z/(sourceCuspScale j:ℂ)))

end

lemma sourceCuspRadialLength_pos (h : Eis) : 0<sourceCuspRadialLength h := by
  by_cases hh:h=0
  · simp only [sourceCuspRadialLength,ite_eq_left hh,zero_lt_one]
  · rw [sourceCuspRadialLength,ite_eq_right hh]
    exact sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hh

section
variable (j : Fin 3)

lemma sourceCuspRadialScale_pos : 0<sourceCuspRadialScale j :=
  div_pos thetaBesselScale_pos <| sourceCuspScale_pos j

lemma sourceCuspRadialCoefficient_norm (z : ℂ) (h : Eis) :
    ‖sourceCuspRadialCoefficient j z h‖=‖sourceCuspRadialBaseCoefficient j h‖ := by
  rw [sourceCuspRadialCoefficient,norm_mul,breveE_norm,mul_one]

lemma sourceCuspRadialCoefficient_zero (z : ℂ) :
    sourceCuspRadialCoefficient j z 0=0 := by
  simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,cuspFrequency,
    map_zero,zero_div,mul_zero,zero_mul]

end

lemma sourceCuspRadialLength_frequency (h : Eis) (hh : h≠0) :
    ‖cuspFrequency h‖=thetaBesselScale*Real.sqrt (sourceCuspRadialLength h) := by
  rw [cuspFrequency_eq_thetaFrequencyScale,norm_mul,sourceCuspRadialLength,ite_eq_right hh,
    Real.sqrt_sq <| norm_nonneg _]
  rfl

variable (j : Fin 3) (z : ℂ) (v : ℝ) (hv : 0<v)
include hv

theorem sourceCuspZTerm_eq_radial (h : Eis) :
    sourceCuspZTerm j z v h=
      sourceCuspRadialCoefficient j z h*(sourceCuspRadialLength h:ℂ)*(v:ℂ)*
        schlafliBesselK (1/3) (4*Real.pi*sourceCuspRadialScale j*Real.sqrt (sourceCuspRadialLength h)*v) := by
  by_cases hh:h=0
  · subst h
    rw [sourceCuspZTerm_zero,sourceCuspRadialCoefficient_zero]
    ring
  · rw [sourceCuspZTerm_bessel j z v hv h hh,sourceCuspRadialLength_frequency h hh]
    rw [show 4*Real.pi*(thetaBesselScale*Real.sqrt (sourceCuspRadialLength h))*(v/sourceCuspScale j)=
        4*Real.pi*sourceCuspRadialScale j*Real.sqrt (sourceCuspRadialLength h)*v by
      unfold sourceCuspRadialScale
      ring]
    simp only [sourceCuspRadialCoefficient,sourceCuspRadialBaseCoefficient,Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr (sourceCuspScale_pos j).ne',Complex.ofReal_ne_zero.mpr (sourceCuspRadialLength_pos h).ne']

theorem sourceCuspZFamily_eq_radialBesselProfile :
    sourceCuspZFamily j z v=
      radialBesselProfile sourceCuspRadialLength (sourceCuspRadialCoefficient j z) (sourceCuspRadialScale j) v := by
  rw [sourceCuspZFamily_series j z v hv]
  exact tsum_congr <| sourceCuspZTerm_eq_radial j z v hv

end CubicEisenstein

namespace CompletedGauss

lemma positive_nat_pow_cpow (x:ℝ) (hx:0≤x) (n:ℕ) (s:ℂ) :
    ((x^n:ℝ):ℂ)^s=((x:ℂ)^s)^n := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [pow_succ,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (pow_nonneg hx n) hx,
        hn,pow_succ]

lemma positive_reflection_powers (Q u d X r:ℝ)
    (hQ:0<Q) (hu:0<u) (hd:0<d) (hX:0<X) (hr:0<r) (w:ℂ) :
    (Q:ℂ)^(1+2*w)*(u:ℂ)^(2-2*w)*(2:ℂ)^(4*w)/(d:ℂ)^(2+2*w)*
      (X:ℂ)^(-w)*(r:ℂ)^(-w)=
      ((Q*(u/d)^2:ℝ):ℂ)*((u^2*d^2*X*r/(16*Q^2):ℝ):ℂ)^(-w) := by
  have hQ0 :=Complex.ofReal_ne_zero.mpr hQ.ne'
  have hu0 :=Complex.ofReal_ne_zero.mpr hu.ne'
  have hd0 :=Complex.ofReal_ne_zero.mpr hd.ne'
  have hQp:(Q:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr <| Or.inl hQ0
  have hup:(u:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr <| Or.inl hu0
  have hdp:(d:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr <| Or.inl hd0
  have hXp:(X:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr <| Or.inl <| Complex.ofReal_ne_zero.mpr hX.ne'
  have hrp:(r:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr <| Or.inl <| Complex.ofReal_ne_zero.mpr hr.ne'
  have h2p:(2:ℂ)^w≠0:=Complex.cpow_ne_zero_iff.mpr <| Or.inl <| by norm_num
  have h16:((16:ℝ):ℂ)^w=((2:ℂ)^w)^4 := by
    have hh:=positive_nat_pow_cpow 2 (by norm_num) 4 w
    norm_num only [show (2:ℝ)^4=16 by norm_num] at hh
    exact hh
  have hy:((u^2*d^2*X*r/(16*Q^2):ℝ):ℂ)^w=
      ((u:ℂ)^w)^2*((d:ℂ)^w)^2*(X:ℂ)^w*(r:ℂ)^w/
        (((2:ℂ)^w)^4*((Q:ℂ)^w)^2) := by
    rw [Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg (by positivity) <| by positivity,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hr.le,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hX.le,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) <| by positivity,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by norm_num) <| by positivity,
      positive_nat_pow_cpow u hu.le,positive_nat_pow_cpow d hd.le,
      positive_nat_pow_cpow Q hQ.le,h16]
  rw [Complex.cpow_add _ _ hQ0,Complex.cpow_one,
    Complex.cpow_sub _ _ hu0,Complex.cpow_add _ _ hd0]
  simp only [Complex.cpow_ofNat_mul,Complex.cpow_ofNat]
  rw [Complex.cpow_neg,Complex.cpow_neg,Complex.cpow_neg,hy]
  push_cast
  field_simp

theorem bessel_reflection_scale (q d Q X r:ℝ)
    (hq:0<q) (hd:0<d) (hQ:0<Q) (hX:0<X) (hr:0<r) (w:ℂ) :
    (Q:ℂ)^(2-2*(1/2-w))*besselReflectionFactor q d (1/2-w)*
      (X:ℂ)^(-w)*(r:ℂ)^(-w)=
      ((Q*(q/d)^2:ℝ):ℂ)*
        ((CubicReflectionKernel.paperScale*(27*q^2*d^2*X*r/Q^2):ℝ):ℂ)^(-w) := by
  have he:=positive_reflection_powers Q (4*Real.pi*q) (4*Real.pi*d) X r
    hQ (by positivity) (by positivity) hX hr w
  have hp:Q*(4*Real.pi*q/(4*Real.pi*d))^2=Q*(q/d)^2 := by
    field_simp
  have hy:(4*Real.pi*q)^2*(4*Real.pi*d)^2*X*r/(16*Q^2)=
      CubicReflectionKernel.paperScale*(27*q^2*d^2*X*r/Q^2) := by
    unfold CubicReflectionKernel.paperScale
    ring
  rw [hp,hy] at he
  unfold besselReflectionFactor
  convert he using 1 ; congr 2 ; ring_nf

end CompletedGauss

namespace CubicReflectionKernel

variable (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0<v0) (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
include hv0 hVs hV

lemma paperKernel_three_halves (x:ℝ) (hx:0<x) :
    paperKernel V x=(1/(2*Real.pi):ℂ)*∫t:ℝ,
      ((paperScale*x:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
        mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I) := by
  have he:=mellinInv_euler_shift V v0 v1 hv0 hVs hV 2 0 (3/2) (by norm_num)
    (paperScale*x) <| mul_pos paperScale_pos hx
  have hl:mellinInv 0 (mellinEulerData V 0) (paperScale*x)=paperKernel V x:=by
    rw [show mellinEulerData V 0=(fun s:ℂ=>mellin V (-s)*gammaMultiplier s) by
      funext s
      simp only [mellinEulerData,pow_zero,one_mul,mellinData]]
    rfl
  rw [hl] at he
  simpa only [mellinInv,smul_eq_mul,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] using he

lemma paperKernel_three_halves_bound :
    ∃C:ℝ,0<C ∧ ∀x:ℝ,0<x→‖paperKernel V x‖≤C*(paperScale*x)^(-(3/2:ℝ)) := by
  obtain ⟨C,hC,hb⟩:=mellinInv_euler_line_bound V v0 v1 hv0 hVs hV 2 0
  refine ⟨C,hC,?_⟩
  intro x hx
  have he:=mellinInv_euler_shift V v0 v1 hv0 hVs hV 2 0 (3/2) (by norm_num)
    (paperScale*x) <| mul_pos paperScale_pos hx
  have hl:mellinInv 0 (mellinEulerData V 0) (paperScale*x)=paperKernel V x:=by
    rw [show mellinEulerData V 0=(fun s:ℂ=>mellin V (-s)*gammaMultiplier s) by
      funext s
      simp only [mellinEulerData,pow_zero,one_mul,mellinData]]
    rfl
  rw [hl] at he
  rw [he]
  exact hb (3/2) (by norm_num) (paperScale*x) <| mul_pos paperScale_pos hx

end CubicReflectionKernel

namespace CompletedGauss

section
open CubicReflectionKernel

theorem paperKernel_weighted_mellin {α:Type*} [Countable α]
    (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (has:Summable fun i=>‖a i‖*r i^(-(3/2:ℝ)))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0<v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (c:ℝ) (hc:0<c) :
    (∑'i,a i*paperKernel V (c*r i))=(1/(2*Real.pi):ℂ)*∫t:ℝ,
      (∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
        (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
          mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I)) := by
  let M:ℝ→ℂ:=fun t=>((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
    mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I)
  have hM:Integrable M:=by
    simpa only [M,inverseMellinIntegrand,Complex.ofReal_div,Complex.ofReal_ofNat] using
      inverseMellinIntegrand_vertical_integrable V v0 v1 hv0 hVs hV 2 0 (3/2)
        (by norm_num) (paperScale*c) <| mul_pos paperScale_pos hc
  have hi (i:α) : a i*paperKernel V (c*r i)=(1/(2*Real.pi):ℂ)*∫t:ℝ,
      a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I))*M t := by
    rw [paperKernel_three_halves V v0 v1 hv0 hVs hV _ <| mul_pos hc <| hr i,
      ←mul_assoc,mul_comm <| a i,mul_assoc,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [show paperScale*(c*r i)=paperScale*c*r i by ring,
      Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (mul_pos paperScale_pos hc).le (hr i).le]
    dsimp only [M]
    ring
  simp_rw [hi]
  rw [tsum_mul_left]
  congr 1
  simpa only [M,Complex.ofReal_div,Complex.ofReal_ofNat] using
    weighted_vertical_sum_integral r hr a (3/2) has M hM

end
open CubicEisenstein CubicReflectionKernel

lemma besselSmoothingIntegrand_reflected_kernel_line {α:Type*} [Countable α]
    (F:ℝ→ℂ) (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (q d Q:ℝ) (hq:0<q) (hd:0<d) (hQ:0<Q) (A:ℂ)
    (hreflect:∀v:ℝ,0<v→F v=A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable fun i=>‖a i‖*r i^(-(3/2:ℝ)))
    (V:ℝ→ℂ) (X:ℝ) (hX:0<X) (t:ℝ) :
    besselSmoothingIntegrand F q V X ((-1:ℂ)+(-t)*Complex.I)=
      A*((Q*(q/d)^2:ℝ):ℂ)*
        ((∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
          (((paperScale*(27*q^2*d^2*X/Q^2):ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
            mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I))) := by
  let s :=(-1:ℂ)+(-t)*Complex.I
  let w :=(3/2:ℂ)+t*Complex.I
  have hs:s.re-1/2=-(3/2:ℝ):=by dsimp [s];norm_num
  have hslt:s.re<4/3:=by dsimp [s];norm_num
  have hsum:Summable fun i=>‖a i‖*r i^(s.re-1/2):=by simpa only [hs] using has
  have hsw:1/2-w=s:=by dsimp [s,w];ring
  have hw:1/2-s=w:=by rw [←hsw];ring
  have hsw':s-1/2=-w:=by rw [←hsw];ring
  have hp:=bessel_reflection_scale q d Q X 1 hq hd hQ hX (by norm_num) w
  simp only [hsw,Complex.ofReal_one,Complex.one_cpow,mul_one] at hp
  have he:=continuedBesselDirichlet_reflection F r hr a q d Q hd hQ A hreflect s hslt hsum
  change besselSmoothingIntegrand F q V X s=_
  rw [besselSmoothingIntegrand,he,hw,hsw']
  change _=A*((Q*(q/d)^2:ℝ):ℂ)*
    ((∑'i,a i*(r i:ℂ)^(-w))*
      (((paperScale*(27*q^2*d^2*X/Q^2):ℝ):ℂ)^(-w)*mellinEulerData V 0 w))
  rw [mellinEulerData,pow_zero,one_mul,mellinData]
  grind

end CompletedGauss

namespace CompletedGauss
open CubicEisenstein CubicReflectionKernel

theorem besselSmoothingIntegral_reflected_kernel {α:Type*} [Countable α]
    (F:ℝ→ℂ) (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (q d Q:ℝ) (hq:0<q) (hd:0<d) (hQ:0<Q) (A:ℂ)
    (hreflect:∀v:ℝ,0<v→F v=A*((v:ℂ)^(-2:ℂ)*radialBesselProfile r a d ((Q*v)⁻¹)))
    (has:Summable fun i=>‖a i‖*r i^(-(3/2:ℝ)))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0<v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (X:ℝ) (hX:0<X) :
    (1/(2*Real.pi):ℂ)*∫t:ℝ,besselSmoothingIntegrand F q V X ((-1:ℂ)+t*Complex.I)=
      A*(Q:ℂ)*((q/d:ℝ):ℂ)^2*
        ∑'i,a i*paperKernel V (27*q^2*d^2*X*r i/Q^2) := by
  let c :=27*q^2*d^2*X/Q^2
  have hc:0<c:=by dsimp [c];positivity
  let M:ℝ→ℂ:=fun t=>(∑'i,a i*(r i:ℂ)^(-((3/2:ℂ)+t*Complex.I)))*
    (((paperScale*c:ℝ):ℂ)^(-((3/2:ℂ)+t*Complex.I))*
      mellinEulerData V 0 ((3/2:ℂ)+t*Complex.I))
  have hk:=paperKernel_weighted_mellin r hr a has V v0 v1 hv0 hVs hV c hc
  have hpoint (t:ℝ) :=
    besselSmoothingIntegrand_reflected_kernel_line F
      r hr a q d Q hq hd hQ A hreflect has V X hX t
  calc
    _=(1/(2*Real.pi):ℂ)*∫t:ℝ,
        besselSmoothingIntegrand F q V X ((-1:ℂ)+(-t)*Complex.I):=by
      congr 1
      simpa using integral_neg_eq_self (fun t:ℝ=>
          besselSmoothingIntegrand F q V X <| (-1:ℂ)+t*Complex.I) volume |>.symm
    _=A*((Q*(q/d)^2:ℝ):ℂ)*((1/(2*Real.pi):ℂ)*∫t:ℝ,M t):=by
      simp_rw [hpoint]
      rw [integral_const_mul]
      ring
    _=A*((Q*(q/d)^2:ℝ):ℂ)*(∑'i,a i*paperKernel V (c*r i)):=by rw [hk]
    _=_:=by
      push_cast
      congr 1
      · ring
      · apply tsum_congr
        intro i
        congr 2
        ring

theorem paperKernel_weighted_norm_summable {α:Type*}
    (r:α→ℝ) (hr:∀i,0<r i) (a:α→ℂ)
    (has:Summable fun i=>‖a i‖*r i^(-(3/2:ℝ)))
    (V:ℝ→ℂ) (v0 v1:ℝ) (hv0:0<v0)
    (hVs:Function.support V⊆Set.Icc v0 v1) (hV:ContDiff ℝ ∞ V)
    (c:ℝ) (hc:0<c) : Summable fun i=>‖a i*paperKernel V (c*r i)‖ := by
  obtain ⟨C,hC,hb⟩:=paperKernel_three_halves_bound V v0 v1 hv0 hVs hV
  apply has.mul_left (C*(paperScale*c)^(-(3/2:ℝ))) |>.of_nonneg_of_le fun i=>norm_nonneg _
  intro i
  rw [norm_mul]
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (hb _ <| mul_pos hc <| hr i) <| norm_nonneg _) <| by
      rw [show paperScale*(c*r i)=paperScale*c*r i by ring,
        Real.mul_rpow (mul_pos paperScale_pos hc).le (hr i).le]
      ring

end CompletedGauss

end OAI
