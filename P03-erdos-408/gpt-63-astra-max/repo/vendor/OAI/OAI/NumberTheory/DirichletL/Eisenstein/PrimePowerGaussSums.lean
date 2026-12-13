module

public import OAI.NumberTheory.DirichletL.Eisenstein.BesselMellinTransform
public import OAI.NumberTheory.DirichletL.Eisenstein.TranslatedFourierResidues

@[expose] public noncomputable section

namespace OAI
open scoped Topology
open Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius ContDiff

namespace CubicEisenstein

def residualCuspDecayRate : ℝ := Real.pi*‖(3:ℂ)*ConcreteTraceCRT.eisLam‖⁻¹/4

lemma residualCuspDecayRate_pos : 0<residualCuspDecayRate := by
  have hd : 0<‖(3:ℂ)*ConcreteTraceCRT.eisLam‖ := norm_pos_iff.mpr
    <| mul_ne_zero (by norm_num) ConcreteTraceCRT.eisLam_ne_zero
  unfold residualCuspDecayRate
  positivity

end CubicEisenstein

namespace ShortDraftCRT

section
variable {R : Type*} [CommRing R]

theorem exists_frequency_lift (N p h : R) (hcop : IsCoprime N p) :
    ∃k : R, N∣k ∧ p∣k-h := by
  obtain ⟨u,v,huv⟩ := hcop
  refine ⟨h*u*N,⟨h*u,by ring⟩,⟨-h*v,?_⟩⟩
  linear_combination h*huv

end

end ShortDraftCRT

namespace ShortDraftCusp

section
open CubicJacobiGlobal

theorem A3_principal_global (a c0 r : Eis)
    (ha : lambda^2∣a-1) (hr : lambda^2∣r-1) :
    symbol (c0*r) a=symbol c0 a*symbol a r := by
  rw [symbol_mul_numerator _ _ a ha,
    symbol_reciprocity r a (primary_ne_zero r hr) (primary_ne_zero a ha) hr ha]

theorem A3_ramified_global (a b cprime d u : Eis)
    (hdet : a*d-b*(u*cprime)=1)
    (ha : lambda^2∣a-1) (hA : lambda^2∣a-u*b-1) :
    symbol (u*cprime-u*d) (a-u*b)=symbol (-u) (a-u*b)*symbol cprime a := by
  have h1 : symbol a (a-u*b)*symbol (u*cprime-u*d) (a-u*b)=symbol (-u) (a-u*b) := by
    rw [←symbol_mul_numerator _ _ _ hA]
    apply symbol_congr
    refine ⟨u*cprime,?_⟩
    linear_combination -u*hdet
  have h2 : symbol (a-u*b) a*symbol cprime a=1 := by
    rw [←symbol_mul_numerator _ _ _ ha,←symbol_one_numerator a ha]
    apply symbol_congr
    refine ⟨cprime-d,?_⟩
    linear_combination hdet
  rw [symbol_reciprocity a (a-u*b) (primary_ne_zero a ha)
    (primary_ne_zero _ hA) ha hA] at h1
  grind

theorem A3_ramified_global_factor (a b c0 r d u : Eis)
    (hdet : a*d-b*(u*(c0*r))=1)
    (ha : lambda^2∣a-1) (hA : lambda^2∣a-u*b-1) (hr : lambda^2∣r-1) :
    symbol (u*(c0*r)-u*d) (a-u*b)=
      symbol (-u) (a-u*b)*symbol c0 a*symbol a r := by
  rw [A3_ramified_global a b (c0*r) d u hdet ha hA,
    A3_principal_global a c0 r ha hr]
  ring

theorem A3_unramified_global (a b c d : Eis)
    (hdet : a*d-b*c=1) (hb : lambda^2∣(-b)-1) (hc : lambda^2∣c-1)
    (h9 : (9:Eis)∣a*d) :
    symbol (-d) (-b)=symbol a c := by
  have hprod : symbol d (-b)*symbol d c=1 := by
    rw [←symbol_mul_denominator]
    have hnine : (9:Eis)∣(-b)*c-1 := by
      convert dvd_neg.mpr h9 using 1
      linear_combination hdet
    rw [symbol_denominator_congr d ((-b)*c) 1 (primary_mul (-b) c hb hc) (by simp) hnine <| by
      refine ⟨-a,?_⟩
      linear_combination hdet,symbol_one]
  have hother : symbol a c*symbol d c=1 := by
    rw [←symbol_mul_numerator _ _ _ hc,←symbol_one_numerator c hc]
    apply symbol_congr
    refine ⟨b,?_⟩
    linear_combination hdet
  rw [symbol_neg_numerator _ _ hb]
  grind

theorem A3_unramified_global_factor (a b c0 r d : Eis)
    (hdet : a*d-b*(c0*r)=1) (hb : lambda^2∣(-b)-1)
    (hc : lambda^2∣c0*r-1) (h9 : (9:Eis)∣a*d) :
    symbol (-d) (-b)=symbol a c0*symbol a r := by
  rw [A3_unramified_global a b (c0*r) d hdet hb hc h9,symbol_mul_denominator]

end
open CubicJacobiGlobal

theorem A3_ramified_fixed_factor_congr (M c0 u a a0 b b0 : Eis)
    (h9M : (9:Eis)∣M) (hcM : c0∣M) (huM : u∣M)
    (ha : lambda^2∣a-1) (ha0 : lambda^2∣a0-1)
    (hA : lambda^2∣a-u*b-1) (hA0 : lambda^2∣a0-u*b0-1)
    (hma : M∣a-a0) (hmb : M∣b-b0) :
    symbol (-u) (a-u*b)*symbol c0 a=
      symbol (-u) (a0-u*b0)*symbol c0 a0 := by
  have hdiff : M∣a-u*b-(a0-u*b0) := by
    convert dvd_sub hma <| dvd_mul_of_dvd_right hmb u using 1 ; ring
  have hfirst : symbol (-u) (a-u*b)=symbol (-u) (a0-u*b0) := by
    apply symbol_denominator_congr _ _ _ hA hA0 <| h9M.trans hdiff
    exact neg_dvd.mpr <| huM.trans hdiff
  rw [hfirst,symbol_denominator_congr c0 a a0 ha ha0 (h9M.trans hma) <| hcM.trans hma]

theorem A3_unramified_fixed_factor_congr (M c0 a a0 : Eis)
    (hcM : c0∣M) (hma : M∣a-a0) : symbol a c0=symbol a0 c0 :=
  symbol_congr <| hcM.trans hma

theorem norm_embedded_cubic_symbol (x a : Eis)
    (ha : lambda^2∣a-1) (hcop : IsCoprime x a) :
    ‖ConcreteTraceCRT.eisEmbedding <| symbol x a‖=1 := by
  have hcube : ConcreteTraceCRT.eisEmbedding (symbol x a)^3=1 := by
    rw [←map_pow,symbol_cube_of_isCoprime x a ha hcop,map_one]
  apply pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (3:ℕ)≠0) |>.mp
  simpa using congrArg norm hcube

theorem norm_A3_ramified_fixed_factor (a b c0 r d u : Eis)
    (hdet : a*d-b*(u*(c0*r))=1)
    (ha : lambda^2∣a-1) (hA : lambda^2∣a-u*b-1) :
    ‖ConcreteTraceCRT.eisEmbedding <| symbol (-u) (a-u*b)*symbol c0 a‖=1 := by
  have hfirst : ‖ConcreteTraceCRT.eisEmbedding <| symbol (-u) <| a-u*b‖=1 := by
    apply norm_embedded_cubic_symbol _ _ hA
    refine ⟨b*(c0*r-d),d,?_⟩
    linear_combination hdet
  have hsecond : ‖ConcreteTraceCRT.eisEmbedding <| symbol c0 a‖=1 := by
    apply norm_embedded_cubic_symbol _ _ ha
    refine ⟨-b*u*r,d,?_⟩
    linear_combination hdet
  simp [*]

theorem norm_A3_unramified_fixed_factor (a b c0 r d : Eis)
    (hdet : a*d-b*(c0*r)=1) (hc : lambda^2∣c0-1) :
    ‖ConcreteTraceCRT.eisEmbedding <| symbol a c0‖=1 := by
  apply norm_embedded_cubic_symbol _ _ hc
  refine ⟨d,-b*r,?_⟩
  linear_combination hdet

end ShortDraftCusp

namespace CubicEisenstein
open CubicJacobiGlobal CompletedGauss
open PrimaryIdealUnitReindex (GoodIdeal)

lemma cubicUnitGaussSum_norm_le (h c:Eis) (hc:c≠0) (hp:lambda^2∣c-1):
    ‖cubicUnitGaussSum h c‖≤Ideal.absNorm ⟮c⟯:=by
  let :=finite_quotient_span hc
  let:Fintype <| Eis⧸⟮c⟯:=Fintype.ofFinite _
  let:Fintype <| CubicUnitResidue c:=Fintype.ofFinite _
  have hs (r:CubicUnitResidue c):
      ‖eisEmbedding <| symbol (GaussianShiftedPartition.representative c r.val) c‖=1:=by
    apply Complex.norm_eq_one_of_pow_eq_one (n:=3) _ <| by decide
    rw [←map_pow,symbol_cube_of_isCoprime _ c hp _ ,map_one]
    apply IsCoprime.symm
    apply isUnit_quotient_span_iff c _ |>.mp
    simpa only [GaussianShiftedPartition.representative_spec] using r.2
  rw [cubicUnitGaussSum,tsum_fintype]
  calc
    _ ≤ (Fintype.card <| CubicUnitResidue c:ℝ) :=
      le_of_le_of_eq (norm_sum_le _ _) <| by
      simp only [norm_mul,hs,residueAdditive,breveE_norm,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    _≤(Fintype.card <| Eis⧸⟮c⟯:ℝ):=by
      exact_mod_cast Fintype.card_subtype_le IsUnit
    _=_:=by
      simp only [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

theorem unramifiedCubicGaussSeries_summable_norm (s:ℂ) (hs:2<s.re) (h:Eis):
    Summable fun I:GoodIdeal=>‖(Ideal.absNorm I.val:ℂ)^(-s)*
      cubicUnitGaussSum h (primaryGenerator I.val)‖:=by
  apply (unramifiedNormWeight_summable_norm (s-1) (by simp only [Complex.sub_re,Complex.one_re];linarith) |>.subtype
    (primaryGenerator ·≠0)).of_nonneg_of_le fun _=>norm_nonneg _
  intro I
  dsimp only [Function.comp_def]
  simp only [unramifiedNormWeight_shift,norm_mul,Complex.norm_natCast,
    unramifiedNormWeight_of_good s I.val I.2]
  have hg:=cubicUnitGaussSum_norm_le h (primaryGenerator I.val) I.2
    (primaryGenerator_spec I.val I.2).2
  rw [primaryGenerator_spec I.val I.2 |>.1] at hg
  nlinarith [norm_nonneg ((Ideal.absNorm I.val:ℂ)^(-s))]

abbrev PrimeDeletedIdeal (p:Eis):={I:GoodIdeal//¬(⟮p⟯:EisIdeal)∣I.val}

def unramifiedPrimeDeletedSeries (p:Eis) (s:ℂ) (h:Eis):ℂ:=
  ∑'I:PrimeDeletedIdeal p,(Ideal.absNorm I.val.val:ℂ)^(-s)*
    cubicUnitGaussSum h (primaryGenerator I.val.val)

lemma primaryGenerator_pow (I:EisIdeal) (n:ℕ):
    primaryGenerator (I^n)=primaryGenerator I^n:=
  map_pow primaryGeneratorHom I n

variable (p:Eis)

section
variable (hp:Prime p)
include hp

lemma gaussPrimeIdeal_prime :Prime (⟮p⟯:EisIdeal):=
  Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
    <| Ideal.span_singleton_prime hp.ne_zero |>.mpr hp

section
variable (hprimary:lambda^2∣p-1)

def gaussPrimeFactorMap (q:ℕ×PrimeDeletedIdeal p):GoodIdeal:=
  ⟨⟮p⟯^q.1*q.2.val.val,by
    rw [primaryGenerator_mul,primaryGenerator_pow,primaryGenerator_span p hp.ne_zero hprimary]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) q.2.val.2⟩

lemma gaussPrimeFactorMap_bijective :
    Function.Bijective <| gaussPrimeFactorMap p hp hprimary:=by
  let P :=⟮p⟯
  have hP :=gaussPrimeIdeal_prime p hp
  constructor
  · rintro ⟨n,I⟩ ⟨m,J⟩ heq
    have hh:P^n*I.val.val=P^m*J.val.val:=congrArg Subtype.val heq
    have hn:n=m:=by
      have hm:=congrArg (multiplicity P) hh
      rw [prime_power_remainder_multiplicity hP I.2,
        prime_power_remainder_multiplicity hP J.2] at hm
      exact hm
    subst m
    have hIJ:I=J:=Subtype.ext <| Subtype.ext
      <| mul_left_cancel₀ (pow_ne_zero n hP.ne_zero) hh
    subst J
    rfl
  · intro I
    obtain ⟨J,hJ,hnot⟩:=FiniteMultiplicity.of_prime_left hP
      (primaryGenerator_ne_zero_ideal I.val I.2) |>.exists_eq_pow_mul_and_not_dvd
    have hgood:primaryGenerator J≠0:=by
      intro hzero
      apply I.2
      rw [hJ,primaryGenerator_mul,hzero,mul_zero]
    refine ⟨(multiplicity P I.val,⟨⟨J,hgood⟩,hnot⟩),?_⟩
    exact Subtype.ext hJ.symm

def gaussPrimeFactorEquiv :
    ℕ×PrimeDeletedIdeal p≃GoodIdeal:=
  Equiv.ofBijective (gaussPrimeFactorMap p hp hprimary)
    <| gaussPrimeFactorMap_bijective p hp hprimary

end

lemma primeDeleted_generator_coprime (I:PrimeDeletedIdeal p):
    IsCoprime p <| primaryGenerator I.val.val:=by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  apply I.2
  rw [Ideal.dvd_iff_le,←primaryGenerator_spec I.val.val I.val.2 |>.1,
    Ideal.span_singleton_le_span_singleton]
  exact hd

end

lemma primary_pow_congruence (hprimary:lambda^2∣p-1) (n:ℕ):
    lambda^2∣p^n-1:=by
  simpa using hprimary.trans <| sub_dvd_pow_sub_pow p 1 n

variable (hp:Prime p)
include hp

section
variable (hprimary:lambda^2∣p-1) (s:ℂ)
include hprimary

lemma gaussPrimeFactor_term (h:Eis) (n:ℕ) (I:PrimeDeletedIdeal p):
    (Ideal.absNorm (gaussPrimeFactorMap p hp hprimary (n,I)).val:ℂ)^(-s)*
      cubicUnitGaussSum h (primaryGenerator (gaussPrimeFactorMap p hp hprimary (n,I)).val)=
    ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^n*cubicUnitGaussSum h (p^n)*
      ((Ideal.absNorm I.val.val:ℂ)^(-s)*cubicUnitGaussSum (h*p^n) (primaryGenerator I.val.val)):=by
  change (Ideal.absNorm <| ⟮p⟯^n*I.val.val:ℂ)^(-s)*
    cubicUnitGaussSum h (primaryGenerator <| ⟮p⟯^n*I.val.val)=_
  rw [primaryGenerator_mul,primaryGenerator_pow,primaryGenerator_span p hp.ne_zero hprimary,
    cubicUnitGaussSum_coprime_product h (p^n) (primaryGenerator I.val.val)
      (pow_ne_zero _ hp.ne_zero) I.val.2 (primary_pow_congruence p hprimary n)
      (primaryGenerator_spec I.val.val I.val.2).2 (primeDeleted_generator_coprime p hp I).pow_left,
    map_mul,map_pow,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  have he:((Ideal.absNorm ⟮p⟯^n:ℕ):ℂ)^(-s)=
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^n:=by
    rw [Nat.cast_pow,←Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
  rw [he]
  ring

theorem unramifiedCubicGaussSeries_prime_reindex (hs:2<s.re) (h:Eis):
    unramifiedCubicGaussSeries s h=
      ∑'n:ℕ,((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^n*cubicUnitGaussSum h (p^n)*
        unramifiedPrimeDeletedSeries p s (h*p^n):=by
  have hpull:=gaussPrimeFactorEquiv p hp hprimary |>.summable_iff.mpr (unramifiedCubicGaussSeries_summable_norm s hs h).of_norm
  change Summable fun q =>
    (Ideal.absNorm (gaussPrimeFactorMap p hp hprimary q).val:ℂ)^(-s)*
      cubicUnitGaussSum h (primaryGenerator (gaussPrimeFactorMap p hp hprimary q).val) at hpull
  rw [unramifiedCubicGaussSeries,←gaussPrimeFactorEquiv p hp hprimary |>.tsum_eq]
  change (∑'q:ℕ×PrimeDeletedIdeal p,
    (Ideal.absNorm (gaussPrimeFactorMap p hp hprimary q).val:ℂ)^(-s)*
      cubicUnitGaussSum h (primaryGenerator (gaussPrimeFactorMap p hp hprimary q).val))=_
  rw [hpull.tsum_prod]
  apply tsum_congr
  intro n
  simp_rw [gaussPrimeFactor_term p hp hprimary s h n]
  exact tsum_mul_left

end

lemma unramifiedPrimeDeletedSeries_cube_shift (s:ℂ) (h:Eis):
    unramifiedPrimeDeletedSeries p s (h*p^3)=unramifiedPrimeDeletedSeries p s h:=by
  apply tsum_congr
  intro I
  congr 1
  exact cubicUnitGaussSum_cube_shift h _ p I.val.2
    (primaryGenerator_spec I.val.val I.val.2).2 (primeDeleted_generator_coprime p hp I).symm

end CubicEisenstein
open Filter MeasureTheory
open scoped FourierTransform

namespace CubicEisenstein

section
open CubicJacobiGlobal CompletedGauss

@[simp] lemma cubicUnitGaussSum_one (h:Eis):cubicUnitGaussSum h 1=1:=by
  let:Subsingleton <| Eis⧸⟮(1:Eis)⟯:=
    Ideal.Quotient.subsingleton_iff.mpr <| by simp
  let r:CubicUnitResidue (1:Eis):=⟨1,isUnit_one⟩
  rw [cubicUnitGaussSum,tsum_eq_single r fun b hb=>False.elim <| hb <| Subsingleton.elim b r,
    symbol_one,map_one,one_mul,
    residueAdditive_three_congr h 1 _ 0 one_ne_zero <| one_dvd _]
  simp only [residueAdditive,map_zero,mul_zero,zero_div,AddChar.map_zero_eq_one]

lemma cubicUnitGaussSum_frequency_dvd (h c:Eis) (hc:c≠0) (hch:c∣h):
    cubicUnitGaussSum h c=cubicUnitGaussSum 0 c:=
  cubicUnitGaussSum_frequency_congr h 0 c hc <| by simpa using hch

variable (p:Eis) (hp:Prime p)
include hp

section
variable (hprimary:lambda^2∣p-1)
include hprimary

lemma cubicUnitGaussSum_prime_power_zero (n:ℕ):
    cubicUnitGaussSum 0 (p^(n+1))=
      if 3∣n+1 then (Ideal.absNorm ⟮p⟯:ℂ)^n*
        ((Ideal.absNorm ⟮p⟯:ℂ)-1) else 0:=by
  have he:=cubicUnitGaussSum_prime_power_lift p hp hprimary n 0
  simp only [mul_zero] at he
  rw [he,primeCubicGauss_of_dvd p hp hprimary (n+1) 0 <| dvd_zero _]
  split_ifs <;>ring

lemma cubicUnitGaussSum_prime_power_too_large (h:Eis) (hph:¬p∣h) (a k:ℕ) (hk:a+1<k):
    cubicUnitGaussSum (h*p^a) (p^k)=0:=by
  by_contra hG
  cases k with
  | zero=>omega
  | succ n=>
    have hd':p^(a+1)∣p^a*h:=by
      rw [mul_comm]
      exact pow_dvd_pow p (by omega:a+1≤n) |>.trans <| cubicUnitGaussSum_prime_power_support p hp hprimary n (h*p^a) hG
    rw [pow_succ] at hd'
    exact hph <| mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero) |>.mp hd'

end

lemma unramifiedPrimeDeletedSeries_pow_mod (s:ℂ) (h:Eis) (n:ℕ):
    unramifiedPrimeDeletedSeries p s (h*p^n)=
      unramifiedPrimeDeletedSeries p s (h*p^(n%3)):=by
  apply tsum_congr
  intro I
  congr 1
  rw [show p^n=p^(n%3)*(p^(n/3))^3 by
    rw [←pow_mul,←pow_add]
    congr 1
    omega,←mul_assoc]
  exact cubicUnitGaussSum_cube_shift _ _ _ I.val.2
    (primaryGenerator_spec I.val.val I.val.2).2
    (primeDeleted_generator_coprime p hp I).symm.pow_right

variable (hprimary:lambda^2∣p-1) (s:ℂ) (hs:2<s.re) (h:Eis) (hph:¬p∣h)
include hprimary hs hph

theorem unramifiedCubicGaussSeries_prime_finite (a:ℕ):
    unramifiedCubicGaussSeries s (h*p^a)=
      ∑k∈Finset.range <| a+2,((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^k*
        cubicUnitGaussSum (h*p^a) (p^k)*unramifiedPrimeDeletedSeries p s (h*p^a*p^k):=by
  rw [unramifiedCubicGaussSeries_prime_reindex p hp hprimary s hs]
  apply tsum_eq_sum
  intro k hk
  have hk':a+1<k:=by
    have hh: a+2≤k:=by simpa only [Finset.mem_range,not_lt] using hk
    omega
  rw [cubicUnitGaussSum_prime_power_too_large p hp hprimary h hph a k hk',mul_zero,zero_mul]

lemma unramifiedCubicGaussSeries_prime_zero_power :
    unramifiedCubicGaussSeries s h=unramifiedPrimeDeletedSeries p s h+
      (Ideal.absNorm ⟮p⟯:ℂ)^(-s)*primeCubicGauss p hp hprimary 1 h*
        unramifiedPrimeDeletedSeries p s (h*p):=by
  simpa only [pow_zero,pow_one,mul_one,cubicUnitGaussSum_one,
    Finset.sum_range_succ,Finset.sum_range_zero,zero_add,one_mul,
    primeCubicGauss_one_eq] using (unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph 0)

lemma unramifiedCubicGaussSeries_prime_one_power :
    unramifiedCubicGaussSeries s (h*p)=unramifiedPrimeDeletedSeries p s (h*p)+
      ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^2*(Ideal.absNorm ⟮p⟯:ℂ)*
        primeCubicGauss p hp hprimary 2 h*unramifiedPrimeDeletedSeries p s h:=by
  have he:=unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph 1
  have hg1:cubicUnitGaussSum (h*p) p=0:=by
    rw [cubicUnitGaussSum_frequency_dvd _ p hp.ne_zero <| dvd_mul_left p h]
    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 0
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    cubicUnitGaussSum_one,mul_one,one_mul,hg1,mul_zero,zero_mul,add_zero,show cubicUnitGaussSum (h*p) (p^2)=
      (Ideal.absNorm ⟮p⟯:ℂ)*primeCubicGauss p hp hprimary 2 h by
      simpa only [pow_one,mul_comm p h] using cubicUnitGaussSum_prime_power_lift p hp hprimary 1 h] at he
  rw [show h*p*p^2=h*p^3 by ring,unramifiedPrimeDeletedSeries_cube_shift p hp] at he
  exact he.trans <| by ring

lemma unramifiedCubicGaussSeries_prime_three_power :
    unramifiedCubicGaussSeries s (h*p^3)=
      (1+((Ideal.absNorm ⟮p⟯:ℂ)^3-(Ideal.absNorm ⟮p⟯:ℂ)^2)*
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^3)*unramifiedPrimeDeletedSeries p s h+
      (Ideal.absNorm ⟮p⟯:ℂ)^3*((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^4*
        primeCubicGauss p hp hprimary 1 h*unramifiedPrimeDeletedSeries p s (h*p):=by
  have he:=unramifiedCubicGaussSeries_prime_finite p hp hprimary s hs h hph 3
  have hg0 (k:ℕ) (hk:k≤3) :=
    cubicUnitGaussSum_frequency_dvd _ _ (pow_ne_zero _ hp.ne_zero)
      <| pow_dvd_pow p hk |>.trans <| dvd_mul_left (p^3) h
  have hg1:cubicUnitGaussSum (h*p^3) p=0:=by
    have hh:=hg0 1 <| by omega
    simp only [pow_one] at hh
    rw [hh]
    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 0
  have hg2:cubicUnitGaussSum (h*p^3) (p^2)=0:=by
    rw [hg0 2 <| by omega]
    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 1
  have hg3:cubicUnitGaussSum (h*p^3) (p^3)=
      (Ideal.absNorm ⟮p⟯:ℂ)^2*((Ideal.absNorm ⟮p⟯:ℂ)-1):=by
    rw [hg0 3 le_rfl]
    simpa using cubicUnitGaussSum_prime_power_zero p hp hprimary 2
  have hg4:cubicUnitGaussSum (h*p^3) (p^4)=
      (Ideal.absNorm ⟮p⟯:ℂ)^3*primeCubicGauss p hp hprimary 1 h:=by
    have hh:=cubicUnitGaussSum_prime_power_lift p hp hprimary 3 h
    rw [primeCubicGauss_mod_three p hp hprimary 4] at hh
    simpa only [mul_comm (p^3) h,Nat.reduceMod] using hh
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    cubicUnitGaussSum_one,mul_one,one_mul,hg1,hg2,hg3,hg4,mul_zero,zero_mul,add_zero] at he
  have hr6:h*p^3*p^3=h*p^6:=by ring
  rw [unramifiedPrimeDeletedSeries_cube_shift p hp,hr6,show h*p^3*p^4=h*p^7 by ring,
    unramifiedPrimeDeletedSeries_pow_mod p hp s h 6,
    unramifiedPrimeDeletedSeries_pow_mod p hp s h 7] at he
  grind

theorem unramifiedCubicGaussSeries_prime_recurrence :
    unramifiedCubicGaussSeries s (h*p^3)=
      (1+(Ideal.absNorm ⟮p⟯:ℂ)^3*((Ideal.absNorm ⟮p⟯:ℂ)^(-s))^3)*
        unramifiedCubicGaussSeries s h-
      (Ideal.absNorm ⟮p⟯:ℂ)^(-s)*primeCubicGauss p hp hprimary 1 h*
        unramifiedCubicGaussSeries s (h*p):=by
  rw [unramifiedCubicGaussSeries_prime_three_power p hp hprimary s hs h hph,
    unramifiedCubicGaussSeries_prime_zero_power p hp hprimary s hs h hph,
    unramifiedCubicGaussSeries_prime_one_power p hp hprimary s hs h hph]
  have hg:=primeCubicGauss_one_mul_two p hp hprimary h hph
  grind

end

section

structure SubexponentialBesselCoefficients where
  value : ActualEisensteinCubic.O→ℂ
  growth : ∀epsilon : ℝ,0<epsilon → ∃C : ℝ,0≤C ∧ ∀h : ActualEisensteinCubic.O,h≠0 →
    ‖value h‖≤C*Real.exp (epsilon*‖cuspFrequency h‖)

namespace SubexponentialBesselCoefficients
variable (coeff : SubexponentialBesselCoefficients)

def term (h : ActualEisensteinCubic.O) (p : ℝ × ℂ) : ℂ :=
  if h=0 then 0 else coeff.value h/cubicBesselNormalizer h*(p.1:ℂ)^(2/3:ℂ)*
    sourceFourierKernel (4/3) (cuspFrequency h*p.1)*ShortDraftTrace.breveE (cuspFrequency h*p.2)

def amplitude (v : ℝ) (h : ActualEisensteinCubic.O) : ℂ :=
  if h=0 then 0 else coeff.value h*(v:ℂ)*
    schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)

lemma term_bessel (h : ActualEisensteinCubic.O) (hh : h≠0) (v : ℝ) (hv : 0<v) (z : ℂ) :
    coeff.term h (v,z)=coeff.value h*(v:ℂ)*
      schlafliBesselK (1/3) (4*Real.pi*‖cuspFrequency h‖*v)*ShortDraftTrace.breveE (cuspFrequency h*z) := by
  rw [term,ite_eq_right hh]
  have hn := cubicBesselNormalizer_ne_zero h hh
  have hp : (v:ℂ)^3*(v:ℂ)^(-(4/3:ℂ)-1)=(v:ℂ)^(2/3:ℂ) := by
    rw [←Complex.cpow_ofNat (v:ℂ) 3,←Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr hv.ne']
    congr 1
    ring
  calc
    _ = coeff.value h/cubicBesselNormalizer h*(v:ℂ)^3*
        ((v:ℂ)^(-(4/3:ℂ)-1)*sourceFourierKernel (4/3) (cuspFrequency h*v))*
          ShortDraftTrace.breveE (cuspFrequency h*z) := by rw [←hp];ring
    _ = _ := by
      rw [sourceFourierKernel_cubic_height h hh v hv]
      field_simp

lemma term_eq_amplitude (v : ℝ) (hv : 0<v) (h : ActualEisensteinCubic.O) (z : ℂ) :
    coeff.term h (v,z)=coeff.amplitude v h*ShortDraftTrace.breveE (cuspFrequency h*z) := by
  by_cases hh : h=0
  · simp only [term,amplitude,ite_eq_left hh,zero_mul]
  · rw [coeff.term_bessel h hh v hv z,amplitude,ite_eq_right hh]

lemma term_continuousOn (h : ActualEisensteinCubic.O) :
    ContinuousOn (coeff.term h) {p : ℝ × ℂ | 0<p.1} := by
  unfold term
  by_cases hh : h=0
  · simp only [ite_eq_left hh]
    exact continuousOn_const
  simp only [ite_eq_right hh]
  intro p hp
  change 0<p.1 at hp
  have hpow :=
    Complex.continuousAt_ofReal_cpow_const p.1 (2/3:ℂ) (Or.inr hp.ne') |>.comp continuousAt_fst
  have hsource : ContinuousAt (fun q : ℝ × ℂ => sourceFourierKernel (4/3) <| cuspFrequency h*q.1) p :=
    sourceFourierKernel_continuous_freq (4/3) (by norm_num) |>.continuousAt.comp <| by fun_prop
  have hphase : Continuous fun q : ℝ × ℂ => ShortDraftTrace.breveE <| cuspFrequency h*q.2 := by
    change Continuous fun q : ℝ × ℂ => Complex.exp <| 2*Real.pi*Complex.I*
      (cuspFrequency h*q.2+starRingEnd ℂ (cuspFrequency h*q.2))
    fun_prop
  exact continuousAt_const.mul hpow |>.mul hsource |>.mul hphase.continuousAt |>.continuousWithinAt

lemma slab_bound (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∃C : ℝ,0≤C ∧ ∀(h : ActualEisensteinCubic.O)(p : ℝ × ℂ),p.1∈Set.Icc a b →
      ‖coeff.term h p‖≤C*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖) := by
  have hb := ha.trans_le hab
  have hd : 0<‖(3:ℂ)*ConcreteTraceCRT.eisLam‖ := norm_pos_iff.mpr
    <| mul_ne_zero (by norm_num) ConcreteTraceCRT.eisLam_ne_zero
  let delta := 4*Real.pi*a*‖(3:ℂ)*ConcreteTraceCRT.eisLam‖⁻¹
  have hdelta : 0<delta := by dsimp [delta];positivity
  have hCu := cubicBesselUpperAway_pos delta hdelta
  obtain ⟨C,hC,hcoeff⟩ := coeff.growth (Real.pi*a) <| mul_pos Real.pi_pos ha
  refine ⟨C*b*cubicBesselUpperAway delta,by positivity,?_⟩
  intro h p hp
  have hv := ha.trans_le hp.1
  by_cases hh : h=0
  · simp only [term,ite_eq_left hh,norm_zero]
    positivity
  have hr := norm_pos_iff.mpr <| cuspFrequency_ne_zero h hh
  have hx : delta≤4*Real.pi*‖cuspFrequency h‖*p.1 := by
    have hmul := mul_le_mul (cuspFrequency_norm_lower h hh) hp.1 ha.le <| norm_nonneg _
    dsimp [delta]
    nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0≤4*Real.pi)]
  rw [show p=(p.1,p.2) from rfl,coeff.term_bessel h hh _ hv,
    norm_mul,norm_mul,norm_mul,breveE_norm,mul_one,Complex.norm_of_nonneg hv.le]
  calc
    _ ≤ C*b*cubicBesselUpperAway delta*Real.exp
        (Real.pi*a*‖cuspFrequency h‖-4*Real.pi*‖cuspFrequency h‖*p.1/2) :=
      le_of_le_of_eq (mul_le_mul (mul_le_mul (hcoeff h hh) hp.2 hv.le <| by positivity)
        (schlafliBesselK_cubic_upper_away delta _ hdelta hx) (norm_nonneg _) <| by positivity) <| by
      rw [Real.exp_sub,show -(4*Real.pi*‖cuspFrequency h‖*p.1)/2=
        -(4*Real.pi*‖cuspFrequency h‖*p.1/2) by ring,Real.exp_neg]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hp.1 (mul_pos Real.pi_pos hr).le]

section
variable (p : ℝ × ℂ)

lemma summable (hp : 0<p.1) : Summable (coeff.term · p) := by
  obtain ⟨C,hC,hbound⟩ := coeff.slab_bound p.1 p.1 hp le_rfl
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun h => norm_nonneg _) (hbound · p ⟨le_rfl,le_rfl⟩)
    <| summable_exp_neg_cuspFrequency_norm (Real.pi*p.1) (mul_pos Real.pi_pos hp) |>.mul_left C

def series : ℂ := ∑'h : ActualEisensteinCubic.O,coeff.term h p

end

lemma series_continuousOn_slab (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ContinuousOn coeff.series {p : ℝ × ℂ | p.1∈Set.Icc a b} := by
  obtain ⟨C,hC,hbound⟩ := coeff.slab_bound a b ha hab
  apply continuousOn_tsum (u := fun h : ActualEisensteinCubic.O => C*Real.exp (-(Real.pi*a)*‖cuspFrequency h‖))
  · intro h
    exact coeff.term_continuousOn h |>.mono fun p hp => ha.trans_le hp.1
  · exact summable_exp_neg_cuspFrequency_norm (Real.pi*a) (mul_pos Real.pi_pos ha) |>.mul_left C
  · exact hbound

lemma series_continuousOn : ContinuousOn coeff.series {p : ℝ × ℂ | 0<p.1} := by
  intro p hp
  change 0<p.1 at hp
  have hclosed := coeff.series_continuousOn_slab (p.1/2) (2*p.1) (by linarith) <| by linarith
  exact hclosed.continuousAt (continuousAt_fst.tendsto.eventually <| Icc_mem_nhds (by linarith) <| by linarith) |>.continuousWithinAt

lemma series_bessel (v : ℝ) (hv : 0<v) (z : ℂ) :
    coeff.series (v,z)=∑'h : ActualEisensteinCubic.O,coeff.amplitude v h*ShortDraftTrace.breveE (cuspFrequency h*z) := tsum_congr (coeff.term_eq_amplitude v hv · z)

lemma series_period (v : ℝ) (z : ℂ) (n : ActualEisensteinCubic.O) :
    coeff.series (v,z+3*ConcreteTraceCRT.eisEmbedding n)=coeff.series (v,z) := by
  apply tsum_congr
  intro h
  by_cases hh : h=0
  · simp only [term,ite_eq_left hh]
  simp only [term,ite_eq_right hh]
  rw [mul_add,AddChar.map_add_eq_mul,cuspFrequency_period,mul_one]

def function (w : HyperbolicSpace) : ℂ := coeff.series (hyperbolicHeight w,hyperbolicHorizontal w)

lemma function_continuous : Continuous coeff.function := by
  apply continuous_iff_continuousAt.mpr
  intro w
  exact coeff.series_continuousOn.continuousAt (isOpen_lt continuous_const continuous_fst |>.mem_nhds <| hyperbolicHeight_pos w) |>.comp
    (f := fun u : HyperbolicSpace => (hyperbolicHeight u,hyperbolicHorizontal u))
    (hyperbolicHeight_continuous.prodMk hyperbolicHorizontal_continuous).continuousAt

end SubexponentialBesselCoefficients

end
open scoped ENNReal

namespace SubexponentialBesselCoefficients
variable (coeff : SubexponentialBesselCoefficients)

section
variable (v : ℝ) (hv : 0<v)
include hv

lemma series_fourier (k : ActualEisensteinCubic.O) :
    (∫z in periodDomain,coeff.series (v,z)*ShortDraftTrace.breveE (-cuspFrequency k*z))=
      ((9*Real.sqrt 3/2:ℝ):ℂ)*coeff.amplitude v k := by
  let := ActualEisensteinCubic.latticeCoordEquiv.injective.countable
  let := isFiniteMeasure_restrict.mpr <| by
    rw [periodDomain_volume]
    exact ENNReal.ofReal_ne_top
  let f := fun h z => coeff.amplitude v h*ShortDraftTrace.breveE (cuspFrequency h*z)*
    ShortDraftTrace.breveE (-cuspFrequency k*z)
  have hc (h : ActualEisensteinCubic.O) : Continuous <| f h := by
    change Continuous fun z => coeff.amplitude v h*
      Complex.exp (2*Real.pi*Complex.I*(cuspFrequency h*z+starRingEnd ℂ (cuspFrequency h*z)))*
      Complex.exp (2*Real.pi*Complex.I*(-cuspFrequency k*z+starRingEnd ℂ (-cuspFrequency k*z)))
    fun_prop
  obtain ⟨C,hC,hbound⟩ := coeff.slab_bound v v hv le_rfl
  have hfbound (h : ActualEisensteinCubic.O) (z : ℂ) : ‖f h z‖≤C*Real.exp (-(Real.pi*v)*‖cuspFrequency h‖) := by
    change ‖coeff.amplitude v h*ShortDraftTrace.breveE (cuspFrequency h*z)*
      ShortDraftTrace.breveE (-cuspFrequency k*z)‖≤_
    rw [←coeff.term_eq_amplitude v hv h z,norm_mul,breveE_norm,mul_one]
    exact hbound h (v,z) ⟨le_rfl,le_rfl⟩
  have hi (h : ActualEisensteinCubic.O) : IntegrableOn (f h) periodDomain volume :=
    integrable_const (C*Real.exp (-(Real.pi*v)*‖cuspFrequency h‖)) |>.mono'
      (hc h).aestronglyMeasurable <| Eventually.of_forall <| hfbound h
  have hnorm (h : ActualEisensteinCubic.O) : (∫z in periodDomain,‖f h z‖)≤
      volume.real periodDomain*(C*Real.exp (-(Real.pi*v)*‖cuspFrequency h‖)) := by
    simpa only [setIntegral_const,smul_eq_mul] using (integral_mono_ae (hi h).norm (integrable_const <| C*Real.exp (-(Real.pi*v)*‖cuspFrequency h‖))
      <| Eventually.of_forall <| hfbound h)
  have hs : Summable (∫z in periodDomain,‖f · z‖) := by
    apply Summable.of_nonneg_of_le (fun h => integral_nonneg fun z => norm_nonneg _) hnorm
    exact summable_exp_neg_cuspFrequency_norm (Real.pi*v) (mul_pos Real.pi_pos hv) |>.mul_left C |>.mul_left
      <| volume.real periodDomain
  have hterm (h : ActualEisensteinCubic.O) : (∫z in periodDomain,f h z)=
      if h=k then ((9*Real.sqrt 3/2:ℝ):ℂ)*coeff.amplitude v h else 0 := by
    change (∫z in periodDomain,coeff.amplitude v h*ShortDraftTrace.breveE (cuspFrequency h*z)*
      ShortDraftTrace.breveE (-cuspFrequency k*z))=_
    simp_rw [mul_assoc]
    rw [integral_const_mul,integral_cusp_character_product]
    split_ifs <;> ring
  calc
    _ = ∑'h : ActualEisensteinCubic.O,∫z in periodDomain,f h z :=
      Eq.trans (by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (∑'h : ActualEisensteinCubic.O,coeff.term h (v,z))*ShortDraftTrace.breveE (-cuspFrequency k*z)=_
        rw [←tsum_mul_right]
        apply tsum_congr
        intro h
        rw [coeff.term_eq_amplitude v hv h z]) (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := Eq.trans (tsum_congr hterm) <| by simp

lemma series_height_continuous :
    Continuous fun z : ℂ => coeff.series (v,z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact coeff.series_continuousOn.continuousAt (isOpen_lt continuous_const continuous_fst |>.mem_nhds hv) |>.comp
    (f := fun z : ℂ => (v,z)) <| by fun_prop

end

variable (constant : ℂ)

def fullFunction (w : HyperbolicSpace) : ℂ :=
  constant*(hyperbolicHeight w:ℂ)^(2/3:ℂ)+coeff.function w

lemma fullFunction_continuous : Continuous <| coeff.fullFunction constant := by
  exact continuous_const.mul (by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact Complex.continuousAt_ofReal_cpow_const (hyperbolicHeight w) (2/3:ℂ)
      (Or.inr (hyperbolicHeight_pos w).ne') |>.comp (f := hyperbolicHeight) hyperbolicHeight_continuous.continuousAt) |>.add coeff.function_continuous

variable (v : ℝ) (hv : 0<v)
include hv

lemma fullFunction_fourier (k : ActualEisensteinCubic.O) :
    (∫z in periodDomain,coeff.fullFunction constant (upperPoint z v hv)*
      ShortDraftTrace.breveE (-cuspFrequency k*z))=
      ((9*Real.sqrt 3/2:ℝ):ℂ)*(if k=0 then constant*(v:ℂ)^(2/3:ℂ) else coeff.amplitude v k) := by
  have hphase : Continuous fun z : ℂ => ShortDraftTrace.breveE <| -cuspFrequency k*z := by
    change Continuous fun z => Complex.exp <| 2*Real.pi*Complex.I*
      (-cuspFrequency k*z+starRingEnd ℂ (-cuspFrequency k*z))
    fun_prop
  have hc0 := periodDomain_integrable_of_continuous
    (fun z => constant*(v:ℂ)^(2/3:ℂ)*ShortDraftTrace.breveE (-cuspFrequency k*z))
    <| continuous_const.mul hphase
  have hcn := periodDomain_integrable_of_continuous
    (fun z => coeff.series (v,z)*ShortDraftTrace.breveE (-cuspFrequency k*z))
    <| coeff.series_height_continuous v hv |>.mul hphase
  simp_rw [fullFunction,function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint,add_mul]
  rw [integral_add hc0 hcn,integral_const_mul,integral_cusp_character,coeff.series_fourier v hv k]
  by_cases hk : k=0
  · simp only [ite_eq_left hk,amplitude,mul_zero]
    ring
  · simp [*]

lemma fullFunction_period (z : ℂ) (n : ActualEisensteinCubic.O) :
    coeff.fullFunction constant (upperPoint (z+3*ConcreteTraceCRT.eisEmbedding n) v hv)=
      coeff.fullFunction constant (upperPoint z v hv) := by
  simp only [fullFunction,function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint,
    coeff.series_period]

lemma fullFunction_height_continuous :
    Continuous fun z : ℂ => coeff.fullFunction constant <| upperPoint z v hv := by
  have hc := coeff.series_height_continuous v hv
  simp only [fullFunction,function,hyperbolicHeight_upperPoint,hyperbolicHorizontal_upperPoint]
  fun_prop

lemma fullFunction_height_memLp :
    MemLp (fun z : ℂ => coeff.fullFunction constant <| cuspCoordinateLift (v,z)) 2
      <| volume.restrict periodDomain := by
  simp_rw [cuspCoordinateLift_positive v _ hv]
  have hc := coeff.fullFunction_height_continuous constant v hv
  apply memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable |>.mpr
  have hn : Continuous fun z : ℂ => ‖coeff.fullFunction constant <| upperPoint z v hv‖^2 := by
    fun_prop
  apply hn.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:ℂ) <| ∑i,‖periodBasis i‖) |>.mono_set
  intro z hz
  simpa only [Metric.mem_closedBall,dist_zero_right] using norm_mem_periodDomain z hz

end SubexponentialBesselCoefficients

end CubicEisenstein

namespace ShortDraftCRT
variable {R : Type*} [CommRing R]

theorem inverse_residue_congr (D r r0 u u0 : R) (hcop : IsCoprime D r)
    (hr : D∣r-r0) (hu : D∣u*r-1) (hu0 : D∣u0*r0-1) : D∣u-u0 := by
  apply hcop.dvd_of_dvd_mul_right
  convert (dvd_sub (dvd_sub hu hu0) <| dvd_mul_of_dvd_right hr u0) using 1 ; ring

theorem inverse_weight_residue_congr (D r r0 u u0 d d0 : R)
    (hcop : IsCoprime D r) (hr : D∣r-r0)
    (hu : D∣u*r-1) (hu0 : D∣u0*r0-1) (hd : D∣d-d0) :
    D∣(-d*u)-(-d0*u0) := by
  have hh := dvd_add (dvd_mul_of_dvd_left hd u) <| dvd_mul_of_dvd_right (inverse_residue_congr D r r0 u u0 hcop hr hu hu0) d0
  convert dvd_neg.mpr hh using 1 ; ring

end ShortDraftCRT
open scoped MatrixGroups

namespace CubicEisenstein
open CubicKubota

section
variable (M:levelTwo) (a b:ℝ)

def translatedHeightCompact : Set KernelQuotient :=
  kernelSourceAction M '' cuspHeightQuotientCompact a b

lemma translatedHeightCompact_isCompact (ha:0<a) :
    IsCompact <| translatedHeightCompact M a b :=
  cuspHeightQuotientCompact_isCompact a b ha |>.image <| kernelSourceAction_continuous M

end

variable (a b:ℝ) (ha:0<a) (ρ:BoundedContinuousFunction ℝ ℂ) (h:Eis) (M:levelTwo)

def translatedHeightFourier : KernelQuotientL2→L[ℂ]ℂ :=
  kernelCuspHeightFourier a b ha ρ h |>.comp (kernelSourcePullback M).toContinuousLinearMap

lemma translatedHeightFourier_integral (F:KernelQuotientL2) :
    translatedHeightFourier a b ha ρ h M F=
      ∫w in cuspPeriodStrip a b,F (kernelSourceAction M <| integralOrbitProjection globalKubotaKernel w)*
        cuspWeightedFourierPhase ρ h w∂hyperbolicVolume := by
  rw [translatedHeightFourier,ContinuousLinearMap.comp_apply,kernelCuspHeightFourier_integral]
  have he:=kernelCuspHeight_quasiMeasurePreserving a b ha |>.ae_eq_comp <| kernelSourcePullback_ae_eq M F
  apply integral_congr_ae
  filter_upwards [he] with w hw
  exact congrArg (·*cuspWeightedFourierPhase ρ h w) hw

lemma translatedHeightFourier_restrict (F:KernelQuotientL2) :
    translatedHeightFourier a b ha ρ h M
      (kernelMassRestrictionCLM (translatedHeightCompact M a b)
        (translatedHeightCompact_isCompact M a b ha).measurableSet F)=translatedHeightFourier a b ha ρ h M F := by
  rw [translatedHeightFourier_integral,translatedHeightFourier_integral]
  have he:=kernelCuspHeight_quasiMeasurePreserving a b ha |>.ae_eq_comp <| kernelSourceAction_measurePreserving M |>.quasiMeasurePreserving.ae_eq_comp
    <| kernelMassRestriction_coe (translatedHeightCompact M a b)
      (translatedHeightCompact_isCompact M a b ha).measurableSet F
  apply integral_congr_ae
  filter_upwards [he,ae_restrict_mem (cuspPeriodStrip_measurable a b)] with w hw hwm
  have hm:kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)∈translatedHeightCompact M a b :=
    ⟨_,cuspPeriodStrip_image_subset a b ha ⟨w,hwm,rfl⟩,rfl⟩
  exact congrArg (·*cuspWeightedFourierPhase ρ h w)
    <| hw.trans <| Set.indicator_of_mem hm _

def translatedHeightFamily (s:ℂ) : ℂ :=
  translatedHeightFourier a b ha ρ h M
    <| kernelLocalCorrectedSeed (translatedHeightCompact M a b)
      (translatedHeightCompact_isCompact M a b ha) 2 3 (by norm_num) (by norm_num) s

lemma translatedHeightFamily_analyticAt (s:ℂ) (hs:s.re≠1) (hi:s.im≠0) :
    AnalyticAt ℂ (translatedHeightFamily a b ha ρ h M) s :=
  ContinuousLinearMap.analyticAt (𝕜:=ℂ) (E:=KernelQuotientL2) (F:=ℂ)
    (translatedHeightFourier a b ha ρ h M) _ |>.comp_of_eq
      (kernelLocalCorrectedSeed_analyticAt_nonreal _ (translatedHeightCompact_isCompact M a b ha)
        2 3 (by norm_num) (by norm_num) s hs hi) rfl

lemma translatedHeightFamily_residue_limit :
    Tendsto (fun s:ℂ=>(s-4/3)*translatedHeightFamily a b ha ρ h M s)
      (𝓝[≠] (4/3:ℂ)) <| 𝓝 <| translatedHeightFourier a b ha ρ h M cubicEisensteinResidue := by
  simpa only [Function.comp_def,map_smul,smul_eq_mul,translatedHeightFourier_restrict,
    translatedHeightFamily] using (translatedHeightFourier a b ha ρ h M |>.continuous.continuousAt.tendsto.comp
      <| cubicEisensteinResidue_local_limit _ <| translatedHeightCompact_isCompact M a b ha)

lemma translatedHeightFamily_initial (s:ℂ) (hs:4<s.re) (hi:0<s.im) :
    translatedHeightFamily a b ha ρ h M s=
      ∫w in cuspPeriodStrip a b,hyperbolicEisenstein s (sourceComplexMatrix M • w)*
        cuspWeightedFourierPhase ρ h w∂hyperbolicVolume := by
  have hcorrected:kernelCorrectedSeed 2 3 (by norm_num) (by norm_num) s=ᵐ[integralQuotientVolume globalKubotaKernel]
      kernelQuotientEisenstein s (by linarith) := by
    filter_upwards [kernelEisensteinL2Correction_initial_overlap 2 3 (by norm_num) (by norm_num) s hs hi] with q hq
    change kernelQuotientSeed 2 3 s q+kernelEisensteinL2Correction 2 3 (by norm_num) (by norm_num) s q=_
    rw [hq]
    ring
  have hsource:=kernelSourceAction_measurePreserving M |>.quasiMeasurePreserving.ae_eq_comp <| kernelLocalCorrectedSeed_ae_eq _ (translatedHeightCompact_isCompact M a b ha)
    2 3 (by norm_num) (by norm_num) s
  have hE:=kernelSourceAction_measurePreserving M |>.quasiMeasurePreserving.ae_eq_comp hcorrected
  have hp:=kernelCuspHeight_quasiMeasurePreserving a b ha |>.ae_eq_comp hsource
  have hpE:=kernelCuspHeight_quasiMeasurePreserving a b ha |>.ae_eq_comp hE
  rw [translatedHeightFamily,translatedHeightFourier_integral]
  apply integral_congr_ae
  filter_upwards [hp,hpE,ae_restrict_mem (cuspPeriodStrip_measurable a b)] with w hw hwe hwm
  have hm:kernelSourceAction M (integralOrbitProjection globalKubotaKernel w)∈translatedHeightCompact M a b :=
    ⟨_,cuspPeriodStrip_image_subset a b ha ⟨w,hwm,rfl⟩,rfl⟩
  dsimp only [Function.comp_def] at hw hwe
  rw [hw,Set.indicator_of_mem hm,hwe,kernelSourceAction_mk,kernelQuotientEisenstein_mk]

end CubicEisenstein

end OAI
