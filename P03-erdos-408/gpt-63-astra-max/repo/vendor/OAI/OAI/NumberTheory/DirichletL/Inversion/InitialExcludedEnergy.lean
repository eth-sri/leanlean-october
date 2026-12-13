module

public import OAI.NumberTheory.DirichletL.Inversion.InitialConjugateEnergy
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialRawDictionary
open scoped Classical
open HeckeFamily HeckeDyadic HeckeDetectorDyadicBridge HeckeRowClosure InverseInitialPoissonBridge
open InverseInitialConjugateEnergy ConcretePrimeRowBridge

section
variable (W : ℝ → ℂ)

def twistedProfile (σ freq : ℝ) (x : ℝ) : ℂ :=
  W x*(x:ℂ)^(-shift σ freq)

theorem finite_source_cover (D b : ℝ) (hD : 0<D)
    (hW : ∀x,W x≠0 → x≤b) (I : HeckeIdeal) (hI : I≠0)
    (hi : W (𝒩 I/D)≠0) : I∈idealsUpTo ⌈D*b⌉₊ := by
  apply mem_idealsUpTo.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hI,?_⟩
  have hn : 𝒩 I≤(⌈D*b⌉₊:ℝ) := le_trans (by simpa only [mul_comm] using (div_le_iff₀ hD |>.mp <| hW _ hi)) <| Nat.le_ceil _
  exact_mod_cast hn

end

theorem normalization_eq (Z r : ℝ) (hZ : 0<Z) :
    ((Z^r:ℝ):ℂ)^(-(1/2:ℂ))=((Z^(-r/2):ℝ):ℂ) := by
  calc
    _ = _ := by
      simpa using Complex.ofReal_cpow
          (Real.rpow_nonneg hZ.le r) (-(1/2:ℝ)) |>.symm
    _ = _ := ?_
  rw [←Real.rpow_mul hZ.le]
  congr 2
  ring

theorem inverse_eq_initial_source (η : HeckeIdeal →* ℂ) (χ : Character) (u : HeckeO)
    (hrow : ∀I,idealCoeff χ I=η I*CanonicalRowCompletion.idealRowHom u I)
    (W : ℝ → ℂ) (Z r σ freq : ℝ) (hZ : 0<Z) (S : HeckeIdeals)
    (hcover : ∀I:HeckeIdeal,I≠0 → W (𝒩 I/Z^r)≠0 → I∈S) :
    polynomial χ true W (Z^r) σ freq=
      originalTotalPolynomial S 1 η (fun _=>1)
        (twistedProfile W σ freq) Z r 0 u := by
  rw [polynomial_eq_finite χ true W (Z^r) σ freq S hcover,normalization_eq Z r hZ]
  unfold originalTotalPolynomial
  simp only [add_zero,map_one,mul_one]
  apply congrArg (((Z^(-r/2):ℝ):ℂ)*·)
  apply Finset.sum_congr rfl
  intro I hI
  simp only [coefficient,ite_true,hrow,heckeIdealCharacter_apply,
    twistedProfile]
  ring

theorem originalTotal_supported_source (S : HeckeIdeals) (P : HeckeIdeal)
    (η : HeckeIdeal →* ℂ) (hη : ∀I,¬CanonicalQuadraticSieve.Supported I → η I=0)
    (a : HeckeIdeal → ℂ) (W : ℝ → ℂ) (Z r z : ℝ) (u : HeckeO) :
    originalTotalPolynomial S P η a W Z r z u=
      originalTotalPolynomial (S.filter CanonicalQuadraticSieve.Supported) P η a W Z r z u := by
  unfold originalTotalPolynomial
  congr 1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I hI
  split_ifs with hi
  · rfl
  · simp only [heckeIdealCharacter_apply,hη I hi,zero_mul,mul_zero]

def fixedBase (η : Character) (m f : HeckeO) : HeckeIdeal →* ℂ :=
  heckeIdealCharacter (idealCoeff η).toMonoidHom <| m^6*f^4

theorem fixedBase_row (η χ : Character) (m f z : HeckeO)
    (hrow : ∀n:HeckeO,elementCoeff χ n=
      CanonicalRowCompletion.rowTwist (elementHom η) m f z n) (I : HeckeIdeal) :
    idealCoeff χ I=fixedBase η m f I*CanonicalRowCompletion.idealRowHom z I := by
  rw [HeckeRowClosure.idealCoeff_eq_row η χ m f z hrow,
    CanonicalRowCompletion.idealRowHom_argument_mul]
  change idealCoeff η I*(CanonicalRowCompletion.idealRowHom (m^6*f^4) I*
    CanonicalRowCompletion.idealRowHom z I)=
    idealCoeff η I*CanonicalRowCompletion.idealRowHom (m^6*f^4) I*
    CanonicalRowCompletion.idealRowHom z I
  ring

theorem fixedBase_zero_unsupported (η : Character) (m f : HeckeO)
    (hmLam : ConcretePrimeRowBridge.goodLambda∣m) (hm2 : (2:HeckeO)∣m)
    (I : HeckeIdeal) (hI : ¬CanonicalQuadraticSieve.Supported I) : fixedBase η m f I=0 := by
  by_cases hi : I=0
  · subst I
    change idealCoeff η 0*_=0
    rw [map_zero,zero_mul]
  let n := ConcretePrimeRowBridge.idealGenerator I
  have hn := ConcretePrimeRowBridge.idealGenerator_ne_zero I hi
  have hs := ConcretePrimeRowBridge.span_idealGenerator I
  have he := CanonicalRowCompletion.rowTwist_zero_of_not_supported
    (elementHom η) m f 1 n hmLam hm2 <| by rwa [hs]
  change elementCoeff η n*CanonicalRowCompletion.idealRowHom (m^6*f^4*1)
    ⟮n⟯=0 at he
  rw [mul_one,hs,←idealCoeff_span η hn,hs] at he
  exact he

end OAI.SevenEighths.InverseInitialRawDictionary

namespace OAI.SevenEighths.InverseInitialExcludedPolynomial
open scoped Classical
open HeckeFamily HeckeDyadic HeckeDetectorDyadicBridge InverseInitialExcludedSource
open IdealMobiusDivisorSum UniqueFactorizationMonoid

theorem prime_product_squarefree (S:HeckeIdeals)(hS:∀P∈S,Prime P):
    Squarefree <| ∏P∈S,P := by
  apply squarefree_iff_nodup_normalizedFactors (Finset.prod_ne_zero_iff.mpr fun P hP=>hS P hP |>.ne_zero) |>.mpr
  have he:normalizedFactors (∏P∈S,P)=S.val:=by
    simpa using normalizedFactors_prod_of_prime (m:=S.val) hS
  rw [he]
  exact S.nodup

section
variable (χ:Character)

theorem deleted_coefficient_product (S:HeckeIdeals)
    (hS:∀P∈S,Prime P)(I:HeckeIdeal):
    idealCoeff (χ.excludePrimes S hS) I=
      if IsCoprime I <| ∏P∈S,P then idealCoeff χ I else 0 := by
  rw [idealCoeff_excludePrimes,IsCoprime.prod_right_iff]
  congr 1

section
variable (S A:HeckeIdeals) (hS:∀P∈S,Prime P)

theorem residual_source {j:HeckeIdeal}(hj:j∣∏P∈S,P)(W:ℝ→ℂ)(X:ℝ)
    (hcover:∀I:HeckeIdeal,I≠0→W (𝒩 I/X)≠0→I∈A):
    (∑c∈columns A (∏P∈S,P) j,(moebius c:ℂ)*idealCoeff χ c*
      W (𝒩 c/(X/𝒩 j)))=
    ∑'c:HeckeIdeal,(moebius c:ℂ)*idealCoeff (χ.excludePrimes S hS) c*
      W (𝒩 c/(X/𝒩 j)) := by
  have hP:=prime_product_squarefree S hS
  have hj0:=ne_zero_of_dvd_ne_zero hP.ne_zero hj
  symm
  calc
    _ = ∑c∈columns A (∏P∈S,P) j,(moebius c:ℂ)*idealCoeff (χ.excludePrimes S hS) c*
        W (𝒩 c/(X/𝒩 j)) := by
      apply tsum_eq_sum
      intro c hc
      by_cases hcs:Squarefree c
      · by_cases hcp:IsCoprime c (∏P∈S,P)
        · have hw:W (𝒩 c/(X/𝒩 j))=0:=by
            by_contra hw
            apply hc
            apply mem_columns hP hj |>.mpr
            refine ⟨hcs,hcp,hcover (j*c) (mul_ne_zero hj0 hcs.ne_zero) ?_⟩
            rwa [cutoff_argument]
          rw [hw,mul_zero]
        · rw [deleted_coefficient_product,ite_eq_right hcp,mul_zero,zero_mul]
      · simp [*]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [deleted_coefficient_product,ite_eq_left (mem_columns hP hj |>.mp hc).2.1]

theorem source_decomposition
    (W:ℝ→ℂ)(X:ℝ)(hcover:∀I:HeckeIdeal,I≠0→W (𝒩 I/X)≠0→I∈A):
    (∑I∈A,(moebius I:ℂ)*idealCoeff χ I*W (𝒩 I/X))=
    ∑j∈idealDivisors <| ∏P∈S,P,(moebius j:ℂ)*idealCoeff χ j*
      ∑'c:HeckeIdeal,(moebius c:ℂ)*idealCoeff (χ.excludePrimes S hS) c*
        W (𝒩 c/(X/𝒩 j)) := by
  have he:=polynomial_decomposition A (prime_product_squarefree S hS)
    (idealCoeff χ).toMonoidHom (fun _=>1) W X
  simp only [mul_one] at he
  trans ∑j∈idealDivisors <| ∏P∈S,P,(moebius j:ℂ)*idealCoeff χ j*
    ∑c∈columns A (∏P∈S,P) j,(moebius c:ℂ)*idealCoeff χ c*
      W (𝒩 c/(X/𝒩 j))
  · exact he
  apply Finset.sum_congr rfl
  intro j hj
  rw [residual_source χ S A hS (mem_idealDivisors (prime_product_squarefree S hS).ne_zero |>.mp hj) W X hcover]

end

theorem polynomial_all_ideals (W:ℝ→ℂ)(X σ t:ℝ):
    polynomial χ true W X σ t=(X:ℂ)^(-(1/2:ℂ))*
      ∑'I:HeckeIdeal,(moebius I:ℂ)*idealCoeff χ I*
        (W (𝒩 I/X)*((𝒩 I/X:ℝ):ℂ)^(-shift σ t)) := by
  unfold polynomial
  congr 1
  let f :=fun I=>(moebius I:ℂ)*idealCoeff χ I*
    (W (𝒩 I/X)*((𝒩 I/X:ℝ):ℂ)^(-shift σ t))
  have hf:Function.support f⊆{I:HeckeIdeal|I≠0}:=by
    intro I hi hz
    subst I
    exact hi <| by simp only [f,map_zero,mul_zero,zero_mul]
  have he:=tsum_subtype_eq_of_support_subset hf
  exact Eq.trans (by
      apply tsum_congr
      intro I
      simp only [summand,coefficient,ite_true,HeckeDyadic.norm,f]
      ring)
    he

end

theorem scale_normalization (X n:ℝ)(hX:0<X)(hn:0<n):
    (n:ℂ)^(-(1/2:ℂ))*((X/n:ℝ):ℂ)^(-(1/2:ℂ))=(X:ℂ)^(-(1/2:ℂ)) := by
  rw [←Complex.mul_cpow_ofReal_nonneg hn.le (div_pos hX hn).le,
    ←Complex.ofReal_mul,mul_div_cancel₀ _ hn.ne']

theorem inverse_polynomial_decomposition (χ:Character)(S:HeckeIdeals)
    (hS:∀P∈S,Prime P)(W:ℝ→ℂ)(X σ t b:ℝ)(hX:0<X)
    (hW:∀x,W x≠0→x≤b):
    polynomial χ true W X σ t=
    ∑j∈idealDivisors <| ∏P∈S,P,
      (moebius j:ℂ)*idealCoeff χ j*(j.absNorm:ℂ)^(-(1/2:ℂ))*
        polynomial (χ.excludePrimes S hS) true W (X/𝒩 j) σ t := by
  let A:=ConcretePrimeRowBridge.idealsUpTo ⌈X*b⌉₊
  let V :=fun x=>W x*(x:ℂ)^(-shift σ t)
  have hc :=
    InverseInitialRawDictionary.finite_source_cover W X b hX hW
  have hcv:∀I:HeckeIdeal,I≠0→V (𝒩 I/X)≠0→I∈A:=by
    intro I hi hv
    apply hc I hi
    intro hw
    exact hv <| by simp [V,hw]
  rw [polynomial_eq_finite χ true W X σ t A hc]
  have hsource:=source_decomposition χ S A hS V X hcv
  have hfinite:(∑I∈A,coefficient χ true I*W (𝒩 I/X)*
      ((𝒩 I/X:ℝ):ℂ)^(-shift σ t))=
      ∑I∈A,(moebius I:ℂ)*idealCoeff χ I*V (𝒩 I/X):=by
    apply Finset.sum_congr rfl
    intro I hi
    simp only [coefficient,ite_true,V]
    ring
  rw [hfinite,hsource,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 :=ne_zero_of_dvd_ne_zero (prime_product_squarefree S hS).ne_zero <| mem_idealDivisors (prime_product_squarefree S hS).ne_zero |>.mp hj
  have hjpos:0<𝒩 j:=by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hj0
  rw [polynomial_all_ideals]
  have hn:=scale_normalization X 𝒩 j hX hjpos
  simp only [Complex.ofReal_natCast] at hn
  rw [←hn]
  ring

end OAI.SevenEighths.InverseInitialExcludedPolynomial

namespace OAI.SevenEighths.InverseInitialExcludedEnergy
open scoped Classical
open HeckeFamily HeckeDyadic InverseInitialExcludedPolynomial IdealMobiusDivisorSum
open UniqueFactorizationMonoid

section
variable (χ:Character)

def deletionWeight (j:HeckeIdeal):ℂ:=
  (moebius j:ℂ)*idealCoeff χ j*(j.absNorm:ℂ)^(-(1/2:ℂ))

theorem deletionWeight_norm_le_one {j:HeckeIdeal}(hj:j≠0):
    ‖deletionWeight χ j‖≤1 := by
  have hn:1≤𝒩 j:=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hj
  have hw:‖(j.absNorm:ℂ)^(-(1/2:ℂ))‖≤1:=by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos <| lt_of_lt_of_le zero_lt_one hn]
    apply Real.rpow_le_one_of_one_le_of_nonpos hn
    norm_num
  dsimp [deletionWeight]
  rw [norm_mul,norm_mul]
  exact le_of_le_of_eq (mul_le_mul
      (by simpa using (mul_le_mul (CubicEisenstein.norm_ideal_moebius_le_one j)
        (idealCoeff_norm_le_one χ j) (norm_nonneg _) zero_le_one)) hw
      (norm_nonneg _) <| by positivity)
    <| one_mul _

theorem marked_pointwise (S:HeckeIdeals)(hS:∀P∈S,Prime P)
    (W:ℝ→ℂ)(X σ t b:ℝ)(hX:0<X)(hW:∀x,W x≠0→x≤b)(mark:ℂ):
    ‖polynomial χ true W X σ t*mark‖^2≤
    (idealDivisors (∏P∈S,P) |>.card:ℝ)*
      ∑j∈idealDivisors <| ∏P∈S,P,
        ‖polynomial (χ.excludePrimes S hS) true W (X/𝒩 j) σ t*mark‖^2 := by
  rw [inverse_polynomial_decomposition χ S hS W X σ t b hX hW,Finset.sum_mul]
  have hn:‖∑j∈idealDivisors <| ∏P∈S,P,
      (moebius j:ℂ)*idealCoeff χ j*(j.absNorm:ℂ)^(-(1/2:ℂ))*
        polynomial (χ.excludePrimes S hS) true W (X/𝒩 j) σ t*mark‖≤
      ∑j∈idealDivisors <| ∏P∈S,P,
        ‖polynomial (χ.excludePrimes S hS) true W (X/𝒩 j) σ t*mark‖:=by
    refine norm_sum_le _ _ |>.trans <| Finset.sum_le_sum ?_
    intro j hj
    change ‖deletionWeight χ j*polynomial _ _ _ _ _ _*mark‖≤_
    rw [mul_assoc,norm_mul]
    apply mul_le_of_le_one_left <| norm_nonneg _
    apply deletionWeight_norm_le_one χ
    exact ne_zero_of_dvd_ne_zero (prime_product_squarefree S hS).ne_zero
      <| mem_idealDivisors (prime_product_squarefree S hS).ne_zero |>.mp hj
  have hh:=Finset.sum_mul_sq_le_sq_mul_sq (idealDivisors <| ∏P∈S,P)
    (fun _=>(1:ℝ)) fun j=>‖polynomial (χ.excludePrimes S hS) true W (X/𝒩 j) σ t*mark‖
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  exact (sq_le_sq₀ (norm_nonneg _) <| Finset.sum_nonneg fun _ _=>norm_nonneg _).mpr hn |>.trans
    hh

end

theorem marked_family {ι:Type*}(rows:Finset ι)(χ:ι→Character)
    (S:HeckeIdeals)(hS:∀P∈S,Prime P)(W:ℝ→ℂ)(X σ t b:ℝ)
    (hX:0<X)(hW:∀x,W x≠0→x≤b)(mark:ι→ℂ)(weight:ι→ℝ)
    (hw:∀u∈rows,0≤weight u):
    (∑u∈rows,weight u*‖polynomial (χ u) true W X σ t*mark u‖^2)≤
      (idealDivisors (∏P∈S,P) |>.card:ℝ)*
      ∑j∈idealDivisors <| ∏P∈S,P,∑u∈rows,weight u*
        ‖polynomial (χ u |>.excludePrimes S hS) true W (X/𝒩 j) σ t*mark u‖^2 := by
  calc
    _≤∑u∈rows,weight u*((idealDivisors (∏P∈S,P) |>.card:ℝ)*
      ∑j∈idealDivisors <| ∏P∈S,P,
        ‖polynomial (χ u |>.excludePrimes S hS) true W (X/𝒩 j) σ t*mark u‖^2):=by
      apply Finset.sum_le_sum
      intro u hu
      exact mul_le_mul_of_nonneg_left (marked_pointwise (χ u) S hS W X σ t b hX hW <| mark u) <| hw u hu
    _=_:=by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro u hu
      ring

end OAI.SevenEighths.InverseInitialExcludedEnergy

namespace OAI.SevenEighths.InverseInitialExcludedPeriod
open scoped Classical
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve CanonicalCoefficientClass
open ConcretePrimeRowBridge IdealMobiusDivisorSum UniqueFactorizationMonoid HeckeFamily

section
variable (q:ℕ)

def deletedPeriod :ℕ := 2592*q^2

theorem deletedPeriod_ne_zero (hq:q≠0):deletedPeriod q≠0 := by
  exact mul_ne_zero (by norm_num) <| pow_ne_zero _ hq

theorem fixed_bad_divides_reflection (P:EisIdeal)(hP:P∈fixedBadPrimes):
    P∣⟮reflectionConductor q⟯ := by
  rcases Finset.mem_insert.mp hP with rfl|hP
  · apply Ideal.dvd_iff_le.mpr
    apply Ideal.span_singleton_le_span_singleton.mpr
    apply CubicEisenstein.halfPrimary_lambda_dvd_three.trans
    refine ⟨(864*q:ℕ),?_⟩
    unfold reflectionConductor
    push_cast
    ring
  · rw [Finset.mem_singleton.mp hP]
    apply Ideal.dvd_iff_le.mpr
    apply Ideal.span_singleton_le_span_singleton.mpr
    refine ⟨(1296*q:ℕ),?_⟩
    unfold reflectionConductor
    push_cast
    ring

theorem excluded_mem_iff (hq:q≠0)(P:EisIdeal):
    P∈reflectionExcludedPrimes q ↔ Prime P ∧ P∣⟮reflectionConductor q⟯ := by
  constructor
  · intro hP
    refine ⟨reflectionExcludedPrimes_prime q P hP,?_⟩
    rcases Finset.mem_union.mp hP with hb|hp
    · exact fixed_bad_divides_reflection q P hb
    · exact dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp hp
  · rintro ⟨hp,hd⟩
    exact reflectionConductor_prime_mem q hq P hp hd

theorem excluded_product_divides_reflection (hq:q≠0):
    (∏P∈reflectionExcludedPrimes q,P)∣⟮reflectionConductor q⟯ := by
  apply support_product_dvd <| Ideal.span_singleton_eq_bot.not.mpr <| reflectionConductor_ne_zero q hq
  intro P hP
  apply Multiset.mem_toFinset.mpr
  apply Ideal.mem_normalizedFactors_iff
    (Ideal.span_singleton_eq_bot.not.mpr <| reflectionConductor_ne_zero q hq) |>.mpr
  obtain ⟨hp,hd⟩:= excluded_mem_iff q hq P |>.mp hP
  exact ⟨Ideal.isPrime_of_prime hp,Ideal.dvd_iff_le.mp hd⟩

theorem deleted_reflection_ideal :
    ⟮reflectionConductor (deletedPeriod q)⟯=
      (⟮reflectionConductor q⟯:EisIdeal)^2 := by
  rw [Ideal.span_singleton_pow]
  congr 1
  unfold reflectionConductor deletedPeriod
  push_cast
  ring_nf

theorem deleted_excluded_eq (hq:q≠0):
    reflectionExcludedPrimes (deletedPeriod q)=reflectionExcludedPrimes q := by
  ext P
  rw [excluded_mem_iff _ <| deletedPeriod_ne_zero q hq,excluded_mem_iff q hq,
    deleted_reflection_ideal]
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨hp,hp.dvd_of_dvd_pow hd⟩
  · rintro ⟨hp,hd⟩
    exact ⟨hp,hd.trans <| dvd_pow_self _ (by decide:2≠0)⟩

theorem deleted_period_ideal :
    (⟮(deletedPeriod q:Eis)⟯:EisIdeal)=
      ⟮(q:Eis)⟯*⟮reflectionConductor q⟯ := by
  rw [Ideal.span_singleton_mul_span_singleton]
  congr 1
  unfold deletedPeriod reflectionConductor
  push_cast
  ring_nf

end

section
variable (χ:Character) (q:ℕ) (hq:q≠0) (hperiod:⟮(q:Eis)⟯≤χ.modulus)
include hq hperiod

theorem deleted_period_le_modulus :
    ⟮(deletedPeriod q:Eis)⟯≤
      (χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q).modulus := by
  rw [deleted_period_ideal]
  exact Ideal.mul_mono hperiod <| Ideal.dvd_iff_le.mp <| excluded_product_divides_reflection q hq

theorem deleted_element_period :
    FactorsModulo (fixedBaseConductor <| deletedPeriod q)
      <| HeckeRowClosure.elementHom
        <| χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q := by
  intro x y hxy
  apply HeckeRowClosure.elementHom_periodic
  exact deleted_period_le_modulus χ q hq hperiod <| Ideal.mul_le_left hxy

theorem deleted_base_gates :
    deletedPeriod q≠0 ∧ reflectionExcludedPrimes (deletedPeriod q)=reflectionExcludedPrimes q ∧
    (∀x,‖HeckeRowClosure.elementHom
      (χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q) x‖≤1) ∧
    FactorsModulo (fixedBaseConductor <| deletedPeriod q)
      (HeckeRowClosure.elementHom
        <| χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q) := ⟨deletedPeriod_ne_zero q hq,deleted_excluded_eq q hq,
    HeckeRowClosure.elementHom_norm _,deleted_element_period χ q hq hperiod⟩

end
open InverseInitialRayAttachment

variable (χ:Character)

theorem elementCharacter_eq_elementHom (hproper:χ.modulus≠⊤):
    elementCharacter (idealCoeff χ).toMonoidHom=HeckeRowClosure.elementHom χ := by
  let :=Ideal.Quotient.nontrivial_iff.mpr hproper
  ext z
  change idealCoeff χ ⟮z⟯=elementCoeff χ z
  by_cases hz:z=0
  · subst z
    simp only [Ideal.span_singleton_zero,←Ideal.zero_eq_bot,
      elementCoeff,map_zero,MulChar.map_zero]
  · exact idealCoeff_span χ hz

variable (q:ℕ)

theorem deleted_modulus_proper :
    (χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q).modulus≠⊤ := by
  have hle:(χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q).modulus≤
      ⟮(2:Eis)⟯:=by
    change χ.modulus*(∏P∈reflectionExcludedPrimes q,P)≤⟮(2:Eis)⟯
    exact Ideal.mul_le_right.trans <| Ideal.dvd_iff_le.mp <| Finset.dvd_prod_of_mem (fun P=>P) <| reflectionExcludedPrimes_bad q <| by simp [fixedBadPrimes]
  intro he
  exact twoIdeal_maximal.ne_top <| top_le_iff.mp <| he ▸ hle

theorem deleted_physical_element_eq :
    elementCharacter (idealCoeff
      <| χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q).toMonoidHom=
      HeckeRowClosure.elementHom
        (χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q) :=
  elementCharacter_eq_elementHom _ <| deleted_modulus_proper χ q

theorem deleted_physical_base_gates (hq:q≠0)
    (hperiod:⟮(q:Eis)⟯≤χ.modulus):
    deletedPeriod q≠0 ∧ reflectionExcludedPrimes (deletedPeriod q)=reflectionExcludedPrimes q ∧
    (∀x,‖elementCharacter (idealCoeff
      <| χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q).toMonoidHom x‖≤1) ∧
    FactorsModulo (fixedBaseConductor <| deletedPeriod q)
      (elementCharacter (idealCoeff
        <| χ.excludePrimes (reflectionExcludedPrimes q) <| reflectionExcludedPrimes_prime q).toMonoidHom) := by
  rw [deleted_physical_element_eq]
  exact deleted_base_gates χ q hq hperiod

end OAI.SevenEighths.InverseInitialExcludedPeriod
