module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceFiber
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawConjugateGates
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceReindex

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseMarkedReference

section
open scoped Classical
open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseInitialDetectorSource
open InverseInitialRawDictionary InverseInitialConjugateEnergy InverseInitialPhysicalSlots
open InverseInitialMarkedDictionary DetectorDictionaryInverseRawInitialGates
open CanonicalQuadraticSieve CanonicalRowCompletion
variable {ι:Type*}[Fintype ι]

variable (data:RowData)

theorem deletedBase_zero_unsupported (I:HeckeIdeal)(hI:¬Supported I) :
    idealCoeff (deletedBase data) I=0 := by
  unfold deletedBase excluded
  rw [idealCoeff_excludePrimes,baseCharacter_coeff,
    fixedBase_zero_unsupported data.η data.m data.f data.lambda_dvd data.two_dvd I hI]
  split_ifs <;> rfl

def deletedSelectedSource (M:HeckeIdeal)[NeZero M]
    (H:Subgroup (HeckeO⧸M)ˣ)(W:ℝ→ℂ)(V:ι→ℝ→ℂ)
    (Z r σ freq bW:ℝ)(b ell:ι→ℝ)(ζ:ι→ℂ)(u:HeckeO) : ℂ :=
  ∑p∈Fintype.piFinset fun i=>livePrimes M H (V i) (b i) <| Z^ell i,
    star (∏i,primeProfile (V i) (Z^ell i) (ζ i) (p i))/
      idealCoeff (deletedBase data) (∏i,p i)*
    originalTotalPolynomial
      (ConcretePrimeRowBridge.idealsUpTo ⌈Z^r*bW⌉₊ |>.filter Supported)
      (∏i,p i) (idealCoeff <| deletedBase data).toMonoidHom (fun _=>1)
      (twistedProfile W σ freq) Z r (∑i,ell i) u

theorem deleted_physical_slots_norm_initial (u:NonzeroElement)
    (M:HeckeIdeal)[NeZero M](H:Subgroup (HeckeO⧸M)ˣ)(W:ℝ→ℂ)(V:ι→ℝ→ℂ)
    (Z r σ freq bW:ℝ)(a b ell:ι→ℝ)(ζ:ι→ℂ)(hZ:0<Z)
    (hW:∀x,W x≠0→x≤bW)(hV:∀i x,V i x≠0→x∈Set.Icc (a i) (b i))
    (hlarge:∀i,(deletedBase data |>.modulus.absNorm:ℝ)<a i*Z^ell i) :
    ‖polynomial (data.character u |>.excludePrimes (excluded data)
        <| reflectionExcludedPrimes_prime <| basePeriod data) true W (Z^r) σ freq*
      (∏i,HeckePrimeRow.canonicalPrimeAmplitude M H u.val (V i) (b i) (Z^ell i) (ζ i))‖=
    ‖deletedSelectedSource data M H W V Z r σ freq bW b ell ζ u.val‖ := by
  let L:=fun i=>livePrimes M H (V i) (b i) <| Z^ell i
  let A:=fun p:ι→HeckeIdeal=>∏i,primeProfile (V i) (Z^ell i) (ζ i) (p i)
  have hn (p:ι→HeckeIdeal)(hp:p∈Fintype.piFinset L)(_ha:A p≠0):
      idealCoeff (deletedBase data) (∏i,p i)≠0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hd:=livePrime_data M H (V i) (a i) (b i) (Z^ell i)
      (Real.rpow_pos_of_pos hZ _) (hV i) (p i) <| Fintype.mem_piFinset.mp hp i
    exact HeckeDetectorRelativePrime.idealCoeff_ne_zero_of_coprime _ _ hd.1.ne_zero
      <| ProbeRaySlots.prime_coprime_of_norm_gt (deletedBase data) ⟨p i,hd.1⟩
        <| hlarge i |>.trans_le hd.2.2.1
  have he:=indexed_conjugate_mark_norm (Fintype.piFinset L) (∏i,· i) A
    (idealCoeff <| deletedBase data).toMonoidHom
    (data.character u |>.excludePrimes (excluded data) <| reflectionExcludedPrimes_prime <| basePeriod data)
    u.val (actual_deleted_row data u) W Z r (∑i,ell i) σ freq hZ
    (ConcretePrimeRowBridge.idealsUpTo ⌈Z^r*bW⌉₊)
    (finite_source_cover W (Z^r) bW (Real.rpow_pos_of_pos hZ _) hW) hn
  rw [amplitude_product_eq_tuples M H _ _ _ _ _ _ hZ,←mul_assoc]
  change ‖polynomial (data.character u |>.excludePrimes (excluded data)
    <| reflectionExcludedPrimes_prime <| basePeriod data) true W (Z^r) σ freq*↑(Z^(-(∑i,ell i)/2))*
    (∑p∈Fintype.piFinset L,A p*star (idealRowHom u.val <| ∏i,p i))‖=_
  rw [he]
  unfold deletedSelectedSource
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [originalTotal_supported_source _ _ _ <| deletedBase_zero_unsupported data]
  rfl

theorem marked_fixed_deletion (rows:Finset NonzeroElement)
    (W:ℝ→ℂ)(X σ t bW:ℝ)(hX:0<X)(hW:∀x,W x≠0→x≤bW)
    (mark:NonzeroElement→ℂ) :
    (∑u∈rows,‖polynomial (data.character u) true W X σ t*mark u‖^2)≤
      (IdealMobiusDivisorSum.idealDivisors (∏P∈excluded data,P) |>.card:ℝ)*
      ∑j∈IdealMobiusDivisorSum.idealDivisors <| ∏P∈excluded data,P,∑u∈rows,
        ‖polynomial (data.character u |>.excludePrimes (excluded data)
          <| reflectionExcludedPrimes_prime <| basePeriod data) true W
          (X/𝒩 j) σ t*mark u‖^2 := by
  simpa using InverseInitialExcludedEnergy.marked_family rows data.character
    (excluded data) (reflectionExcludedPrimes_prime <| basePeriod data) W X σ t bW hX hW mark
    (fun _=>1) fun _ _=>zero_le_one

end
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve InverseInitialCommonRatios InverseInitialExcludedPool
variable {ι:Type*}[Fintype ι][DecidableEq ι]

variable (L:ι→HeckeIdeals)

section
variable (hp:∀i,∀P∈L i,Prime P) (hs:∀i,∀P∈L i,Supported P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L) (q:Tuple L)
include hs

theorem tuple_supported :
    Supported <| ∏i,(q i).val := by
  have hh (T:Finset ι):Supported <| ∏i∈T,(q i).val := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨one_ne_zero,by intro P hP;simp only [UniqueFactorizationMonoid.normalizedFactors_one,Multiset.notMem_zero] at hP⟩
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi]
      exact supported_mul_iff _ _ |>.mpr ⟨hs i _ (q i).property,ih⟩
  exact hh Finset.univ

include hp hdis in
theorem tuple_admissible :
    Admissible <| ∏i,(q i).val :=
  ⟨tuple_supported L hs q |>.1,tuple_product_squarefree _ (fun i=>hp i _ (q i).property)
    <| tuple_injective L hdis q,tuple_supported L hs q |>.2⟩

end

section
variable (J:Finset ι) (t:∀i∈Finset.univ\J,HeckeIdeal) (ht:t∈(Finset.univ\J).pi L)

def remainingFromPi : Remaining L J :=
  fun i=>⟨t i.val <| Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,i.property⟩,
    Finset.mem_pi.mp ht i.val <| Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,i.property⟩⟩

theorem remainingIdeal_fromPi :
    remainingIdeal L J (remainingFromPi L J t ht)=survivingProduct (Finset.univ\J) t := by
  unfold remainingIdeal
  rw [remaining_product_attach]
  rfl

end

section
variable (hp:∀i,∀P∈L i,Prime P) (hs:∀i,∀P∈L i,Supported P)
  (hdis:((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L) (J:Finset ι) (x:Assigned L J)
  (t:∀i∈Finset.univ\J,HeckeIdeal) (ht:t∈(Finset.univ\J).pi L)
include hp hdis ht

include hs in
theorem remaining_tuple_admissible :
    Admissible <| assignedIdeal L J x*survivingProduct (Finset.univ\J) t := by
  rw [←remainingIdeal_fromPi L J t ht,←joinTuple_product]
  exact tuple_admissible L hp hs hdis _

theorem remaining_tuple_coprime :
    Pairwise <| Function.onFun IsCoprime fun i:↥(Finset.univ\J)=>t i.val i.property := by
  intro i j hij
  have hiP:=hp i.val _ <| Finset.mem_pi.mp ht i.val i.property
  have hjP:=hp j.val _ <| Finset.mem_pi.mp ht j.val j.property
  let :=Ideal.isPrime_of_prime hiP |>.isMaximal hiP.ne_zero
  let :=Ideal.isPrime_of_prime hjP |>.isMaximal hjP.ne_zero
  apply Ideal.isCoprime_of_isMaximal
  intro he
  dsimp only at he
  exact Finset.disjoint_left.mp (hdis (Finset.mem_univ i.val) (Finset.mem_univ j.val)
    fun hh=>hij <| Subtype.ext hh) (Finset.mem_pi.mp ht i.val i.property)
      <| by grind

end

variable (E:HeckeIdeals) (hE:∀P∈E,Prime P) (hout:∀i,∀P∈L i,outside E P)
include hE hout

omit [DecidableEq ι] in
theorem tuple_outside (q:Tuple L) : outside E <| ∏i,(q i).val := by
  intro P hP hd
  obtain ⟨i,hi,hdi⟩:=hE P hP |>.dvd_finsetProd_iff (fun i=>q i |>.val) |>.mp hd
  exact hout i _ (q i).property P hP hdi

theorem remaining_tuple_outside (J:Finset ι)(x:Assigned L J)
    (t:∀i∈Finset.univ\J,HeckeIdeal)(ht:t∈(Finset.univ\J).pi L) :
    outside E <| assignedIdeal L J x*survivingProduct (Finset.univ\J) t := by
  rw [←remainingIdeal_fromPi L J t ht,←joinTuple_product]
  exact tuple_outside L E hE hout _

end OAI.SevenEighths.DetectorDictionaryInverseMarkedReference
