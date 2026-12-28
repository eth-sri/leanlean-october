module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceFiber
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawConjugateGates
public import OAI.NumberTheory.DirichletL.Inversion.InitialExcludedEnergy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.DetectorDictionaryInverseMarkedReference

open HeckeFamily HeckeDyadic HeckeInverseAmplification InverseInitialDetectorSource InverseInitialRawDictionary InverseInitialConjugateEnergy InverseInitialPhysicalSlots InverseInitialMarkedDictionary DetectorDictionaryInverseRawInitialGates CanonicalQuadraticSieve CanonicalRowCompletion

local notation "O"=>HeckeFamily.O

variable {ι:Type*}[Fintype ι]

variable (data : RowData)

theorem deletedBase_zero_unsupported(I:Ideal O)(hI:¬Supported I) :
    idealCoeff (deletedBase data) I=0 := by
  unfold deletedBase excluded
  rw [idealCoeff_excludePrimes,baseCharacter_coeff,
    fixedBase_zero_unsupported data.η data.m data.f data.lambda_dvd data.two_dvd I hI]
  simp

def deletedSelectedSource(M:Ideal O)[NeZero M]
    (H)(W)(V:ι→ℝ→ℂ)
    (Z r σ freq bW)(b ell:ι→ℝ)(ζ:ι→ℂ)(u:O)  :=
  ∑p∈Fintype.piFinset (fun i=>livePrimes M H (V i) (b i) (Z^ ell i)),
    star (∏i,primeProfile (V i) (Z^ ell i) (ζ i) (p i))/
      idealCoeff (deletedBase data) (∏i,p i) *
    originalTotalPolynomial
      ((ConcretePrimeRowBridge.idealsUpTo ⌈Z^r*bW⌉₊).filter Supported)
      (∏i,p i) (idealCoeff (deletedBase data)).toMonoidHom (fun _=>1)
      (twistedProfile W σ freq) Z r (∑i,ell i) u

theorem deleted_physical_slots_norm_initial(u)
    (M)[NeZero M](H)(W)(V)
    (Z r σ freq bW)(a b ell:ι→ℝ)(ζ)(hZ:0<Z)
    (hW:∀x,W x≠0→x≤bW)(hV:∀i x,V i x≠0→x∈Set.Icc (a i) (b i))
    (hlarge:∀i,((deletedBase data).modulus.absNorm:ℝ)<a i*Z^ ell i) :
    ‖polynomial ((data.character u).excludePrimes (excluded data)
        (reflectionExcludedPrimes_prime (basePeriod data))) true W (Z^r) σ freq*
      (∏i,HeckePrimeRow.canonicalPrimeAmplitude M H u.val (V i) (b i) (Z^ ell i) (ζ i))‖=
    ‖deletedSelectedSource data M H W V Z r σ freq bW b ell ζ u.val‖ := by
  let L:=fun i=>livePrimes M H (V i) (b i) (Z^ ell i)
  let A:=fun p:ι→Ideal O=>∏i,primeProfile (V i) (Z^ ell i) (ζ i) (p i)
  have hn (p:ι→Ideal O)(hp:p∈Fintype.piFinset L)(_ha:A p≠0):
      idealCoeff (deletedBase data) (∏i,p i)≠0 := by
    rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hd:=livePrime_data M H (V i) (a i) (b i) (Z^ ell i)
      (Real.rpow_pos_of_pos hZ _) (hV i) (p i) (Fintype.mem_piFinset.mp hp i)
    exact HeckeDetectorRelativePrime.idealCoeff_ne_zero_of_coprime _ _ hd.1.ne_zero
      (ProbeRaySlots.prime_coprime_of_norm_gt (deletedBase data) ⟨p i,hd.1⟩
        ((hlarge i).trans_le hd.2.2.1))
  rw [show ∏i,HeckePrimeRow.canonicalPrimeAmplitude M H (↑u) (V i) (b i) (Z^ ell i) (ζ i) = ((Z^(-(∑i,ell i)/2):ℝ):ℂ)* ∑p∈Fintype.piFinset (fun i=>livePrimes M H (V i) (b i) (Z^ ell i)), (∏i,primeProfile (V i) (Z^ ell i) (ζ i) (p i))* star (CanonicalRowCompletion.idealRowHom (↑u) (∏i,p i)) by
      simp_rw [amplitude_eq_live M H _ _ _ _ _ _ hZ]
      rw [Finset.prod_mul_distrib,slot_normalization Z hZ,conjugate_mark_product],←mul_assoc]
  change ‖polynomial ((data.character u).excludePrimes (excluded data)
    (reflectionExcludedPrimes_prime (basePeriod data))) true W (Z^r) σ freq*↑(Z^(-(∑i,ell i)/2))*
    (∑p∈Fintype.piFinset L,A p*star (idealRowHom u.val (∏i,p i)))‖=_
  rw [indexed_conjugate_mark_norm (Fintype.piFinset L) (fun p=>∏i,p i) A
        (idealCoeff (deletedBase data)).toMonoidHom
        ((data.character u).excludePrimes (excluded data) (reflectionExcludedPrimes_prime (basePeriod data)))
        u.val (actual_deleted_row data u) W Z r (∑i,ell i) σ freq hZ
        (ConcretePrimeRowBridge.idealsUpTo ⌈Z^r*bW⌉₊)
        (finite_source_cover W (Z^r) bW (Real.rpow_pos_of_pos hZ _) hW) hn]
  unfold deletedSelectedSource
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [originalTotal_supported_source _ _ _ (deletedBase_zero_unsupported data)]
  rfl

theorem marked_fixed_deletion(rows)
    (W)(X σ t bW)(hX:0<X)(hW:∀x,W x≠0→x≤bW)
    (mark:NonzeroElement→ℂ) :
    ∑u∈rows,‖polynomial (data.character u) true W X σ t*mark u‖^2 ≤
      ((IdealMobiusDivisorSum.idealDivisors (∏P∈excluded data,P)).card:ℝ)*
      ∑j∈IdealMobiusDivisorSum.idealDivisors (∏P∈excluded data,P),∑u∈rows,
        ‖polynomial ((data.character u).excludePrimes (excluded data)
          (reflectionExcludedPrimes_prime (basePeriod data))) true W
          (X/(j.absNorm:ℝ)) σ t*mark u‖^2 := by
  simpa  using InverseInitialExcludedEnergy.marked_family rows data.character
    (excluded data) (reflectionExcludedPrimes_prime (basePeriod data)) W X σ t bW hX hW mark
    (fun _=>1) (fun _ _=>zero_le_one)
