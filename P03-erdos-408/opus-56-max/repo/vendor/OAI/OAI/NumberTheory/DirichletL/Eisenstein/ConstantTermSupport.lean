module

public import OAI.NumberTheory.DirichletL.CubicSieve.FixedProfiles

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField UniqueFactorizationMonoid Set

open scoped SchwartzMap Classical

namespace CubicEisenstein

section

open CubicJacobiGlobal

lemma multiset_cube_remainder {α } [DecidableEq α] (s) (p)
    (hdiv : ∀ q, q ≠ p → 3 ∣ s.count q) :
    ∃ t : Multiset α, s=(s.count p % 3) • {p} + 3 • t := by
  let t := Finsupp.toMultiset (s.toFinsupp.mapRange (fun n => n/3) (by decide))
  refine ⟨t,?_⟩
  apply Multiset.ext.mpr
  intro q
  simp only [Multiset.count_add,Multiset.count_nsmul,Multiset.count_singleton,
    t,Finsupp.count_toMultiset,Finsupp.mapRange_apply,Multiset.toFinsupp_apply]
  grind

lemma residue_lambda_prime : Prime lambda := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (IsCyclotomicExtension.zeta_spec 3 ℚ K).zeta_sub_one_prime'

lemma constant_coefficient_unramified_count [NormalizationMonoid O]
    (c) (hc : c ≠ 0) (hlevel : 3 ∣ c) (hA : arithmeticResidueSum 0 c ≠ 0)
    (q : O) (hq : q ≠ normalize lambda) : 3 ∣ (normalizedFactors c).count q := by
  by_cases hmem : q ∈ normalizedFactors c
  · have hprime := prime_of_normalized_factor q hmem
    let P : Ideal O := Ideal.span {q}
    let : P.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hprime.irreducible
    obtain ⟨p,hP,hprimary,-⟩ := cubicJacobi_exists_primary_generator P (by
        intro hl
        apply hq
        exact (normalize_normalized_factor q hmem).symm.trans
          (normalize_eq_normalize_iff_associated.mpr (hprime.associated_of_dvd residue_lambda_prime (Ideal.mem_span_singleton.mp hl))))
    have hqp := Ideal.span_singleton_eq_span_singleton.mp hP
    have hp := hqp.prime_iff.mp hprime
    obtain ⟨b,hfactor,hpb⟩ := (FiniteMultiplicity.of_prime_left hp hc).exists_eq_pow_mul_and_not_dvd
    have hcount := multiplicity_eq_count_normalizedFactors hprime.irreducible hc
    rw [normalize_normalized_factor q hmem] at hcount
    rw [← hcount,← multiplicity_eq_of_associated_left hqp]
    exact constant_coefficient_primary_prime_exponent c p b (multiplicity p c)
          hc hlevel hp hprimary hpb hfactor hA
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact dvd_zero _

theorem constant_coefficient_cube_reduction (c) (hc : c ≠ 0)
    (hlevel : 3 ∣ c) (hA : arithmeticResidueSum 0 c ≠ 0) :
    ∃ (u : Oˣ) (r : ℕ) (a : O), r < 3 ∧ c= u *lambda^r*a^3 := by
  let : StrongNormalizationMonoid O := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := normalizedFactors c
  obtain ⟨t,ht⟩ := multiset_cube_remainder s _
    (constant_coefficient_unramified_count c hc hlevel hA)
  let r := s.count (normalize lambda) % 3
  obtain ⟨u,hu⟩ := by
      apply ((normalize_associated lambda).pow_pow.mul_right _).symm.trans
      rw [← show s.prod= normalize lambda ^r*t.prod^3 by rw [ht,Multiset.prod_add,Multiset.prod_nsmul,Multiset.prod_singleton,Multiset.prod_nsmul]]
      exact prod_normalizedFactors hc
  grind

end

section

open CubicJacobiGlobal CubicRamified

lemma constant_coefficient_ramified_equation (c) (hc : c ≠ 0) (hlevel : 3 ∣ c)
    (hA : arithmeticResidueSum 0 c ≠ 0) (u : Oˣ) (r) (a) (ha : a ≠ 0)
    (hfactor : c=(u:O)*lambda^r*a^3) (A B) :
    symbol (u:O) (primaryCoord A B)* cubicExp A ^r=1 := by
  let t0 := primaryCoord A B
  have ht0 : lambda^2 ∣ t0-1 := primaryCoord_primary A B
  obtain ⟨w,hw⟩ := exists_coprime_three_shift t0 3 a ht0 (primary_coprime_three t0 ht0) ha
  let t := t0+3*w*3
  have ht : lambda^2 ∣ t-1 := primary_add_multiple_three t0 3 w ht0
  have h9 : 9 ∣ t-t0 := ⟨w,by ring⟩
  have hat : IsCoprime a t := hw.symm
  have htriv := arithmeticResidueSum_ne_zero_forces_trivial c hc hlevel hA t
    ⟨by
        rw [hfactor,show (u:O)*lambda^r*a^3=(u:O)*(lambda^r*a^3) by ring]
        apply (isCoprime_mul_unit_left_left u.isUnit _ _).mpr
        exact (coprime_of_dvd_sub_one lambda t ((show lambda ∣ lambda^2 from ⟨lambda,by ring⟩).trans ht)).pow_left.mul_left hat.pow_left,three_dvd_primary_sub_one t ht⟩
  have hacube : symbol (a^3) t=1 := by
    rw [symbol_pow_numerator a t ht 3]
    exact symbol_cube_of_isCoprime a t ht hat
  rw [hfactor,symbol_mul_numerator _ _ t ht,symbol_mul_numerator _ _ t ht,
    symbol_pow_numerator lambda t ht r,hacube,mul_one,
    symbol_unit_congr_mod_nine (u:O) t t0 u.isUnit ht ht0 h9,
    symbol_lambda_congr_mod_nine t t0 ht ht0 h9,
    symbol_lambda_eq_linearRay t0 ht0] at htriv
  simpa only [t0,linearRay_primaryCoord,one_mul,zero_mul,add_zero] using htriv

lemma unit_eq_sign_of_symbol_class (u : Oˣ)
    (hu : symbol (u:O) (primaryCoord 0 1)=1) : (u:O)=1 ∨ (u:O)=-1 := by
  let ζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  let η : Oˣ := (ζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have hη : (η:O)=omega := rfl
  have hlist : u ∈ [1,-1,η,-η,η^2,-η^2] :=
    IsCyclotomicExtension.Rat.Three.Units.mem ζ u
  have hω : symbol omega (primaryCoord 0 1)=omega^2 := by
    rw [symbol_omega_eq_linearRay _ (primaryCoord_primary 0 1),linearRay_primaryCoord]
    norm_num [cubicExp]
  have hω2 : symbol (omega^2) (primaryCoord 0 1)=omega^4 := by
    rw [symbol_pow_numerator omega _ (primaryCoord_primary 0 1) 2,hω,← pow_mul]
  have hn2 : omega^2 ≠ 1 := (omega_primitive.pow_eq_one_iff_dvd 2).not.mpr (by decide)
  have hn4 : omega^4 ≠ 1 := (omega_primitive.pow_eq_one_iff_dvd 4).not.mpr (by decide)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hlist
  rcases hlist with h | h | h | h | h | h
  · exact Or.inl (by rw [h,Units.val_one])
  · exact Or.inr (by rw [h,Units.val_neg,Units.val_one])
  · grind
  · exact False.elim (hn2 (by simpa only [h,Units.val_neg,hη,
      (symbol_neg_numerator _ _ (primaryCoord_primary 0 1)),hω] using hu))
  · exact False.elim (hn4 (by simpa only [h,Units.val_pow_eq_pow_val,hη,hω2] using hu))
  · exact False.elim (hn4 (by simpa only [h,Units.val_neg,Units.val_pow_eq_pow_val,hη,
      (symbol_neg_numerator _ _ (primaryCoord_primary 0 1)),hω2] using hu))

theorem arithmeticResidueSum_ne_zero_implies_cube (c) (hc : c ≠ 0)
    (hlevel : 3 ∣ c) (hA : arithmeticResidueSum 0 c ≠ 0) : ∃ a,c=a^3 := by
  obtain ⟨u,r,a,hr,hfactor⟩ := constant_coefficient_cube_reduction c hc hlevel hA
  have ha : a ≠ 0 := by
    grind
  have husign := unit_eq_sign_of_symbol_class u (by
    simpa  using constant_coefficient_ramified_equation c hc hlevel hA u r a ha hfactor 0 1)
  have h10 := constant_coefficient_ramified_equation c hc hlevel hA u r a ha hfactor 1 0
  have hdiv : 3 ∣ r := (omega_primitive.pow_eq_one_iff_dvd r).mp (by
      rcases husign with hu | hu
      · simpa only [hu,symbol_one_numerator _ (primaryCoord_primary 1 0),one_mul,
          cubicExp,Int.reduceMod,Int.toNat_one,pow_one] using h10
      · simpa only [hu,symbol_neg_one _ (primaryCoord_primary 1 0),one_mul,
          cubicExp,Int.reduceMod,Int.toNat_one,pow_one] using h10)
  rw [show r=0 by omega,pow_zero,mul_one] at hfactor
  rcases husign with hu | hu
  · grind
  · refine ⟨-a,?_⟩
    grind

end

open CubicJacobiGlobal

theorem arithmeticResidueSum_ne_zero_iff_cube (c) (hc : c ≠ 0) (hlevel : 3 ∣ c) :
    arithmeticResidueSum 0 c ≠ 0 ↔ ∃ a,c=a^3 := by
  constructor
  · exact arithmeticResidueSum_ne_zero_implies_cube c hc hlevel
  · rintro ⟨a,rfl⟩
    exact arithmeticResidueSum_cube_ne_zero a (by grind)

end CubicEisenstein

namespace CanonicalQuadraticSieve

section

open CompletedGauss ConcretePrimeRowBridge

section
variable (D : Ideal O)

def idealZeroMask (z : O) : ℂ :=
  if ∃ P ∈ UniqueFactorizationMonoid.normalizedFactors D, z ∈ P then 0 else 1

theorem idealSupport_singleton_univ :
    idealSupport {D} D = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro P
  apply (mem_idealSupport_iff {D} D P).mpr
  obtain ⟨I, hI, hP⟩ := mem_primePool_iff.mp P.property
  grind

theorem singleton_rowCoprimeMask_eq_idealZeroMask (z : O) :
    rowCoprimeMask (fun P : primePool {D} => P.val) Finset.univ z = idealZeroMask D z := by
  simp only [rowCoprimeMask, idealZeroMask, show (∃ P ∈ (Finset.univ : Finset (primePool {D})), z ∈ P.val) ↔ ∃ P ∈ UniqueFactorizationMonoid.normalizedFactors D, z ∈ P by
      constructor
      · rintro ⟨P, _, hz⟩
        obtain ⟨I, hI, hP⟩ := mem_primePool_iff.mp P.property
        grind
      · rintro ⟨P, hP, hz⟩
        exact ⟨⟨P, mem_primePool_iff.mpr ⟨D, Finset.mem_singleton_self D, hP⟩⟩, Finset.mem_univ _, hz⟩]

section
variable (hD : Admissible D) (z : O)
include hD

theorem canonical_quadraticRow_star :
    star (quadraticRow D z) = quadraticRow D z := by
  let F : Finset (Ideal O) := {D}
  rw [quadraticRow_eq_pool F (by grind) D (Finset.mem_singleton_self D)]
  exact QuadraticInitialBound.quadraticRow_star _ _ _ _

theorem canonical_quadraticRow_squared :
    quadraticRow D z * quadraticRow D z = idealZeroMask D z := by
  let F : Finset (Ideal O) := {D}
  rw [quadraticRow_eq_pool F (by grind) D (Finset.mem_singleton_self D), ← QuadraticSquarefreeKernel.quadraticRow_mul _ _ _ z z, ← pow_two,
    QuadraticSquarefreeKernel.quadraticRow_square, idealSupport_singleton_univ]
  exact singleton_rowCoprimeMask_eq_idealZeroMask D z

end

def gcdMaskPrimes  :=
  {Ideal.span {lambda}, Ideal.span { 2 }} ∪
    (UniqueFactorizationMonoid.normalizedFactors D).toFinset

end

instance gcdMaskPrimes_maximal (D : Ideal O) (P : gcdMaskPrimes D) : P.val.IsMaximal := by
  rcases Finset.mem_union.mp P.property with hp | hp
  · rcases Finset.mem_insert.mp hp with hp | hp
    · rw [hp]
      exact lambdaIdeal_maximal
    · rw [Finset.mem_singleton.mp hp]
      exact twoIdeal_maximal
  · have h := UniqueFactorizationMonoid.prime_of_normalized_factor P.val (Multiset.mem_toFinset.mp hp)
    exact (Ideal.isPrime_of_prime h).isMaximal h.ne_zero

theorem gcdMaskPrimes_mask (D) (z : O) :
    rowCoprimeMask (fun P : gcdMaskPrimes D => P.val) Finset.univ z =
      rowCoprimeMask badPrime Finset.univ z * idealZeroMask D z := by
  change (if ∃ P ∈ (Finset.univ : Finset (gcdMaskPrimes D)), z ∈ P.val then 0 else 1) = _
  simp only [show (∃ P ∈ (Finset.univ : Finset (gcdMaskPrimes D)), z ∈ P.val) ↔ (lambda ∣ z ∨ (2 : O) ∣ z) ∨ ∃ P ∈ UniqueFactorizationMonoid.normalizedFactors D, z ∈ P by
      constructor
      · rintro ⟨P, _, hz⟩
        rcases Finset.mem_union.mp P.property with hp | hp
        · rcases Finset.mem_insert.mp hp with hp | hp
          · exact Or.inl (Or.inl (Ideal.mem_span_singleton.mp (hp ▸ hz)))
          · exact Or.inl (Or.inr (Ideal.mem_span_singleton.mp (Finset.mem_singleton.mp hp ▸ hz)))
        grind
      · rintro ((hz | hz) | ⟨P, hP, hz⟩)
        · exact ⟨⟨Ideal.span {lambda}, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩,
            Finset.mem_univ _, Ideal.mem_span_singleton.mpr hz⟩
        · exact ⟨⟨Ideal.span {(2 : O)}, Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩,
            Finset.mem_univ _, Ideal.mem_span_singleton.mpr hz⟩
        · exact ⟨⟨P, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hP)⟩, Finset.mem_univ _, hz⟩]
  rw [badPrime_mask, supported_span_iff]
  unfold idealZeroMask
  grind

end

section

open CompletedGauss ConcretePrimeRowBridge ActualEisensteinCoordinates EisensteinSchwartzPoisson GaussGeneratorTransport QuadraticUnitInvariance

theorem canonical_same_ray_pair_poisson
    {α } [DecidableEq α]
    (R : α → Ideal O) [∀ i, (R i).IsMaximal] (hinj : Function.Injective R) (S)
    (I J) (hI : Admissible I) (hJ : Admissible J)
    (hcop : IsCoprime I J) (hray : columnRay I = columnRay J)
    (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    let n := primaryGenerator I * primaryGenerator J
    let χ := fun z => quadraticRow I z * quadraticRow J z
    ∑' z : O, rowCoprimeMask R S z * χ z * W (‖eisEmbedding z‖ ^ 2 / M) =
      M / ‖eisEmbedding n‖ *
        ∑ E ∈ S.powerset,
          let d := primeSubsetGenerator R E
          UniqueFactorizationMonoid.moebius (∏ i ∈ E, R i) * χ d /
            (‖eisEmbedding d‖ ^ 2 : ℝ) *
          ∑' h : O, χ h * paperRadialFourier W
            (M * ‖eisEmbedding h‖ ^ 2 / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding n‖ ^ 2)) := by
  let F : Finset (Ideal O) := {I, J}
  have hF : ∀ lengthScale ∈ F, Admissible lengthScale := by
    grind
  have hIF : I ∈ F := by grind
  have hJF : J ∈ F := by grind
  let p := poolPrimary F
  let A := idealSupport F I
  let B := idealSupport F J
  let : ∀ i : primePool F, (Ideal.span {p i}).IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  have hd := idealSupport_disjoint_of_coprime F I J hcop
  have hpgI := primaryGenerator_eq_poolProduct F hF I hIF
  have hpgJ := primaryGenerator_eq_poolProduct F hF J hJF
  have hrowI (z : O) : QuadraticInitialBound.quadraticRow
      (fun i => Ideal.span {p i}) (poolPrimary_good F hF) A z = quadraticRow I z :=
    (quadraticRow_eq_primaryPool F hF I hIF z).symm
  have hrowJ (z : O) : QuadraticInitialBound.quadraticRow
      (fun i => Ideal.span {p i}) (poolPrimary_good F hF) B z = quadraticRow J z :=
    (quadraticRow_eq_primaryPool F hF J hJF z).symm
  simpa only [show ∏ i ∈ A ∪ B, p i = primaryGenerator I * primaryGenerator J by rw [Finset.prod_union hd, ← hpgI, ← hpgJ], hrowI, hrowJ] using same_ray_quadratic_pair_poisson R hinj S p (poolPrimary_ne_zero F hF)
        (poolPrimary_coprime F hF) (poolPrimary_good F hF) (poolPrimary_odd F hF)
        A B hd (by
            rwa [← hpgI, ← hpgJ]) W M hM

open PrimaryIdealUnitReindex

theorem canonical_pair_unit_invariant (I J) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (u : Oˣ) (z) :
    quadraticRow I (u.val * z) * quadraticRow J (u.val * z) =
      quadraticRow I z * quadraticRow J z := by
  let F : Finset (Ideal O) := {I, J}
  have hF : ∀ lengthScale ∈ F, Admissible lengthScale := by
    grind
  have hIF : I ∈ F := by grind
  have hJF : J ∈ F := by grind
  let p := poolPrimary F
  let A := idealSupport F I
  let B := idealSupport F J
  let : ∀ i : primePool F, (Ideal.span {p i}).IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  have hcA : Pairwise (Function.onFun IsCoprime (fun i : A => Ideal.span {p i.val})) :=
    fun i j hij => poolPrimary_coprime F hF (fun h => hij (Subtype.ext h))
  have hcB : Pairwise (Function.onFun IsCoprime (fun i : B => Ideal.span {p i.val})) :=
    fun i j hij => poolPrimary_coprime F hF (fun h => hij (Subtype.ext h))
  have hrowI (w : O) : finiteSexticRow (fun i : A => Ideal.span {p i.val})
      (fun i => poolPrimary_good F hF i.val) (fun _ => 3) w = quadraticRow I w :=
    (quadraticRow_eq_primarySubset F hF I hIF w).symm
  have hrowJ (w : O) : finiteSexticRow (fun i : B => Ideal.span {p i.val})
      (fun i => poolPrimary_good F hF i.val) (fun _ => 3) w = quadraticRow J w :=
    (quadraticRow_eq_primarySubset F hF J hJF w).symm
  simpa only [hrowI, hrowJ] using quadratic_pair_unit_invariant
        (fun i : A => p i.val) (fun i => poolPrimary_ne_zero F hF i.val) hcA
        (fun i => poolPrimary_good F hF i.val) (fun i => poolPrimary_odd F hF i.val)
        (fun i : B => p i.val) (fun i => poolPrimary_ne_zero F hF i.val) hcB
        (fun i => poolPrimary_good F hF i.val) (fun i => poolPrimary_odd F hF i.val) (by
            rwa [Finset.prod_coe_sort, Finset.prod_coe_sort,
              ← primaryGenerator_eq_poolProduct F hF I hIF, ← primaryGenerator_eq_poolProduct F hF J hJF]) u z

variable {α : Type*} (R : α → Ideal O) (S : Finset α)

section
variable (I J : Ideal O)

theorem canonical_masked_pair_summable (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    Summable (fun z : O => rowCoprimeMask R S z *
      (quadraticRow I z * quadraticRow J z) * W (‖eisEmbedding z‖ ^ 2 / M)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun z => norm_nonneg _) _ (by
      simpa  using
        actual_eisenstein_summable_norm (scaledRadialTest W M hM))
  intro z
  simp only [norm_mul]
  calc
    _ ≤ 1 * (1 * 1) * ‖W _‖ := by
      gcongr
      · exact rowCoprimeMask_norm_le_one R S z
      · exact quadraticRow_norm_le_one I z
      · exact quadraticRow_norm_le_one J z
    _ = _ := by ring

theorem canonical_pair_lattice_eq_primary_ideal_sum (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    (∑' z : O, if lambda ∣ z then 0 else rowCoprimeMask R S z *
      (quadraticRow I z * quadraticRow J z) * W (‖eisEmbedding z‖ ^ 2 / M)) =
    (Nat.card Oˣ : ℂ) * ∑' lengthScale : GoodIdeal,
      rowCoprimeMask R S (primaryGenerator lengthScale.val) *
      (quadraticRow I (primaryGenerator lengthScale.val) * quadraticRow J (primaryGenerator lengthScale.val)) *
      W ((Ideal.absNorm lengthScale.val : ℝ) / M) := by
  have hs := canonical_masked_pair_summable R S I J W M hM
  have hu (u : Oˣ) (lengthScale : GoodIdeal) :
      rowCoprimeMask R S (u.val * primaryGenerator lengthScale.val) *
        (quadraticRow I (u.val * primaryGenerator lengthScale.val) * quadraticRow J (u.val * primaryGenerator lengthScale.val)) *
        W (‖eisEmbedding (u.val * primaryGenerator lengthScale.val)‖ ^ 2 / M) =
      rowCoprimeMask R S (primaryGenerator lengthScale.val) *
        (quadraticRow I (primaryGenerator lengthScale.val) * quadraticRow J (primaryGenerator lengthScale.val)) *
        W (‖eisEmbedding (primaryGenerator lengthScale.val)‖ ^ 2 / M) := by
    rw [rowCoprimeMask_unit_mul, canonical_pair_unit_invariant I J hI hJ hray,
      norm_eisEmbedding_unit_mul]
  have ht := tsum_ramified_mask_unit_invariant _ hs hu
  have hn (lengthScale : GoodIdeal) := primaryGenerator_norm_sq lengthScale.val lengthScale.property
  simpa only [hn] using ht

end

theorem canonical_mask_lattice_eq_six_all_ideals
    (hmask : ∀ z : O, lambda ∣ z → rowCoprimeMask R S z = 0)
    (I J) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    ∑' z : O, rowCoprimeMask R S z *
      (quadraticRow I z * quadraticRow J z) * W (‖eisEmbedding z‖ ^ 2 / M) =
    (6 : ℂ) * ∑' lengthScale : Ideal O,
      rowCoprimeMask R S (primaryGenerator lengthScale) *
      (quadraticRow I (primaryGenerator lengthScale) * quadraticRow J (primaryGenerator lengthScale)) *
      W ((Ideal.absNorm lengthScale : ℝ) / M) := by
  have ht := canonical_pair_lattice_eq_primary_ideal_sum R S I J hI hJ hray W M hM
  rw [card_units_eq_six] at ht
  have hl : (∑' z : O, if lambda ∣ z then 0 else rowCoprimeMask R S z *
      (quadraticRow I z * quadraticRow J z) * W (‖eisEmbedding z‖ ^ 2 / M)) =
      ∑' z : O, rowCoprimeMask R S z *
      (quadraticRow I z * quadraticRow J z) * W (‖eisEmbedding z‖ ^ 2 / M) := by
    grind
  rw [hl] at ht
  rw [ht]
  congr 1
  let f : Ideal O → ℂ := fun lengthScale => rowCoprimeMask R S (primaryGenerator lengthScale) *
    (quadraticRow I (primaryGenerator lengthScale) * quadraticRow J (primaryGenerator lengthScale)) *
    W (Ideal.absNorm lengthScale / M)
  rw [show ∑' lengthScale : GoodIdeal, f lengthScale.val = ∑' lengthScale : Ideal O, ({lengthScale : Ideal O | primaryGenerator lengthScale ≠ 0}).indicator f lengthScale from tsum_subtype _ f]
  apply tsum_congr
  intro lengthScale
  by_cases hg : primaryGenerator lengthScale ≠ 0
  · exact Set.indicator_of_mem hg f
  · rw [Set.indicator_of_notMem hg]
    have hz : primaryGenerator lengthScale = 0 := not_not.mp hg
    rw [hz, hmask 0 (dvd_zero _)]
    simp

end

open CompletedGauss ConcretePrimeRowBridge EisensteinSchwartzPoisson GaussGeneratorTransport PrimaryIdealUnitReindex

theorem badPrime_injective : Function.Injective badPrime := by
  have hgood : lambda ∉ Ideal.span {(2 : O)} := by
    have hg := cubicTwoIdeal_good
    simpa only [cubicTwoIdeal, Ideal.span_singleton_neg] using hg
  intro i j hij
  cases i <;> cases j
  · rfl
  · exfalso
    apply hgood
    rw [← show Ideal.span {lambda} = Ideal.span {2} from hij]
    simp
  · exfalso
    apply hgood
    rw [show Ideal.span {2} = Ideal.span {lambda} from hij]
    simp
  · rfl

variable (lengthScale : Ideal O)

theorem supported_primaryGenerator_ne_zero (hL : Supported lengthScale) :
    primaryGenerator lengthScale ≠ 0 :=
  primaryGenerator_ne_zero_of_good_factors lengthScale hL.1 (fun P hP => (hL.2 P hP).1)

theorem supported_span_primaryGenerator_iff :
    Supported (Ideal.span {primaryGenerator lengthScale}) ↔ Supported lengthScale := by
  constructor
  · intro h
    rwa [(primaryGenerator_spec lengthScale (by
        intro hz
        apply h.1
        simp [hz])).1] at h
  · intro h
    rwa [(primaryGenerator_spec lengthScale (supported_primaryGenerator_ne_zero lengthScale h)).1]

theorem badPrime_mask_primaryGenerator :
    rowCoprimeMask badPrime Finset.univ (primaryGenerator lengthScale) = if Supported lengthScale then 1 else 0 := by
  rw [badPrime_mask, supported_span_primaryGenerator_iff]
