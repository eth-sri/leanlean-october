module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.TruncatedSecondTransfer

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

section
open IdealMobiusDivisorSum

theorem ideals_coprime_of_relprime (A B : Ideal O) (h : IsRelPrime A B) : IsCoprime A B := by
  apply Ideal.isCoprime_iff_gcd.mpr
  simpa using Ideal.isUnit_iff.mp <| h (GCDMonoid.gcd_dvd_left A B) <| GCDMonoid.gcd_dvd_right A B

theorem squarefree_quotient_gcd_coprime (B G : Ideal O) (hB : Squarefree B) :
    IsCoprime (idealQuotient (gcd B G) B) G := by
  let D := gcd B G
  have hDB := GCDMonoid.gcd_dvd_left B G
  have hDG := GCDMonoid.gcd_dvd_right B G
  have hc :=
    gcd_eq_iff_quotient_coprime D B G (ne_zero_of_dvd_ne_zero hB.ne_zero hDB) hDB hDG |>.mp rfl
  have hdq :=
    ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp <| by rw [idealQuotient_mul hDB]; exact hB).1
  have hh := hdq.symm.mul_right hc
  rw [idealQuotient_mul hDG] at hh
  exact hh

theorem gcd_mul_of_coprime_divisor (D H G : Ideal O) (hDG : D ∣ G) (hHG : IsCoprime H G) :
    gcd (D * H) G = D := by
  have hright := hHG.mono (dvd_refl H) (GCDMonoid.gcd_dvd_right (D * H) G) |>.symm.dvd_of_dvd_mul_right <| GCDMonoid.gcd_dvd_left _ _
  exact associated_iff_eq.mp <| associated_of_dvd_dvd hright <| GCDMonoid.dvd_gcd (dvd_mul_right D H) hDG

def squarefreeGcdEquiv (G : Ideal O) (hG : Squarefree G) :
    {B : Ideal O // Squarefree B} ≃
      idealDivisors G × {H : Ideal O // Squarefree H ∧ IsCoprime H G} where
  toFun B := (⟨gcd B.val G, mem_idealDivisors hG.ne_zero |>.mpr <| GCDMonoid.gcd_dvd_right _ _⟩,
    ⟨idealQuotient (gcd B.val G) B.val,
      B.property.squarefree_of_dvd <| idealQuotient_dvd <| GCDMonoid.gcd_dvd_left _ _,
      squarefree_quotient_gcd_coprime B.val G B.property⟩)
  invFun p := ⟨p.1.val * p.2.val, squarefree_mul_iff.mpr
    ⟨p.2.property.2.mono (dvd_refl _) (mem_idealDivisors hG.ne_zero |>.mp p.1.property) |>.symm.isRelPrime,
      hG.squarefree_of_dvd <| mem_idealDivisors hG.ne_zero |>.mp p.1.property, p.2.property.1⟩⟩
  left_inv B := Subtype.ext <| idealQuotient_mul <| GCDMonoid.gcd_dvd_left B.val G
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact gcd_mul_of_coprime_divisor p.1.val p.2.val G
        (mem_idealDivisors hG.ne_zero |>.mp p.1.property) p.2.property.2
    · apply Subtype.ext
      change idealQuotient (gcd (p.1.val * p.2.val) G) (p.1.val * p.2.val) = p.2.val
      rw [gcd_mul_of_coprime_divisor p.1.val p.2.val G
        (mem_idealDivisors hG.ne_zero |>.mp p.1.property) p.2.property.2]
      have hD : p.1.val ≠ 0 := ne_zero_of_dvd_ne_zero hG.ne_zero
        <| mem_idealDivisors hG.ne_zero |>.mp p.1.property
      exact mul_left_cancel₀ hD <| idealQuotient_mul <| dvd_mul_right p.1.val p.2.val

def coprimeSquarefreeRange (G : Ideal O) (K : ℝ) : Finset <| Ideal O :=
  squarefreeIdealRange K |>.filter fun H => IsCoprime H G

theorem squarefree_cutoff_summable (K : ℝ) (f : Ideal O → ℂ) :
    Summable fun B : {B : Ideal O // Squarefree B} =>
      if 𝒩 B.val ≤ K then f B.val else 0 := by
  let e : squarefreeIdealRange K → {B : Ideal O // Squarefree B} :=
    fun B => ⟨B.val, mem_squarefreeIdealRange.mp B.property |>.1⟩
  apply summable_of_hasFiniteSupport
  apply Set.finite_range e |>.subset
  intro B hB
  exact ⟨⟨B.val, mem_squarefreeIdealRange.mpr ⟨B.property, by
    by_contra hn
    exact hB <| ite_eq_right hn⟩⟩, Subtype.ext rfl⟩

theorem norm_le_mul_of_ne_zero (D H : Ideal O) (hD : D ≠ 0) :
    Ideal.absNorm H ≤ Ideal.absNorm (D * H) := by
  have hD1 := Nat.one_le_iff_ne_zero.mpr
    fun h => hD <| Ideal.absNorm_eq_zero_iff.mp h
  simpa using Nat.mul_le_mul_right (Ideal.absNorm H) hD1

theorem coprime_squarefree_cutoff (G D : Ideal O) (hD : D ≠ 0) (K : ℝ) (f : Ideal O → ℂ) :
    (∑' H : {H : Ideal O // Squarefree H ∧ IsCoprime H G},
      if 𝒩 (D * H.val) ≤ K then f <| D * H.val else 0) =
      ∑ H : coprimeSquarefreeRange G K,
        if 𝒩 (D * H.val) ≤ K then f <| D * H.val else 0 := by
  let e : coprimeSquarefreeRange G K → {H : Ideal O // Squarefree H ∧ IsCoprime H G} :=
    fun H => ⟨H.val, mem_squarefreeIdealRange.mp (Finset.mem_filter.mp H.property).1 |>.1,
      Finset.mem_filter.mp H.property |>.2⟩
  have he : Function.Injective e := by
    intro H J h
    apply Subtype.ext
    exact congrArg (fun C : {H : Ideal O // Squarefree H ∧ IsCoprime H G} => C.val) h
  let F : {H : Ideal O // Squarefree H ∧ IsCoprime H G} → ℂ := fun H =>
    if 𝒩 (D * H.val) ≤ K then f <| D * H.val else 0
  have hs : Function.support F ⊆ Set.range e := by
    intro H hH
    have hHN : 𝒩 H.val ≤ K :=
      Nat.cast_le.mpr (norm_le_mul_of_ne_zero D H.val hD) |>.trans <| by
        by_contra hn
        exact hH <| ite_eq_right hn
    exact ⟨⟨H.val, Finset.mem_filter.mpr
      ⟨mem_squarefreeIdealRange.mpr ⟨H.property.1, hHN⟩, H.property.2⟩⟩, Subtype.ext rfl⟩
  simpa only [tsum_fintype, F, e] using he.tsum_eq hs |>.symm

theorem squarefree_gcd_finite_sum (G : Ideal O) (hG : Squarefree G) (K : ℝ) (f : Ideal O → ℂ) :
    (∑ B : squarefreeIdealRange K, f B.val) =
      ∑ D : idealDivisors G, ∑ H : coprimeSquarefreeRange G K,
        if 𝒩 (D.val * H.val) ≤ K then f <| D.val * H.val else 0 := by
  let F : {B : Ideal O // Squarefree B} → ℂ := fun B =>
    if 𝒩 B.val ≤ K then f B.val else 0
  have hs := squarefreeGcdEquiv G hG |>.symm.summable_iff.mpr <| squarefree_cutoff_summable K f
  calc
    _ = _ := tsum_squarefree_norm_cutoff K f |>.symm
    _ = _ := squarefreeGcdEquiv G hG |>.symm.tsum_eq F |>.symm
    _ = _ :=
      Eq.trans hs.tsum_prod <| by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro D _
      exact coprime_squarefree_cutoff G D.val
        (ne_zero_of_dvd_ne_zero hG.ne_zero <| mem_idealDivisors hG.ne_zero |>.mp D.property) K f

end

section
open ConcretePrimeRowBridge IdealMobiusDivisorSum

theorem canonical_quadraticRow_one (I : Ideal O) (hI : Admissible I) : quadraticRow I 1 = 1 := by
  rw [quadraticRow, dite_eq_left hI]
  simp [idealSexticRow, finiteSquarefreeRow]

theorem unrestrictedPairCharacter_one (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) : unrestrictedPairCharacter I J 1 = 1 := by
  simpa only [Ideal.span_singleton_one, canonical_quadraticRow_one I hI,
    canonical_quadraticRow_one J hJ, one_mul, Ideal.one_eq_top] using (unrestrictedPairCharacter_span I J hI hJ hray 1)

def normalizedIdealPair (I J lengthScale : Ideal O) : ℂ :=
  unrestrictedPairCharacter I J lengthScale / (Real.sqrt 𝒩 lengthScale : ℂ)

section
variable (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
include hI hJ

section
variable (hray : columnRay I = columnRay J)
include hray

theorem normalizedIdealPair_mul (A B : Ideal O) :
    normalizedIdealPair I J (A * B) = normalizedIdealPair I J A * normalizedIdealPair I J B := by
  simp only [normalizedIdealPair, unrestrictedPairCharacter_mul I J hI hJ hray,
    map_mul, Nat.cast_mul, Real.sqrt_mul <| Nat.cast_nonneg _, Complex.ofReal_mul, div_mul_div_comm]

def normalizedIdealPairHom : Ideal O →* ℂ where
  toFun := normalizedIdealPair I J
  map_one' := by
    rw [normalizedIdealPair, unrestrictedPairCharacter_one I J hI hJ hray, map_one]
    norm_num
  map_mul' := normalizedIdealPair_mul I J hI hJ hray

end

theorem normalizedIdealPair_square (lengthScale : Ideal O) :
    normalizedIdealPair I J lengthScale ^ 2 =
      idealZeroMask I (idealGenerator lengthScale) * idealZeroMask J (idealGenerator lengthScale) / (Ideal.absNorm lengthScale : ℂ) := by
  have hc : unrestrictedPairCharacter I J lengthScale ^ 2 =
      idealZeroMask I (idealGenerator lengthScale) * idealZeroMask J (idealGenerator lengthScale) := by
    unfold unrestrictedPairCharacter
    trans quadraticRow I (idealGenerator lengthScale) * quadraticRow I (idealGenerator lengthScale) *
        (quadraticRow J (idealGenerator lengthScale) * quadraticRow J (idealGenerator lengthScale))
    · ring
    · rw [canonical_quadraticRow_squared I hI, canonical_quadraticRow_squared J hJ]
  rw [normalizedIdealPair, div_pow, hc, show (Real.sqrt 𝒩 lengthScale : ℂ) ^ 2 = (Ideal.absNorm lengthScale : ℂ) by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg <| Ideal.absNorm lengthScale : (0 : ℝ) ≤ _)]

end

theorem squarefree_divisor_sum_eq_support (G : Ideal O) (hG : Squarefree G) (f : Ideal O → ℂ) :
    (∑ D ∈ idealDivisors G, f D) =
      ∑ S ∈ IdealMobiusDivisorSum.primeSupport G |>.powerset, f (∏ P ∈ S, P) := by
  rw [← show (idealDivisors G).filter Squarefree = idealDivisors G by
    apply Finset.filter_eq_self.mpr
    intro D hD
    exact hG.squarefree_of_dvd <| mem_idealDivisors hG.ne_zero |>.mp hD, squarefree_divisors_eq_image G hG.ne_zero, Finset.sum_image]
  intro S hS T hT hST
  exact support_product_injective (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hST

theorem normalizedIdealPair_double_divisor
    (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (hray : columnRay I = columnRay J)
    (G : Ideal O) (hG : Squarefree G) :
    (∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G,
      (UniqueFactorizationMonoid.moebius E : ℂ) * normalizedIdealPair I J (D * E)) =
      ∏ P ∈ IdealMobiusDivisorSum.primeSupport G,
        (1 - idealZeroMask I (idealGenerator P) * idealZeroMask J (idealGenerator P) /
          (Ideal.absNorm P : ℂ)) := by
  rw [squarefree_divisor_sum_eq_support G hG]
  simp_rw [squarefree_divisor_sum_eq_support G hG]
  have hprod (S : Finset <| Ideal O) : normalizedIdealPair I J (∏ P ∈ S, P) =
      ∏ P ∈ S, normalizedIdealPair I J P := map_prod (normalizedIdealPairHom I J hI hJ hray) (fun P => P) S
  have hm (E : Finset <| Ideal O) (hE : E ∈ (IdealMobiusDivisorSum.primeSupport G).powerset) :
      (UniqueFactorizationMonoid.moebius <| ∏ P ∈ E, P : ℂ) = (-1 : ℂ) ^ E.card :=
    moebius_support_product <| Finset.mem_powerset.mp hE
  have heq : (∑ D ∈ IdealMobiusDivisorSum.primeSupport G |>.powerset,
      ∑ E ∈ IdealMobiusDivisorSum.primeSupport G |>.powerset,
        (UniqueFactorizationMonoid.moebius <| ∏ P ∈ E, P : ℂ) *
          normalizedIdealPair I J ((∏ P ∈ D, P) * ∏ P ∈ E, P)) =
      ∑ D ∈ IdealMobiusDivisorSum.primeSupport G |>.powerset,
        ∑ E ∈ IdealMobiusDivisorSum.primeSupport G |>.powerset,
          (-1 : ℂ) ^ E.card * (∏ P ∈ D, normalizedIdealPair I J P) *
            ∏ P ∈ E, normalizedIdealPair I J P := by
    apply Finset.sum_congr rfl
    intro D hD
    apply Finset.sum_congr rfl
    intro E hE
    rw [hm E hE, normalizedIdealPair_mul I J hI hJ hray, hprod D, hprod E]
    ring
  rw [heq]
  simpa only [Finset.union_empty, Finset.powerset_empty, Finset.sum_singleton,
    Finset.prod_empty, Finset.card_empty, pow_zero, mul_one,
    normalizedIdealPair_square I J hI hJ] using (QuadraticDivisorCancellation.double_divisor_factorization
      (normalizedIdealPair I J) (IdealMobiusDivisorSum.primeSupport G) ∅ <| by simp)

end

section
open IdealMobiusDivisorSum QuadraticMainBoundary

def idealNormCutoff (K : ℝ) (H : Ideal O) : ℂ := if 𝒩 H ≤ K then 1 else 0

def normalizedPairPartial (I J : Ideal O) (K : ℝ) : ℂ :=
  ∑ B : squarefreeIdealRange K, normalizedIdealPair I J B.val

section
variable (I J G : Ideal O)

def normalizedPairCoprimePartial (K : ℝ) : ℂ :=
  ∑ H : coprimeSquarefreeRange G K, normalizedIdealPair I J H.val

def normalizedPairDivisors : ℂ :=
  ∑ E ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius E : ℂ) * normalizedIdealPair I J E

def normalizedPairDensity : ℂ :=
  ∏ P ∈ IdealMobiusDivisorSum.primeSupport G,
    (1 - idealZeroMask I (ConcretePrimeRowBridge.idealGenerator P) *
      idealZeroMask J (ConcretePrimeRowBridge.idealGenerator P) / (Ideal.absNorm P : ℂ))

end

variable (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
  (hray : columnRay I = columnRay J) (G : Ideal O) (hG : Squarefree G) (K : ℝ)
include hI hJ hray hG

theorem normalizedPairPartial_split :
    normalizedPairPartial I J K =
      ∑ H : coprimeSquarefreeRange G K, ∑ D ∈ idealDivisors G,
        normalizedIdealPair I J H.val * normalizedIdealPair I J D * idealNormCutoff K (H.val * D) := by
  rw [normalizedPairPartial, squarefree_gcd_finite_sum G hG K, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.sum_coe_sort (idealDivisors G)
    fun D => if 𝒩 (D * H.val) ≤ K then normalizedIdealPair I J <| D * H.val else 0]
  apply Finset.sum_congr rfl
  intro D hD
  rw [mul_comm D H.val, normalizedIdealPair_mul I J hI hJ hray]
  unfold idealNormCutoff
  split_ifs <;> ring

theorem normalizedPair_main_difference :
    normalizedPairPartial I J K * normalizedPairDivisors I J G -
      normalizedPairCoprimePartial I J G K * normalizedPairDensity I J G =
      ∑ H : coprimeSquarefreeRange G K, ∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G,
        (UniqueFactorizationMonoid.moebius E : ℂ) * normalizedIdealPair I J (H.val * D * E) *
          (cutoffDifference K H.val D : ℂ) := by
  rw [normalizedPairPartial_split I J hI hJ hray G hG K, show normalizedPairDensity I J G =
      ∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G,
        (UniqueFactorizationMonoid.moebius E : ℂ) *
          (normalizedIdealPair I J D * normalizedIdealPair I J E) by
    rw [normalizedPairDensity, ← normalizedIdealPair_double_divisor I J hI hJ hray G hG]
    simp only [normalizedIdealPair_mul I J hI hJ hray]]
  unfold normalizedPairDivisors normalizedPairCoprimePartial
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro H _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro D hD
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E hE
  have hc : (cutoffDifference K H.val D : ℂ) = idealNormCutoff K (H.val * D) - 1 := by
    unfold cutoffDifference idealNormCutoff
    rw [ite_eq_left (mem_squarefreeIdealRange.mp (Finset.mem_filter.mp H.property).1).2]
    split_ifs <;> norm_num
  rw [hc, normalizedIdealPair_mul I J hI hJ hray,
    normalizedIdealPair_mul I J hI hJ hray]
  ring

end
open ConcretePrimeRowBridge IdealMobiusDivisorSum

def commonMaskIdeal (D : Ideal O) : Ideal O := ∏ P ∈ gcdMaskPrimes D, P

theorem commonMaskIdeal_squarefree (D : Ideal O) : Squarefree <| commonMaskIdeal D := by
  have hp (P : Ideal O) (hP : P ∈ gcdMaskPrimes D) : Prime P := by
    let : P.IsMaximal := gcdMaskPrimes_maximal D ⟨P, hP⟩
    exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro P hP Q hQ hne
    let := gcdMaskPrimes_maximal D ⟨P, hP⟩
    let := gcdMaskPrimes_maximal D ⟨Q, hQ⟩
    exact Ideal.isCoprime_of_isMaximal hne |>.isRelPrime
  · intro P hP
    exact hp P hP |>.squarefree

theorem fixedBadPrimes_dvd_commonMaskIdeal (D P : Ideal O) (hP : P ∈ fixedBadPrimes) :
    P ∣ commonMaskIdeal D := by
  apply Finset.dvd_prod_of_mem
  exact Finset.mem_union_left _ hP

theorem admissible_of_squarefree_coprime_bad
    (H G : Ideal O) (hH : Squarefree H) (hc : IsCoprime H G)
    (hbad : ∀ P ∈ fixedBadPrimes, P ∣ G) : Admissible H := by
  refine ⟨hH.ne_zero, hH, ?_⟩
  intro P hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
  apply prime_good_iff_not_bad P |>.mpr
  intro hb
  exact hp.not_isUnit <| hc.isRelPrime (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP) <| hbad P hb

theorem coprimeSquarefreeRange_subset_idealRange (G : Ideal O)
    (hbad : ∀ P ∈ fixedBadPrimes, P ∣ G) (K : ℝ) :
    coprimeSquarefreeRange G K ⊆ idealRange K := by
  intro H hH
  obtain ⟨hHs, hc⟩ := Finset.mem_filter.mp hH
  obtain ⟨hsf, hN⟩ := mem_squarefreeIdealRange.mp hHs
  exact mem_idealRange.mpr ⟨admissible_of_squarefree_coprime_bad H G hsf hc hbad, hN⟩

variable (D : Ideal O) (hD : Admissible D)
include hD

theorem commonMaskIdeal_eq_fixed_mul :
    commonMaskIdeal D = (∏ P ∈ fixedBadPrimes, P) * D := by
  have hd : Disjoint fixedBadPrimes <| IdealMobiusDivisorSum.primeSupport D := by
    apply Finset.disjoint_left.mpr
    intro P hp hP
    have hfac := Multiset.mem_toFinset.mp hP
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hfac
    let : P.IsMaximal := Ideal.isPrime_of_prime hprime |>.isMaximal hprime.ne_zero
    exact prime_good_iff_not_bad P |>.mp (hD.2.2 P hfac) hp
  change (∏ P ∈ fixedBadPrimes ∪ IdealMobiusDivisorSum.primeSupport D, P) = _
  rw [Finset.prod_union hd, squarefree_support_product_self hD.2.1]

theorem commonMaskIdeal_norm :
    Ideal.absNorm (commonMaskIdeal D) = Ideal.absNorm (∏ P ∈ fixedBadPrimes, P) * Ideal.absNorm D := by
  rw [commonMaskIdeal_eq_fixed_mul D hD, map_mul]

end OAI.CanonicalQuadraticSieve
