module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.TruncatedSecondTransfer

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace CanonicalQuadraticSieve

section

open CompletedGauss IdealMobiusDivisorSum

theorem ideals_coprime_of_relprime (A B : Ideal O) (h : IsRelPrime A B) : IsCoprime A B := by
  apply Ideal.isCoprime_iff_gcd.mpr
  simpa  using Ideal.isUnit_iff.mp (h (GCDMonoid.gcd_dvd_left A B) (GCDMonoid.gcd_dvd_right A B))

theorem squarefree_quotient_gcd_coprime (B G : Ideal O) (hB : Squarefree B) :
    IsCoprime (idealQuotient (gcd B G) B) G := by
  let D := gcd B G
  have hDB := GCDMonoid.gcd_dvd_left B G
  have hDG := GCDMonoid.gcd_dvd_right B G
  have hh := (ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp (by
          rwa [idealQuotient_mul hDB])).1).symm.mul_right ((gcd_eq_iff_quotient_coprime D B G (ne_zero_of_dvd_ne_zero hB.ne_zero hDB) hDB hDG).mp rfl)
  rwa [idealQuotient_mul hDG] at hh

theorem gcd_mul_of_coprime_divisor (D H G : Ideal O) (hDG : D ∣ G) (hHG : IsCoprime H G) :
    gcd (D * H) G = D := associated_iff_eq.mp (associated_of_dvd_dvd (((hHG.mono (dvd_refl H) (GCDMonoid.gcd_dvd_right (D * H) G)).symm).dvd_of_dvd_mul_right (GCDMonoid.gcd_dvd_left _ _)) (GCDMonoid.dvd_gcd (dvd_mul_right D H) hDG))

def squarefreeGcdEquiv (G : Ideal O) (hG : Squarefree G) :
    {B : Ideal O // Squarefree B} ≃
      (idealDivisors G) × {H : Ideal O // Squarefree H ∧ IsCoprime H G} where
  toFun B := (⟨gcd B.val G, (mem_idealDivisors hG.ne_zero).mpr (GCDMonoid.gcd_dvd_right _ _)⟩,
    ⟨idealQuotient (gcd B.val G) B.val,
      B.property.squarefree_of_dvd (idealQuotient_dvd (GCDMonoid.gcd_dvd_left _ _)),
      squarefree_quotient_gcd_coprime B.val G B.property⟩)
  invFun p := ⟨p.1.val * p.2.val, squarefree_mul_iff.mpr
    ⟨(p.2.property.2.mono (dvd_refl _) ((mem_idealDivisors hG.ne_zero).mp p.1.property)).symm.isRelPrime,
      hG.squarefree_of_dvd ((mem_idealDivisors hG.ne_zero).mp p.1.property), p.2.property.1⟩⟩
  left_inv B := Subtype.ext (idealQuotient_mul (GCDMonoid.gcd_dvd_left B.val G))
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact gcd_mul_of_coprime_divisor p.1.val p.2.val G
        ((mem_idealDivisors hG.ne_zero).mp p.1.property) p.2.property.2
    · apply Subtype.ext
      change idealQuotient (gcd (p.1.val * p.2.val) G) (p.1.val * p.2.val) = p.2.val
      rw [gcd_mul_of_coprime_divisor p.1.val p.2.val G
        ((mem_idealDivisors hG.ne_zero).mp p.1.property) p.2.property.2]
      have hD : p.1.val ≠ 0 := ne_zero_of_dvd_ne_zero hG.ne_zero
        ((mem_idealDivisors hG.ne_zero).mp p.1.property)
      exact mul_left_cancel₀ hD (idealQuotient_mul (dvd_mul_right p.1.val p.2.val))

def coprimeSquarefreeRange (G : Ideal O) (K : ℝ) : Finset (Ideal O) :=
  (squarefreeIdealRange K).filter (fun H => IsCoprime H G)

theorem squarefree_gcd_finite_sum (G : Ideal O) (hG : Squarefree G) (K : ℝ) (f : Ideal O → ℂ) :
    (∑ B : squarefreeIdealRange K, f B.val) =
      ∑ D : idealDivisors G, ∑ H : coprimeSquarefreeRange G K,
        if (Ideal.absNorm (D.val * H.val) : ℝ) ≤ K then f (D.val * H.val) else 0 := by
  let F : {B : Ideal O // Squarefree B} → ℂ := fun B =>
    if (Ideal.absNorm B.val) ≤ K then f B.val else 0
  calc
    _ = _ := (tsum_squarefree_norm_cutoff K f).symm
    _ = _ := (((squarefreeGcdEquiv G hG).symm.tsum_eq F).symm)
    _ = _ := ((squarefreeGcdEquiv G hG).symm.summable_iff.mpr (show Summable (fun B : {B : Ideal O // Squarefree B} => if (Ideal.absNorm B.val : ℝ) ≤ K then f B.val else 0) by
        let e : squarefreeIdealRange K → {B : Ideal O // Squarefree B} :=
          fun B => ⟨B.val, (mem_squarefreeIdealRange.mp B.property).1⟩
        apply summable_of_hasFiniteSupport
        apply (Set.finite_range e).subset
        intro B hB
        exact ⟨⟨B.val, mem_squarefreeIdealRange.mpr ⟨B.property, by
            by_contra hn
            exact hB (ite_eq_right hn)⟩⟩, Subtype.ext rfl⟩)).tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro D _
      exact show (∑' H : {H : Ideal O // Squarefree H ∧ IsCoprime H G}, if (Ideal.absNorm (D.val * H.val) : ℝ) ≤ K then f (D.val * H.val) else 0) = ∑ H : coprimeSquarefreeRange G K, if (Ideal.absNorm (D.val * H.val) : ℝ) ≤ K then f (D.val * H.val) else 0 by
          let e : coprimeSquarefreeRange G K → {H : Ideal O // Squarefree H ∧ IsCoprime H G} :=
            fun H => ⟨H.val, (mem_squarefreeIdealRange.mp (Finset.mem_filter.mp H.property).1).1,
              (Finset.mem_filter.mp H.property).2⟩
          have he : Function.Injective e := by
            intro H J h
            grind
          let F : {H : Ideal O // Squarefree H ∧ IsCoprime H G} → ℂ := fun H =>
            if (Ideal.absNorm (D.val * H.val) : ℝ) ≤ K then f (D.val * H.val) else 0
          simpa only [tsum_fintype, F, e] using (he.tsum_eq (by
              intro H hH
              exact ⟨⟨H.val, Finset.mem_filter.mpr
                ⟨mem_squarefreeIdealRange.mpr ⟨H.property.1, (Nat.cast_le.mpr (show Ideal.absNorm H.val ≤ Ideal.absNorm (D.val * H.val) by
                    simpa  using Nat.mul_le_mul_right (Ideal.absNorm H.val) (Nat.one_le_iff_ne_zero.mpr
                          (fun h => (ne_zero_of_dvd_ne_zero hG.ne_zero ((mem_idealDivisors hG.ne_zero).mp D.property)) (Ideal.absNorm_eq_zero_iff.mp h))))).trans (by
                    by_contra hn
                    exact hH (ite_eq_right hn))⟩, H.property.2⟩⟩, Subtype.ext rfl⟩)).symm

end

section

open ConcretePrimeRowBridge CompletedGauss IdealMobiusDivisorSum

theorem canonical_quadraticRow_one (I : Ideal O) (hI : Admissible I) : quadraticRow I 1 = 1 := by
  rw [quadraticRow, dite_eq_left hI]
  simp [idealSexticRow, finiteSquarefreeRow]

def normalizedIdealPair (I J lengthScale : Ideal O) : ℂ :=
  unrestrictedPairCharacter I J lengthScale / (Real.sqrt (Ideal.absNorm lengthScale : ℝ) : ℂ)

theorem normalizedIdealPair_mul (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (A B : Ideal O) :
    normalizedIdealPair I J (A * B) = normalizedIdealPair I J A * normalizedIdealPair I J B := by
  simp only [normalizedIdealPair, unrestrictedPairCharacter_mul I J hI hJ hray,
    map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, div_mul_div_comm]

def normalizedIdealPairHom (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) : Ideal O →* ℂ where
  toFun := normalizedIdealPair I J
  map_one' := by
    rw [normalizedIdealPair, (show unrestrictedPairCharacter I J 1 = 1 by
        have h := unrestrictedPairCharacter_span I J hI hJ hray 1
        simpa only [Ideal.span_singleton_one, canonical_quadraticRow_one I hI,
          canonical_quadraticRow_one J hJ, one_mul, Ideal.one_eq_top] using h), map_one]
    norm_num
  map_mul' := normalizedIdealPair_mul I J hI hJ hray

theorem normalizedIdealPair_square (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (lengthScale : Ideal O) :
    normalizedIdealPair I J lengthScale ^ 2 =
      (idealZeroMask I (idealGenerator lengthScale) * idealZeroMask J (idealGenerator lengthScale)) / (Ideal.absNorm lengthScale : ℂ) := by
  have hc : unrestrictedPairCharacter I J lengthScale ^ 2 =
      idealZeroMask I (idealGenerator lengthScale) * idealZeroMask J (idealGenerator lengthScale) := by
    unfold unrestrictedPairCharacter
    calc
      _ = (quadraticRow I (idealGenerator lengthScale) * quadraticRow I (idealGenerator lengthScale)) *
        (quadraticRow J (idealGenerator lengthScale) * quadraticRow J (idealGenerator lengthScale)) := by ring
      _ = _ := by rw [canonical_quadraticRow_squared I hI, canonical_quadraticRow_squared J hJ]
  rw [normalizedIdealPair, div_pow, hc, show (Real.sqrt (Ideal.absNorm lengthScale) : ℂ) ^ 2 = (Ideal.absNorm lengthScale) by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Ideal.absNorm lengthScale))]

theorem squarefree_divisor_sum_eq_support (G : Ideal O) (hG : Squarefree G) (f : Ideal O → ℂ) :
    (∑ D ∈ idealDivisors G, f D) =
      ∑ S ∈ (IdealMobiusDivisorSum.primeSupport G).powerset, f (∏ P ∈ S, P) := by
  rw [← show (idealDivisors G).filter Squarefree = idealDivisors G by
      apply Finset.filter_eq_self.mpr
      intro D hD
      exact hG.squarefree_of_dvd ((mem_idealDivisors hG.ne_zero).mp hD), squarefree_divisors_eq_image G hG.ne_zero, Finset.sum_image]
  intro S hS T hT hST
  exact support_product_injective (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hST

end

section

open CompletedGauss IdealMobiusDivisorSum QuadraticMainBoundary

def idealNormCutoff (K : ℝ) (H : Ideal O) : ℂ := if (Ideal.absNorm H : ℝ) ≤ K then 1 else 0

def normalizedPairPartial (I J : Ideal O) (K : ℝ) : ℂ :=
  ∑ B : squarefreeIdealRange K, normalizedIdealPair I J B.val

def normalizedPairCoprimePartial (I J G : Ideal O) (K : ℝ) : ℂ :=
  ∑ H : coprimeSquarefreeRange G K, normalizedIdealPair I J H.val

def normalizedPairDivisors (I J G : Ideal O) : ℂ :=
  ∑ E ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius E : ℂ) * normalizedIdealPair I J E

def normalizedPairDensity (I J G : Ideal O) : ℂ :=
  ∏ P ∈ IdealMobiusDivisorSum.primeSupport G,
    (1 - (idealZeroMask I (ConcretePrimeRowBridge.idealGenerator P) *
      idealZeroMask J (ConcretePrimeRowBridge.idealGenerator P)) / (Ideal.absNorm P : ℂ))

theorem normalizedPair_main_difference
    (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (hray : columnRay I = columnRay J)
    (G : Ideal O) (hG : Squarefree G) (K : ℝ) :
    normalizedPairPartial I J K * normalizedPairDivisors I J G -
      normalizedPairCoprimePartial I J G K * normalizedPairDensity I J G =
      ∑ H : coprimeSquarefreeRange G K, ∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G,
        (UniqueFactorizationMonoid.moebius E : ℂ) * normalizedIdealPair I J (H.val * D * E) *
          (cutoffDifference K H.val D : ℂ) := by
  rw [(show normalizedPairPartial I J K = ∑ H : coprimeSquarefreeRange G K, ∑ D ∈ idealDivisors G, normalizedIdealPair I J H.val * normalizedIdealPair I J D * idealNormCutoff K (H.val * D) by
      rw [normalizedPairPartial, squarefree_gcd_finite_sum G hG K, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro H _
      rw [Finset.sum_coe_sort (idealDivisors G)
        (fun D => if (Ideal.absNorm (D * H.val)) ≤ K then normalizedIdealPair I J (D * H.val) else 0)]
      apply Finset.sum_congr rfl
      intro D hD
      rw [mul_comm D H.val, normalizedIdealPair_mul I J hI hJ hray]
      unfold idealNormCutoff
      simp), show normalizedPairDensity I J G = ∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius E) * (normalizedIdealPair I J D * normalizedIdealPair I J E) by
      rw [normalizedPairDensity, ← (show (∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius E : ℂ) * normalizedIdealPair I J (D * E)) = ∏ P ∈ IdealMobiusDivisorSum.primeSupport G, (1 - (idealZeroMask I (OAI.ConcretePrimeRowBridge.idealGenerator P) * idealZeroMask J (OAI.ConcretePrimeRowBridge.idealGenerator P)) / (Ideal.absNorm P : ℂ)) by
          rw [squarefree_divisor_sum_eq_support G hG]
          simp_rw [squarefree_divisor_sum_eq_support G hG]
          have hprod (S : Finset (Ideal O)) : normalizedIdealPair I J (∏ P ∈ S, P) =
              ∏ P ∈ S, normalizedIdealPair I J P := map_prod (normalizedIdealPairHom I J hI hJ hray) (fun P => P) S
          have hm (E : Finset (Ideal O)) (hE : E ∈ (IdealMobiusDivisorSum.primeSupport G).powerset) :
              (UniqueFactorizationMonoid.moebius (∏ P ∈ E, P) : ℂ) = (-1 : ℂ) ^ E.card :=
            moebius_support_product (Finset.mem_powerset.mp hE)
          have heq : (∑ D ∈ (IdealMobiusDivisorSum.primeSupport G).powerset,
              ∑ E ∈ (IdealMobiusDivisorSum.primeSupport G).powerset,
                (UniqueFactorizationMonoid.moebius (∏ P ∈ E, P) : ℂ) *
                  normalizedIdealPair I J ((∏ P ∈ D, P) * ∏ P ∈ E, P)) =
              ∑ D ∈ (IdealMobiusDivisorSum.primeSupport G).powerset,
                ∑ E ∈ (IdealMobiusDivisorSum.primeSupport G).powerset,
                  (-1 : ℂ) ^ E.card * (∏ P ∈ D, normalizedIdealPair I J P) *
                    ∏ P ∈ E, normalizedIdealPair I J P := by
            apply Finset.sum_congr rfl
            intro D hD
            apply Finset.sum_congr rfl
            intro E hE
            rw [hm E hE, normalizedIdealPair_mul I J hI hJ hray, hprod D, hprod E]
            ring
          rw [heq]
          have hh := QuadraticDivisorCancellation.double_divisor_factorization
            (normalizedIdealPair I J) (IdealMobiusDivisorSum.primeSupport G) ∅ (by simp)
          simpa only [Finset.union_empty, Finset.powerset_empty, Finset.sum_singleton,
            Finset.prod_empty, Finset.card_empty, pow_zero, mul_one,
            normalizedIdealPair_square I J hI hJ] using hh)]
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
  rw [show (cutoffDifference K H.val D) = idealNormCutoff K (H.val * D) - 1 by
      unfold cutoffDifference idealNormCutoff
      rw [ite_eq_left ((mem_squarefreeIdealRange.mp (Finset.mem_filter.mp H.property).1).2)]
      split_ifs <;> norm_num, normalizedIdealPair_mul I J hI hJ hray,
    normalizedIdealPair_mul I J hI hJ hray]
  ring

end

open ConcretePrimeRowBridge CompletedGauss IdealMobiusDivisorSum

def commonMaskIdeal (D : Ideal O) : Ideal O := ∏ P ∈ gcdMaskPrimes D, P

theorem commonMaskIdeal_squarefree (D : Ideal O) : Squarefree (commonMaskIdeal D) := by
  have hp (P : Ideal O) (hP : P ∈ gcdMaskPrimes D) : Prime P := by
    let : P.IsMaximal := gcdMaskPrimes_maximal D ⟨P, hP⟩
    exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro P hP Q hQ hne
    let : P.IsMaximal := gcdMaskPrimes_maximal D ⟨P, hP⟩
    let : Q.IsMaximal := gcdMaskPrimes_maximal D ⟨Q, hQ⟩
    exact (Ideal.isCoprime_of_isMaximal hne).isRelPrime
  · intro P hP
    exact (hp P hP).squarefree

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
  let : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  apply (prime_good_iff_not_bad P).mpr
  intro hb
  exact hp.not_isUnit (hc.isRelPrime (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP) (hbad P hb))

theorem coprimeSquarefreeRange_subset_idealRange (G : Ideal O)
    (hbad : ∀ P ∈ fixedBadPrimes, P ∣ G) (K : ℝ) :
    coprimeSquarefreeRange G K ⊆ idealRange K := by
  intro H hH
  obtain ⟨hHs, hc⟩ := Finset.mem_filter.mp hH
  obtain ⟨hsf, hN⟩ := mem_squarefreeIdealRange.mp hHs
  exact mem_idealRange.mpr ⟨admissible_of_squarefree_coprime_bad H G hsf hc hbad, hN⟩

theorem commonMaskIdeal_eq_fixed_mul (D : Ideal O) (hD : Admissible D) :
    commonMaskIdeal D = (∏ P ∈ fixedBadPrimes, P) * D := by
  change (∏ P ∈ fixedBadPrimes ∪ IdealMobiusDivisorSum.primeSupport D, P) = _
  rw [Finset.prod_union (by
      apply Finset.disjoint_left.mpr
      intro P hp hP
      have hfac := Multiset.mem_toFinset.mp hP
      have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hfac
      let : P.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
      exact (prime_good_iff_not_bad P).mp (hD.2.2 P hfac) hp), squarefree_support_product_self hD.2.1]
