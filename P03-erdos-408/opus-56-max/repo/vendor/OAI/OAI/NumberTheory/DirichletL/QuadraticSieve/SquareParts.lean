module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.AnnularRecursion
public import OAI.NumberTheory.DirichletL.Eisenstein.ConstantTermSupport

@[expose] public noncomputable section

namespace OAI

open AddChar Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

section

open CompletedGauss ConcretePrimeRowBridge QuadraticSquarefreeKernel

theorem supported_mul_iff (A B) : Supported (A * B) ↔ Supported A ∧ Supported B := by
  constructor
  · intro h
    have hA := left_ne_zero_of_mul h.1
    have hB := right_ne_zero_of_mul h.1
    refine ⟨⟨hA, ?_⟩, ⟨hB, ?_⟩⟩
    · intro P hP
      apply h.2 P
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hA hB]
      grind
    · intro P hP
      apply h.2 P
      rw [UniqueFactorizationMonoid.normalizedFactors_mul hA hB]
      grind
  · rintro ⟨hA, hB⟩
    refine ⟨mul_ne_zero hA.1 hB.1, ?_⟩
    intro P hP
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hA.1 hB.1] at hP
    rcases Multiset.mem_add.mp hP with hP | hP
    · exact hA.2 P hP
    · exact hB.2 P hP

theorem supported_sq_iff (A) : Supported (A ^ 2) ↔ Supported A := by
  rw [pow_two, supported_mul_iff, and_self]

theorem supported_square_parts (lengthScale) :
    Supported lengthScale ↔ Supported (squarePart lengthScale) ∧ Admissible (squarefreePart lengthScale) := by
  have he := supported_mul_iff (squarePart lengthScale ^ 2) (squarefreePart lengthScale)
  rw [squarePart_sq_mul_squarefreePart, supported_sq_iff] at he
  rw [he]
  constructor
  · rintro ⟨hA, hB⟩
    exact ⟨hA, hB.1, squarefree_squarefreePart lengthScale, hB.2⟩
  · rintro ⟨hA, hB⟩
    exact ⟨hA, hB.1, hB.2.2⟩

def supportedSquarefreeEquiv : {lengthScale : Ideal O // Supported lengthScale} ≃
    ({A : Ideal O // Supported A} × {B : Ideal O // Admissible B}) where
  toFun lengthScale := (⟨squarePart lengthScale.val, ((supported_square_parts lengthScale.val).mp lengthScale.property).1⟩,
    ⟨squarefreePart lengthScale.val, ((supported_square_parts lengthScale.val).mp lengthScale.property).2⟩)
  invFun p := ⟨p.1.val ^ 2 * p.2.val,
    (supported_mul_iff _ _).mpr ⟨(supported_sq_iff _).mpr p.1.property, admissible_supported p.2.property⟩⟩
  left_inv lengthScale := Subtype.ext (squarePart_sq_mul_squarefreePart lengthScale.val)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (squarePart_mul_squarefree p.1.property.1 p.2.property.2.1).1
    · exact Subtype.ext (squarePart_mul_squarefree p.1.property.1 p.2.property.2.1).2

variable (D : Ideal O) (hD : Admissible D)
include hD

theorem canonical_quadraticRow_argument_mul (a b) :
    quadraticRow D (a * b) = quadraticRow D a * quadraticRow D b := by
  let F : Finset (Ideal O) := {D}
  simp only [quadraticRow_eq_pool F (by grind) D (Finset.mem_singleton_self D)]
  exact QuadraticSquarefreeKernel.quadraticRow_mul _ _ _ a b

theorem canonical_quadraticRow_square_argument (a) :
    quadraticRow D (a ^ 2) = idealZeroMask D a := by
  rw [pow_two, canonical_quadraticRow_argument_mul D hD, canonical_quadraticRow_squared D hD]

theorem canonical_quadraticRow_primary_squarefree
    (A B : Ideal O) :
    quadraticRow D (primaryGenerator (A ^ 2 * B)) =
      idealZeroMask D (primaryGenerator A) * quadraticRow D (primaryGenerator B) := by
  rw [primaryGenerator_mul, show primaryGenerator (A ^ 2) = primaryGenerator A ^ 2 from map_pow primaryGeneratorHom A 2, canonical_quadraticRow_argument_mul D hD, canonical_quadraticRow_square_argument D hD]

end

section

open CompletedGauss EisensteinSchwartzPoisson PrimaryIdealUnitReindex QuadraticSquarefreeKernel

theorem supported_generator_injective :
    Function.Injective (fun lengthScale : {lengthScale : Ideal O // Supported lengthScale} => primaryGenerator lengthScale.val) := by
  intro I J h
  change primaryGenerator I.val = primaryGenerator J.val at h
  apply Subtype.ext
  rw [← (primaryGenerator_spec I.val (primaryGenerator_ne_zero_of_good_factors I.val I.property.1 (fun P hP => (I.property.2 P hP).1))).1, ← (primaryGenerator_spec J.val (primaryGenerator_ne_zero_of_good_factors J.val J.property.1 (fun P hP => (J.property.2 P hP).1))).1, h]

theorem supported_radial_norm_summable (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    Summable (fun lengthScale : Ideal O => if Supported lengthScale then ‖W ((Ideal.absNorm lengthScale : ℝ) / M)‖ else 0) := by
  have hp := (show Summable (fun z : O => ‖W (‖eisEmbedding z‖ ^ 2 / M)‖) by simpa only [scaledRadialTest_apply] using actual_eisenstein_summable_norm (scaledRadialTest W M hM)).comp_injective supported_generator_injective
  exact (summable_subtype_iff_indicator).mp (by
      apply hp.congr
      intro lengthScale
      dsimp only [Function.comp_def]
      rw [primaryGenerator_norm_sq lengthScale.val (primaryGenerator_ne_zero_of_good_factors lengthScale.val
        lengthScale.property.1 (fun P hP => (lengthScale.property.2 P hP).1))])

variable (I J : Ideal O)

section
variable (W : ℝ → ℂ) (M : ℝ)

def originalPairSource (lengthScale)  :=
  if Supported lengthScale then star (quadraticRow I (primaryGenerator lengthScale)) *
    quadraticRow J (primaryGenerator lengthScale) * W (Ideal.absNorm lengthScale / M) else 0

section
variable (K : ℝ) (lengthScale : Ideal O)

def originalPairLow  :=
  if Ideal.absNorm (squarefreePart lengthScale) ≤ K then originalPairSource I J W M lengthScale else 0

def originalPairHigh  :=
  if K < Ideal.absNorm (squarefreePart lengthScale) then originalPairSource I J W M lengthScale else 0

end

end

variable (W : 𝓢(ℝ, ℂ)) (M : ℝ)

theorem originalPairSource_summable (hM : 0 < M) :
    Summable (originalPairSource I J W M) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun lengthScale => norm_nonneg _) _ (supported_radial_norm_summable W M hM)
  intro lengthScale
  by_cases hL : Supported lengthScale
  · simp only [originalPairSource, ite_eq_left hL, norm_mul, norm_star]
    calc
      _ ≤ 1 * 1 * ‖W _‖ := by
        gcongr
        · exact quadraticRow_norm_le_one I _
        · exact quadraticRow_norm_le_one J _
      _ = _ := by ring
  · simp only [originalPairSource, ite_eq_right hL, norm_zero, le_refl]

variable (K : ℝ) (hM : 0 < M)
include hM

theorem originalPairLow_summable :
    Summable (originalPairLow I J W M K) :=
  (originalPairSource_summable I J W M hM).indicator _

theorem originalPairHigh_summable :
    Summable (originalPairHigh I J W M K) :=
  (originalPairSource_summable I J W M hM).indicator _

theorem originalPairHigh_eq_source_sub_low :
    ∑' lengthScale : Ideal O, originalPairHigh I J W M K lengthScale =
      ∑' lengthScale : Ideal O, originalPairSource I J W M lengthScale -
        ∑' lengthScale : Ideal O, originalPairLow I J W M K lengthScale := by
  calc
    _ = _ := by
      apply tsum_congr
      intro lengthScale
      by_cases hK : Ideal.absNorm (squarefreePart lengthScale) ≤ K
      · simp [originalPairHigh, originalPairLow, hK, not_lt.mpr hK]
      · simp [originalPairHigh, originalPairLow, hK, lt_of_not_ge hK]
    _ = _ := (originalPairSource_summable I J W M hM).tsum_sub (originalPairLow_summable I J W M K hM)

end

section

open CompletedGauss EisensteinSchwartzPoisson GaussGeneratorTransport

variable (D I J : Ideal O)

section
variable (hI : Admissible I) (hJ : Admissible J)
include hI hJ

theorem canonical_gcd_masked_pair_poisson
    (hcop : IsCoprime I J) (hray : columnRay I = columnRay J)
    (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    let n := primaryGenerator I * primaryGenerator J
    let χ := fun z => quadraticRow I z * quadraticRow J z
    let R := fun P : gcdMaskPrimes D => P.val
    (∑' lengthScale : Ideal O, if Supported lengthScale then idealZeroMask D (primaryGenerator lengthScale) *
      χ (primaryGenerator lengthScale) * W (Ideal.absNorm lengthScale / M) else 0) =
      M / (6 * ‖eisEmbedding n‖) *
        ∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset,
          let d := primeSubsetGenerator R E
          UniqueFactorizationMonoid.moebius (∏ i ∈ E, R i) * χ d /
            (‖eisEmbedding d‖ ^ 2 : ℝ) *
          ∑' h : O, χ h * paperRadialFourier W
            (M * ‖eisEmbedding h‖ ^ 2 / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding n‖ ^ 2)) := by
  let R := fun P : gcdMaskPrimes D => P.val
  have hm (z : O) (hz : lambda ∣ z) : rowCoprimeMask R Finset.univ z = 0 := by
    rw [gcdMaskPrimes_mask, badPrime_mask]
    have hns : ¬Supported (Ideal.span {z}) := fun h => (supported_span_iff z).mp h |>.1 hz
    grind
  have hlat := canonical_same_ray_pair_poisson R Subtype.val_injective Finset.univ I J hI hJ hcop hray W M hM
  have hid := canonical_mask_lattice_eq_six_all_ideals R Finset.univ hm I J hI hJ hray W M hM
  have he : ∑' lengthScale : Ideal O, rowCoprimeMask R Finset.univ (primaryGenerator lengthScale) *
      (quadraticRow I (primaryGenerator lengthScale) * quadraticRow J (primaryGenerator lengthScale)) *
      W (Ideal.absNorm lengthScale / M) =
      ∑' lengthScale : Ideal O, if Supported lengthScale then idealZeroMask D (primaryGenerator lengthScale) *
        (quadraticRow I (primaryGenerator lengthScale) * quadraticRow J (primaryGenerator lengthScale)) *
        W (Ideal.absNorm lengthScale / M) else 0 := by
    apply tsum_congr
    intro lengthScale
    rw [gcdMaskPrimes_mask, badPrime_mask_primaryGenerator]
    simp
  grind

theorem canonical_pair_divisor_mask
    (hDI : D ∣ I) (hDJ : D ∣ J) (z) :
    star (quadraticRow I z) * quadraticRow J z =
      idealZeroMask D z *
        (quadraticRow (idealQuotient D I) z * quadraticRow (idealQuotient D J) z) := by
  rw [canonical_quadraticRow_star I hI, quadraticRow_divisor_factor I D hI hDI,
    quadraticRow_divisor_factor J D hJ hDJ]
  calc
    _ = quadraticRow D z * quadraticRow D z *
        (quadraticRow (idealQuotient D I) z * quadraticRow (idealQuotient D J) z) := by ring
    _ = _ := by rw [canonical_quadraticRow_squared D (admissible_of_dvd hI hDI)]

theorem canonical_original_pair_poisson
    (hgcd : gcd I J = D) (hray : columnRay I = columnRay J)
    (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    let I' := idealQuotient D I
    let J' := idealQuotient D J
    let n := primaryGenerator I' * primaryGenerator J'
    let χ := fun z => quadraticRow I' z * quadraticRow J' z
    let R := fun P : gcdMaskPrimes D => P.val
    (∑' lengthScale : Ideal O, if Supported lengthScale then
      star (quadraticRow I (primaryGenerator lengthScale)) * quadraticRow J (primaryGenerator lengthScale) *
        W (Ideal.absNorm lengthScale / M) else 0) =
      M / (6 * ‖eisEmbedding n‖) *
        ∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset,
          let d := primeSubsetGenerator R E
          UniqueFactorizationMonoid.moebius (∏ i ∈ E, R i) * χ d /
            (‖eisEmbedding d‖ ^ 2 : ℝ) *
          ∑' h : O, χ h * paperRadialFourier W
            (M * ‖eisEmbedding h‖ ^ 2 / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding n‖ ^ 2)) := by
  have hDI := hgcd ▸ gcd_dvd_left I J
  have hDJ := hgcd ▸ gcd_dvd_right I J
  have h := canonical_gcd_masked_pair_poisson D _ _
    (admissible_idealQuotient hI hDI) (admissible_idealQuotient hJ hDJ) ((gcd_eq_iff_quotient_coprime D I J (admissible_of_dvd hI hDI).1 hDI hDJ).mp hgcd) (columnRay_idealQuotient_eq D I J hI hJ hDI hDJ hray) W M hM
  grind [canonical_pair_divisor_mask]

end

theorem residual_pair_nontrivial (hDI : D ∣ I) (hDJ : D ∣ J)
    (hIJ : I ≠ J) : idealQuotient D I ≠ 1 ∨ idealQuotient D J ≠ 1 := by
  by_contra hn
  push Not at hn
  apply hIJ
  calc
    I = _ := (idealQuotient_mul hDI).symm
    _ = D := by grind
    _ = _ := by grind
    _ = J := idealQuotient_mul hDJ

end

section

open CompletedGauss QuadraticSquarefreeKernel

def rayPairCoefficient (N) (D) (c)
    (a : idealRange N → ℂ) (I J : idealRange N)  :=
  if gcd I.val J.val = D ∧ columnRay I.val = c ∧ columnRay J.val = c then star (a I) * a J else 0

theorem annularRayGcdBlock_eq_pair_high
    (M N K) (hM : 0 < M) (D) (c)
    (a) :
    annularRayGcdBlock M N K D c a =
      ∑ I : idealRange N, ∑ J : idealRange N, rayPairCoefficient N D c a I J *
        ∑' lengthScale : Ideal O, originalPairHigh I.val J.val QuadraticInitialBound.annularSieveCutoff M K lengthScale := by
  let W := QuadraticInitialBound.annularSieveCutoff
  let f := fun I J lengthScale =>
    rayPairCoefficient N D c a I J * originalPairHigh I.val J.val W M K lengthScale
  have hf (I J : idealRange N) : Summable (f I J) :=
    (originalPairHigh_summable I.val J.val W M K hM).mul_left _
  have hterm (lengthScale : Ideal O) :
      (if Supported lengthScale ∧ K < Ideal.absNorm (squarefreePart lengthScale) then
        W (Ideal.absNorm lengthScale / M) * rayPairValue N D c a lengthScale else 0) =
      ∑ I : idealRange N, ∑ J : idealRange N, f I J lengthScale := by
    rw [rayPairValue_eq]
    by_cases hs : Supported lengthScale
    · by_cases hk : K < Ideal.absNorm (squarefreePart lengthScale)
      · rw [ite_eq_left (by grind)]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro I _
        apply Finset.sum_congr rfl
        intro J _
        dsimp only [f, rayPairCoefficient, originalPairHigh, originalPairSource]
        rw [ite_eq_left hk, ite_eq_left hs]
        by_cases hc : gcd I.val J.val = D ∧ columnRay I.val = c ∧ columnRay J.val = c
        · rw [ite_eq_left hc, ite_eq_left hc]
          simp only [star_mul]
          ring
        grind
      · simp [f, originalPairHigh, hk]
    · simp [f, originalPairHigh, originalPairSource, hs]
  rw [annularRayGcdBlock_eq_tsum M N K hM D c a]
  change (∑' lengthScale : Ideal O, if Supported lengthScale ∧ K < Ideal.absNorm (squarefreePart lengthScale) then
    W _ * rayPairValue N D c a lengthScale else 0) = _
  calc
    _ = _ := tsum_congr hterm
    _ = _ :=
      Summable.tsum_finsetSum (fun I _ => summable_sum (fun J _ => hf I J))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro I _
      rw [Summable.tsum_finsetSum (fun J _ => hf I J)]
      apply Finset.sum_congr rfl
      intro J _
      exact tsum_mul_left

end

open CompletedGauss EisensteinSchwartzPoisson GaussGeneratorTransport

variable (D I J : Ideal O)

def originalPairDualKernel (W) (M)  :=
  let I' := idealQuotient D I
  let J' := idealQuotient D J
  let n := primaryGenerator I' * primaryGenerator J'
  let χ := fun z => quadraticRow I' z * quadraticRow J' z
  let R := fun P : gcdMaskPrimes D => P.val
  M / (6 * ‖eisEmbedding n‖) *
    ∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset,
      let d := primeSubsetGenerator R E
      UniqueFactorizationMonoid.moebius (∏ i ∈ E, R i) * χ d /
        (‖eisEmbedding d‖ ^ 2 : ℝ) *
      ∑' h : O, χ h * paperRadialFourier W
        (M * ‖eisEmbedding h‖ ^ 2 / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding n‖ ^ 2))

theorem originalPairSource_poisson (hI : Admissible I) (hJ : Admissible J)
    (hgcd : gcd I J = D) (hray : columnRay I = columnRay J)
    (W : 𝓢(ℝ, ℂ)) (M) (hM : 0 < M) :
    ∑' lengthScale : Ideal O, originalPairSource I J W M lengthScale = originalPairDualKernel D I J W M :=
  canonical_original_pair_poisson D I J hI hJ hgcd hray W M hM
