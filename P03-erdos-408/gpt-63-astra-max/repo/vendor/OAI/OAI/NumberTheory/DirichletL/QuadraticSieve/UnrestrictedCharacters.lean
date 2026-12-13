module

public import OAI.NumberTheory.DirichletL.CubicSieve.ResidualSectors

@[expose] public noncomputable section

namespace OAI.CanonicalQuadraticSieve
open scoped Topology FourierTransform SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

section
open ConcretePrimeRowBridge CompletedGauss

def unrestrictedPairCharacter (I J lengthScale : Ideal O) : ℂ :=
  quadraticRow I (idealGenerator lengthScale) * quadraticRow J (idealGenerator lengthScale)

section
variable (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
  (hray : columnRay I = columnRay J)
include hI hJ hray

theorem unrestrictedPairCharacter_span (z : O) :
    unrestrictedPairCharacter I J ⟮z⟯ = quadraticRow I z * quadraticRow J z := by
  obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp <| span_idealGenerator _)
  have hv := canonical_pair_unit_invariant I J hI hJ hray u <| idealGenerator ⟮z⟯
  rw [show u.val * idealGenerator ⟮z⟯ = z by simpa only [mul_comm] using hu] at hv
  exact hv.symm

theorem unrestrictedPairCharacter_mul (A B : Ideal O) :
    unrestrictedPairCharacter I J (A * B) =
      unrestrictedPairCharacter I J A * unrestrictedPairCharacter I J B := by
  rw [← show ⟮idealGenerator A * idealGenerator B⟯ = A * B by
    rw [← Ideal.span_singleton_mul_span_singleton, span_idealGenerator, span_idealGenerator], unrestrictedPairCharacter_span I J hI hJ hray, canonical_quadraticRow_argument_mul I hI, canonical_quadraticRow_argument_mul J hJ]
  unfold unrestrictedPairCharacter
  ring

theorem unrestrictedPairCharacter_eq_primary (lengthScale : Ideal O) (hL : Supported lengthScale) :
    unrestrictedPairCharacter I J lengthScale =
      quadraticRow I (primaryGenerator lengthScale) * quadraticRow J (primaryGenerator lengthScale) := by
  have hz := PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors lengthScale hL.1
    fun P hP => hL.2 P hP |>.1
  have h := unrestrictedPairCharacter_span I J hI hJ hray <| primaryGenerator lengthScale
  rw [primaryGenerator_spec lengthScale hz |>.1] at h
  exact h

end
open EisensteinSchwartzPoisson UnrestrictedIdealReindex GaussGeneratorTransport

theorem idealGenerator_norm_sq (lengthScale : Ideal O) :
    ‖eisEmbedding <| idealGenerator lengthScale‖ ^ 2 = 𝒩 lengthScale := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span, span_idealGenerator]

variable (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
  (hray : columnRay I = columnRay J) (hnt : I ≠ 1 ∨ J ≠ 1) (W : 𝒮ℂ) (t : ℝ) (ht : 0 < t)
include ht

theorem canonical_pair_fourier_summable :
    Summable fun h : O => quadraticRow I h * quadraticRow J h *
      paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun h => norm_nonneg _) _
    <| paperRadialFourier_lattice_summable_norm W t ht
  intro h
  simp only [norm_mul]
  calc
    _ ≤ 1 * 1 * ‖paperRadialFourier W <| t * ‖eisEmbedding h‖ ^ 2‖ := by
      gcongr
      · exact quadraticRow_norm_le_one I h
      · exact quadraticRow_norm_le_one J h
    _ = _ := by ring

include hI hJ hray hnt in
theorem canonical_nonprincipal_dual_ideal_reindex :
    (∑' h : O, quadraticRow I h * quadraticRow J h *
      paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)) =
      (6 : ℂ) * ∑' lengthScale : NonzeroIdeal, unrestrictedPairCharacter I J lengthScale.val *
        paperRadialFourier W (t * 𝒩 lengthScale.val) := by
  let f := fun h => quadraticRow I h * quadraticRow J h *
    paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)
  have hf := canonical_pair_fourier_summable I J W t ht
  have h0 : f 0 = 0 := by
    dsimp only [f]
    rw [quadratic_pair_zero_of_nontrivial I J hI hJ hnt, zero_mul]
  have hu (u : Oˣ) (z : O) : f (u.val * z) = f z := by
    dsimp only [f]
    rw [canonical_pair_unit_invariant I J hI hJ hray, norm_eisEmbedding_unit_mul]
  simpa only [f, idealGenerator_norm_sq, unrestrictedPairCharacter] using (tsum_unit_invariant_of_zero f hf h0 hu)

end

section
open ConcretePrimeRowBridge CompletedGauss IdealMobiusDivisorSum

def fixedBadPrimes : Finset <| Ideal O := {⟮lambda⟯, ⟮(2 : O)⟯}

theorem prime_good_iff_not_bad (P : Ideal O) [P.IsMaximal] :
    lambda ∉ P ∧ ringChar (O ⧸ P) ≠ 2 ↔ P ∉ fixedBadPrimes := by
  constructor
  · rintro ⟨hl, hc⟩ hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · exact hl <| hp ▸ Ideal.subset_span (by simp)
    · exact hc <| (Finset.mem_singleton.mp hp) ▸ twoIdeal_characteristic
  · intro hp
    constructor
    · intro hl
      exact hp <| (maximal_ideal_eq_span_of_mem P inferInstance lambda lambdaIdeal_maximal hl) ▸ Finset.mem_insert_self _ _
    · intro hc
      have ht : (2 : O) ∈ P := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hz : (2 : O ⧸ P) = 0 := ringChar.spec (O ⧸ P) 2 |>.mpr <| by rw [hc]
        simpa only [map_ofNat] using hz
      exact hp <| (maximal_ideal_eq_span_of_mem P inferInstance (2 : O) twoIdeal_maximal ht) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

section
variable (I : Ideal O)

def badPrimeSupport : Finset <| Ideal O := IdealMobiusDivisorSum.primeSupport I ∩ fixedBadPrimes
def goodPrimeSupport : Finset <| Ideal O := IdealMobiusDivisorSum.primeSupport I \ fixedBadPrimes
def goodSquarefreePart : Ideal O := ∏ P ∈ goodPrimeSupport I, P

theorem badPrimeSupport_subset : badPrimeSupport I ⊆ fixedBadPrimes :=
  Finset.inter_subset_right

theorem goodSquarefreePart_admissible : Admissible <| goodSquarefreePart I := by
  have hs : goodPrimeSupport I ⊆ IdealMobiusDivisorSum.primeSupport I := Finset.sdiff_subset
  refine ⟨support_product_ne_zero hs, squarefree_support_product hs, ?_⟩
  intro P hP
  change P ∈ UniqueFactorizationMonoid.normalizedFactors (∏ Q ∈ goodPrimeSupport I, Q) at hP
  rw [factors_support_product hs] at hP
  have hp := hP
  have hprime := support_prime <| hs hp
  let := Ideal.isPrime_of_prime hprime |>.isMaximal hprime.ne_zero
  exact prime_good_iff_not_bad P |>.mpr (Finset.mem_sdiff.mp hp).2

theorem squarefree_bad_good_product (hI : Squarefree I) :
    (∏ P ∈ badPrimeSupport I, P) * goodSquarefreePart I = I := by
  have hu : badPrimeSupport I ∪ goodPrimeSupport I = IdealMobiusDivisorSum.primeSupport I := by
    ext P
    simp only [badPrimeSupport, goodPrimeSupport, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [goodSquarefreePart, ← Finset.prod_union <| by
    apply Finset.disjoint_left.mpr
    intro P hp hq
    exact Finset.mem_sdiff.mp hq |>.2 (Finset.mem_inter.mp hp).2, hu]
  exact squarefree_support_product_self hI

end

theorem unrestrictedPairCharacter_squarefree_bad_split
    (I J B : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (hB : Squarefree B) :
    unrestrictedPairCharacter I J B =
      unrestrictedPairCharacter I J (∏ P ∈ badPrimeSupport B, P) *
        (quadraticRow I (primaryGenerator <| goodSquarefreePart B) *
          quadraticRow J (primaryGenerator <| goodSquarefreePart B)) := by
  conv_lhs => rw [← squarefree_bad_good_product B hB]
  rw [unrestrictedPairCharacter_mul I J hI hJ hray,
    unrestrictedPairCharacter_eq_primary I J hI hJ hray _
      <| admissible_supported <| goodSquarefreePart_admissible B]

end

section
open ConcretePrimeRowBridge

theorem fixedBadPrimes_card : fixedBadPrimes.card = 2 := by
  simp [fixedBadPrimes, show (⟮lambda⟯ : Ideal O) ≠ ⟮(2 : O)⟯ by
    intro h
    have hb : badPrime false = badPrime true := h
    have := badPrime_injective hb
    cases this]

theorem fixedBadPrimes_powerset_card : fixedBadPrimes.powerset.card = 4 := by
  rw [Finset.card_powerset, fixedBadPrimes_card]
  norm_num

def badPrimeSector (I : Ideal O) : fixedBadPrimes.powerset :=
  ⟨badPrimeSupport I, Finset.mem_powerset.mpr <| badPrimeSupport_subset I⟩

theorem goodSquarefreePart_injective_on_sector (I J : Ideal O) (hI : Squarefree I) (hJ : Squarefree J)
    (hs : badPrimeSector I = badPrimeSector J) (hg : goodSquarefreePart I = goodSquarefreePart J) : I = J := by
  have he : badPrimeSupport I = badPrimeSupport J := congrArg Subtype.val hs
  calc
    I = (∏ P ∈ badPrimeSupport I, P) * goodSquarefreePart I := squarefree_bad_good_product I hI |>.symm
    _ = (∏ P ∈ badPrimeSupport J, P) * goodSquarefreePart J := by rw [he, hg]
    _ = J := squarefree_bad_good_product J hJ

variable (I : Ideal O) (hI : Squarefree I)
include hI

theorem goodSquarefreePart_norm_le :
    Ideal.absNorm (goodSquarefreePart I) ≤ Ideal.absNorm I := by
  have hd : goodSquarefreePart I ∣ I := ⟨∏ P ∈ badPrimeSupport I, P, squarefree_bad_good_product I hI |>.symm.trans <| mul_comm _ _⟩
  apply Nat.le_of_dvd
  · exact Nat.pos_iff_ne_zero.mpr fun hn => hI.ne_zero <| Ideal.absNorm_eq_zero_iff.mp hn
  · exact map_dvd Ideal.absNorm hd

theorem goodSquarefreePart_mem_idealRange (M : ℝ)
    (hM : 𝒩 I ≤ M) : goodSquarefreePart I ∈ idealRange M := by
  apply mem_idealRange.mpr
  exact ⟨goodSquarefreePart_admissible I, Nat.cast_le.mpr (goodSquarefreePart_norm_le I hI) |>.trans hM⟩

end

section
open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson GaussGeneratorTransport
open UnrestrictedIdealReindex

variable (D I J : Ideal O)

def originalPairIdealDualKernel (W : ℝ → ℂ) (M : ℝ) : ℂ :=
  let I' := idealQuotient D I
  let J' := idealQuotient D J
  let n := primaryGenerator I' * primaryGenerator J'
  let χ := fun z => quadraticRow I' z * quadraticRow J' z
  let R := fun P : gcdMaskPrimes D => P.val
  (M : ℂ) / (‖eisEmbedding n‖ : ℂ) *
    ∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset,
      let d := primeSubsetGenerator R E
      (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, R i : ℂ) * χ d /
        (‖eisEmbedding d‖ ^ 2 : ℝ) *
      ∑' lengthScale : NonzeroIdeal, unrestrictedPairCharacter I' J' lengthScale.val * paperRadialFourier W
        (M * 𝒩 lengthScale.val / (‖eisEmbedding d‖ ^ 2 * ‖eisEmbedding n‖ ^ 2))

theorem originalPairDualKernel_eq_ideal (hI : Admissible I) (hJ : Admissible J)
    (hDI : D ∣ I) (hDJ : D ∣ J) (hIJ : I ≠ J) (hray : columnRay I = columnRay J)
    (W : 𝒮ℂ) (M : ℝ) (hM : 0 < M) :
    originalPairDualKernel D I J W M = originalPairIdealDualKernel D I J W M := by
  let Q := idealQuotient D I
  let T := idealQuotient D J
  let n := primaryGenerator Q * primaryGenerator T
  let R := fun P : gcdMaskPrimes D => P.val
  let χ := fun z => quadraticRow Q z * quadraticRow T z
  let a := fun E : Finset <| gcdMaskPrimes D =>
    (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, R i : ℂ) * χ (primeSubsetGenerator R E) /
      (‖eisEmbedding <| primeSubsetGenerator R E‖ ^ 2 : ℝ)
  let f := fun E : Finset <| gcdMaskPrimes D => ∑' h : O, χ h * paperRadialFourier W
    (M * ‖eisEmbedding h‖ ^ 2 / (‖eisEmbedding <| primeSubsetGenerator R E‖ ^ 2 * ‖eisEmbedding n‖ ^ 2))
  let g := fun E : Finset <| gcdMaskPrimes D => ∑' lengthScale : NonzeroIdeal,
    unrestrictedPairCharacter Q T lengthScale.val * paperRadialFourier W
      (M * 𝒩 lengthScale.val / (‖eisEmbedding <| primeSubsetGenerator R E‖ ^ 2 * ‖eisEmbedding n‖ ^ 2))
  have hQ := admissible_idealQuotient hI hDI
  have hT := admissible_idealQuotient hJ hDJ
  have hn0 := mul_ne_zero
    (supported_primaryGenerator_ne_zero Q <| admissible_supported hQ)
    <| supported_primaryGenerator_ne_zero T <| admissible_supported hT
  have hfg (E : Finset <| gcdMaskPrimes D) : f E = 6 * g E := by
    let X := M / (‖eisEmbedding <| primeSubsetGenerator R E‖ ^ 2 * ‖eisEmbedding n‖ ^ 2)
    have hX : 0 < X := div_pos hM <| mul_pos (sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero <| primeSubsetGenerator_ne_zero R E) <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hn0
    have he := canonical_nonprincipal_dual_ideal_reindex Q T hQ hT
      (columnRay_idealQuotient_eq D I J hI hJ hDI hDJ hray)
      (residual_pair_nontrivial D I J hDI hDJ hIJ) W X hX
    have harg (r : ℝ) : X * r =
        M * r / (‖eisEmbedding <| primeSubsetGenerator R E‖ ^ 2 * ‖eisEmbedding n‖ ^ 2) := by
      dsimp only [X]
      ring
    simpa only [harg, f, g, χ] using he
  have hs : (∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset, a E * f E) =
      6 * ∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset, a E * g E := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E _
    rw [hfg]
    ring
  change (M : ℂ) / (6 * ‖eisEmbedding n‖ : ℂ) *
      (∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset, a E * f E) =
    (M : ℂ) / (‖eisEmbedding n‖ : ℂ) *
      (∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset, a E * g E)
  rw [hs]
  ring

end
open ConcretePrimeRowBridge CompletedGauss UnrestrictedIdealReindex

theorem unrestrictedPairCharacter_square
    (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I = columnRay J) (A : Ideal O) :
    unrestrictedPairCharacter I J (A ^ 2) =
      idealZeroMask I (idealGenerator A) * idealZeroMask J (idealGenerator A) := by
  rw [pow_two, unrestrictedPairCharacter_mul I J hI hJ hray]
  unfold unrestrictedPairCharacter
  trans quadraticRow I (idealGenerator A) * quadraticRow I (idealGenerator A) *
      (quadraticRow J (idealGenerator A) * quadraticRow J (idealGenerator A))
  · ring
  · rw [canonical_quadraticRow_squared I hI, canonical_quadraticRow_squared J hJ]

end OAI.CanonicalQuadraticSieve
