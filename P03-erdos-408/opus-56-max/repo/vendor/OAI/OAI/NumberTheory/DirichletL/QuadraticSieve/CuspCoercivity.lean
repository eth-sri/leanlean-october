module

public import OAI.NumberTheory.DirichletL.CubicSieve.PrincipalDensity
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

namespace OAI

open Filter MeasureTheory Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField RingOfIntegers Set

open scoped SchwartzMap Classical

namespace CanonicalQuadraticSieve

open ConcretePrimeRowBridge IdealMobiusDivisorSum

variable {n : Type} [Fintype n]

theorem unrestrictedPrincipalDensity_twisted_squarefree [DecidableEq n]
    (cols : n → Ideal O) (a) (q : Ideal O) (M K) (hM : 0 ≤ M)
    (hcols : ∀ j, Admissible (cols j)) :
    unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
      (fun j => a j*quadraticRow (cols j) (idealGenerator q))
      (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/(Ideal.absNorm q:ℝ)) =
      (Real.sqrt M : ℂ)*densityPairSum cols a
        (fun I J => normalizedPairPartial I J K*normalizedIdealPair I J q) := by
  rw [unrestrictedPrincipalDensity_squarefree _ _ _ _ (by positivity),Real.sqrt_div hM]
  simp only [densityPairSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : IsCoprime (cols j) (cols k)
  · simp only [hc,ite_true,star_mul,canonical_quadraticRow_star _ (hcols j),
      normalizedIdealPair,unrestrictedPairCharacter,Complex.ofReal_div]
    ring
  grind

theorem densityPairSum_weighted_sum
    (cols : n → Ideal O) (a) {ι } (S) (c : ι → ℂ)
    (P : Ideal O → Ideal O → ℂ) (Q : ι → Ideal O → Ideal O → ℂ) :
    ∑ q ∈ S, c q*densityPairSum cols a (fun I J => P I J*Q q I J) =
      densityPairSum cols a (fun I J => P I J*∑ q ∈ S, c q*Q q I J) := by
  simp only [densityPairSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : IsCoprime (cols j) (cols k)
  · grind
  · simp only [hc,ite_false,mul_zero,Finset.sum_const_zero]

variable [DecidableEq n] (cols : n → Ideal O) (a : n → ℂ) (G : Ideal O)

theorem summed_dual_density (M K) (hM : 0 ≤ M)
    (hcols : ∀ j, Admissible (cols j)) :
    ∑ q ∈ idealDivisors G, UniqueFactorizationMonoid.moebius q *
      unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
        (fun j => a j*quadraticRow (cols j) (idealGenerator q))
        (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/ Ideal.absNorm q) =
      Real.sqrt M *densityPairSum cols a
        (fun I J => normalizedPairPartial I J K*normalizedPairDivisors I J G) := by
  simp_rw [unrestrictedPrincipalDensity_twisted_squarefree cols a _ M K hM hcols]
  calc
    _ = Real.sqrt M *∑ q ∈ idealDivisors G, UniqueFactorizationMonoid.moebius q *
        densityPairSum cols a (fun I J => normalizedPairPartial I J K*normalizedIdealPair I J q) := by
      rw [Finset.mul_sum]
      grind
    _ = _ := by
      rw [densityPairSum_weighted_sum]
      rfl

theorem actual_source_dual_density_cancellation (hG : G ≠ 0)
    (M K) (hM : 0 ≤ M) (hcols : ∀ j, Admissible (cols j))
    (hray : ∀ j k, columnRay (cols j)=columnRay (cols k))
    (hGc : ∀ j, IsCoprime G (cols j)) (hbad : ∀ P ∈ fixedBadPrimes, P ∣ G) :
    ∑ q ∈ idealDivisors G, UniqueFactorizationMonoid.moebius q *
      unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
        (fun j => a j*quadraticRow (cols j) (idealGenerator q))
        (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/ Ideal.absNorm q) -
      maskedSourceDensity G (fun I : coprimeSquarefreeRange G K => I.val) cols a M =
      Real.sqrt M *actualPrincipalDifference cols (densityColumn cols a) G K := by
  rw [summed_dual_density cols a G M K hM hcols,
    maskedSourceDensity_coprime_squarefree G hG K M hM cols a hcols hray hGc hbad,
    actualPrincipalDifference_densityColumn cols a G K
      (fun j => (hcols j).1) (fun j => (hGc j).symm)]
  change _ = Real.sqrt M *(densityPairSum cols a
    (fun I J => normalizedPairPartial I J K*normalizedPairDivisors I J G) -
    primePoolDensity G*densityPairSum cols a (fun I J => normalizedPairCoprimePartial I J G K))
  ring

end CanonicalQuadraticSieve

namespace CubicEisenstein

lemma cusp_height_volume (a) (ha : 0<a) :
    ∫⁻v in Set.Ioi a,ENNReal.ofReal ((v^3)⁻¹) =ENNReal.ofReal (1/(2*a^2)) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (show IntegrableOn (fun v : ℝ => (v^3)⁻¹) (Set.Ioi a) volume by
      simpa  using integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
            exact inv_nonneg.mpr (pow_nonneg (ha.trans hv).le 3))]
  congr 1
  have he := integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha
  norm_num only at he
  simp only [show (-3:ℝ)=-(3:ℕ) by norm_num,Real.rpow_neg_natCast,zpow_neg,
    zpow_natCast] at he
  rw [he]
  norm_num [show -3 +1=-2 by norm_num]
  ring

end CubicEisenstein

namespace CanonicalQuadraticSieve

open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson GaussGeneratorTransport UnrestrictedIdealReindex IdealMobiusDivisorSum

section
variable (D : Ideal O)

theorem commonMaskIdeal_primeSupport :
    IdealMobiusDivisorSum.primeSupport (commonMaskIdeal D) = gcdMaskPrimes D := by
  rw [IdealMobiusDivisorSum.primeSupport,show UniqueFactorizationMonoid.normalizedFactors (commonMaskIdeal D) = (gcdMaskPrimes D).val by simpa [commonMaskIdeal] using UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (show ∀ P ∈ (gcdMaskPrimes D).val, Prime P by
      intro P hP
      let : P.IsMaximal := gcdMaskPrimes_maximal D ⟨P,hP⟩
      exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance),Finset.val_toFinset]

theorem commonMask_subset_sum_eq_divisors (f : Ideal O → ℂ) :
    ∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset,
      f (∏ P ∈ E, P.val) = ∑ q ∈ idealDivisors (commonMaskIdeal D), f q := by
  rw [sum_subtype_powerset_products,← commonMaskIdeal_primeSupport D]
  exact (squarefree_divisor_sum_eq_support _ (commonMaskIdeal_squarefree D) f).symm

end

theorem primaryProduct_norm (I J) (hI : Admissible I) (hJ : Admissible J) :
    ‖eisEmbedding (primaryGenerator I*primaryGenerator J)‖ =
      Real.sqrt (Ideal.absNorm I * Ideal.absNorm J) := by
  rw [← show ‖eisEmbedding (primaryGenerator I*primaryGenerator J)‖^2 = Ideal.absNorm I * Ideal.absNorm J by
      rw [map_mul,norm_mul,mul_pow,
        primaryGenerator_norm_sq I (supported_primaryGenerator_ne_zero I (admissible_supported hI)),
        primaryGenerator_norm_sq J (supported_primaryGenerator_ne_zero J (admissible_supported hJ))],Real.sqrt_sq (norm_nonneg _)]

def maskedPairIdealDualKernel (G I J : Ideal O) (W) (M)  :=
  M / Real.sqrt (Ideal.absNorm I * Ideal.absNorm J) *
    ∑ q ∈ idealDivisors G,
      UniqueFactorizationMonoid.moebius q *unrestrictedPairCharacter I J q/ Ideal.absNorm q *
      ∑' B : NonzeroIdeal, unrestrictedPairCharacter I J B.val*paperRadialFourier W
        (M/(Ideal.absNorm q * Ideal.absNorm I * Ideal.absNorm J) * Ideal.absNorm B.val)

variable (D I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (hDI : D ∣ I) (hDJ : D ∣ J)
include hI hJ hDI hDJ

theorem originalPairIdealDualKernel_eq_divisors (W) (M) :
    originalPairIdealDualKernel D I J W M =
      maskedPairIdealDualKernel (commonMaskIdeal D) (idealQuotient D I) (idealQuotient D J) W M := by
  let Q := idealQuotient D I
  let T := idealQuotient D J
  have hn := primaryProduct_norm Q T (admissible_idealQuotient hI hDI) (admissible_idealQuotient hJ hDJ)
  unfold originalPairIdealDualKernel maskedPairIdealDualKernel
  change M/ ‖eisEmbedding (primaryGenerator Q*primaryGenerator T)‖ *_ =
    M/(Real.sqrt (Ideal.absNorm Q * Ideal.absNorm T):ℂ) *_
  rw [hn]
  congr 1
  rw [← commonMask_subset_sum_eq_divisors D]
  apply Finset.sum_congr rfl
  intro E hE
  simp only [Real.sq_sqrt (show 0 ≤ Ideal.absNorm Q *(Ideal.absNorm T:ℝ) by positivity),primeSubsetGenerator,unrestrictedPairCharacter,
    idealGenerator_norm_sq,Complex.ofReal_natCast]
  grind

theorem originalPairDualKernel_eq_divisors (hIJ : I ≠ J) (hray : columnRay I=columnRay J)
    (W : 𝓢(ℝ,ℂ)) (M) (hM : 0<M) :
    originalPairDualKernel D I J W M =
      maskedPairIdealDualKernel (commonMaskIdeal D) (idealQuotient D I) (idealQuotient D J) W M := by
  rw [originalPairDualKernel_eq_ideal D I J hI hJ hDI hDJ hIJ hray W M hM]
  exact originalPairIdealDualKernel_eq_divisors D I J hI hJ hDI hDJ W M
