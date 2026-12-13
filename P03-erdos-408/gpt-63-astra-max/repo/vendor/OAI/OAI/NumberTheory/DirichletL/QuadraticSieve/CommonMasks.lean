module

public import OAI.NumberTheory.DirichletL.CubicSieve.PrincipalDensity
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CanonicalQuadraticSieve
open ConcretePrimeRowBridge IdealMobiusDivisorSum

variable {n : Type} [Fintype n]

theorem unrestrictedPrincipalDensity_twisted_squarefree [DecidableEq n]
    (cols : n → Ideal O) (a : n → ℂ) (q : Ideal O) (M K : ℝ) (hM : 0 ≤ M)
    (hcols : ∀ j, Admissible <| cols j) :
    unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
      (fun j => a j*quadraticRow (cols j) (idealGenerator q))
      (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/𝒩 q) =
      (Real.sqrt M : ℂ)*densityPairSum cols a
        (fun I J => normalizedPairPartial I J K*normalizedIdealPair I J q) := by
  rw [unrestrictedPrincipalDensity_squarefree _ _ _ _ <| by positivity,Real.sqrt_div hM]
  simp only [densityPairSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : IsCoprime (cols j) (cols k)
  · simp only [hc,ite_true,star_mul,canonical_quadraticRow_star _ <| hcols j,
      normalizedIdealPair,unrestrictedPairCharacter,Complex.ofReal_div]
    ring
  · simp only [hc,ite_false,mul_zero]

theorem densityPairSum_weighted_sum
    (cols : n → Ideal O) (a : n → ℂ) {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (P : Ideal O → Ideal O → ℂ) (Q : ι → Ideal O → Ideal O → ℂ) :
    (∑ q ∈ S, c q*densityPairSum cols a (fun I J => P I J*Q q I J)) =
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
  · simp [*]

variable [DecidableEq n] (cols : n → Ideal O) (a : n → ℂ) (G : Ideal O) (hG : G ≠ 0) (M K : ℝ)
  (hM : 0 ≤ M) (hcols : ∀ j, Admissible <| cols j)
include hM hcols

theorem summed_dual_density :
    (∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
      unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
        (fun j => a j*quadraticRow (cols j) (idealGenerator q))
        (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/𝒩 q)) =
      (Real.sqrt M : ℂ)*densityPairSum cols a
        (fun I J => normalizedPairPartial I J K*normalizedPairDivisors I J G) := by
  simp_rw [unrestrictedPrincipalDensity_twisted_squarefree cols a _ M K hM hcols]
  calc
    _ = (Real.sqrt M : ℂ)*∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
        densityPairSum cols a (fun I J => normalizedPairPartial I J K*normalizedIdealPair I J q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    _ = _ := by
      rw [densityPairSum_weighted_sum]
      rfl

include hG in
theorem actual_source_dual_density_cancellation
    (hray : ∀ j k, columnRay (cols j)=columnRay (cols k))
    (hGc : ∀ j, IsCoprime G <| cols j) (hbad : ∀ P ∈ fixedBadPrimes, P ∣ G) :
    (∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
      unrestrictedPrincipalDensity (fun I : squarefreeIdealRange K => I.val) cols cols
        (fun j => a j*quadraticRow (cols j) (idealGenerator q))
        (fun j => a j*quadraticRow (cols j) (idealGenerator q)) (M/𝒩 q)) -
      maskedSourceDensity G (fun I : coprimeSquarefreeRange G K => I.val) cols a M =
      (Real.sqrt M : ℂ)*actualPrincipalDifference cols (densityColumn cols a) G K := by
  rw [summed_dual_density cols a G M K hM hcols,
    maskedSourceDensity_coprime_squarefree G hG K M hM cols a hcols hray hGc hbad,
    actualPrincipalDifference_densityColumn cols a G K
      (fun j => hcols j |>.1) fun j => hGc j |>.symm]
  change _ = (Real.sqrt M:ℂ)*(densityPairSum cols a
    (fun I J => normalizedPairPartial I J K*normalizedPairDivisors I J G) -
    primePoolDensity G*densityPairSum cols a (fun I J => normalizedPairCoprimePartial I J G K))
  ring

end CanonicalQuadraticSieve
open scoped InnerProductSpace

namespace CubicEisenstein

section
open scoped ENNReal

lemma cusp_height_volume (a : ℝ) (ha : 0<a) :
    (∫⁻v in Set.Ioi a,ENNReal.ofReal ((v^3)⁻¹))=ENNReal.ofReal (1/(2*a^2)) := by
  have hi : IntegrableOn (fun v : ℝ => (v^3)⁻¹) (Set.Ioi a) volume := by
    simpa only [show (-3:ℝ)=-(3:ℕ) by norm_num,Real.rpow_neg_natCast,zpow_neg,
      zpow_natCast] using (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha)
  rw [←ofReal_integral_eq_lintegral_ofReal hi <| by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact inv_nonneg.mpr <| pow_nonneg (ha.trans hv).le 3]
  congr 1
  have he := integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha
  norm_num only at he
  simp only [show (-3:ℝ)=-(3:ℕ) by norm_num,Real.rpow_neg_natCast,zpow_neg,
    zpow_natCast] at he
  rw [he]
  norm_num [show (-3:ℝ)+1=-2 by norm_num]
  ring

end

end CubicEisenstein

namespace CanonicalQuadraticSieve
open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson UnrestrictedIdealReindex
open IdealMobiusDivisorSum

theorem commonMaskIdeal_primeSupport (D : Ideal O) :
    IdealMobiusDivisorSum.primeSupport (commonMaskIdeal D) = gcdMaskPrimes D := by
  have hp : ∀ P ∈ gcdMaskPrimes D |>.val, Prime P := by
    intro P hP
    let : P.IsMaximal := gcdMaskPrimes_maximal D ⟨P,hP⟩
    exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  rw [IdealMobiusDivisorSum.primeSupport,show UniqueFactorizationMonoid.normalizedFactors (commonMaskIdeal D) = (gcdMaskPrimes D).val by
    simpa [commonMaskIdeal] using UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hp,Finset.val_toFinset]

theorem commonMask_subset_sum_eq_divisors (D : Ideal O) (f : Ideal O → ℂ) :
    (∑ E ∈ (Finset.univ : Finset (gcdMaskPrimes D)).powerset,
      f (∏ P ∈ E, P.val)) = ∑ q ∈ idealDivisors <| commonMaskIdeal D, f q := by
  rw [sum_subtype_powerset_products,← commonMaskIdeal_primeSupport D]
  exact squarefree_divisor_sum_eq_support _ (commonMaskIdeal_squarefree D) f |>.symm

theorem primaryProduct_norm (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) :
    ‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖ =
      Real.sqrt (𝒩 I*𝒩 J) := by
  have hs : ‖eisEmbedding <| primaryGenerator I*primaryGenerator J‖^2 =
      𝒩 I*𝒩 J := by
    rw [map_mul,norm_mul,mul_pow,
      primaryGenerator_norm_sq I <| supported_primaryGenerator_ne_zero I <| admissible_supported hI,
      primaryGenerator_norm_sq J <| supported_primaryGenerator_ne_zero J <| admissible_supported hJ]
  rw [← hs,Real.sqrt_sq <| norm_nonneg _]

def maskedPairIdealDualKernel (G I J : Ideal O) (W : ℝ → ℂ) (M : ℝ) : ℂ :=
  (M:ℂ)/(Real.sqrt <| 𝒩 I*𝒩 J:ℂ)*
    ∑ q ∈ idealDivisors G,
      (UniqueFactorizationMonoid.moebius q:ℂ)*unrestrictedPairCharacter I J q/(Ideal.absNorm q:ℂ)*
      ∑' B : NonzeroIdeal, unrestrictedPairCharacter I J B.val*paperRadialFourier W
        (M/(𝒩 q*𝒩 I*𝒩 J)*𝒩 B.val)

variable (D I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (hDI : D ∣ I) (hDJ : D ∣ J)
include hI hJ hDI hDJ

theorem originalPairIdealDualKernel_eq_divisors (W : ℝ → ℂ) (M : ℝ) :
    originalPairIdealDualKernel D I J W M =
      maskedPairIdealDualKernel (commonMaskIdeal D) (idealQuotient D I) (idealQuotient D J) W M := by
  let Q := idealQuotient D I
  let T := idealQuotient D J
  have hQ := admissible_idealQuotient hI hDI
  have hn := primaryProduct_norm Q T hQ <| admissible_idealQuotient hJ hDJ
  have hnonneg : 0 ≤ 𝒩 Q*𝒩 T := by positivity
  unfold originalPairIdealDualKernel maskedPairIdealDualKernel
  change (M:ℂ)/(‖eisEmbedding <| primaryGenerator Q*primaryGenerator T‖:ℂ)*_ =
    (M:ℂ)/(Real.sqrt <| 𝒩 Q*𝒩 T:ℂ)*_
  rw [hn]
  congr 1
  rw [← commonMask_subset_sum_eq_divisors D]
  apply Finset.sum_congr rfl
  intro E hE
  simp only [Real.sq_sqrt hnonneg,primeSubsetGenerator,unrestrictedPairCharacter,
    idealGenerator_norm_sq,Complex.ofReal_natCast]
  congr 1
  apply tsum_congr
  intro B
  congr 2
  ring

theorem originalPairDualKernel_eq_divisors (hIJ : I ≠ J) (hray : columnRay I=columnRay J)
    (W : 𝒮ℂ) (M : ℝ) (hM : 0<M) :
    originalPairDualKernel D I J W M =
      maskedPairIdealDualKernel (commonMaskIdeal D) (idealQuotient D I) (idealQuotient D J) W M := by
  rw [originalPairDualKernel_eq_ideal D I J hI hJ hDI hDJ hIJ hray W M hM]
  apply originalPairIdealDualKernel_eq_divisors <;> assumption

end CanonicalQuadraticSieve

end OAI

namespace OAI.CanonicalQuadraticSieve
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

section

section
open ConcretePrimeRowBridge CompletedGauss EisensteinSchwartzPoisson UnrestrictedIdealReindex
open IdealMobiusDivisorSum

def maskedPairDualTail (G I J : Ideal O) (W : 𝒮ℂ) (M K : ℝ) : ℂ :=
  (M:ℂ)/(Real.sqrt <| 𝒩 I*𝒩 J:ℂ)*
    ∑ q ∈ idealDivisors G,
      (UniqueFactorizationMonoid.moebius q:ℂ)*unrestrictedPairCharacter I J q/(Ideal.absNorm q:ℂ)*
        dualSquarefreeTail I J W
          (M/(𝒩 q*𝒩 I*𝒩 J)) K

def retainedDualPair (I J : Ideal O) (W : 𝒮ℂ) (M F K : ℝ) : ℂ :=
  ∑ B : squarefreeIdealRange K, unrestrictedPairCharacter I J B.val*
    (((M/(Real.sqrt (𝒩 I*𝒩 J)*F):ℝ):ℂ)*
      dualPrincipalIdeal I J W
        (Real.sqrt <| F*𝒩 I*𝒩 J/(M*𝒩 B.val)))

theorem maskedPairIdealDualKernel_retained
    (G I J : Ideal O) (hG : G ≠ 0) (hI : Admissible I) (hJ : Admissible J)
    (hray : columnRay I=columnRay J) (W : 𝒮ℂ) (M K : ℝ) (hM : 0<M) :
    maskedPairIdealDualKernel G I J W M =
      (∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*unrestrictedPairCharacter I J q*
        retainedDualPair I J (quadraticTransformedSquareProfile W) M 𝒩 q K) +
      maskedPairDualTail G I J W M K := by
  have hNI : 0<𝒩 I := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun hz => hI.1 <| Ideal.absNorm_eq_zero_iff.mp hz
  have hNJ : 0<𝒩 J := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun hz => hJ.1 <| Ideal.absNorm_eq_zero_iff.mp hz
  have hqpos (q : Ideal O) (hq : q ∈ idealDivisors G) : 0<𝒩 q := by
    have hqG := mem_idealDivisors hG |>.mp hq
    have hq0 : q ≠ 0 := by intro hz; rw [hz,zero_dvd_iff] at hqG; exact hG hqG
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun hz => hq0 <| Ideal.absNorm_eq_zero_iff.mp hz
  have hpoint (q : Ideal O) (hq : q ∈ idealDivisors G) :
      (M:ℂ)/(Real.sqrt <| 𝒩 I*𝒩 J:ℂ)*
        ((UniqueFactorizationMonoid.moebius q:ℂ)*unrestrictedPairCharacter I J q/(Ideal.absNorm q:ℂ)*
          ∑' B : NonzeroIdeal, unrestrictedPairCharacter I J B.val*paperRadialFourier W
            (M/(𝒩 q*𝒩 I*𝒩 J)*𝒩 B.val)) =
        (UniqueFactorizationMonoid.moebius q:ℂ)*unrestrictedPairCharacter I J q*
          retainedDualPair I J (quadraticTransformedSquareProfile W) M 𝒩 q K +
        (M:ℂ)/(Real.sqrt <| 𝒩 I*𝒩 J:ℂ)*
          ((UniqueFactorizationMonoid.moebius q:ℂ)*unrestrictedPairCharacter I J q/(Ideal.absNorm q:ℂ)*
            dualSquarefreeTail I J W
              (M/(𝒩 q*𝒩 I*𝒩 J)) K) := by
    have hqN := hqpos q hq
    have ht : 0 < M/(𝒩 q*𝒩 I*𝒩 J) := by
      positivity
    rw [dual_ideal_low_add_tail I J W _ K ht,dualSquarefreeLow_principal_finite I J hI hJ hray W _ K ht,
      mul_add,mul_add]
    congr 1
    simp only [retainedDualPair,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    have hB : 0<𝒩 B.val := by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr
        fun hz => mem_squarefreeIdealRange.mp B.property |>.1.ne_zero <| Ideal.absNorm_eq_zero_iff.mp hz
    have harg : (1:ℝ)/(M/(𝒩 q*𝒩 I*𝒩 J)*𝒩 B.val) =
        𝒩 q*𝒩 I*𝒩 J/(M*𝒩 B.val) := by
      field_simp
    rw [harg]
    push_cast
    ring
  unfold maskedPairIdealDualKernel maskedPairDualTail
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hpoint

end

section
open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson

variable {n : Type} [Fintype n]

section
variable [DecidableEq n] (W : 𝒮ℂ) (cols : n → Ideal O) (a : n → ℂ) (M F K : ℝ)

theorem retainedDualPrincipalSum_pair_expansion :
    retainedDualPrincipalSum W (fun I : squarefreeIdealRange K => I.val) cols a M F =
      ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
        star (a j)*a k*retainedDualPair (cols j) (cols k) W M F K else 0 := by
  unfold retainedDualPrincipalSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : IsCoprime (cols j) (cols k)
  · simp only [unrestrictedPairTerm,retainedDualPair,hc,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    ring
  · simp only [unrestrictedPairTerm,hc,ite_false,zero_mul,Finset.sum_const_zero]

theorem retainedDualPrincipalSum_twist_expansion (q : Ideal O)
    (hcols : ∀ j, Admissible <| cols j) :
    retainedDualPrincipalSum W (fun I : squarefreeIdealRange K => I.val) cols
      (fun j => a j*quadraticRow (cols j) (idealGenerator q)) M F =
      ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
        star (a j)*a k*unrestrictedPairCharacter (cols j) (cols k) q*
          retainedDualPair (cols j) (cols k) W M F K else 0 := by
  rw [retainedDualPrincipalSum_pair_expansion]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hc : IsCoprime (cols j) (cols k)
  · simp only [hc,ite_true,star_mul,canonical_quadraticRow_star _ <| hcols j,unrestrictedPairCharacter]
    ring
  · simp only [hc,ite_false]

end

section
variable (G : Ideal O) (cols : n → Ideal O) (a : n → ℂ) (W : 𝒮ℂ)

def maskedDualFamily (M : ℝ) : ℂ :=
  ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
    star (a j)*a k*maskedPairIdealDualKernel G (cols j) (cols k) W M else 0

def maskedDualTailFamily (M K : ℝ) : ℂ :=
  ∑ j, ∑ k, if IsCoprime (cols j) <| cols k then
    star (a j)*a k*maskedPairDualTail G (cols j) (cols k) W M K else 0

end

theorem maskedDualFamily_retained [DecidableEq n]
    (G : Ideal O) (hG : G ≠ 0) (cols : n → Ideal O) (a : n → ℂ)
    (W : 𝒮ℂ) (M K : ℝ) (hM : 0<M) (hcols : ∀ j, Admissible <| cols j)
    (hray : ∀ j k, columnRay (cols j)=columnRay (cols k)) :
    maskedDualFamily G cols a W M =
      (∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
        retainedDualPrincipalSum (quadraticTransformedSquareProfile W)
          (fun I : squarefreeIdealRange K => I.val) cols
          (fun j => a j*quadraticRow (cols j) (idealGenerator q)) M 𝒩 q) +
      maskedDualTailFamily G cols a W M K := by
  have hp (j k : n) :
      (if IsCoprime (cols j) <| cols k then
        star (a j)*a k*maskedPairIdealDualKernel G (cols j) (cols k) W M else 0) =
      (∑ q ∈ idealDivisors G, (UniqueFactorizationMonoid.moebius q:ℂ)*
        (if IsCoprime (cols j) <| cols k then
          star (a j)*a k*unrestrictedPairCharacter (cols j) (cols k) q*
            retainedDualPair (cols j) (cols k) (quadraticTransformedSquareProfile W) M 𝒩 q K
          else 0)) +
      (if IsCoprime (cols j) <| cols k then
        star (a j)*a k*maskedPairDualTail G (cols j) (cols k) W M K else 0) := by
    by_cases hc : IsCoprime (cols j) (cols k)
    · simp only [hc,ite_true,maskedPairIdealDualKernel_retained G (cols j) (cols k)
        hG (hcols j) (hcols k) (hray j k) W M K hM,mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      ring
    · simp [*]
  simp only [maskedDualFamily,hp,Finset.sum_add_distrib,maskedDualTailFamily]
  congr 1
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset n)) (t := idealDivisors G)]
  apply Finset.sum_congr rfl
  intro q hq
  rw [retainedDualPrincipalSum_twist_expansion _ cols a _ _ _ q hcols]
  simp only [Finset.mul_sum]

end

section
open ConcretePrimeRowBridge EisensteinSchwartzPoisson CompletedGauss IdealMobiusDivisorSum

section
variable (D : Ideal O)

theorem normalizedFactors_commonMaskIdeal :
    UniqueFactorizationMonoid.normalizedFactors (commonMaskIdeal D) = (gcdMaskPrimes D).val := by
  have hp (P : Ideal O) (hP : P∈(gcdMaskPrimes D).val) : Prime P := by
    let : P.IsMaximal := gcdMaskPrimes_maximal D ⟨P,hP⟩
    exact Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  simpa only [commonMaskIdeal,Finset.prod_val,id_eq] using (UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hp)

theorem idealZeroMask_commonMaskIdeal (z : O) :
    idealZeroMask (commonMaskIdeal D) z =
      rowCoprimeMask (fun P : gcdMaskPrimes D => P.val) Finset.univ z := by
  classical
  simp only [idealZeroMask,normalizedFactors_commonMaskIdeal,rowCoprimeMask,
    Finset.mem_univ,true_and,Subtype.exists,exists_prop,Finset.mem_val]

lemma idealZeroMask_idempotent (z : O) :
    idealZeroMask D z*idealZeroMask D z=idealZeroMask D z := by
  classical
  unfold idealZeroMask
  split_ifs <;> norm_num

end

section
variable (D B : Ideal O)

theorem idealZeroMask_generator_eq_indicator (hD : D≠0) :
    idealZeroMask D (idealGenerator B) = if IsCoprime B D then 1 else 0 := by
  classical
  by_cases hc : IsCoprime B D
  · rw [ite_eq_left hc,idealZeroMask_generator_eq_one D B hc.symm]
  · rw [ite_eq_right hc]
    apply ite_eq_left
    by_contra hn
    apply hc
    apply IsCoprime.symm
    apply ideals_coprime_of_relprime
    apply UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hD |>.mpr
    intro P hPD hPB hp
    exact hn ⟨P,(UniqueFactorizationMonoid.mem_normalizedFactors_iff hD |>.mpr ⟨hp,hPD⟩),by
      apply Ideal.span_singleton_le_iff_mem P |>.mp
      rw [span_idealGenerator]
      exact Ideal.dvd_iff_le.mp hPB⟩

theorem idealZeroMask_primary_eq_indicator (hD : D≠0) (hB : Supported B) :
    idealZeroMask D (primaryGenerator B) = if IsCoprime B D then 1 else 0 := by
  have he : ⟮primaryGenerator B⟯=⟮idealGenerator B⟯ := by
    rw [primaryGenerator_spec B (supported_primaryGenerator_ne_zero B hB) |>.1,span_idealGenerator]
  rw [idealZeroMask_span_eq D _ _ he,idealZeroMask_generator_eq_indicator D B hD]

theorem commonMask_primary_indicator (hB : Supported B) :
    idealZeroMask D (primaryGenerator B) = if IsCoprime B <| commonMaskIdeal D then 1 else 0 := by
  have he := idealZeroMask_commonMaskIdeal D <| primaryGenerator B
  rw [gcdMaskPrimes_mask,badPrime_mask_primaryGenerator,ite_eq_left hB,one_mul] at he
  rw [←he,idealZeroMask_primary_eq_indicator _ B (commonMaskIdeal_squarefree D).ne_zero hB]

end

section
variable (D I J : Ideal O) (hI : Admissible I) (hJ : Admissible J) (hDI : D∣I) (hDJ : D∣J)
include hI hJ hDI hDJ

theorem residual_joint_mask (z : O) :
    rowCoprimeMask (fun P : gcdMaskPrimes <| I*J => P.val) Finset.univ z =
      rowCoprimeMask (fun P : primePool {commonMaskIdeal D*(idealQuotient D I*idealQuotient D J)} => P.val)
        Finset.univ z := by
  have hD := admissible_of_dvd hI hDI
  have hIq := admissible_idealQuotient hI hDI
  have hJq := admissible_idealQuotient hJ hDJ
  have hi : idealZeroMask I z=idealZeroMask D z*idealZeroMask (idealQuotient D I) z := Eq.trans (congrArg (idealZeroMask · z) (idealQuotient_mul hDI).symm)
      <| idealZeroMask_mul D _ hD.1 hIq.1 z
  have hj : idealZeroMask J z=idealZeroMask D z*idealZeroMask (idealQuotient D J) z := Eq.trans (congrArg (idealZeroMask · z) (idealQuotient_mul hDJ).symm)
      <| idealZeroMask_mul D _ hD.1 hJq.1 z
  rw [gcdMaskPrimes_mask,singleton_rowCoprimeMask_eq_idealZeroMask,
    idealZeroMask_mul I J hI.1 hJ.1,
    idealZeroMask_mul (commonMaskIdeal D) _ (commonMaskIdeal_squarefree D).ne_zero <| mul_ne_zero hIq.1 hJq.1,
    idealZeroMask_mul _ _ hIq.1 hJq.1,idealZeroMask_commonMaskIdeal,gcdMaskPrimes_mask,hi,hj]
  trans rowCoprimeMask badPrime Finset.univ z*(idealZeroMask D z*idealZeroMask D z)*
      (idealZeroMask (idealQuotient D I) z*idealZeroMask (idealQuotient D J) z)
  · ring
  · rw [idealZeroMask_idempotent]

theorem lowPrincipalLattice_residual (W : 𝒮ℂ) (X : ℝ) :
    lowPrincipalLattice I J W X =
      ∑' z : O, rowCoprimeMask
        (fun P : primePool {commonMaskIdeal D*(idealQuotient D I*idealQuotient D J)} => P.val) Finset.univ z *
        (if z=0 then 0 else quadraticSquareProfile W <| ‖eisEmbedding z‖^2/X) := by
  unfold lowPrincipalLattice
  apply tsum_congr
  intro z
  by_cases hz : z=0
  · subst z
    simp only [jointMask_zero,ite_true,mul_zero,zero_mul]
  · rw [ite_eq_right hz,quadraticSquareProfile_apply,residual_joint_mask D I J hI hJ hDI hDJ]

end

section
variable (G : Ideal O) (K : ℝ) (hbad : ∀ P∈fixedBadPrimes, P∣G)
include hbad

theorem idealRange_filter_coprime :
    (idealRange K).filter (IsCoprime · G)=coprimeSquarefreeRange G K := by
  classical
  ext B
  constructor
  · intro h
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp h
    have hB := mem_idealRange.mp hb
    exact Finset.mem_filter.mpr ⟨mem_squarefreeIdealRange.mpr ⟨hB.1.2.1,hB.2⟩,hc⟩
  · intro h
    refine Finset.mem_filter.mpr ⟨?_,Finset.mem_filter.mp h |>.2⟩
    exact coprimeSquarefreeRange_subset_idealRange G hbad K h

theorem sum_idealRange_coprime (f : Ideal O → ℂ) :
    (∑ B : idealRange K, if IsCoprime B.val G then f B.val else 0) =
      ∑ B : coprimeSquarefreeRange G K, f B.val := by
  classical
  rw [Finset.sum_coe_sort (idealRange K) fun B => if IsCoprime B G then f B else 0,
    ←Finset.sum_filter,idealRange_filter_coprime G K hbad,
    Finset.sum_coe_sort (coprimeSquarefreeRange G K) f]

end

def pairMaskedSquareSource (G I J : Ideal O) (W : 𝒮ℂ) (M : ℝ) (B : Ideal O) : ℂ :=
  quadraticRow I (primaryGenerator B)*quadraticRow J (primaryGenerator B)*
    ∑' z : O, rowCoprimeMask (fun P : primePool {G*(I*J)} => P.val) Finset.univ z *
      (if z=0 then 0 else quadraticSquareProfile W <| ‖eisEmbedding z‖^2/sourcePrincipalScale M B)

theorem originalPairLow_residual_finite (D I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (hDI : D∣I) (hDJ : D∣J) (W : 𝒮ℂ) (M K : ℝ) (hM : 0<M) :
    (∑' lengthScale : Ideal O, originalPairLow I J W M K lengthScale) =
      (6:ℂ)⁻¹*∑ B : coprimeSquarefreeRange (commonMaskIdeal D) K,
        pairMaskedSquareSource (commonMaskIdeal D) (idealQuotient D I) (idealQuotient D J) W M B.val := by
  classical
  rw [originalPairLow_principal_finite I J hI hJ W M K hM]
  have ht (B : idealRange K) :
      quadraticRow I (primaryGenerator B.val)*quadraticRow J (primaryGenerator B.val)*
        ((6:ℂ)⁻¹*lowPrincipalLattice I J W (Real.sqrt <| M/𝒩 B.val)) =
      (6:ℂ)⁻¹*(if IsCoprime B.val <| commonMaskIdeal D then
        pairMaskedSquareSource (commonMaskIdeal D) (idealQuotient D I) (idealQuotient D J) W M B.val else 0) := by
    have hB := admissible_supported (mem_idealRange.mp B.property).1
    have hp := canonical_pair_divisor_mask D I J hI hJ hDI hDJ <| primaryGenerator B.val
    rw [canonical_quadraticRow_star I hI,commonMask_primary_indicator D B.val hB] at hp
    rw [hp,lowPrincipalLattice_residual D I J hI hJ hDI hDJ]
    by_cases hc : IsCoprime B.val (commonMaskIdeal D)
    · simp only [hc,ite_true,one_mul,pairMaskedSquareSource,sourcePrincipalScale]
      ring
    · simp [*]
  simp_rw [ht]
  rw [←Finset.mul_sum,sum_idealRange_coprime (commonMaskIdeal D) K
    <| fixedBadPrimes_dvd_commonMaskIdeal D]

theorem originalLow_gcd_aggregate
    {n : Type} [Fintype n] [DecidableEq n]
    (D : Ideal O) (hD : D≠0) (cols : n → Ideal O) (hcols : ∀ j, Admissible <| cols j)
    (hdiv : ∀ j, D∣cols j) (a : n → ℂ) (W : 𝒮ℂ) (M K : ℝ) (hM : 0<M) :
    (∑ j, ∑ k, if gcd (cols j) (cols k)=D then
      star (a j)*a k*(∑' lengthScale : Ideal O, originalPairLow (cols j) (cols k) W M K lengthScale) else 0) =
      (6:ℂ)⁻¹ * maskedPrincipalSourceSum (commonMaskIdeal D) (quadraticSquareProfile W)
        (fun B : coprimeSquarefreeRange (commonMaskIdeal D) K => B.val)
        (fun j => idealQuotient D <| cols j) a M := by
  classical
  let S := coprimeSquarefreeRange (commonMaskIdeal D) K
  let q := fun j => idealQuotient D <| cols j
  have hq (j : n) : Admissible <| q j := admissible_idealQuotient (hcols j) <| hdiv j
  have ht (j k : n) :
      (if gcd (cols j) (cols k)=D then
        star (a j)*a k*(∑' lengthScale : Ideal O, originalPairLow (cols j) (cols k) W M K lengthScale) else 0) =
      (6:ℂ)⁻¹ * ∑ B : S,
        originalTerm (fun B : S => B.val) q q a a 1 1 B j k *
          ∑' z : O, rowCoprimeMask (fun P : primePool {commonMaskIdeal D*(q j*q k)} => P.val) Finset.univ z *
            (if z=0 then 0 else quadraticSquareProfile W <| ‖eisEmbedding z‖^2/sourcePrincipalScale M B.val) := by
    have heq := gcd_eq_iff_quotient_coprime D (cols j) (cols k) hD (hdiv j) <| hdiv k
    by_cases hc : IsCoprime (q j) (q k)
    · rw [ite_eq_left <| heq.mpr hc,originalPairLow_residual_finite D _ _ (hcols j) (hcols k) (hdiv j) (hdiv k) W M K hM]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro B _
      simp only [originalTerm,hc,ite_true,one_dvd,pairMaskedSquareSource,star_mul,
        canonical_quadraticRow_star _ <| hq j]
      dsimp only [q]
      ring
    · have hg : ¬gcd (cols j) (cols k)=D := fun h => hc <| heq.mp h
      simp only [hg,ite_false,originalTerm,hc,Finset.sum_const_zero,zero_mul,mul_zero]
  simp_rw [ht,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ:Finset n)) (t := (Finset.univ:Finset S))]
  simp only [maskedPrincipalSourceSum,Finset.mul_sum,S,q,sourcePrincipalScale]

end
open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson

variable {n : Type} [Fintype n] [DecidableEq n] (D : Ideal O) (hD : D≠0) (cols : n → Ideal O)
  (hcols : ∀ j, Admissible <| cols j) (hdiv : ∀ j, D∣cols j) (hproper : ∀ j, cols j≠D)
  (hray : ∀ j k, columnRay (cols j)=columnRay (cols k)) (a : n → ℂ) (W : 𝒮ℂ)
include hD hcols hdiv hproper hray

theorem originalDual_gcd_aggregate (M : ℝ) (hM : 0<M) :
    (∑ j, ∑ k, if gcd (cols j) (cols k)=D then
      star (a j)*a k*originalPairDualKernel D (cols j) (cols k) W M else 0) =
      maskedDualFamily (commonMaskIdeal D) (fun j => idealQuotient D <| cols j) a W M := by
  unfold maskedDualFamily
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have heq := gcd_eq_iff_quotient_coprime D (cols j) (cols k) hD (hdiv j) <| hdiv k
  by_cases hg : gcd (cols j) (cols k)=D
  · have hneq : cols j≠cols k := by
      intro h
      rw [← h] at hg
      exact hproper j <| by simpa using hg
    rw [ite_eq_left hg,ite_eq_left <| heq.mp hg,
      originalPairDualKernel_eq_divisors D (cols j) (cols k) (hcols j) (hcols k)
        (hdiv j) (hdiv k) hneq (hray j k) W M hM]
  grind

theorem originalHigh_gcd_principal_assembly (M K : ℝ) (hM : 0<M) :
    (∑ j, ∑ k, if gcd (cols j) (cols k)=D then
      star (a j)*a k*(∑' lengthScale : Ideal O, originalPairHigh (cols j) (cols k) W M K lengthScale) else 0) =
      (∑ q ∈ idealDivisors <| commonMaskIdeal D, (UniqueFactorizationMonoid.moebius q:ℂ)*
        retainedDualPrincipalSum (quadraticTransformedSquareProfile W)
          (fun I : squarefreeIdealRange K => I.val) (fun j => idealQuotient D <| cols j)
          (fun j => a j*quadraticRow (idealQuotient D <| cols j) (idealGenerator q)) M 𝒩 q) +
      maskedDualTailFamily (commonMaskIdeal D) (fun j => idealQuotient D <| cols j) a W M K -
      (6:ℂ)⁻¹ * maskedPrincipalSourceSum (commonMaskIdeal D) (quadraticSquareProfile W)
        (fun B : coprimeSquarefreeRange (commonMaskIdeal D) K => B.val)
        (fun j => idealQuotient D <| cols j) a M := by
  have hsplit :
      (∑ j, ∑ k, if gcd (cols j) (cols k)=D then
        star (a j)*a k*(∑' lengthScale : Ideal O, originalPairHigh (cols j) (cols k) W M K lengthScale) else 0) =
      (∑ j, ∑ k, if gcd (cols j) (cols k)=D then
        star (a j)*a k*originalPairDualKernel D (cols j) (cols k) W M else 0) -
      (∑ j, ∑ k, if gcd (cols j) (cols k)=D then
        star (a j)*a k*(∑' lengthScale : Ideal O, originalPairLow (cols j) (cols k) W M K lengthScale) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hg : gcd (cols j) (cols k)=D
    · rw [ite_eq_left hg,ite_eq_left hg,ite_eq_left hg,
        originalPairHigh_eq_source_sub_low (cols j) (cols k) W M K hM,
        originalPairSource_poisson D (cols j) (cols k) (hcols j) (hcols k) hg (hray j k) W M hM]
      ring
    · simp only [hg,ite_false,sub_self]
  rw [hsplit,originalDual_gcd_aggregate D hD cols hcols hdiv hproper hray a W M hM,
    originalLow_gcd_aggregate D hD cols hcols hdiv a W M K hM,
    maskedDualFamily_retained _ (commonMaskIdeal_squarefree D).ne_zero _ a W M K hM
      (fun j => admissible_idealQuotient (hcols j) <| hdiv j)
      fun j k => columnRay_idealQuotient_eq D (cols j) (cols k) (hcols j) (hcols k)
        (hdiv j) (hdiv k) <| hray j k]

end

section
open ConcretePrimeRowBridge IdealMobiusDivisorSum

variable (D I : Ideal O)

theorem residual_commonMask_coprime (hI : Admissible I) (hDI : D∣I) :
    IsCoprime (commonMaskIdeal D) <| idealQuotient D I := by
  have hQ := admissible_idealQuotient hI hDI
  have hrel := squarefree_mul_iff.mp (by rw [idealQuotient_mul hDI]; exact hI.2.1) |>.1
  have hG := commonMaskIdeal_squarefree D |>.ne_zero
  apply ideals_coprime_of_relprime
  apply UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hG |>.mpr
  intro P hPG hPQ hp
  have hf :=
    UniqueFactorizationMonoid.mem_normalizedFactors_iff hG |>.mpr ⟨hp,hPG⟩
  rw [normalizedFactors_commonMaskIdeal] at hf
  rcases (Finset.mem_union.mp hf) with hbad | hPD
  · let := Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero
    exact prime_good_iff_not_bad P |>.mp (hQ.2.2 P <| UniqueFactorizationMonoid.mem_normalizedFactors_iff hQ.1 |>.mpr ⟨hp,hPQ⟩) hbad
  · exact hp.not_isUnit <| hrel (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors <| Multiset.mem_toFinset.mp hPD) hPQ

variable (hD : D≠0) (hDI : D∣I)
include hD hDI

theorem idealQuotient_norm_eq :
    𝒩 (idealQuotient D I)=𝒩 I/𝒩 D := by
  apply eq_div_iff (by
    exact_mod_cast (show Ideal.absNorm D≠0 from fun h => hD <| Ideal.absNorm_eq_zero_iff.mp h)) |>.mpr
  rw [mul_comm,←Nat.cast_mul,←map_mul,idealQuotient_mul hDI]

theorem idealQuotient_shell (N : ℝ)
    (hI : N/2≤𝒩 I ∧ 𝒩 I≤N) :
    N/𝒩 D/2≤𝒩 (idealQuotient D I) ∧
      𝒩 (idealQuotient D I)≤N/𝒩 D := by
  have hn : 0<𝒩 D := by
    exact_mod_cast Nat.pos_iff_ne_zero.mpr fun h => hD <| Ideal.absNorm_eq_zero_iff.mp h
  rw [idealQuotient_norm_eq D I hD hDI]
  constructor
  · exact le_of_eq_of_le (by ring) <| div_le_div_of_nonneg_right hI.1 hn.le
  · exact div_le_div_of_nonneg_right hI.2 hn.le

end
open ConcretePrimeRowBridge IdealMobiusDivisorSum EisensteinSchwartzPoisson

section
variable {n : Type} [Fintype n] (cols : n → Ideal O) (a : n → ℂ) (D : Ideal O)
  (c : EisensteinEPrimaryPhase.Coord)

def gcdRaySupport : Finset n :=
  Finset.univ.filter fun j => D ∣ cols j ∧ columnRay (cols j)=c ∧ a j≠0

theorem mem_gcdRaySupport (j : n) :
    j∈gcdRaySupport cols a D c ↔ D∣cols j ∧ columnRay (cols j)=c ∧ a j≠0 := by
  simp only [gcdRaySupport,Finset.mem_filter,Finset.mem_univ,true_and]

theorem gcd_ray_pair_sum_restrict (H : n → n → ℂ) :
    (∑ j, ∑ k, if gcd (cols j) (cols k)=D ∧ columnRay (cols j)=c ∧ columnRay (cols k)=c
      then star (a j)*a k*H j k else 0) =
    ∑ j : gcdRaySupport cols a D c, ∑ k : gcdRaySupport cols a D c,
      if gcd (cols j.val) (cols k.val)=D then star (a j.val)*a k.val*H j.val k.val else 0 := by
  classical
  let S := gcdRaySupport cols a D c
  let f := fun j k => if gcd (cols j) (cols k)=D ∧ columnRay (cols j)=c ∧ columnRay (cols k)=c
    then star (a j)*a k*H j k else 0
  have hjzero (j : n) (hj : j∉S) (k : n) : f j k=0 := by
    dsimp only [f]
    split_ifs with h
    · have hz : a j=0 := by
        by_contra hn
        apply hj
        exact mem_gcdRaySupport cols a D c j |>.mpr
          ⟨h.1 ▸ GCDMonoid.gcd_dvd_left (cols j) (cols k),h.2.1,hn⟩
      simp only [hz,star_zero,zero_mul]
    · rfl
  have hkzero (k : n) (hk : k∉S) (j : n) : f j k=0 := by
    dsimp only [f]
    split_ifs with h
    · have hz : a k=0 := by
        by_contra hn
        apply hk
        exact mem_gcdRaySupport cols a D c k |>.mpr
          ⟨h.1 ▸ GCDMonoid.gcd_dvd_right (cols j) (cols k),h.2.2,hn⟩
      simp only [hz,mul_zero,zero_mul]
    · rfl
  have hleft : (∑ j∈S, ∑ k, f j k) = ∑ j, ∑ k, f j k := by
    apply Finset.sum_subset <| Finset.subset_univ S
    intro j _ hj
    exact Finset.sum_eq_zero fun k _ => hjzero j hj k
  change (∑ j, ∑ k, f j k)=_
  rw [←hleft,←Finset.sum_coe_sort S (∑ k, f · k)]
  apply Finset.sum_congr rfl
  intro j _
  rw [←show (∑ k∈S, f j.val k) = ∑ k, f j.val k by
    apply Finset.sum_subset <| Finset.subset_univ S
    intro k _ hk
    exact hkzero k hk j.val,←Finset.sum_coe_sort S <| f j.val]
  apply Finset.sum_congr rfl
  intro k _
  have hj := mem_gcdRaySupport cols a D c j.val |>.mp j.property
  simp only [f,hj.2.1,mem_gcdRaySupport cols a D c k.val |>.mp k.property |>.2.1,and_true]

end

variable (N X : ℝ) (a : idealRange N → ℂ) (ha : CoefficientOnShell N X a) (D : Ideal O)
include ha

theorem gcdRaySupport_quotient_properties (hD : D≠0)
    (c : EisensteinEPrimaryPhase.Coord) :
    let cols := fun j : gcdRaySupport (fun I : idealRange N => I.val) a D c =>
      idealQuotient D j.val.val
    Function.Injective cols ∧
    (∀ j, Admissible (cols j) ∧
      X/𝒩 D/2≤𝒩 (cols j) ∧
      𝒩 (cols j)≤X/𝒩 D ∧
      IsCoprime (commonMaskIdeal D) (cols j)) ∧
    (∀ j k, columnRay (cols j)=columnRay (cols k)) := by
  dsimp only
  have hp (j : gcdRaySupport (fun I : idealRange N => I.val) a D c) :=
    mem_gcdRaySupport (fun I : idealRange N => I.val) a D c j.val |>.mp j.property
  refine ⟨?_,?_,?_⟩
  · intro j k hjk
    apply Subtype.ext
    apply Subtype.ext
    exact idealQuotient_injective_on D (hp j).1 (hp k).1 hjk
  · intro j
    have hadm := mem_idealRange.mp j.val.property |>.1
    have hshell := idealQuotient_shell D j.val.val hD (hp j).1 X
      ⟨ha j.val (hp j).2.2 |>.1.le,ha j.val (hp j).2.2 |>.2⟩
    exact ⟨admissible_idealQuotient hadm (hp j).1,hshell.1,hshell.2,
      residual_commonMask_coprime D j.val.val hadm (hp j).1⟩
  · intro j k
    exact columnRay_idealQuotient_eq D j.val.val k.val.val
      (mem_idealRange.mp j.val.property).1 (mem_idealRange.mp k.val.property).1
      (hp j).1 (hp k).1 <| hp j |>.2.1.trans (hp k).2.1.symm

theorem gcdRaySupport_proper (c : EisensteinEPrimaryPhase.Coord)
    (hsmall : 𝒩 D≤X/2)
    (j : gcdRaySupport (fun I : idealRange N => I.val) a D c) : j.val.val≠D := by
  intro h
  have hs := ha j.val (mem_gcdRaySupport (fun I : idealRange N => I.val) a D c j.val |>.mp j.property).2.2 |>.1
  rw [h] at hs
  exact not_lt_of_ge hsmall hs

end OAI.CanonicalQuadraticSieve
