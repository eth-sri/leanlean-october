module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.GcdReduction
public import OAI.NumberTheory.DirichletL.CubicSieve.RowMajorants

@[expose] public noncomputable section

namespace OAI
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CanonicalQuadraticSieve

section
open CompletedGauss ConcretePrimeRowBridge

instance canonicalPoolMaximal (F : Finset <| Ideal O) (i : primePool F) : i.val.IsMaximal := by
  obtain ⟨I, hIF, hi⟩ := mem_primePool_iff.mp i.property
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor i.val hi
  exact Ideal.isPrime_of_prime hp |>.isMaximal hp.ne_zero

section
variable (F : Finset <| Ideal O)

section
variable (hF : ∀ I ∈ F, Admissible I) (i : primePool F)
include hF

theorem poolGood :
    lambda ∉ i.val := by
  obtain ⟨I, hIF, hi⟩ := mem_primePool_iff.mp i.property
  exact hF I hIF |>.2.2 i.val hi |>.1

theorem poolOdd :
    ringChar (O ⧸ i.val) ≠ 2 := by
  obtain ⟨I, hIF, hi⟩ := mem_primePool_iff.mp i.property
  exact hF I hIF |>.2.2 i.val hi |>.2

end

def poolPrimary (i : primePool F) : O := primaryPrime i.val

variable (hF : ∀ I ∈ F, Admissible I) (i : primePool F)
include hF

theorem poolPrimary_ne_zero : poolPrimary F i ≠ 0 := primaryPrime_ne_zero i.val <| poolGood F hF i

theorem poolPrimary_span : ⟮poolPrimary F i⟯ = i.val :=
  primaryPrime_spec i.val (poolPrimary_ne_zero F hF i) |>.2.2.1

end

theorem primaryPrime_eq_primaryGenerator (P : Ideal O) [P.IsMaximal] :
    primaryPrime P = primaryGenerator P := by
  have hp := Ideal.prime_of_isPrime (NeZero.ne P) inferInstance
  rw [primaryGenerator, ite_eq_right hp.ne_zero, UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible,
    normalize_eq]
  simp

section
variable (F : Finset <| Ideal O) (hF : ∀ I ∈ F, Admissible I)
include hF

section
variable (I : Ideal O) (hIF : I ∈ F)
include hIF

theorem primaryGenerator_eq_poolProduct :
    primaryGenerator I = ∏ i ∈ idealSupport F I, poolPrimary F i := by
  calc
    _ = ∏ i ∈ idealSupport F I, primaryGenerator i.val :=
      Eq.trans (congrArg primaryGenerator (idealSupport_product_eq F hIF (hF I hIF).2.1).symm) <| by
      change primaryGeneratorHom (∏ i ∈ idealSupport F I, i.val) =
        ∏ i ∈ idealSupport F I, primaryGeneratorHom i.val
      rw [map_prod]
    _ = _ := Finset.prod_congr rfl fun i hi => primaryPrime_eq_primaryGenerator i.val |>.symm

theorem quadraticRow_eq_pool (z : O) :
    quadraticRow I z = QuadraticInitialBound.quadraticRow
      (fun i : primePool F => i.val) (poolGood F hF) (idealSupport F I) z := by
  rw [quadraticRow_eq F hF I hIF z]
  rfl

end

theorem poolPrimary_coprime :
    Pairwise (Function.onFun IsCoprime (⟮poolPrimary F ·⟯)) := by
  intro i j hij
  change IsCoprime ⟮poolPrimary F i⟯ ⟮poolPrimary F j⟯
  rw [poolPrimary_span F hF i, poolPrimary_span F hF j]
  exact Ideal.isCoprime_of_isMaximal fun he => hij <| Subtype.ext he

theorem poolPrimary_good (i : primePool F) :
    lambda ∉ ⟮poolPrimary F i⟯ := by rw [poolPrimary_span F hF i]; exact poolGood F hF i

theorem poolPrimary_odd (i : primePool F) :
    ringChar (O ⧸ ⟮poolPrimary F i⟯) ≠ 2 := by rw [poolPrimary_span F hF i]; exact poolOdd F hF i

end
open ActualEisensteinCoordinates

section
variable (F : Finset <| Ideal O)

section
variable (hF : ∀ I ∈ F, Admissible I) (I : Ideal O) (hIF : I ∈ F) (z : O)
include hIF

theorem quadraticRow_eq_primaryPool :
    letI : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    quadraticRow I z = QuadraticInitialBound.quadraticRow
      (⟮poolPrimary F ·⟯) (poolPrimary_good F hF) (idealSupport F I) z := by
  simpa only [funext <| poolPrimary_span F hF] using quadraticRow_eq_pool F hF I hIF z

theorem quadraticRow_eq_primeSubset :
    quadraticRow I z = finiteSexticRow
      (fun i : idealSupport F I => i.val.val) (poolGood F hF ·.val) (fun _ => 3) z := by
  rw [quadraticRow_eq_pool F hF I hIF z, QuadraticInitialBound.quadraticRow_eq_canonical]

end

theorem idealSupport_disjoint_of_coprime (I J : Ideal O)
    (hIJ : IsCoprime I J) : Disjoint (idealSupport F I) <| idealSupport F J := by
  apply Finset.disjoint_left.mpr
  intro P hPI hPJ
  have hi := mem_idealSupport_iff F I P |>.mp hPI
  have hj := mem_idealSupport_iff F J P |>.mp hPJ
  exact UniqueFactorizationMonoid.prime_of_normalized_factor P.val hi |>.not_isUnit <| hIJ.isRelPrime
    (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hi)
    <| UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hj

end

theorem primaryGenerator_unit_mod_four (I : Ideal O) (hI : Admissible I) :
    IsUnit <| Ideal.Quotient.mk ⟮(4 : O)⟯ <| primaryGenerator I := by
  let F : Finset <| Ideal O := {I}
  have hF : ∀ J ∈ F, Admissible J := by
    intro J hJ
    simpa only [Finset.mem_singleton.mp hJ] using hI
  let : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
    fun i => by rw [poolPrimary_span F hF i]; infer_instance
  rw [primaryGenerator_eq_poolProduct F hF I <| Finset.mem_singleton_self I]
  exact RayFourExpansion.prime_product_unit_mod_four (poolPrimary F) (poolPrimary_odd F hF) _

theorem columnRay_idealQuotient_eq (D I J : Ideal O) (hI : Admissible I) (_hJ : Admissible J)
    (hDI : D ∣ I) (hDJ : D ∣ J) (hIJ : columnRay I = columnRay J) :
    columnRay (idealQuotient D I) = columnRay (idealQuotient D J) := by
  have hu := primaryGenerator_unit_mod_four D <| admissible_of_dvd hI hDI
  obtain ⟨u, hu⟩ := hu
  obtain ⟨z, hz⟩ := congr_mod_four_of_residue_eq hIJ
  have hquot : Ideal.Quotient.mk ⟮(4 : O)⟯ (primaryGenerator I) =
      Ideal.Quotient.mk ⟮(4 : O)⟯ (primaryGenerator J) := by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨z, hz⟩
  have hprodI : primaryGenerator I = primaryGenerator D * primaryGenerator (idealQuotient D I) := by
    rw [← primaryGenerator_mul, idealQuotient_mul hDI]
  rw [hprodI, show primaryGenerator J = primaryGenerator D * primaryGenerator (idealQuotient D J) by
    rw [← primaryGenerator_mul, idealQuotient_mul hDJ], map_mul, map_mul, ← hu] at hquot
  exact QuadraticGaussRay.residue_eq_of_quotient_four_eq _ _ <| Units.mul_right_inj u |>.mp hquot

end

section
open CompletedGauss ConcretePrimeRowBridge ActualEisensteinCoordinates EisensteinSchwartzPoisson

theorem quadraticRow_eq_primarySubset (F : Finset <| Ideal O) (hF : ∀ I ∈ F, Admissible I)
    (I : Ideal O) (hIF : I ∈ F) (z : O) :
    letI : ∀ i : primePool F, ⟮poolPrimary F i⟯.IsMaximal :=
      fun i => by rw [poolPrimary_span F hF i]; infer_instance
    quadraticRow I z = finiteSexticRow
      (fun i : idealSupport F I => ⟮poolPrimary F i.val⟯)
      (fun i => poolPrimary_good F hF i.val) (fun _ => 3) z := by
  have he : (fun i : idealSupport F I => ⟮poolPrimary F i.val⟯) =
      (fun i : idealSupport F I => i.val.val) := funext fun i => poolPrimary_span F hF i.val
  simpa only [he] using quadraticRow_eq_primeSubset F hF I hIF z

end
open CompletedGauss ConcretePrimeRowBridge

theorem quadraticRow_zero_of_ne_one (I : Ideal O) (hI : Admissible I) (hI1 : I ≠ 1) :
    quadraticRow I 0 = 0 := by
  let F : Finset <| Ideal O := {I}
  have hIF := Finset.mem_singleton_self I
  have hF : ∀ J ∈ F, Admissible J := by
    intro J hJ
    simpa only [Finset.mem_singleton.mp hJ] using hI
  have hS : idealSupport F I |>.Nonempty := by
    by_contra hn
    have hp := idealSupport_product_eq F hIF hI.2.1
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.prod_empty] at hp
    exact hI1 hp.symm
  let : Nonempty <| idealSupport F I := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  rw [quadraticRow_eq_primeSubset F hF I hIF]
  exact finiteSexticRow_zero _ _ _

theorem quadratic_pair_zero_of_nontrivial (I J : Ideal O) (hI : Admissible I) (hJ : Admissible J)
    (h : I ≠ 1 ∨ J ≠ 1) : quadraticRow I 0 * quadraticRow J 0 = 0 := by
  rcases h with h | h
  · rw [quadraticRow_zero_of_ne_one I hI h, zero_mul]
  · rw [quadraticRow_zero_of_ne_one J hJ h, mul_zero]

end CanonicalQuadraticSieve

namespace SecondPassIntegration
open FirstPassCubeLabels

def elementNorm (a : O) : ℝ := ‖eisEmbedding a‖ ^ 2
lemma elementNorm_pos (a : O) (ha : a ≠ 0) : 0 < elementNorm a := sq_pos_of_pos <| norm_pos_iff.mpr <| ConcreteTraceCRT.eisEmbedding_ne_zero ha

variable (g : 𝒮ℂ)

def conjugateProfile : 𝒮ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap g

@[simp] lemma conjugateProfile_apply (s : ℝ) :
    conjugateProfile g s = star (g s) := rfl

end SecondPassIntegration

namespace SecondPassArithmetic

section
open EisensteinSchwartzPoisson (paperRadialFourier)
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

section
variable (S T : Finset ι)

private theorem active_row_norm_le_one (a : O) :
    ‖finiteSexticRow (activePrimes (spans p) S T)
      (fun i => hg i.val) (activeExponent S T) a‖ ≤ 1 := by
  rw [finiteSexticRow_activeSupport, norm_mul, norm_star]
  exact mul_le_mul (finiteSquarefreeRow_norm_le_one _ hg _ _)
    (finiteSquarefreeRow_norm_le_one _ hg _ _) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul 1

def secondPairRadialMode (e k : O) (W : 𝒮ℂ) (Y : ℝ) : ℂ :=
  let n := ∏ i : activeSupport T S, p i.val
  (Y : ℂ) / (‖eisEmbedding n‖ : ℂ) *
    paperRadialFourier W (Y * ‖eisEmbedding k‖ ^ 2 /
      (‖eisEmbedding e‖ ^ 2 * ‖eisEmbedding n‖ ^ 2)) *
    activeGaussRowFactor p hp hinj hg T S e k

theorem secondPairRadialMode_summable (e : O) (he : e ≠ 0)
    (W : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    Summable (secondPairRadialMode p hp hg hinj S T e · W Y) := by
  let n := ∏ i : activeSupport T S, p i.val
  let G := FiniteGaussPhase.canonicalProductGauss (fun i : activeSupport T S => p i.val)
    (fun i => hp i.val) (activePrimes_pairwise_isCoprime (spans p) hinj T S)
    (fun i => hg i.val) <| activeExponent T S
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => hp i.val
  have hs := EisensteinSchwartzPoisson.paperRadialFourier_lattice_summable_norm W _ <| div_pos hY <| mul_pos (sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero he)
      <| sq_pos_of_pos <| norm_pos_iff.mpr <| eisEmbedding_ne_zero hn
  have hgk (k : O) : ‖activeGaussRowFactor p hp hinj hg T S e k‖ ≤ ‖G‖ := by
    simp only [activeGaussRowFactor, norm_mul, norm_star]
    change ‖G‖ * (_ * _) ≤ ‖G‖
    exact mul_le_of_le_one_right (norm_nonneg _) <| by
      simpa only [one_mul] using mul_le_mul (active_row_norm_le_one p hg T S e)
        (active_row_norm_le_one p hg T S k) (norm_nonneg _) zero_le_one
  have harg (k : O) : Y * ‖eisEmbedding k‖ ^ 2 / (‖eisEmbedding e‖ ^ 2 * ‖eisEmbedding n‖ ^ 2) =
      Y / (‖eisEmbedding e‖ ^ 2 * ‖eisEmbedding n‖ ^ 2) * ‖eisEmbedding k‖ ^ 2 := by ring
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    <| hs.mul_left ‖(Y : ℂ) / (‖eisEmbedding n‖ : ℂ)‖ |>.mul_right ‖G‖
  intro k
  simp only [secondPairRadialMode, norm_mul]
  rw [show (∏ i : activeSupport T S, p i.val) = n from rfl, harg]
  bound

end

theorem maskedSecondDual_eq_modes (G S T : Finset ι) (W : 𝒮ℂ) (Y : ℝ) :
    maskedSecondDual p hg hp hinj G S T W Y =
      ∑ E ∈ G.powerset,
        (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) /
          (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖ ^ 2 : ℝ) *
        ∑' k : O, secondPairRadialMode p hp hg hinj S T
          (primeSubsetGenerator (spans p) E) k W Y := by
  simp only [maskedSecondDual, secondPairRadialMode, mul_assoc, tsum_mul_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  ring

variable (F G : Finset ι) (Ψ₁ Ψ₂ : O →* ℂ) (m c d : O) (H₁ H₂ : Finset ι → ℂ)

def residualSecondMode (e k : O) (W : 𝒮ℂ) (Y : ℝ) : ℂ :=
  ∑ S ∈ (F \ G).powerset, ∑ T ∈ (F \ G).powerset,
    if Disjoint S T then
      star (supportMobius (spans p) S * secondInputCoefficient p hg Ψ₁ m c d H₁ S) *
      (supportMobius (spans p) T * secondInputCoefficient p hg Ψ₂ m c d H₂ T) *
      secondPairRadialMode p hp hg hinj S T e k W Y
    else 0

theorem residualSecondMode_summable (e : O) (he : e ≠ 0) (W : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    Summable (residualSecondMode p hp hg hinj F G Ψ₁ Ψ₂ m c d H₁ H₂ e · W Y) := by
  apply summable_sum
  intro S hS
  apply summable_sum
  intro T hT
  by_cases hd : Disjoint S T
  · simp only [ite_eq_left hd]
    exact secondPairRadialMode_summable p hp hg hinj S T e he W Y hY |>.mul_left _
  · simp only [ite_eq_right hd]
    exact summable_zero

end
open EisensteinSchwartzPoisson (paperRadialFourier)
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)
open FirstPassCubeLabels (primeProductNorm)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hg : ∀ i, lambda ∉ ⟮p i⟯)
  (hinj : Function.Injective <| spans p)

def secondFrequencyKernel (F : Finset ι) (Ψ₁ Ψ₂ : O →* ℂ) (m r c d e k : O)
    (H₁ H₂ : Finset ι → ℂ) (W : 𝒮ℂ) (Y : ℝ) : ℂ :=
  ∑ S ∈ F.powerset, ∑ T ∈ F.powerset, if Disjoint S T then
    (Y : ℂ) / (‖eisEmbedding <| ∏ i ∈ S ∪ T, p i‖ : ℂ) *
    paperRadialFourier W (Y * ‖eisEmbedding k‖ ^ 2 /
      (‖eisEmbedding e‖ ^ 2 * primeProductNorm p (S ∪ T))) *
    secondGaussTerm p hp hg hinj Ψ₁ Ψ₂ m r c d e k H₁ H₂ S T
  else 0

section
variable (F G : Finset ι)

theorem residualSecondMode_tsum (Ψ₁ Ψ₂ : O →* ℂ) (m c d : O)
    (H₁ H₂ : Finset ι → ℂ) (e : O) (he : e ≠ 0) (W : 𝒮ℂ) (Y : ℝ) (hY : 0 < Y) :
    (∑' k : O, residualSecondMode p hp hg hinj F G Ψ₁ Ψ₂ m c d H₁ H₂ e k W Y) =
      ∑ S ∈ (F \ G).powerset, ∑ T ∈ (F \ G).powerset,
        ∑' k : O, if Disjoint S T then
          star (supportMobius (spans p) S * secondInputCoefficient p hg Ψ₁ m c d H₁ S) *
          (supportMobius (spans p) T * secondInputCoefficient p hg Ψ₂ m c d H₂ T) *
          secondPairRadialMode p hp hg hinj S T e k W Y
        else 0 := by
  have hs (S T : Finset ι) : Summable fun k : O => if Disjoint S T then
      star (supportMobius (spans p) S * secondInputCoefficient p hg Ψ₁ m c d H₁ S) *
      (supportMobius (spans p) T * secondInputCoefficient p hg Ψ₂ m c d H₂ T) *
      secondPairRadialMode p hp hg hinj S T e k W Y else 0 := by
    by_cases hd : Disjoint S T
    · simp only [ite_eq_left hd]
      exact secondPairRadialMode_summable p hp hg hinj S T e he W Y hY |>.mul_left _
    · simp only [ite_eq_right hd]
      exact summable_zero
  unfold residualSecondMode
  rw [Summable.tsum_finsetSum fun S _ => summable_sum fun T _ => hs S T]
  apply Finset.sum_congr rfl
  intro S hS
  exact Summable.tsum_finsetSum fun T _ => hs S T

variable (Ψ : O →* ℂ) (m c d : O) (H : Finset ι → ℂ) (W : 𝒮ℂ) (Y : ℝ)

def secondOverlapBlock : ℂ :=
  ∑ S ∈ (F \ G).powerset, ∑ T ∈ (F \ G).powerset, if Disjoint S T then
    overlapPairWeight p hg Ψ m c d H G S T * maskedSecondDual p hg hp hinj G S T W Y
  else 0

theorem secondOverlapBlock_eq_modes (hY : 0 < Y) :
    secondOverlapBlock p hp hg hinj F G Ψ m c d H W Y =
      (↑(‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2) : ℂ) *
        ∑ E ∈ G.powerset,
          (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) /
            (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖ ^ 2 : ℝ) *
          ∑' k : O, residualSecondMode p hp hg hinj F G Ψ Ψ m c d
            (fun U => H <| G ∪ U) (fun U => H <| G ∪ U)
            (primeSubsetGenerator (spans p) E) k W Y := by
  let a := (↑(‖secondInputCoefficient p hg Ψ m c d (fun _ => 1) G‖ ^ 2) : ℂ)
  let w := fun E : Finset ι =>
    (UniqueFactorizationMonoid.moebius <| ∏ i ∈ E, ⟮p i⟯ : ℂ) /
      (‖eisEmbedding <| primeSubsetGenerator (spans p) E‖ ^ 2 : ℝ)
  let f := fun (E S T : Finset ι) (k : O) => if Disjoint S T then
    star (supportMobius (spans p) S *
      secondInputCoefficient p hg Ψ m c d (fun U => H <| G ∪ U) S) *
    (supportMobius (spans p) T *
      secondInputCoefficient p hg Ψ m c d (fun U => H <| G ∪ U) T) *
    secondPairRadialMode p hp hg hinj S T (primeSubsetGenerator (spans p) E) k W Y
    else 0
  have hterm (S T : Finset ι) :
      (if Disjoint S T then overlapPairWeight p hg Ψ m c d H G S T *
        maskedSecondDual p hg hp hinj G S T W Y else 0) =
      a * ∑ E ∈ G.powerset, w E * ∑' k : O, f E S T k := by
    by_cases hd : Disjoint S T
    · simp only [ite_eq_left hd, maskedSecondDual_eq_modes p hp hg hinj,
        overlapPairWeight, f, Finset.mul_sum, tsum_mul_left]
      apply Finset.sum_congr rfl
      intro E hE
      ring
    · simp [hd, f]
  calc
    _ = a * ∑ S ∈ (F \ G).powerset, ∑ T ∈ (F \ G).powerset,
        ∑ E ∈ G.powerset, w E * ∑' k : O, f E S T k := by
      simp only [secondOverlapBlock, hterm, Finset.mul_sum]
    _ = a * ∑ S ∈ (F \ G).powerset, ∑ E ∈ G.powerset,
        ∑ T ∈ (F \ G).powerset, w E * ∑' k : O, f E S T k := by
      congr 1
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.sum_comm]
    _ = a * ∑ E ∈ G.powerset, ∑ S ∈ (F \ G).powerset,
        ∑ T ∈ (F \ G).powerset, w E * ∑' k : O, f E S T k := by
      rw [Finset.sum_comm]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro E hE
      rw [residualSecondMode_tsum p hp hg hinj F G Ψ Ψ m c d
        (fun U => H <| G ∪ U) (fun U => H <| G ∪ U)
        (primeSubsetGenerator (spans p) E)
        (primeSubsetGenerator_ne_zero _ E) W Y hY]
      simp only [Finset.mul_sum]
      rfl

end

theorem residualSecondMode_eq_frequencyKernel (F G E : Finset ι) (hEG : E ⊆ G)
    (Ψ₁ Ψ₂ : O →* ℂ) (m c d : O) (H₁ H₂ : Finset ι → ℂ)
    (k : O) (W : 𝒮ℂ) (Y : ℝ) :
    residualSecondMode p hp hg hinj F G Ψ₁ Ψ₂ m c d H₁ H₂
      (primeSubsetGenerator (spans p) E) k W Y =
    secondFrequencyKernel p hp hg hinj F Ψ₁ Ψ₂ m (secondMaskQuotient p E G hEG) c d
      (primeSubsetGenerator (spans p) E) k H₁ H₂ W Y := by
  unfold residualSecondMode
  rw [input_pair_fixed_pool p hg hinj F G Ψ₁ Ψ₂ m c d H₁ H₂]
  unfold secondFrequencyKernel
  apply Finset.sum_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro T hT
  by_cases hd : Disjoint S T
  · rw [ite_eq_left hd, ite_eq_left hd]
    simp only [secondPairRadialMode, secondGaussTerm, show (∏ i : activeSupport T S, p i.val) = ∏ i ∈ S ∪ T, p i by
      rw [Finset.prod_coe_sort]
      simp only [activeSupport, Finset.sdiff_eq_self_of_disjoint hd,
        Finset.sdiff_eq_self_of_disjoint hd.symm, Finset.union_comm T S], primeProductNorm,
      ← secondMaskQuotient_spec p E G hEG]
    ring
  · simp [hd]

end SecondPassArithmetic

end OAI
