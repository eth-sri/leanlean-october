module

public import OAI.NumberTheory.DirichletL.Mellin.UniformKernelBounds
public import OAI.NumberTheory.DirichletL.QuadraticSieve.FiniteOperator

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField UniqueFactorizationMonoid RingOfIntegers Set

open scoped Classical

namespace FirstPassCubeLabels

open MixedCrossSeparation (quadraticCrossPhase columnPrimeCoprime)

open FiniteGaussPhase (canonicalProductGauss)

variable {ι : Type*} [DecidableEq ι]

theorem blockCross_union_left
    (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S T C : Finset ι)
    (hd : Disjoint S T) (e) :
    blockCross p hg (S ∪ T) C e = blockCross p hg S C e * blockCross p hg T C e :=
  Finset.prod_union hd

def threeBlockExponent (N P : Finset ι)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (i)  :=
  if i ∈ N then 5 else if i ∈ P then 1
  else (conductorExponent (parity (v i)) (ε₁ i) (ε₂ i)).val

variable (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

theorem gaussBlock_three_cube_partition
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (N P B) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v) (ε₁ ε₂) :
    gaussBlock p hp hg (N ∪ P ∪ cubeActiveSupport B v ε₁ ε₂)
      (threeBlockExponent N P v ε₁ ε₂) =
    gaussBlock p hp hg N (fun _ => 5) * gaussBlock p hp hg P (fun _ => 1) *
      gaussBlock p hp hg (cubeActiveSupport B v ε₁ ε₂)
        (fun k => (conductorExponent (parity (v k)) (ε₁ k) (ε₂ k)).val) *
      quadraticCrossPhase p hg N P * mixedCubeCross p hg N B v ε₁ ε₂ true *
        mixedCubeCross p hg P B v ε₁ ε₂ false := by
  let C := cubeActiveSupport B v ε₁ ε₂
  let e := threeBlockExponent N P v ε₁ ε₂
  have hNC : Disjoint N C := hNB.mono_right (Finset.filter_subset _ _)
  have hPC : Disjoint P C := hPB.mono_right (Finset.filter_subset _ _)
  have hNPC : Disjoint (N ∪ P) C := Finset.disjoint_union_left.mpr ⟨hNC, hPC⟩
  have hN (i : ι) (hi : i ∈ N) : e i = 5 := by simp [e, threeBlockExponent, hi]
  have hP (i : ι) (hi : i ∈ P) : e i = 1 := by
    have hn : i ∉ N := fun h => Finset.disjoint_left.mp hNP h hi
    simp [e, threeBlockExponent, hn, hi]
  have hC (i : ι) (hi : i ∈ C) : e i =
      (conductorExponent (parity (v i)) (ε₁ i) (ε₂ i)).val := by
    simp [e, threeBlockExponent, show i ∉ N from fun h => Finset.disjoint_left.mp hNC h hi, show i ∉ P from fun h => Finset.disjoint_left.mp hPC h hi]
  change gaussBlock p hp hg (N ∪ P ∪ C) e = _
  rw [gaussBlock_union p hp hg (N ∪ P) C hNPC, gaussBlock_union p hp hg N P hNP,
    blockCross_union_left p hg N P C hNP,
    gaussBlock_congr p hp hg N e (fun _ => 5) hN,
    gaussBlock_congr p hp hg P e (fun _ => 1) hP,
    gaussBlock_congr p hp hg C e _ hC, show blockCross p hg N P e = quadraticCrossPhase p hg N P by
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        intro k hk
        rw [hN i hi, hP k hk, pow_one]
        exact MixedCrossSeparation.mixed_cross_eq_quadratic p hg i k (hpr i) (hpr k), show blockCross p hg N C e = mixedCubeCross p hg N B v ε₁ ε₂ true by
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        grind, show blockCross p hg P C e = mixedCubeCross p hg P B v ε₁ ε₂ false by
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        intro k hk
        rw [hP i hi, hC k hk]
        rfl]
  ring

variable (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, lambda ∉ Ideal.span {p i})
include hcop

theorem canonicalProductGauss_three_cube_partition
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (N P B) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v) (ε₁ ε₂) :
    canonicalProductGauss
      (fun i : ↥(N ∪ P ∪ cubeActiveSupport B v ε₁ ε₂) => p i.val)
      (fun i => hp i.val) (columnPrimeCoprime p hcop _) (fun i => hg i.val)
      (fun i => threeBlockExponent N P v ε₁ ε₂ i.val) =
    gaussBlock p hp hg N (fun _ => 5) * gaussBlock p hp hg P (fun _ => 1) *
      gaussBlock p hp hg (cubeActiveSupport B v ε₁ ε₂)
        (fun k => (conductorExponent (parity (v k)) (ε₁ k) (ε₂ k)).val) *
      quadraticCrossPhase p hg N P *
      (star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg N (crtLabel p B v ε₁ ε₂ true)) *
        quadraticCrossPhase p hg N (cubeOddSupport B v ε₁ ε₂)) *
      (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg P (crtLabel p B v ε₁ ε₂ false) *
        quadraticCrossPhase p hg P (cubeOddSupport B v ε₁ ε₂)) := by
  rw [canonicalProductGauss_eq_gaussBlock p hp hcop hg _ _ (by
      intro i hi
      by_cases hn : i ∈ N
      · simp [threeBlockExponent, hn]
      by_cases hp' : i ∈ P
      · simp [threeBlockExponent, hn, hp']
      · simp only [threeBlockExponent, ite_eq_right hn, ite_eq_right hp']
        exact (ZMod.val_eq_zero _).not.mpr (Finset.mem_filter.mp (show i ∈ cubeActiveSupport B v ε₁ ε₂ by grind)).2),
    gaussBlock_three_cube_partition p hp hg hpr N P B hNP hNB hPB,
    mixedCubeCross_eq_row_quadratic p hcop hg hpr N B hNB,
    mixedCubeCross_eq_row_quadratic p hcop hg hpr P B hPB]
  rfl

variable (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2) (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
include hc hpr

theorem gaussBlock_eq_mobius_converted (S : Finset ι) (side : Bool) :
    gaussBlock p hp hg S (fun _ => if side then 5 else 1) =
      FirstCauchyArithmetic.supportMobius (fun i => Ideal.span {p i}) S *
        MixedCrossSeparation.convertedColumnBlock p hp hg S side := by
  have hprime (i : ι) : Prime (Ideal.span {p i}) :=
    Ideal.prime_of_isPrime (NeZero.ne (Ideal.span {p i})) inferInstance
  rw [FirstCauchyArithmetic.supportMobius,
    prime_product_moebius (fun i => Ideal.span {p i}) hprime (by
        intro i k hik
        by_contra hne
        have ht := (hcop hne).sup_eq
        rw [hik, sup_idem] at ht
        exact (inferInstance : (Ideal.span {p k}).IsMaximal).ne_top ht) S]
  unfold gaussBlock MixedCrossSeparation.convertedColumnBlock
  rw [← Finset.prod_neg]
  apply Finset.prod_congr rfl
  intro i hi
  have hl := MixedGaussConversion.neg_localGauss_eq_converted (p i) (hp i) (hg i) (hc i) (hpr i) side
  grind

theorem a_weighted_three_cube_gauss
    (N P B) (hNP : Disjoint N P) (hNB : Disjoint N B) (hPB : Disjoint P B)
    (v) (ε₁ ε₂) (C₁ C₂) :
    star (MixedCrossSeparation.columnCoefficient p hp hcop hg N * C₁ N) *
      (MixedCrossSeparation.columnCoefficient p hp hcop hg P * C₂ P) *
      canonicalProductGauss
        (fun i : ↥(N ∪ P ∪ cubeActiveSupport B v ε₁ ε₂) => p i.val)
        (fun i => hp i.val) (columnPrimeCoprime p hcop _) (fun i => hg i.val)
        (fun i => threeBlockExponent N P v ε₁ ε₂ i.val) =
    gaussBlock p hp hg (cubeActiveSupport B v ε₁ ε₂)
        (fun k => (conductorExponent (parity (v k)) (ε₁ k) (ε₂ k)).val) *
      quadraticCrossPhase p hg N P *
      quadraticCrossPhase p hg N (cubeOddSupport B v ε₁ ε₂) *
      quadraticCrossPhase p hg P (cubeOddSupport B v ε₁ ε₂) *
      star (FirstCauchyArithmetic.supportMobius (fun i => Ideal.span {p i}) N *
        FirstCauchyArithmetic.firstPassColumnMinus p hp hcop hg C₁ (crtLabel p B v ε₁ ε₂ true) N) *
      (FirstCauchyArithmetic.supportMobius (fun i => Ideal.span {p i}) P *
        FirstCauchyArithmetic.firstPassColumnPlus p hp hcop hg C₂ (crtLabel p B v ε₁ ε₂ false) P) := by
  rw [canonicalProductGauss_three_cube_partition p hp hcop hg hpr N P B hNP hNB hPB]
  have hconvN := gaussBlock_eq_mobius_converted p hp hcop hg hc hpr N true
  have hconvP := gaussBlock_eq_mobius_converted p hp hcop hg hc hpr P false
  simp only [Bool.false_eq_true, ↓reduceIte] at hconvN hconvP
  rw [hconvN, hconvP]
  have hn := MixedCrossSeparation.columnCoefficient_cancel_true p hp hcop hg hc hpr N
  have hp' := MixedCrossSeparation.columnCoefficient_cancel_false p hp hcop hg hc hpr P
  simp only [FirstCauchyArithmetic.firstPassColumnMinus, FirstCauchyArithmetic.firstPassColumnPlus,
    star_mul, star_star, FirstCauchyArithmetic.star_supportMobius]
  grind

end FirstPassCubeLabels

namespace QuadraticGaussRay

open EisensteinEPrimaryPhase ActualEisensteinCoordinates

theorem quadraticRayValue_square (r) (hr : odd r) :
    quadraticRayValue (mul r r) = 1 := by
  have h : mul r r = (1, 0) ∨ mul r r = (3, 3) ∨ mul r r = (0, 1) := by
    decide +revert
  rcases h with h | h | h
  · rw [h]
    change breveGaussianFourTerms 1 0 = 1
    rw [breveGaussianFourTerms_formula]
    simp
  · rw [h]
    change breveGaussianFourTerms 3 3 = 1
    rw [breveGaussianFourTerms_formula]
    simp
  · rw [h]
    change breveGaussianFourTerms 0 1 = 1
    rw [breveGaussianFourTerms_formula]
    norm_num [show Complex.I⁻¹ = -Complex.I by
        apply inv_eq_of_mul_eq_one_right
        norm_num]
    ring

theorem quadraticRayValue_same_residue_product (a b : ActualEisensteinCubic.O)
    (ha : odd (residue a)) (hab : residue a = residue b) :
    quadraticRayValue (residue (a * b)) = 1 := by
  rw [residue_mul, ← hab]
  exact quadraticRayValue_square _ ha

end QuadraticGaussRay

namespace CoprimeSieveOperator

open FiniteSieveOperator CoprimeMobiusExtension

theorem square_norm_sum {n } [Fintype n] (z : n → ℂ) :
    (↑(‖∑ j, z j‖ ^ 2) : ℂ) = ∑ j, ∑ k, star (z j) * z k := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  simp only [map_sum, starRingEnd_apply]
  rw [Finset.sum_mul_sum]

section
variable {ι n : Type*} [DecidableEq ι] [Fintype n] (B : Finset ι) (support : n → Finset ι) (hs : ∀ j, support j ⊆ B)
include hs

theorem disjoint_gram_expansion (z : n → ℂ) :
    (∑ j, ∑ k, if Disjoint (support j) (support k) then star (z j) * z k else 0) =
      ∑ D ∈ B.powerset, (-1 : ℂ) ^ D.card *
        (↑(‖∑ j, if D ⊆ support j then z j else 0‖ ^ 2) : ℂ) := by
  have hp (j k : n) :
      (if Disjoint (support j) (support k) then star (z j) * z k else 0) =
      ∑ D ∈ B.powerset, (-1) ^ D.card *
        if D ⊆ support j ∧ D ⊆ support k then star (z j) * z k else 0 := by
    calc
      _ = (if Disjoint (support j) (support k) then 1 else 0) * (star (z j) * z k) := by
        simp
      _ = _ := by
        rw [disjoint_indicator_expansion B _ _ (hs j) (hs k), Finset.sum_mul]
        simp
  simp_rw [hp]
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro D _
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [square_norm_sum]
      apply Finset.sum_congr rfl
      grind

theorem masked_coefficient_energy (a : n → ℂ) :
    ∑ D ∈ B.powerset, ∑ j, ‖if D ⊆ support j then a j else 0‖ ^ 2 =
      ∑ j, (2 : ℝ) ^ (support j).card * ‖a j‖ ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hite (D : Finset ι) : ‖if D ⊆ support j then a j else 0‖ ^ 2 =
      if D ⊆ support j then ‖a j‖ ^ 2 else 0 := by split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter, show B.powerset.filter (fun D => D ⊆ support j) = (support j).powerset by grind]
  simp

end

theorem weighted_energy_bound {m n } [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A) (a : n → ℂ) (w : m → ℂ) (W)
    (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W) :
    ‖∑ i, w i * (↑(‖∑ j, A i j * a j‖ ^ 2) : ℂ)‖ ≤
      W * ‖operator A‖ ^ 2 * ∑ j, ‖a j‖ ^ 2 := by
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i, W * ‖∑ j, A i j * a j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    _ = W * ∑ i, ‖∑ j, A i j * a j‖ ^ 2 := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (energy_bound A a) hW

theorem coprime_gram_operator_bound {ι m n } [DecidableEq ι]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B) (support : n → Finset ι) (hs : ∀ j, support j ⊆ B)
    (A) (a : n → ℂ) (w : m → ℂ) (W)
    (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W) :
    ‖∑ i, w i * (∑ j, ∑ k,
      if Disjoint (support j) (support k) then
        star (A i j * a j) * (A i k * a k) else 0)‖ ≤
      W * ‖operator A‖ ^ 2 * ∑ j, (2 : ℝ) ^ (support j).card * ‖a j‖ ^ 2 := by
  rw [show ∑ i, w i * (∑ j, ∑ k, if Disjoint (support j) (support k) then star (A i j * a j) * (A i k * a k) else 0) = ∑ D ∈ B.powerset, (-1) ^ D.card * ∑ i, w i * ↑(‖∑ j, A i j * (if D ⊆ support j then a j else 0)‖ ^ 2) by
      simp_rw [disjoint_gram_expansion B support hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      grind]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro D _
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact weighted_energy_bound A _ w W hW hw
    _ = _ := by
      rw [← Finset.mul_sum, masked_coefficient_energy B support hs a]

end CoprimeSieveOperator

namespace IdealCoprimeSieveOperator

abbrev O := ActualEisensteinCubic.O

open IdealMobiusDivisorSum CoprimeSieveOperator FiniteSieveOperator

theorem primeSupport_disjoint_iff {I J : Ideal O} (hI : I ≠ 0) (hJ : J ≠ 0) :
    Disjoint (primeSupport I) (primeSupport J) ↔ IsCoprime I J := by
  constructor
  · intro h
    apply Ideal.isCoprime_iff_gcd.mpr
    exact associated_iff_eq.mp (associated_one_iff_isUnit.mpr (gcd_isUnit_iff_isRelPrime.mpr ((isRelPrime_iff_no_prime_factors hI).mpr (by
          intro P hPI hPJ hP
          apply Finset.disjoint_left.mp h
          · apply Multiset.mem_toFinset.mpr
            exact (Ideal.mem_normalizedFactors_iff hI).mpr
              ⟨Ideal.isPrime_of_prime hP, Ideal.dvd_iff_le.mp hPI⟩
          · apply Multiset.mem_toFinset.mpr
            exact (Ideal.mem_normalizedFactors_iff hJ).mpr
              ⟨Ideal.isPrime_of_prime hP, Ideal.dvd_iff_le.mp hPJ⟩))))
  · intro h
    exact Multiset.disjoint_toFinset.mpr (disjoint_normalizedFactors h.isRelPrime)

section
variable (ε : ℝ) (hε : 0 < ε)

def supportConstant  :=
  (SquarefreeDivisorBound.prime_support_subsets_bound ε hε).choose

theorem supportConstant_pos : 0 < supportConstant ε hε :=
  (SquarefreeDivisorBound.prime_support_subsets_bound ε hε).choose_spec.1

theorem support_card_bound (I : Ideal O) (hI : I ≠ 0) :
    2 ^ (primeSupport I).card ≤ supportConstant ε hε * Ideal.absNorm I ^ ε :=
  (SquarefreeDivisorBound.prime_support_subsets_bound ε hε).choose_spec.2 I hI

end

theorem ideal_coprime_gram_operator_bound {m n }
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ε) (hε : 0 < ε) (column : n → Ideal O) (hcol : ∀ j, column j ≠ 0)
    (N) (_hN : 0 ≤ N) (hnorm : ∀ j, (Ideal.absNorm (column j) : ℝ) ≤ N)
    (A) (a : n → ℂ) (w : m → ℂ) (W)
    (hW : 0 ≤ W) (hw : ∀ i, ‖w i‖ ≤ W) :
    ‖∑ i, w i * (∑ j, ∑ k,
      if IsCoprime (column j) (column k) then
        star (A i j * a j) * (A i k * a k) else 0)‖ ≤
      W * ‖operator A‖ ^ 2 * (supportConstant ε hε * N ^ ε) * ∑ j, ‖a j‖ ^ 2 := by
  let B : Finset (Ideal O) := Finset.univ.biUnion (fun j => primeSupport (column j))
  have hs (j : n) : primeSupport (column j) ⊆ B := by
    grind
  have h := coprime_gram_operator_bound B (fun j => primeSupport (column j)) hs A a w W hW hw
  simp_rw [primeSupport_disjoint_iff (hcol _) (hcol _)] at h
  apply h.trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (show ∑ j, 2 ^ (primeSupport (column j)).card * ‖a j‖ ^ 2 ≤ supportConstant ε hε * N ^ ε * ∑ j, ‖a j‖ ^ 2 by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (support_card_bound ε hε _ (hcol j)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hnorm j) hε.le)
          (supportConstant_pos ε hε).le))
    (mul_nonneg hW (sq_nonneg ‖operator A‖))

end IdealCoprimeSieveOperator

namespace QuadraticMainOperatorBound

abbrev O := ActualEisensteinCubic.O

open IdealMobiusDivisorSum QuadraticMainBoundary IdealCoprimeSieveOperator FiniteSieveOperator

section
variable (K : ℝ)

def mainWeight (H D E : Ideal O)  :=
  cutoffDifference K H D / (Real.sqrt (Ideal.absNorm (H * D * E)) : ℂ)

theorem mainWeight_norm_le (hK : 0 < K) (H D E)
    (hD : D ≠ 0) (hE : E ≠ 0) : ‖mainWeight K H D E‖ ≤ 1 / Real.sqrt K := by
  by_cases hc : cutoffDifference K H D = 0
  · simp [mainWeight, hc]
  have hle := Real.sqrt_le_sqrt (show K < (Ideal.absNorm (H * D * E) : ℝ) by exact lt_of_not_ge (fun h => hc (cutoffDifference_eq_zero_of_product_le K hD hE h))).le
  rw [mainWeight, cutoffDifference_eq_neg_one_of_nonzero K H D hD hc]
  simp only [norm_div, Complex.ofReal_neg, Complex.ofReal_one, norm_neg, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr

end

theorem main_difference_operator_bound {m n }
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (ε) (hε : 0 < ε) (K) (hK : 0 < K)
    (G : Ideal O) (hG : G ≠ 0) (H : m → Ideal O)
    (column : n → Ideal O) (hcol : ∀ j, column j ≠ 0)
    (N) (hN : 0 ≤ N) (hnorm : ∀ j, (Ideal.absNorm (column j) : ℝ) ≤ N)
    (A) (a : n → ℂ)
    (r : Ideal O → Ideal O → n → ℂ) (hr : ∀ D E j, ‖r D E j‖ ≤ 1) :
    ‖∑ D ∈ idealDivisors G, ∑ E ∈ idealDivisors G,
      (UniqueFactorizationMonoid.moebius E : ℂ) *
      (∑ i, mainWeight K (H i) D E *
        ∑ j, ∑ k, if IsCoprime (column j) (column k) then
          star (A i j * (a j * r D E j)) * (A i k * (a k * r D E k)) else 0)‖ ≤
      ((idealDivisors G).card : ℝ) ^ 2 *
        (1 / Real.sqrt K * ‖operator A‖ ^ 2 * (supportConstant ε hε * N ^ ε) *
          ∑ j, ‖a j‖ ^ 2) := by
  let B := 1 / Real.sqrt K * ‖operator A‖ ^ 2 * (supportConstant ε hε * N ^ ε) *
    ∑ j, ‖a j‖ ^ 2
  have hterm (D : Ideal O) (hD : D ∈ idealDivisors G)
      (E : Ideal O) (hE : E ∈ idealDivisors G) :
      ‖ UniqueFactorizationMonoid.moebius E *
        (∑ i, mainWeight K (H i) D E *
          ∑ j, ∑ k, if IsCoprime (column j) (column k) then
            star (A i j * (a j * r D E j)) * (A i k * (a k * r D E k)) else 0)‖ ≤ B := by
    have he := ideal_coprime_gram_operator_bound ε hε column hcol N hN hnorm A
      (fun j => a j * r D E j) (fun i => mainWeight K (H i) D E) (1 / Real.sqrt K)
      (by positivity) (fun i => mainWeight_norm_le K hK _ D E (IdealDivisorBound.divisor_ne_zero hG hD) (IdealDivisorBound.divisor_ne_zero hG hE))
    rw [norm_mul]
    calc
      _ ≤ _ := mul_le_mul (by
          unfold UniqueFactorizationMonoid.moebius
          split_ifs <;> simp) (by
          apply he.trans
          exact mul_le_mul_of_nonneg_left (by
              apply Finset.sum_le_sum
              intro j _
              apply pow_le_pow_left₀ (norm_nonneg _)
              rw [norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg _) (hr D E j)) (by
            have hC := (supportConstant_pos ε hε).le
            positivity)) (norm_nonneg _) (by norm_num)
      _ = B := one_mul B
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro D hD
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun E hE => hterm D hD E hE))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B]; ring

open ConcretePrimeRowBridge

theorem ideal_quadraticRow_norm_le_one (F : Finset (Ideal O))
    (hFpos : ∀ I ∈ F, I ≠ ⊥)
    (hFgood : ∀ I ∈ F, ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ P)
    (J : Ideal O) (z : O) : ‖ idealSexticRow F hFpos hFgood J z ^ 3‖ ≤ 1 := by
  let : ∀ i : primePool F, (i.val).IsMaximal := primePool_maximal F hFpos
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _)
  exact finiteSquarefreeRow_norm_le_one (fun i : primePool F => i.val)
    (primePool_good F hFgood) (idealSupport F J) z
