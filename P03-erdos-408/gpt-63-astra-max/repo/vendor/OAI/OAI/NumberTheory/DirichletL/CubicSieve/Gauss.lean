module

public import OAI.NumberTheory.DirichletL.CubicSieve.ExtractionBounds
public import OAI.NumberTheory.DirichletL.Descent.IdealMasks

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve
open scoped Classical
open ActualEisensteinCubic

lemma extracted_norm_bounds (I : EisIdeal) (hI : I ≠ 0) :
    (1 ≤ 𝒩 (firstPart I) ∧
      𝒩 (firstPart I) ≤ Ideal.absNorm I) ∧
    1 ≤ 𝒩 (secondPart I) ∧
      𝒩 (secondPart I) ≤ Ideal.absNorm I := by
  have hn := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hp := extracted_parts_ne_zero I hI
  have hda : firstPart I ∣ I := ⟨secondPart I ^ 2 * cubePart I ^ 3, by
    simpa only [mul_assoc] using cubic_factorization I hI⟩
  have hdb : secondPart I ∣ I := ⟨firstPart I * secondPart I * cubePart I ^ 3, Eq.trans (cubic_factorization I hI) <| by ring⟩
  exact ⟨⟨by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hp.1), by exact_mod_cast Nat.le_of_dvd hn <| map_dvd Ideal.absNorm hda⟩,
    ⟨by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr hp.2.1), by exact_mod_cast Nat.le_of_dvd hn <| map_dvd Ideal.absNorm hdb⟩⟩

def extractionLabel (M : ℝ) (z : Eis) :
    Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1) ×
      Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1) :=
  (CanonicalQuadraticSieve.divisorDyadicLabel M <| firstPart ⟮z⟯,
   CanonicalQuadraticSieve.divisorDyadicLabel M <| secondPart ⟮z⟯)

def extractionBin (R : Finset Eis) (M : ℝ)
    (j : Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1) ×
      Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1)) : Finset Eis :=
  R.filter fun z => extractionLabel M z = j

lemma sum_extractionBins {A : Type*} [AddCommMonoid A] (R : Finset Eis) (M : ℝ) (f : Eis → A) :
    (∑ z ∈ R, f z) = ∑ j, ∑ z ∈ extractionBin R M j, f z := by
  simp only [extractionBin, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  simp

section
variable (R : Finset Eis) (M : ℝ) (hR : ∀ z ∈ R, z ≠ 0 ∧ 𝒩 ⟮z⟯ ≤ M)
  (j : Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1) ×
    Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1))
include hR

lemma extractionBin_bounds (z : Eis) (hz : z ∈ extractionBin R M j) :
    (CanonicalQuadraticSieve.divisorDyadicScale j.1.val ≤
        𝒩 (firstPart ⟮z⟯) ∧
      𝒩 (firstPart ⟮z⟯) ≤
        2 * CanonicalQuadraticSieve.divisorDyadicScale j.1.val) ∧
    CanonicalQuadraticSieve.divisorDyadicScale j.2.val ≤
        𝒩 (secondPart ⟮z⟯) ∧
      𝒩 (secondPart ⟮z⟯) ≤
        2 * CanonicalQuadraticSieve.divisorDyadicScale j.2.val := by
  obtain ⟨hzR, hj⟩ := Finset.mem_filter.mp hz
  have hparts := extracted_norm_bounds ⟮z⟯
    <| Ideal.span_singleton_eq_bot.not.mpr (hR z hzR).1
  have hx := CanonicalQuadraticSieve.divisorDyadicLabel_bounds M _ hparts.1.1
    <| hparts.1.2.trans (hR z hzR).2
  have hy := CanonicalQuadraticSieve.divisorDyadicLabel_bounds M _ hparts.2.1
    <| hparts.2.2.trans (hR z hzR).2
  have hj1 := congrArg Prod.fst hj
  have hj2 := congrArg Prod.snd hj
  change CanonicalQuadraticSieve.divisorDyadicLabel M _ = j.1 at hj1
  change CanonicalQuadraticSieve.divisorDyadicLabel M _ = j.2 at hj2
  rw [hj1] at hx
  rw [hj2] at hy
  refine ⟨⟨max_le hparts.1.1 hx.1.le, ?_⟩, ⟨max_le hparts.2.1 hy.1.le, ?_⟩⟩
  · have hm := le_max_right (1 : ℝ) <| (2 : ℝ)^j.1.val/2
    change _ ≤ 2 * max 1 _
    linarith [hx.2]
  · have hm := le_max_right (1 : ℝ) <| (2 : ℝ)^j.2.val/2
    change _ ≤ 2 * max 1 _
    linarith [hy.2]

lemma extractionBin_scale_product (hj : extractionBin R M j |>.Nonempty) :
    CanonicalQuadraticSieve.divisorDyadicScale j.1.val *
      CanonicalQuadraticSieve.divisorDyadicScale j.2.val ^ 2 ≤ M := by
  obtain ⟨z, hz⟩ := hj
  have hzR := Finset.mem_filter.mp hz |>.1
  have hI :=
    Ideal.span_singleton_eq_bot.not.mpr (hR z hzR).1
  have hh := extractionBin_bounds R M hR j z hz
  exact le_trans
    (le_trans
      (mul_le_mul hh.1.1 (pow_le_pow_left₀
        (le_trans (by norm_num) <| CanonicalQuadraticSieve.divisorDyadicScale_ge_one _) hh.2.1 2)
        (sq_nonneg _) <| Nat.cast_nonneg _)
      <| le_mul_of_one_le_right (by positivity) <| one_le_pow₀ <| by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          <| Ideal.absNorm_eq_zero_iff.not.mpr (extracted_parts_ne_zero _ hI).2.2)
    <| le_of_eq_of_le (extracted_norm_product _ hI).symm (hR z hzR).2

end

theorem full_element_dyadic_extraction {n : Type*} [Fintype n] [DecidableEq n]
    (R : Finset Eis) (hRne : R.Nonempty) (M N : ℝ)
    (hR : ∀ z ∈ R, z ≠ 0 ∧ 𝒩 ⟮z⟯ ≤ M)
    (cols : n → EisIdeal) (hinj : Function.Injective cols)
    (hcols : ∀ j, Admissible (cols j) ∧ 𝒩 (cols j) ≤ N)
    (coef : n → ℂ) :
    ∃ X Y : ℝ, 1 ≤ X ∧ 1 ≤ Y ∧ X * Y ^ 2 ≤ M ∧
      (∑ z ∈ R, ‖∑ j, coef j * elementCharacter (cols j) (hcols j).1.2 z‖ ^ 2) ≤
        (192 * 128 ^ 2 : ℝ) *
          (CanonicalQuadraticSieve.columnDyadicLength M + 1 : ℝ) ^ 2 *
          (M / (X * Y ^ 2)) ^ᵣ (1 / 3) *
          min (Y * sieveNorm (2 * X) N) (X * sieveNorm (2 * Y) N) *
          ∑ j, ‖coef j‖ ^ 2 := by
  let J := Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1) ×
    Fin (CanonicalQuadraticSieve.columnDyadicLength M + 1)
  let active := Finset.univ.filter fun j => extractionBin R M j |>.Nonempty
  let E := fun z => ‖∑ j, coef j * elementCharacter (cols j) (hcols j).1.2 z‖ ^ 2
  let b := fun j => ∑ z ∈ extractionBin R M j, E z
  have hactive : active.Nonempty := by
    obtain ⟨z, hz⟩ := hRne
    refine ⟨extractionLabel M z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image active b hactive
  have hsum : (∑ z ∈ R, E z) ≤ (Fintype.card J : ℝ) * b j := by
    rw [sum_extractionBins R M E]
    calc
      _ ≤ ∑ k : J, b j := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases hka : k ∈ active
        · exact hmax k hka
        · have hempty : extractionBin R M k = ∅ := by
            exact Finset.not_nonempty_iff_eq_empty.mp <| by
              simpa only [active, Finset.mem_filter, Finset.mem_univ, true_and] using hka
          simpa only [hempty, Finset.sum_empty] using (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = _ := by simp
  let X := CanonicalQuadraticSieve.divisorDyadicScale j.1.val
  let Y := CanonicalQuadraticSieve.divisorDyadicScale j.2.val
  have hX : 1 ≤ X := CanonicalQuadraticSieve.divisorDyadicScale_ge_one _
  have hY : 1 ≤ Y := CanonicalQuadraticSieve.divisorDyadicScale_ge_one _
  have hXY := extractionBin_scale_product R M hR j (Finset.mem_filter.mp hj).2
  refine ⟨X, Y, hX, hY, hXY, ?_⟩
  have hb := full_element_dyadic_block_bound (extractionBin R M j)
    (fun z hz => hR z (Finset.mem_filter.mp hz).1 |>.1) M X Y N hX hY hXY
    (fun z hz => extractionBin_bounds R M hR j z hz |>.1)
    (fun z hz => extractionBin_bounds R M hR j z hz |>.2)
    (fun z hz => hR z (Finset.mem_filter.mp hz).1 |>.2) cols hinj hcols coef
  calc
    _ ≤ _ := le_trans hsum <| mul_le_mul_of_nonneg_left hb <| Nat.cast_nonneg _
    _ = _ := by
      simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring

open CompletedGauss ConcreteTraceCRT
open CanonicalQuadraticSieve (idealQuotient totalQuotient gcdPool)

def cubicRow (I : EisIdeal) (z : Eis) : ℂ :=
  eisEmbedding <| CubicJacobiGlobal.idealSymbol I z

lemma cubicRow_mul (I J : EisIdeal) (z : Eis) :
    cubicRow (I * J) z = cubicRow I z * cubicRow J z := by
  simp only [cubicRow, ← CanonicalRowCompletion.idealRowHom_square, map_mul, mul_pow]

lemma cubicRow_square_eq_star (I : EisIdeal) (z : Eis) :
    cubicRow I z ^ 2 = star (cubicRow I z) :=
  square_eq_star_of_fourth_eq _ <| idealSymbol_fourth I z

section
variable (D : EisIdeal) (hD : primaryGenerator D ≠ 0) (z : Eis)
include hD

lemma cubicRow_common_mask :
    star (cubicRow D z) * cubicRow D z =
      if IsCoprime D ⟮z⟯ then 1 else 0 := by
  rw [← cubicRow_square_eq_star]
  calc
    _ = cubicRow D z ^ 3 := by ring
    _ = _ := idealSymbol_cube_mask D z hD

lemma cubicRow_common_mobius :
    star (cubicRow D z) * cubicRow D z =
      ∑ E ∈ IdealMobiusDivisorSum.idealDivisors D,
        if E ∣ ⟮z⟯ then (UniqueFactorizationMonoid.moebius E : ℂ) else 0 := by
  rw [cubicRow_common_mask D hD z]
  exact SevenEighths.InverseMoment.ideal_coprime_mobius D _ <| primaryGenerator_ne_zero_ideal D hD

end

section
variable {I D : EisIdeal} (hI : Admissible I) (hD : D ∣ I)
include hI hD

lemma cubic_admissible_of_dvd :
    Admissible D := by
  refine ⟨hI.1.squarefree_of_dvd hD, ?_⟩
  obtain ⟨J, he⟩ := hD
  have hp := hI.2
  rw [he, primaryGenerator_mul] at hp
  exact mul_ne_zero_iff.mp hp |>.1

lemma cubic_admissible_quotient :
    Admissible <| idealQuotient D I :=
  cubic_admissible_of_dvd hI <| CanonicalQuadraticSieve.idealQuotient_dvd hD

end

lemma cubicRow_divisor_factor (D I : EisIdeal) (hDI : D ∣ I) (z : Eis) :
    cubicRow I z = cubicRow D z * cubicRow (idealQuotient D I) z := by
  conv_lhs => rw [← CanonicalQuadraticSieve.idealQuotient_mul hDI]
  exact cubicRow_mul _ _ _

section
variable {n : Type*}

section
variable (D : EisIdeal) (hD : D ≠ 0) (cols : n → EisIdeal) (a : n → ℂ) (z : Eis) (j k : n)

def cubicGcdTerm : ℂ :=
  if gcd (cols j) (cols k) = D then
    star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) else 0

include hD in
theorem cubicGcdTerm_eq_quotient :
    cubicGcdTerm D cols a z j k =
      star (cubicRow D z) * cubicRow D z *
      (if IsCoprime (totalQuotient D <| cols j) <| totalQuotient D <| cols k then
        star (cubicRow (totalQuotient D <| cols j) z * (if D ∣ cols j then a j else 0)) *
          (cubicRow (totalQuotient D <| cols k) z * (if D ∣ cols k then a k else 0)) else 0) := by
  by_cases hj : D ∣ cols j
  · by_cases hk : D ∣ cols k
    · simp only [cubicGcdTerm, totalQuotient, ite_eq_left hj, ite_eq_left hk]
      rw [← CanonicalQuadraticSieve.gcd_eq_iff_quotient_coprime D (cols j) (cols k) hD hj hk]
      by_cases hg : gcd (cols j) (cols k) = D
      · rw [ite_eq_left hg, ite_eq_left hg, cubicRow_divisor_factor D _ hj,
          cubicRow_divisor_factor D _ hk]
        simp only [star_mul]
        ring
      · simp only [ite_eq_right hg, mul_zero]
    · have hg : gcd (cols j) (cols k) ≠ D := fun he => hk <| he ▸ gcd_dvd_right (cols j) (cols k)
      simp only [cubicGcdTerm, ite_eq_right hg]
      simp [hk]
  · have hg : gcd (cols j) (cols k) ≠ D := fun he => hj <| he ▸ gcd_dvd_left (cols j) (cols k)
    simp only [cubicGcdTerm, ite_eq_right hg]
    simp [hj]

end

theorem cubic_weighted_energy_eq_gcd_blocks [Fintype n]
    (R : Finset Eis) (w : Eis → ℂ) (cols : n → EisIdeal) (a : n → ℂ) :
    (∑ z ∈ R, w z * (‖∑ j, cubicRow (cols j) z * a j‖ ^ 2 : ℝ)) =
      ∑ D ∈ gcdPool cols, ∑ z ∈ R, w z * ∑ j, ∑ k, cubicGcdTerm D cols a z j k := by
  have hp (z : Eis) (j k : n) :
      (∑ D ∈ gcdPool cols, cubicGcdTerm D cols a z j k) =
      star (cubicRow (cols j) z * a j) * (cubicRow (cols k) z * a k) := by
    rw [Finset.sum_eq_single <| gcd (cols j) <| cols k]
    · simp only [cubicGcdTerm, ite_true]
    · intro D hD hne
      exact ite_eq_right <| Ne.symm hne
    · exact fun h => h (CanonicalQuadraticSieve.mem_gcdPool cols j k) |>.elim
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext j; rw [Finset.sum_comm]
  simp_rw [hp]
  exact CoprimeSieveOperator.square_norm_sum
    fun j => cubicRow (cols j) z * a j

end

section
variable (I : EisIdeal) (hI : Admissible I)

def cubicQuotientCharacter : MulChar (Eis ⧸ I) ℂ where
  toFun := CompletedGauss.cubicRow I hI.2
  map_one' := by simp [CompletedGauss.cubicRow]
  map_mul' x y := by simp only [CompletedGauss.cubicRow, map_mul, Finset.prod_mul_distrib]
  map_nonunit' x hx := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [CubicEisenstein.cubicRow_eq_idealSymbol I hI.2 hI.1]
    have hcop : ¬ IsCoprime I ⟮z⟯ := by
      simpa only [CubicEisenstein.isUnit_quotient_iff_sup, Ideal.isCoprime_iff_sup_eq] using hx
    have hc := idealSymbol_cube_mask I z hI.2
    rw [ite_eq_right hcop] at hc
    exact (eq_zero_of_pow_eq_zero hc)

@[simp] lemma cubicQuotientCharacter_mk (z : Eis) :
    cubicQuotientCharacter I hI (Ideal.Quotient.mk I z) = cubicRow I z :=
  CubicEisenstein.cubicRow_eq_idealSymbol I hI.2 hI.1 z

lemma cubicQuotientCharacter_cube :
    cubicQuotientCharacter I hI ^ 3 = 1 := by
  apply DFunLike.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), cubicQuotientCharacter_mk, cubicRow,
    idealSymbol_cube_mask I z hI.2]
  have hu : IsUnit (Ideal.Quotient.mk I z) ↔ IsCoprime I ⟮z⟯ := by
    rw [CubicEisenstein.isUnit_quotient_iff_sup, Ideal.isCoprime_iff_sup_eq]
  by_cases h : IsUnit (Ideal.Quotient.mk I z)
  · rw [ite_eq_left <| hu.mp h, MulChar.one_apply h]
  · rw [ite_eq_right fun hcop => h <| hu.mpr hcop, MulChar.map_nonunit _ h]

lemma cubicQuotientCharacter_neg_one :
    cubicQuotientCharacter I hI (-1) = 1 := by
  have h3 := congrArg (· <| -1) <| cubicQuotientCharacter_cube I hI
  rw [MulChar.pow_apply' _ (by decide : (3 : ℕ) ≠ 0), MulChar.one_apply isUnit_neg_one] at h3
  have h2 : cubicQuotientCharacter I hI (-1) ^ 2 = 1 := by rw [← map_pow]; norm_num
  grind

end

def quotientCharacterTransport {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (χ : MulChar S ℂ) : MulChar R ℂ where
  toFun x := χ <| e x
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]
  map_nonunit' x hx := MulChar.map_nonunit χ fun h => hx <| by simpa using h.map e.symm.toMonoidHom

section
variable (I : EisIdeal) (hI : Admissible I)

def principalCubicCharacter :
    MulChar (Eis ⧸ ⟮primaryGenerator I⟯) ℂ :=
  quotientCharacterTransport (Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1)
    <| cubicQuotientCharacter I hI

@[simp] lemma principalCubicCharacter_mk (z : Eis) :
    principalCubicCharacter I hI (Ideal.Quotient.mk _ z) = cubicRow I z := by
  change cubicQuotientCharacter I hI (Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1 <| Ideal.Quotient.mk _ z) = _
  simp

lemma principalCubicCharacter_neg_one :
    principalCubicCharacter I hI (-1) = 1 := by
  change cubicQuotientCharacter I hI (Ideal.quotEquivOfEq (primaryGenerator_spec I hI.2).1 <| -1) = 1
  rw [map_neg, map_one, cubicQuotientCharacter_neg_one]

lemma gaussTwo_eq_gaussSum :
    let : Finite <| Eis ⧸ ⟮primaryGenerator I⟯ := finite_quotient_span hI.2
    let : Fintype <| Eis ⧸ ⟮primaryGenerator I⟯ := Fintype.ofFinite _
    gaussTwo I hI.2 = gaussSum (principalCubicCharacter I hI)
      (eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        (primaryGenerator I) hI.2) / (‖eisEmbedding <| primaryGenerator I‖ : ℂ) := by
  dsimp only [gaussTwo, gaussSum, principalCubicCharacter, quotientCharacterTransport, cubicQuotientCharacter]
  congr 1

end

lemma gaussSum_inverse_of_even {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (ψ : AddChar R ℂ) (heven : χ (-1) = 1) :
    gaussSum χ⁻¹ ψ = star (gaussSum χ ψ) := by
  rw [star_gaussSum_eq]
  have hh : χ⁻¹ (-1) = 1 := by rw [← MulChar.star_apply', heven, star_one]
  have h := gaussSum_mulShift χ⁻¹ ψ (-1 : Rˣ)
  rw [Units.coe_neg_one, ← ψ.inv_mulShift, hh, one_mul] at h
  exact h.symm

variable (I J : EisIdeal) (hI : Admissible I) (hJ : Admissible J)

lemma cubic_pair_cross_phase (hcop : IsCoprime I J) :
    (principalCubicCharacter I hI)⁻¹ (Ideal.Quotient.mk _ <| primaryGenerator J) *
      principalCubicCharacter J hJ (Ideal.Quotient.mk _ <| primaryGenerator I) = 1 := by
  let := finite_quotient_span hI.2
  rw [← MulChar.star_apply', principalCubicCharacter_mk, principalCubicCharacter_mk]
  change star (idealKernel I J) * idealKernel J I = 1
  rw [← idealKernel_reciprocity I J hI.2 hJ.2]
  change star (cubicRow I <| primaryGenerator J) * cubicRow I (primaryGenerator J) = 1
  rw [cubicRow_common_mask I hI.2, primaryGenerator_spec J hJ.2 |>.1, ite_eq_left hcop]

def cubicPairGauss : ℂ := by
  let a := primaryGenerator I
  let b := primaryGenerator J
  let : Finite <| Eis ⧸ ⟮a⟯ * ⟮b⟯ := finite_quotient_product hI.2 hJ.2
  let : Fintype <| Eis ⧸ ⟮a⟯ * ⟮b⟯ := Fintype.ofFinite _
  exact (∑ x : Eis ⧸ ⟮a⟯ * ⟮b⟯,
    (principalCubicCharacter I hI)⁻¹ (Ideal.Quotient.factor Ideal.mul_le_left x) *
      principalCubicCharacter J hJ (Ideal.Quotient.factor Ideal.mul_le_right x) *
      eisTraceProdChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates a b hI.2 hJ.2 x) /
      ((‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ))

theorem cubicPairGauss_separation (hcop : IsCoprime I J) :
    cubicPairGauss I J hI hJ = star (gaussTwo I hI.2) * gaussTwo J hJ.2 := by
  let := finite_quotient_span hI.2
  let : Fintype <| Eis ⧸ ⟮primaryGenerator I⟯ := Fintype.ofFinite _
  let := finite_quotient_span hJ.2
  let : Fintype <| Eis ⧸ ⟮primaryGenerator J⟯ := Fintype.ofFinite _
  let :=
    finite_quotient_product hI.2 hJ.2
  let : Fintype <| Eis ⧸ ⟮primaryGenerator I⟯ * ⟮primaryGenerator J⟯ := Fintype.ofFinite _
  have hc : IsCoprime ⟮primaryGenerator I⟯ ⟮primaryGenerator J⟯ := by
    rwa [primaryGenerator_spec I hI.2 |>.1, primaryGenerator_spec J hJ.2 |>.1]
  dsimp only [cubicPairGauss]
  rw [gauss_sum_actual_O ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
    (primaryGenerator I) (primaryGenerator J) hI.2 hJ.2 hc,
    cubic_pair_cross_phase I J hI hJ hcop, one_mul,
    gaussSum_inverse_of_even _ _ <| principalCubicCharacter_neg_one I hI,
    gaussTwo_eq_gaussSum I hI, gaussTwo_eq_gaussSum J hJ]
  have halg (a b : ℂ) (x y : ℝ) :
      star a * b / ((x : ℂ) * (y : ℂ)) = star (a / (x : ℂ)) * (b / (y : ℂ)) := by
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    ring
  apply halg

end OAI.SevenEighths.CubicSieve
