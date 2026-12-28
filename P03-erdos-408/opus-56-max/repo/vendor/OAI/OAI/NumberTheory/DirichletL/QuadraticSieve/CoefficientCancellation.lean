module

public import OAI.NumberTheory.DirichletL.GaussSum.RayCharacters

@[expose] public noncomputable section

namespace OAI

open MulChar Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap Classical

namespace MixedCrossSeparation

open FiniteGaussPhase MixedGaussConversion

theorem local_coefficient_cancel (p : O) (hp : p ≠ 0) [(Ideal.span {p}).IsMaximal]
    (hg : lambda ∉ Ideal.span {p}) (hc : ringChar (O ⧸ Ideal.span {p}) ≠ 2)
    (hpr : lambda ^ 2 ∣ p - 1) :
    localCoefficient p hp hg * convertedLocal p hp hg false = localG p hp hg ∧
      star (localCoefficient p hp hg) * convertedLocal p hp hg true =
        canonicalSextic (Ideal.span {p}) hg (Ideal.Quotient.mk (Ideal.span {p}) (-1 : O)) *
          star (localG p hp hg) := by
  have hA : localCoefficient p hp hg * star (localCoefficient p hp hg) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', show ‖localCoefficient p hp hg‖ = 1 by
        rw [localCoefficient, norm_mul, norm_star, norm_angularFactor p hp,
          norm_localGauss p hp hg hc 2 (by decide) (by decide), one_mul]]
    norm_num
  have hG : localG p hp hg * star (localG p hp hg) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', norm_localG p hp hg hc hpr]
    norm_num
  have hGsn := star_ne_zero.mpr (show localG p hp hg ≠ 0 by grind)
  constructor
  · simp only [convertedLocal, Bool.false_eq_true, ↓reduceIte]
    grind
  · simp only [convertedLocal, ↓reduceIte]
    grind

section
variable {ι : Type*}

section
variable [Fintype ι]

theorem canonicalProductG_crt
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) :
    canonicalProductG p hp hcop hg = canonicalCrossFactor p hg ^ 3 *
      ∏ i, localG (p i) (hp i) (hg i) := by
  rw [canonicalProductG, canonicalProductGauss_constant_power p hp hcop hg 3 (by decide)]
  change (∏ i, canonicalSextic (Ideal.span {p i}) (hg i)
      (Ideal.Quotient.mk (Ideal.span {p i}) 4))⁻¹ *
      (canonicalCrossFactor p hg ^ 3 * ∏ i, localGauss (p i) (hp i) (hg i) 3) = _
  simp only [localG, breveLocalG, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  change (∏ i, canonicalSextic (Ideal.span {p i}) (hg i)
      (Ideal.Quotient.mk (Ideal.span {p i}) 4))⁻¹ *
      (canonicalCrossFactor p hg ^ 3 * ∏ i, localGauss (p i) (hp i) (hg i) 3) =
    canonicalCrossFactor p hg ^ 3 *
      ((∏ i, canonicalSextic (Ideal.span {p i}) (hg i)
        (Ideal.Quotient.mk (Ideal.span {p i}) 4))⁻¹ *
        ∏ i, localGauss (p i) (hp i) (hg i) 3)
  ring

section
variable [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

theorem convertedColumnBlock_univ
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (b) :
    convertedColumnBlock p hp hg Finset.univ b =
      canonicalCrossFactor p hg ^ (if b then 5 else 1) *
        ∏ i, convertedLocal (p i) (hp i) (hg i) b := by
  simp only [convertedColumnBlock, Finset.prod_mul_distrib, ← Finset.prod_pow,
    canonicalCrossFactor, crossSymbol]
  congr 2
  funext i
  congr 1
  ext k
  simp

section
variable (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, lambda ∉ Ideal.span {p i}) (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2) (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
include hc hpr

theorem coefficient_cancel_univ_false :
    canonicalProductCoefficient p hp hcop hg * convertedColumnBlock p hp hg Finset.univ false =
      canonicalProductG p hp hcop hg := by
  rw [canonicalProductCoefficient_crt, convertedColumnBlock_univ, canonicalProductG_crt]
  change (canonicalCrossFactor p hg ^ 2 * ∏ i, localCoefficient (p i) (hp i) (hg i)) *
      (canonicalCrossFactor p hg ^ 1 * ∏ i, convertedLocal (p i) (hp i) (hg i) false) = _
  calc
    _ = canonicalCrossFactor p hg ^ 3 * ∏ i,
        localCoefficient (p i) (hp i) (hg i) * convertedLocal (p i) (hp i) (hg i) false := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      exact Finset.prod_congr rfl (fun i _ => (local_coefficient_cancel _ _ _ (hc i) (hpr i)).1)

theorem coefficient_cancel_univ_true :
    star (canonicalProductCoefficient p hp hcop hg) * convertedColumnBlock p hp hg Finset.univ true =
      (∏ i, canonicalSextic (Ideal.span {p i}) (hg i)
        (Ideal.Quotient.mk (Ideal.span {p i}) (-1))) * star (canonicalProductG p hp hcop hg) := by
  let C := canonicalCrossFactor p hg
  have hC6 : C ^ 6 = 1 := canonicalCrossFactor_pow_six p hcop hg
  have hCC : C * star C = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hC6 (by decide)]
    norm_num
  have hC3 : star C ^ 3 = C ^ 3 := by
    grind
  rw [canonicalProductCoefficient_crt, convertedColumnBlock_univ, canonicalProductG_crt]
  change star (C ^ 2 * ∏ i, localCoefficient (p i) (hp i) (hg i)) *
      (C ^ 5 * ∏ i, convertedLocal (p i) (hp i) (hg i) true) =
        _ * star (C ^ 3 * ∏ i, localG (p i) (hp i) (hg i))
  simp only [star_mul, star_pow, star_prod, hC3]
  calc
    _ = (C * star C) ^ 2 * C ^ 3 * ∏ i,
        star (localCoefficient (p i) (hp i) (hg i)) * convertedLocal (p i) (hp i) (hg i) true := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = C ^ 3 * ∏ i,
        canonicalSextic (Ideal.span {p i}) (hg i)
          (Ideal.Quotient.mk (Ideal.span {p i}) (-1)) * star (localG (p i) (hp i) (hg i)) := by
      rw [hCC, one_pow, one_mul]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => (local_coefficient_cancel _ _ (hg i) (hc i) (hpr i)).2)
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

end

end

end

theorem columnPrimeCoprime (p : ι → O)
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (S : Finset ι) :
    Pairwise (Function.onFun IsCoprime (fun i : S => Ideal.span {p i.val})) := by
  intro i j hij
  exact hcop (fun h => hij (Subtype.ext h))

end

def columnCoefficient {ι } [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S : Finset ι)  :=
  canonicalProductCoefficient (fun i : S => p i.val) (fun i => hp i.val)
    (columnPrimeCoprime p hcop S) (fun i => hg i.val)

def columnG {ι } [DecidableEq ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S : Finset ι)  :=
  canonicalProductG (fun i : S => p i.val) (fun i => hp i.val)
    (columnPrimeCoprime p hcop S) (fun i => hg i.val)

variable {ι : Type*} [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

theorem convertedColumnBlock_subtype
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (S : Finset ι) (b : Bool) :
    convertedColumnBlock (fun i : S => p i.val) (fun i => hp i.val)
      (fun i => hg i.val) Finset.univ b = convertedColumnBlock p hp hg S b := by
  have h := convertedColumnBlock_image p hp hg (Subtype.val : S → ι)
    Subtype.val_injective Finset.univ b
  have he : (Finset.univ : Finset S).image Subtype.val = S := by ext; simp
  grind

variable (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, lambda ∉ Ideal.span {p i}) (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2) (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S : Finset ι)
include hc hpr

theorem columnCoefficient_cancel_false :
    columnCoefficient p hp hcop hg S * convertedColumnBlock p hp hg S false =
      columnG p hp hcop hg S := by
  have h := coefficient_cancel_univ_false (fun i : S => p i.val) (fun i => hp i.val)
    (columnPrimeCoprime p hcop S) (fun i => hg i.val) (fun i => hc i.val) (fun i => hpr i.val)
  rwa [convertedColumnBlock_subtype] at h

theorem columnCoefficient_cancel_true :
    star (columnCoefficient p hp hcop hg S) * convertedColumnBlock p hp hg S true =
      finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S (-1) *
        star (columnG p hp hcop hg S) := by
  have h := coefficient_cancel_univ_true (fun i : S => p i.val) (fun i => hp i.val)
    (columnPrimeCoprime p hcop S) (fun i => hg i.val) (fun i => hc i.val) (fun i => hpr i.val)
  rwa [convertedColumnBlock_subtype, show ∏ i : S, canonicalSextic (Ideal.span {p i.val}) (hg i.val) (Ideal.Quotient.mk (Ideal.span {p i.val}) (-1 : O)) = finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S (-1) by
      simpa only [finiteSquarefreeRow] using
        Finset.prod_coe_sort S (fun i => canonicalSextic (Ideal.span {p i}) (hg i)
          (Ideal.Quotient.mk (Ideal.span {p i}) (-1)))] at h

end MixedCrossSeparation

namespace FirstCauchyArithmetic

open FiniteGaussPhase MixedGaussConversion MixedCrossSeparation GaussGeneratorTransport ConcretePrimeRowBridge EisensteinSchwartzPoisson

variable {ι : Type*} [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

section
variable (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hg : ∀ i, lambda ∉ Ideal.span {p i}) (C : Finset ι → ℂ) (d : O) (S : Finset ι)

def firstPassColumnMinus  :=
  star (finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S (-1)) *
    columnG p hp hcop hg S * finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S d * C S

def firstPassColumnPlus  :=
  columnG p hp hcop hg S * finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S d * C S

end

variable (hinj : Function.Injective (fun i => Ideal.span {p i})) (hg : ∀ i, lambda ∉ Ideal.span {p i})

theorem active_productGauss_eq_mobius_converted
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S T) :
    let q : activeSupport S T → O := fun i => p i.val
    canonicalProductGauss q (fun i => hp i.val)
      (activePrimes_pairwise_isCoprime (fun i => Ideal.span {p i}) hinj S T)
      (fun i => hg i.val) (activeExponent S T) =
    supportMobius (fun i => Ideal.span {p i}) S *
      supportMobius (fun i => Ideal.span {p i}) T * activeConvertedGauss p hp hg S T := by
  dsimp only
  let : DecidableEq (activeSupport S T) := fun a b => Classical.propDecidable (a = b)
  let q : activeSupport S T → O := fun i => p i.val
  let hq := activePrimes_pairwise_isCoprime (fun i => Ideal.span {p i}) hinj S T
  have h' : supportMobius (fun i => Ideal.span {p i}) S *
      supportMobius (fun i => Ideal.span {p i}) T *
      canonicalProductGauss q (fun i => hp i.val) hq (fun i => hg i.val)
        (activeExponent S T) = activeConvertedGauss p hp hg S T := by
    rw [supportMobius, supportMobius, show (UniqueFactorizationMonoid.moebius (∏ i ∈ S, Ideal.span {p i}) : ℂ) * (UniqueFactorizationMonoid.moebius (∏ i ∈ T, Ideal.span {p i}) : ℂ) = (UniqueFactorizationMonoid.moebius (Ideal.span {∏ i : activeSupport S T, p i.val}) : ℂ) by
        have hprime (i : ι) : Prime (Ideal.span {p i}) :=
          Ideal.prime_of_isPrime (NeZero.ne (Ideal.span {p i})) inferInstance
        have hcop := activePrimes_pairwise_isCoprime (fun i => Ideal.span {p i}) hinj S T
        rw [prime_product_moebius (fun i => Ideal.span {p i}) hprime hinj S,
          prime_product_moebius (fun i => Ideal.span {p i}) hprime hinj T,
          product_moebius_eq_sign (fun i : activeSupport S T => p i.val) hcop, ← pow_add]
        have ha : Fintype.card (activeSupport S T) = (S \ T).card + (T \ S).card := by
          rw [Fintype.card_coe, activeSupport, Finset.card_union_of_disjoint (by
              apply Finset.disjoint_left.mpr
              grind)]
        have hs := Finset.card_sdiff_add_card_inter S T
        have ht := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm T S] at ht
        rw [show S.card + T.card = Fintype.card (activeSupport S T) + 2 * (S ∩ T).card by omega, pow_add, pow_mul]
        norm_num]
    unfold activeConvertedGauss
    rw [show activeExponent S T = fun i => if decide (i.val ∈ S \ T) then 5 else 1 by
        funext i
        simp only [activeExponent, decide_eq_true_eq]]
    exact moebius_mixed_gauss_conversion q (fun i => hp i.val) hq (fun i => hg i.val)
      (fun i => hc i.val) (fun i => hpr i.val) (fun i => decide (i.val ∈ S \ T))
  have hprime (i : ι) : Prime (Ideal.span {p i}) :=
    Ideal.prime_of_isPrime (NeZero.ne (Ideal.span {p i})) inferInstance
  have hs := supportMobius_sq (fun i => Ideal.span {p i}) hprime hinj S
  have ht := supportMobius_sq (fun i => Ideal.span {p i}) hprime hinj T
  grind

def activeGaussRowFactor
    (S T) (d h : O)  :=
  let P : ι → Ideal O := fun i => Ideal.span {p i}
  let row := finiteSexticRow (activePrimes P S T) (fun i => hg i.val) (activeExponent S T)
  canonicalProductGauss (fun i : activeSupport S T => p i.val) (fun i => hp i.val)
    (activePrimes_pairwise_isCoprime P hinj S T) (fun i => hg i.val) (activeExponent S T) *
      (row d * star (row h))

end FirstCauchyArithmetic

namespace QuadraticInitialBound

abbrev O := ActualEisensteinCubic.O

open EisensteinSchwartzPoisson

def pvSeminorms  :=
  Classical.choose paperRadialFourier_nonzero_lattice_uniform

def pvConstant  :=
  Classical.choose (Classical.choose_spec paperRadialFourier_nonzero_lattice_uniform)

theorem pvConstant_pos : 0 < pvConstant :=
  (Classical.choose_spec
    (Classical.choose_spec paperRadialFourier_nonzero_lattice_uniform)).1

section
variable (W : 𝓢(ℝ, ℂ))

def pvControl  :=
  pvConstant * pvSeminorms.sup (schwartzSeminormFamily ℝ ℝ ℂ) W

theorem pvControl_nonneg : 0 ≤ pvControl W :=
  mul_nonneg pvConstant_pos.le (apply_nonneg _ _)

theorem pv_lattice_bound (t) (ht : 0 < t) :
    t * ∑' h : {h : O // h ≠ 0},
      ‖paperRadialFourier W (t * ‖eisEmbedding h.val‖ ^ 2)‖ ≤ pvControl W :=
  (Classical.choose_spec
    (Classical.choose_spec paperRadialFourier_nonzero_lattice_uniform)).2 W t ht

end

theorem norm_finite_character_le_one {R } [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (r) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    simpa  using
      (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)).le
  · rw [MulChar.map_nonunit χ hr, norm_zero]
    exact zero_le_one

section
variable {ι : Type*} [Fintype ι]

theorem finiteSexticRow_norm_le_one
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (j) (a : O) :
    ‖finiteSexticRow P hg j a‖ ≤ 1 := by
  let (i : ι) : Fintype (O ⧸ P i) := Fintype.ofFinite _
  let (i : ι) : Field (O ⧸ P i) := Ideal.Quotient.field _
  rw [finiteSexticRow, norm_prod]
  calc
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => norm_finite_character_le_one
        _ _)
    _ = 1 := by simp

theorem canonical_polya_vinogradov [Nonempty ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hg : ∀ i, lambda ∉ P i) (hc : ∀ i, ringChar (O ⧸ P i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
    (W) (M) (hM : 0 < M) :
    ‖∑' z : O, finiteSexticRow P hg j z * W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤
      pvControl W * ‖eisEmbedding (finitePrimeModulus P)‖ := by
  let c := finitePrimeModulus P
  let q := ‖eisEmbedding c‖
  have hq := norm_pos_iff.mpr (eisEmbedding_ne_zero (finitePrimeModulus_ne_zero P))
  let t := M / q ^ 2
  have ht : 0 < t := by positivity
  let F : O → ℂ := fun h => star (finiteSexticRow P hg j h) *
    paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)
  have hF (h : O) : ‖F h‖ ≤ ‖paperRadialFourier W (t * ‖eisEmbedding h‖ ^ 2)‖ := by
    dsimp only [F]
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (finiteSexticRow_norm_le_one P hg j h)
  have hs := paperRadialFourier_lattice_summable_norm W t ht
  have hFs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hs
  rw [canonical_radial_poisson_normalized P hcop hg hc j hj0 hj6 W M hM]
  have hargs (h : O) : M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2 =
      t * ‖eisEmbedding h‖ ^ 2 := by ring
  change ‖ M * canonicalNormalizedGauss P hcop hg j / q *
    ∑' h : O, star (finiteSexticRow P hg j h) *
      paperRadialFourier W (M * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding c‖ ^ 2)‖ ≤ _
  simp_rw [hargs]
  change ‖ M * canonicalNormalizedGauss P hcop hg j / q * ∑' h : O, F h‖ ≤ _
  rw [norm_mul, norm_div, norm_mul, norm_canonicalNormalizedGauss P hcop hg hc j hj0 hj6,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  change M / q * ‖∑' h : O, F h‖ ≤ pvControl W * q
  calc
    _ = _ := by grind
    _ ≤ _ := mul_le_mul_of_nonneg_left (show t * ‖∑' h : O, F h‖ ≤ pvControl W from (mul_le_mul_of_nonneg_left (by
            rw [show ∑' h : O, F h = ∑' h : {h : O // h ≠ 0}, F h by
                symm
                apply tsum_subtype_eq_of_support_subset
                intro h hh
                  hz
                subst h
                exact hh (by simp only [F, finiteSexticRow_zero, star_zero, zero_mul])]
            exact (norm_tsum_le_tsum_norm (hFs.subtype _)).trans
              ((hFs.subtype _).tsum_le_tsum (fun h => hF h) (hs.subtype _))) ht.le).trans (pv_lattice_bound W t ht)) hq.le
    _ = _ := mul_comm _ _

end

theorem norm_ideal_moebius_le_one (I : Ideal O) :
    ‖(UniqueFactorizationMonoid.moebius I : ℂ)‖ ≤ 1 := by
  unfold UniqueFactorizationMonoid.moebius
  split_ifs <;> simp

theorem canonical_masked_polya_vinogradov
    {α ι } [DecidableEq α] [Fintype ι] [Nonempty ι]
    (P : α → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)
    (S) (Q : ι → Ideal O) [∀ i, (Q i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime Q))
    (hg : ∀ i, lambda ∉ Q i) (hc : ∀ i, ringChar (O ⧸ Q i) ≠ 2)
    (j) (hj0 : ∀ i, j i ≠ 0) (hj6 : ∀ i, j i < 6)
    (W) (M) (hM : 0 < M) :
    ‖∑' z : O, rowCoprimeMask P S z * finiteSexticRow Q hg j z *
        W (‖eisEmbedding z‖ ^ 2 / M)‖ ≤
      2 ^ S.card * (pvControl W * ‖eisEmbedding (finitePrimeModulus Q)‖) := by
  rw [canonical_masked_radial_dilations P hinj S Q hcop hg j W M hM]
  calc
    _ ≤ _ :=
      norm_sum_le _ _
    _ ≤ ∑ _E ∈ S.powerset, pvControl W * ‖eisEmbedding (finitePrimeModulus Q)‖ := by
      apply Finset.sum_le_sum
      intro E hE
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by
          calc
            _ ≤ _ := mul_le_mul (norm_ideal_moebius_le_one _)
              (finiteSexticRow_norm_le_one Q hg j _) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul _)).trans (canonical_polya_vinogradov Q hcop hg hc j hj0 hj6 W _
                  (primeSubset_reducedScale_pos P E hM))
    _ = _ := by simp
