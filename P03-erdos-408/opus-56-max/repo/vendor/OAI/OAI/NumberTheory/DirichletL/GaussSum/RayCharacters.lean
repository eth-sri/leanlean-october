module

public import OAI.NumberTheory.DirichletL.GaussSum.CompletedExpansion

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Finset Complex ActualEisensteinCubic EisensteinEmbedding Ideal NumberField Set

open scoped Classical

namespace RayFourExpansion

open FiniteGaussPhase QuadraticGaussRay ActualEisensteinCoordinates MixedCrossSeparation

variable {ι : Type*}

section
variable (p : ι → O) [∀ i, (Ideal.span {p i}).IsMaximal] (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2) (S : Finset ι)
include hchar

theorem prime_product_unit_mod_four :
    IsUnit (Ideal.Quotient.mk (Ideal.span { 4 }) (∏ i ∈ S, p i)) := by
  rw [map_prod]
  exact IsUnit.prod_iff.mpr (fun i _ => by
      let : Field (O ⧸ Ideal.span { p i }) := Ideal.Quotient.field _
      let : Fintype (O ⧸ Ideal.span { p i }) := Fintype.ofFinite _
      let : (Ideal.span {(2 : O)}).IsMaximal := by
        simpa only [cubicTwoIdeal, Ideal.span_singleton_neg] using cubicTwoIdeal_isMaximal
      obtain ⟨a, b, hab⟩ := IdealGaussCRT.bezout_of_principal_coprime (show IsCoprime (Ideal.span { p i }) (Ideal.span {(2 : O)}) by
          apply Ideal.isCoprime_of_isMaximal
          intro heq
          apply show (2 : O) ∉ Ideal.span { p i } by
              intro hm
              have hz : (2 : O ⧸ Ideal.span { p i }) = 0 := by
                simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
              apply hchar i
              exact (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime (O ⧸ Ideal.span { p i }) _)
                Nat.prime_two).mp ((ringChar.spec (O ⧸ Ideal.span { p i }) 2).mp hz)
          rw [heq]
          simp)
      have hcp : IsCoprime (p i) (2 : O) := ⟨a, b, hab⟩
      obtain ⟨a, b, hab⟩ := by
          simpa only [show (2 : O) ^ 2 = 4 by norm_num] using
            (hcp.pow_right : IsCoprime (p i) ((2 : O) ^ 2))
      have hm := congrArg (Ideal.Quotient.mk (Ideal.span {4})) hab
      simp only [map_add, map_mul, map_one, show Ideal.Quotient.mk (Ideal.span {4}) (4 : O) = 0 by simp, mul_zero, add_zero] at hm
      exact IsUnit.of_mul_eq_one_right _ hm)

theorem rayMask_prime_product :
    rayMask (∏ i ∈ S, p i) = 1 := by
  rw [rayMask, ite_eq_left (prime_product_unit_mod_four p hchar S)]

end

theorem canonicalProductG_character_expansion [Fintype ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1) :
    canonicalProductG p hp hcop hgood =
      ∑ χ : RayCharacter, gCoeff χ * rayCharacter χ (∏ i, p i) := by
  rw [canonicalProductG_eq_fixedGValue p hp hcop hgood hchar hprimary]
  have h := fixedG_character_expansion (∏ i, p i)
  rwa [rayMask_prime_product p hchar Finset.univ, one_mul] at h

theorem quadraticCrossPhase_character_expansion [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (A B : Finset ι) (hd : Disjoint A B) :
    quadraticCrossPhase p hg A B =
      ∑ χ : RayCharacter, ∑ η : RayCharacter,
        crossCoeff χ η * rayCharacter χ (∏ i ∈ A, p i) *
          rayCharacter η (∏ i ∈ B, p i) := by
  rw [quadraticCrossPhase_eq_rayPair p hp hcop hg hchar A B hd]
  have h := quadraticRayPair_character_expansion (∏ i ∈ A, p i) (∏ i ∈ B, p i)
  rwa [rayMask_prime_product p hchar A, rayMask_prime_product p hchar B, one_mul, one_mul] at h

end RayFourExpansion

namespace MixedCrossSeparation

open FiniteGaussPhase MixedGaussConversion QuadraticGaussRay ActualEisensteinCoordinates GaussGeneratorTransport

variable {ι : Type*}

section
variable {κ : Type*} [DecidableEq ι] [DecidableEq κ] (p : ι → O)

theorem convertedColumnBlock_image (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (e : κ → ι) (he : Function.Injective e)
    (A) (inverse) :
    convertedColumnBlock (fun i => p (e i)) (fun i => hp (e i)) (fun i => hg (e i)) A inverse =
      convertedColumnBlock p hp hg (A.image e) inverse := by
  unfold convertedColumnBlock
  rw [Finset.prod_image (fun a ha b hb hab => he hab)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.image_erase he A i, Finset.prod_image (fun a ha b hb hab => he hab)]
  rfl

theorem quadraticCrossPhase_image [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i}) (e : κ → ι) (he : Function.Injective e)
    (A B : Finset κ) :
    quadraticCrossPhase (fun i => p (e i)) (fun i => hg (e i)) A B =
      quadraticCrossPhase p hg (A.image e) (B.image e) := by
  unfold quadraticCrossPhase
  rw [Finset.prod_image (fun a ha b hb hab => he hab)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.prod_image (fun a ha b hb hab => he hab)]
  rfl

end

variable [DecidableEq ι]

section
variable (S T : Finset ι)

private theorem negative_active_image :
    (Finset.univ.filter (fun i : activeSupport S T => i.val ∈ S \ T)).image Subtype.val = S \ T := by
  ext i
  constructor
  · grind
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_union_left _ hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

private theorem positive_active_image :
    (Finset.univ.filter (fun i : activeSupport S T => i.val ∉ S \ T)).image Subtype.val = T \ S := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp a.property with hleft | hright
    · grind
    · exact hright
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_union_right _ hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp h).1⟩, rfl⟩

end

theorem activeConvertedGauss_eq_columnBlocks (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, (Ideal.span {p i}).IsMaximal]
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1) (S T : Finset ι) :
    activeConvertedGauss p hp hg S T =
      convertedColumnBlock p hp hg (S \ T) true *
        convertedColumnBlock p hp hg (T \ S) false *
          quadraticCrossPhase p hg (S \ T) (T \ S) := by
  rw [activeConvertedGauss_separated p hp hg hprimary S T, convertedColumnBlock_image p hp hg Subtype.val Subtype.val_injective,
    convertedColumnBlock_image p hp hg Subtype.val Subtype.val_injective,
    quadraticCrossPhase_image p hg Subtype.val Subtype.val_injective,
    negative_active_image, positive_active_image]

end MixedCrossSeparation

namespace FirstCauchyArithmetic

abbrev O := ActualEisensteinCubic.O

def supportMobius {ι } (P : ι → Ideal O) (S)  :=
  (UniqueFactorizationMonoid.moebius (∏ i ∈ S, P i) : ℂ)

def supportConjugateSum {ι } [DecidableEq ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (B : Finset ι) (C : Finset ι → ℂ) (h : O)  :=
  ∑ S ∈ B.powerset, supportMobius P S * C S * star (finiteSquarefreeRow P hg S h)

section
variable {ι : Type*}

theorem supportMobius_sq [DecidableEq ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hprime : ∀ i, Prime (P i)) (hinj : Function.Injective P) (S) :
    supportMobius P S * supportMobius P S = 1 := by
  rw [supportMobius, prime_product_moebius P hprime hinj, ← mul_pow]
  norm_num

theorem star_supportMobius (P : ι → Ideal O) (S : Finset ι) :
    star (supportMobius P S) = supportMobius P S := by
  simp [supportMobius]

end

section

open FiniteGaussPhase MixedCrossSeparation RayFourExpansion

def supportRay {ι } (p : ι → O) (χ) (S)  :=
  rayCharacter χ (∏ i ∈ S, p i)

end

open ConcretePrimeRowBridge

section
variable {ι : Type*}

section
variable (P : ι → Ideal O) [∀ i, (P i).IsMaximal]

private theorem family_prime (i) :
    Prime (P i) := Ideal.prime_of_isPrime (NeZero.ne (P i)) inferInstance

private theorem family_prod_ne_zero (S) :
    ∏ i ∈ S, P i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (family_prime P i).ne_zero)

end

section
variable [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal] (hinj : Function.Injective P)
include hinj

theorem family_prime_dvd_product_iff (S) (i) :
    P i ∣ ∏ j ∈ S, P j ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hd⟩ := ((family_prime P i).dvd_finsetProd_iff P).mp h
    have he : P i = P j := associated_iff_eq.mp
      ((family_prime P i).associated_of_dvd (family_prime P j) hd)
    grind
  · exact Finset.dvd_prod_of_mem P

theorem family_product_injective : Function.Injective (fun S => ∏ i ∈ S, P i) := by
  intro S T h
  grind [family_prime_dvd_product_iff]

end

end

def supportIdealFamily {ι } [DecidableEq ι]
    (P : ι → Ideal O) (B : Finset ι)  :=
  B.powerset.image (fun S => ∏ i ∈ S, P i)

section
variable {ι : Type*} [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]

theorem supportIdealFamily_pos (B) :
    ∀ I ∈ supportIdealFamily P B, I ≠ ⊥ := by
  intro I hI
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hI
  exact family_prod_ne_zero P S

private theorem factor_family_product_iff (S) (Q) :
    Q ∈ UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ S, P i) ↔
      ∃ i ∈ S, Q = P i := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff (family_prod_ne_zero P S)]
  constructor
  · rintro ⟨hQ, hd⟩
    obtain ⟨i, hi, hdiv⟩ := (hQ.dvd_finsetProd_iff P).mp hd
    exact ⟨i, hi, associated_iff_eq.mp (hQ.associated_of_dvd (family_prime P i) hdiv)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨family_prime P i, Finset.dvd_prod_of_mem P hi⟩

theorem supportIdealFamily_good
    (hg : ∀ i, lambda ∉ P i) (B) :
    ∀ I ∈ supportIdealFamily P B,
      ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ Q := by
  intro I hI Q hQ
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨i, hi, rfl⟩ := (factor_family_product_iff P S Q).mp hQ
  exact hg i

end

def recoveredSupport {ι } [DecidableEq ι]
    (P : ι → Ideal O) (B : Finset ι) (I)  :=
  B.filter (fun i => P i ∣ I)

theorem supportConjugateSum_eq_conjugateIdealRowSum
    {ι } [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hinj : Function.Injective P) (hg : ∀ i, lambda ∉ P i)
    (B) (C) (h : O) :
    supportConjugateSum P hg B C h =
      conjugateIdealRowSum (supportIdealFamily P B) (supportIdealFamily_pos P B)
        (supportIdealFamily_good P hg B) (fun I => C (recoveredSupport P B I)) h := by
  let f : Ideal O → ℂ := fun I =>
    mobiusIdealColumn (fun I => C (recoveredSupport P B I)) I *
      star (idealSexticRow (supportIdealFamily P B) (supportIdealFamily_pos P B)
        (supportIdealFamily_good P hg B) I h)
  change supportConjugateSum P hg B C h =
    ∑ I ∈ B.powerset.image (fun S => ∏ i ∈ S, P i), f I
  rw [Finset.sum_image (fun S hS T hT h => family_product_injective P hinj h)]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro S hS
  have hSB := Finset.mem_powerset.mp hS
  dsimp only [f]
  rw [show idealSexticRow (supportIdealFamily P B) (supportIdealFamily_pos P B) (supportIdealFamily_good P hg B) (∏ i ∈ S, P i) h = finiteSquarefreeRow P hg S h by
      let F := supportIdealFamily P B
      let idx (i : ι) (hi : i ∈ S) : primePool F :=
        ⟨P i, mem_primePool_iff.mpr ⟨∏ j ∈ S, P j, Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hSB, rfl⟩,
          (factor_family_product_iff P S _).mpr ⟨i, hi, rfl⟩⟩⟩
      symm
      unfold idealSexticRow finiteSquarefreeRow
      apply Finset.prod_bij idx
      · intro i hi
        exact (mem_idealSupport_iff F _ (idx i hi)).mpr
          ((factor_family_product_iff P S _).mpr ⟨i, hi, rfl⟩)
      · grind
      · intro Q hQ
        have hm := (mem_idealSupport_iff F _ Q).mp hQ
        grind [factor_family_product_iff]
      grind]
  simp only [mobiusIdealColumn, supportMobius, show recoveredSupport P B (∏ i ∈ S, P i) = S by
      ext i
      simp only [recoveredSupport, Finset.mem_filter, family_prime_dvd_product_iff P hinj S i]
      grind]
