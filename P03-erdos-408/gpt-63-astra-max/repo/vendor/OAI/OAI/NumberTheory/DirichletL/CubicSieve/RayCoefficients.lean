module

public import OAI.NumberTheory.DirichletL.Poisson.QuadraticProfiles

@[expose] public noncomputable section

namespace OAI.SecondPassArithmetic
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

section

abbrev O := ActualEisensteinCubic.O

open MixedCrossSeparation (columnCoefficient columnG convertedColumnBlock quadraticCrossPhase columnPrimeCoprime columnCoefficient_cancel_false columnCoefficient_cancel_true)
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)

variable {ι : Type*} [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
  [MaximalSpans p]

section
variable (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯) (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
include hc

theorem columnCoefficient_norm_one (S : Finset ι) :
    ‖columnCoefficient p hp hcop hg S‖ = 1 := by
  rw [FirstPassCubeLabels.columnCoefficient_eq_gaussBlock, norm_mul, norm_star,
    FiniteGaussPhase.norm_angularFactor _
      <| Finset.prod_ne_zero_iff.mpr fun i _ => hp i,
    FirstPassCubeLabels.gaussBlock_norm_one p hp hcop hg hc S (fun _ => 2)
      (fun _ _ => by decide) fun _ _ => by decide, one_mul]

theorem columnCoefficient_mul_star (S : Finset ι) :
    columnCoefficient p hp hcop hg S * star (columnCoefficient p hp hcop hg S) = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj', columnCoefficient_norm_one p hp hcop hg hc S]
  norm_num

theorem convertedColumnBlock_restore
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S : Finset ι) :
    convertedColumnBlock p hp hg S false =
      star (columnCoefficient p hp hcop hg S) * columnG p hp hcop hg S ∧
    convertedColumnBlock p hp hg S true =
      columnCoefficient p hp hcop hg S * finiteSquarefreeRow (spans p) hg S (-1) *
        star (columnG p hp hcop hg S) := by
  have ha := columnCoefficient_mul_star p hp hcop hg hc S
  constructor
  · have h := congrArg (star (columnCoefficient p hp hcop hg S) * ·)
      <| columnCoefficient_cancel_false p hp hcop hg hc hpr S
    grind
  · have h := congrArg (columnCoefficient p hp hcop hg S * ·)
      <| columnCoefficient_cancel_true p hp hcop hg hc hpr S
    grind

end

section
variable (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯) (C : Finset ι → ℂ) (e k : O) (S : Finset ι)

def secondColumnMinus : ℂ :=
  columnCoefficient p hp hcop hg S * star (columnG p hp hcop hg S) * C S *
    star (finiteSquarefreeRow (spans p) hg S e) *
    finiteSquarefreeRow (spans p) hg S k

def secondColumnPlus : ℂ :=
  columnCoefficient p hp hcop hg S * finiteSquarefreeRow (spans p) hg S (-1) *
    star (columnG p hp hcop hg S) * C S *
    star (finiteSquarefreeRow (spans p) hg S e) *
    finiteSquarefreeRow (spans p) hg S k

end

theorem mobius_second_gauss_restore
    (hinj : Function.Injective <| spans p)
    (hcop : CoprimeSpans p)
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S T : Finset ι) (hd : Disjoint S T)
    (C₁ C₂ : Finset ι → ℂ) (e k : O) :
    star (supportMobius (spans p) S * C₁ S) *
      (supportMobius (spans p) T * C₂ T) *
      activeGaussRowFactor p hp hinj hg T S e k =
    quadraticCrossPhase p hg T S * star (secondColumnMinus p hp hcop hg C₁ e k S) *
      secondColumnPlus p hp hcop hg C₂ e k T := by
  have hprime (i : ι) :=
    Ideal.prime_of_isPrime (NeZero.ne ⟮p i⟯) inferInstance
  have hmS := FirstCauchyArithmetic.supportMobius_sq _ hprime hinj S
  have hmT := FirstCauchyArithmetic.supportMobius_sq _ hprime hinj T
  have hr (u : O) :
      finiteSexticRow (activePrimes (spans p) T S)
        (fun i => hg i.val) (activeExponent T S) u =
      star (finiteSquarefreeRow (spans p) hg T u) *
        finiteSquarefreeRow (spans p) hg S u := by
    have hh := finiteSquarefreeRow_pair_activeSupport (spans p) hg T S u
    simpa [Finset.disjoint_iff_inter_eq_empty.mp hd.symm, rowCoprimeMask] using hh.symm
  unfold activeGaussRowFactor
  dsimp only
  rw [FirstCauchyArithmetic.active_productGauss_eq_mobius_converted p hp hinj hg hc hpr,
    MixedCrossSeparation.activeConvertedGauss_eq_columnBlocks p hp hg hpr T S,
    Finset.sdiff_eq_self_of_disjoint hd.symm, Finset.sdiff_eq_self_of_disjoint hd,
    convertedColumnBlock_restore p hp hcop hg hc hpr S |>.1,
    convertedColumnBlock_restore p hp hcop hg hc hpr T |>.2, hr e, hr k]
  simp only [secondColumnMinus, secondColumnPlus, star_mul, star_star,
    FirstCauchyArithmetic.star_supportMobius]
  grind

end

section
open MixedCrossSeparation (columnCoefficient)
open FirstPassCubeLabels (row_union mask_union mask_mul)

section Masks
variable {ι : Type*} (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
  (hg : ∀ i, lambda ∉ P i) (S : Finset ι)

theorem mask_star_row (e : O) :
    rowCoprimeMask P S e * star (finiteSquarefreeRow P hg S e) =
      star (finiteSquarefreeRow P hg S e) := by
  by_cases h : ∃ i ∈ S, e ∈ P i
  · have hm : rowCoprimeMask P S e = 0 := by simp [rowCoprimeMask, h]
    rw [FirstPassCubeLabels.row_zero_of_mask_zero P hg S e hm]
    simp
  · simp [rowCoprimeMask, h]

theorem second_child_masked (m r c d e k v : O) :
    rowCoprimeMask P S (m * (e * r)) *
      star (finiteSquarefreeRow P hg S e) *
      finiteSquarefreeRow P hg S d * finiteSquarefreeRow P hg S k *
      finiteSquarefreeRow P hg S c ^ 4 * finiteSquarefreeRow P hg S v ^ 4 =
    rowCoprimeMask P S (m * r) *
      finiteSquarefreeRow P hg S (d * e * k) *
      finiteSquarefreeRow P hg S (c * e * v) ^ 4 := by
  have hr := finiteSquarefreeRow_second_child P hg S d e k c 1 v
  simp only [mul_one] at hr
  rw [mask_mul P hg S m <| e * r, mask_mul P hg S e r,
    mask_mul P hg S m r]
  calc
    _ = rowCoprimeMask P S m * rowCoprimeMask P S r *
      (rowCoprimeMask P S e * star (finiteSquarefreeRow P hg S e)) *
      finiteSquarefreeRow P hg S d * finiteSquarefreeRow P hg S k *
      finiteSquarefreeRow P hg S c ^ 4 * finiteSquarefreeRow P hg S v ^ 4 := by ring
    _ = _ := by
      rw [mask_star_row]
      grind

end Masks
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

section
variable (Ψ : O →* ℂ)

def secondPreColumn (m c d e k : O)
    (H : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  columnCoefficient p hp hcop hg S * Ψ (∏ i ∈ S, p i) *
    rowCoprimeMask (spans p) S m *
    finiteSquarefreeRow (spans p) hg S c ^ 4 *
    finiteSquarefreeRow (spans p) hg S d *
    star (finiteSquarefreeRow (spans p) hg S e) *
    finiteSquarefreeRow (spans p) hg S k * H S

def secondChildColumn (m f y : O)
    (H : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  columnCoefficient p hp hcop hg S * Ψ (∏ i ∈ S, p i) *
    rowCoprimeMask (spans p) S m *
    finiteSquarefreeRow (spans p) hg S f ^ 4 *
    finiteSquarefreeRow (spans p) hg S y * H S

end

theorem secondPreColumn_union
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (Ψ : O →* ℂ) (m r c d e k : O) (H : Finset ι → ℂ)
    (V N : Finset ι) (hd : Disjoint V N) :
    secondPreColumn p hp hcop hg Ψ (m * (e * r)) c d e k H (V ∪ N) =
      secondPreColumn p hp hcop hg Ψ (m * (e * r)) c d e k (fun _ => 1) V *
      secondChildColumn p hp hcop hg Ψ (m * r) (c * e * ∏ i ∈ V, p i) (d * e * k)
        (fun U => H <| V ∪ U) N := by
  have hA := FirstPassCubeLabels.columnCoefficient_union_row_four
    p hp hcop hg hpr N V hd.symm
  rw [Finset.union_comm N V] at hA
  have hrow := second_child_masked (spans p) hg N m r c d e k <| ∏ i ∈ V, p i
  simp only [secondPreColumn, secondChildColumn, hA, Finset.prod_union hd,
    map_mul, row_union _ hg V N hd, mask_union _ hg V N hd,
    mul_pow, star_mul, mul_one]
  grind

end
open FirstCauchyArithmetic (supportMobius)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

def secondCommonWeight (Ψ₁ Ψ₂ : O →* ℂ) (m r c d e k₁ k₂ : O) (V : Finset ι) : ℂ :=
  supportMobius (spans p) V *
    star (secondPreColumn p hp hcop hg Ψ₁ (m * (e * r)) c d e k₁ (fun _ => 1) V) *
      secondPreColumn p hp hcop hg Ψ₂ (m * (e * r)) c d e k₂ (fun _ => 1) V

def secondChildSum (F V : Finset ι) (Ψ : O →* ℂ)
    (m r c d e k : O) (H : Finset ι → ℂ) : ℂ :=
  ∑ N ∈ (F \ V).powerset,
    secondChildColumn p hp hcop hg Ψ (m * r) (c * e * ∏ i ∈ V, p i) (d * e * k)
      (fun U => H <| V ∪ U) N

end OAI.SecondPassArithmetic

namespace OAI
open scoped Topology Classical
open ActualEisensteinCubic
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace SecondPassArithmetic

section
open MixedCrossSeparation (columnG columnPrimeCoprime quadraticCrossPhase)
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)
open RayFourExpansion (RayCharacter rayCharacter gCoeff crossCoeff)

section
variable (χ : RayCharacter)

def rayMonoid : O →* ℂ where
  toFun := rayCharacter χ
  map_one' := by simp [rayCharacter]
  map_mul' := RayFourExpansion.rayCharacter_mul χ

def conjugateRayMonoid : O →* ℂ :=
  starRingEnd ℂ |>.toMonoidHom.comp <| rayMonoid χ

@[simp] theorem rayMonoid_apply (a : O) :
    rayMonoid χ a = rayCharacter χ a := rfl

@[simp] theorem conjugateRayMonoid_apply (a : O) :
    conjugateRayMonoid χ a = star (rayCharacter χ a) := rfl

end
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

theorem columnG_eq_ray_sum
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S : Finset ι) :
    columnG p hp hcop hg S = ∑ χ : RayCharacter, gCoeff χ * rayCharacter χ (∏ i ∈ S, p i) := by
  simpa only [columnG, Finset.prod_coe_sort] using (RayFourExpansion.canonicalProductG_character_expansion
    (fun i : S => p i.val) (fun i => hp i.val) (columnPrimeCoprime p hcop S)
    (fun i => hg i.val) (fun i => hc i.val) fun i => hpr i.val)

def secondInputCoefficient (Ψ : O →* ℂ) (m c d : O)
    (H : Finset ι → ℂ) (S : Finset ι) : ℂ :=
  Ψ (∏ i ∈ S, p i) * rowCoprimeMask (spans p) S m *
    finiteSquarefreeRow (spans p) hg S c ^ 4 *
    finiteSquarefreeRow (spans p) hg S d * H S

section
variable (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2) (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
  (Ψ : O →* ℂ) (m c d e k : O) (H : Finset ι → ℂ) (S : Finset ι)
include hc hpr

theorem secondColumnMinus_ray_expansion :
    secondColumnMinus p hp hcop hg (secondInputCoefficient p hg Ψ m c d H) e k S =
      ∑ χ : RayCharacter, star (gCoeff χ) *
        secondPreColumn p hp hcop hg (conjugateRayMonoid χ * Ψ) m c d e k H S := by
  simp only [secondColumnMinus, columnG_eq_ray_sum p hp hcop hg hc hpr,
    star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp only [secondPreColumn, secondInputCoefficient, MonoidHom.mul_apply, conjugateRayMonoid_apply]
  ring

theorem secondColumnPlus_ray_expansion :
    secondColumnPlus p hp hcop hg (secondInputCoefficient p hg Ψ m c d H) e k S =
      ∑ χ : RayCharacter, star (gCoeff χ) *
        secondPreColumn p hp hcop hg (conjugateRayMonoid χ * Ψ) m c d e (-k) H S := by
  have hk : finiteSquarefreeRow (spans p) hg S (-k) =
      finiteSquarefreeRow (spans p) hg S (-1) *
        finiteSquarefreeRow (spans p) hg S k := by
    simpa only [neg_one_mul] using finiteSquarefreeRow_mul (spans p) hg S (-1) k
  simp only [secondColumnPlus, columnG_eq_ray_sum p hp hcop hg hc hpr,
    star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp only [secondPreColumn, secondInputCoefficient, MonoidHom.mul_apply, conjugateRayMonoid_apply, hk]
  ring

end

theorem second_gauss_ray_expansion
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (Ψ₁ Ψ₂ : O →* ℂ) (m c d e k : O) (H₁ H₂ : Finset ι → ℂ)
    (S T : Finset ι) (hd : Disjoint S T) :
    star (supportMobius (spans p) S * secondInputCoefficient p hg Ψ₁ m c d H₁ S) *
      (supportMobius (spans p) T * secondInputCoefficient p hg Ψ₂ m c d H₂ T) *
      activeGaussRowFactor p hp hinj hg T S e k =
    ∑ b : RayCharacter, ∑ a : RayCharacter, ∑ χ : RayCharacter, ∑ η : RayCharacter,
      crossCoeff χ η * gCoeff a * star (gCoeff b) *
        star (secondPreColumn p hp hcop hg
          (conjugateRayMonoid η * (conjugateRayMonoid a * Ψ₁)) m c d e k H₁ S) *
        secondPreColumn p hp hcop hg
          (rayMonoid χ * (conjugateRayMonoid b * Ψ₂)) m c d e (-k) H₂ T := by
  rw [mobius_second_gauss_restore p hp hinj hcop hg hc hpr S T hd,
    secondColumnMinus_ray_expansion p hp hcop hg hc hpr,
    secondColumnPlus_ray_expansion p hp hcop hg hc hpr,
    RayFourExpansion.quadraticCrossPhase_character_expansion p hp hcop hg hc T S hd.symm]
  simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro χ hχ
  apply Finset.sum_congr rfl
  intro η hη
  simp only [secondPreColumn, MonoidHom.mul_apply, conjugateRayMonoid_apply,
    rayMonoid_apply, star_mul, star_star]
  ring

end

section
open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)
open RayFourExpansion (RayCharacter gCoeff crossCoeff)

abbrev SecondRayIndex := (RayCharacter × RayCharacter) × RayCharacter × RayCharacter

def secondRayCoefficient (r : SecondRayIndex) : ℂ :=
  crossCoeff r.2.1 r.2.2 * gCoeff r.1.2 * star (gCoeff r.1.1)

section
variable (Ψ : O →* ℂ) (r : SecondRayIndex)

def secondRayMinus : O →* ℂ :=
  conjugateRayMonoid r.2.2 * (conjugateRayMonoid r.1.2 * Ψ)

def secondRayPlus : O →* ℂ :=
  rayMonoid r.2.1 * (conjugateRayMonoid r.1.1 * Ψ)

end
variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, lambda ∉ ⟮p i⟯)

def secondTotalWeight (Ψ₁ Ψ₂ : O →* ℂ) (m r c d e k : O)
    (z : SecondRayIndex × Finset ι) : ℂ :=
  secondRayCoefficient z.1 *
    secondCommonWeight p hp hcop hg (secondRayMinus Ψ₁ z.1) (secondRayPlus Ψ₂ z.1)
      m r c d e k (-k) z.2

end

end SecondPassArithmetic

namespace CubicJacobiGlobal
open CubicRamified

theorem symbol_ne_zero_of_isCoprime (x a : O) (ha : lambda ^ 2 ∣ a-1)
    (hcop : IsCoprime x a) : symbol x a ≠ 0 := by
  classical
  have ha0 := primary_ne_zero a ha
  have hI0 : (⟮a⟯ : Ideal O) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha0
  rw [symbol, idealSymbol, ite_eq_right hI0]
  apply Multiset.prod_ne_zero
  intro hzero
  obtain ⟨P,hP,hzero⟩ := Multiset.mem_map.mp hzero
  have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let : P.IsMaximal := Ideal.isPrime_of_prime hprime |>.isMaximal hprime.ne_zero
  have hle := Ideal.mem_normalizedFactors_iff hI0 |>.mp hP |>.2
  have haP : a ∈ P := hle <| Ideal.subset_span <| by simp
  have hg := primary_maximal_divisor_good a ha P haP
  have hxP : x ∉ P := by
    intro hxP
    obtain ⟨r,s,hrs⟩ := hcop
    have hmem := P.add_mem (P.mul_mem_left r hxP) <| P.mul_mem_left s haP
    rw [hrs] at hmem
    exact Ideal.IsMaximal.ne_top (inferInstance : P.IsMaximal)
      <| Ideal.eq_top_iff_one P |>.mpr hmem
  rw [primeValue_eq P hg] at hzero
  exact cubicValue_ne_zero P hg x hxP hzero

theorem primary_mul (a b : O) (ha : lambda ^ 2 ∣ a-1) (hb : lambda ^ 2 ∣ b-1) :
    lambda ^ 2 ∣ a*b-1 := by
  convert (dvd_add (dvd_mul_of_dvd_left ha b) hb) using 1 ; ring

theorem primary_add_multiple_three (a c t : O) (ha : lambda ^ 2 ∣ a-1) :
    lambda ^ 2 ∣ a+3*t*c-1 := by
  convert (dvd_add ha <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_left lambda_sq_dvd_three t) c) using 1 ; ring

theorem kubota_mul_of_isCoprime (a b c d e g : O)
    (hdet : a*d-b*c=1) (ha : lambda ^ 2 ∣ a-1) (he : lambda ^ 2 ∣ e-1)
    (hb : (3 : O) ∣ b) (hg : (3 : O) ∣ g) (hag : IsCoprime a g) :
    symbol (c*e+d*g) (a*e+b*g) = symbol c a * symbol g e := by
  let productA := a*e+b*g
  let productC := c*e+d*g
  have hA : lambda ^ 2 ∣ productA-1 := by
    convert (dvd_add (primary_mul a e ha he)
      <| dvd_mul_of_dvd_left (lambda_sq_dvd_three.trans hb) g) using 1 ; dsimp [productA] ; ring
  have hrelation : a*productC-c*productA=g := by
    dsimp [productA,productC]
    linear_combination g*hdet
  have hcop : IsCoprime a productA := by
    obtain ⟨r,s,hrs⟩ := hag
    refine ⟨r+s*productC,-s*c,?_⟩
    linear_combination hrs + s*hrelation
  have hnonzero := symbol_ne_zero_of_isCoprime a productA hA hcop
  have h1 : symbol a productA * symbol productC productA = symbol g productA := by
    rw [← symbol_mul_numerator _ _ productA hA]
    exact symbol_congr ⟨c, by linear_combination hrelation⟩
  have h2 : symbol a productA * symbol c a = symbol g a := by
    rw [symbol_reciprocity a productA (primary_ne_zero a ha) (primary_ne_zero productA hA) ha hA,
      ← symbol_mul_numerator _ _ a ha]
    exact Eq.trans (by
        apply symbol_congr
        refine ⟨productC,?_⟩
        linear_combination -hrelation)
      <| symbol_neg_numerator g a ha
  have h3 : symbol g productA = symbol g a * symbol g e := by
    rw [← symbol_mul_denominator]
    apply symbol_denominator_congr g productA (a*e) hA <| primary_mul a e ha he
    · obtain ⟨b0,hb0⟩ := hb
      obtain ⟨g0,hg0⟩ := hg
      refine ⟨b0*g0,?_⟩
      dsimp [productA]
      rw [hb0,hg0]
      ring
    · exact ⟨b,by ring⟩
  apply mul_left_cancel₀ hnonzero
  rw [h1,h3,← h2]
  ring

lemma three_dvd_primary_sub_one (a : O) (ha : lambda ^ 2 ∣ a-1) : (3 : O) ∣ a-1 := by
  obtain ⟨A,B,rfl⟩ := exists_primaryCoord a ha
  rw [primaryCoord_eq]
  exact ⟨(A : O)+(B : O)*omega,by ring⟩

theorem exists_coprime_three_shift (a c g : O)
    (ha : lambda ^ 2 ∣ a-1) (hac : IsCoprime a c) (hg0 : g ≠ 0) :
    ∃ t : O, IsCoprime (a+3*t*c) g := by
  classical
  let : StrongNormalizationMonoid O := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := UniqueFactorizationMonoid.normalizedFactors g |>.filter (¬· ∣ a)
  refine ⟨s.prod, ?_⟩
  apply IsCoprime.symm
  apply isCoprime_of_prime_dvd <| by simp_all
  intro p hp hpg hpnew
  by_cases hpa : p ∣ a
  · have hp3 : ¬p ∣ (3 : O) := by
      intro h3
      have hsub : p ∣ a-1 := h3.trans <| three_dvd_primary_sub_one a ha
      exact hp.not_dvd_one <| by
        convert dvd_sub hpa hsub using 1 ; ring
    have hpc : ¬p ∣ c := fun hpc => hp.not_isUnit <| hac.isUnit_of_dvd' hpa hpc
    have hps : ¬p ∣ s.prod := by
      intro hdiv
      obtain ⟨q,hqs,hpq⟩ := hp.exists_mem_multiset_dvd hdiv
      have hqs' : q ∈ UniqueFactorizationMonoid.normalizedFactors g ∧ ¬q ∣ a :=
        Multiset.mem_filter.mp hqs
      have hqprime := UniqueFactorizationMonoid.prime_of_normalized_factor q hqs'.1
      exact hqs'.2 <| hp.associated_of_dvd hqprime hpq |>.dvd'.trans hpa
    have hpterm : p ∣ 3*s.prod*c := by
      convert dvd_sub hpnew hpa using 1 ; ring
    rcases hp.dvd_or_dvd hpterm with hleft | hright
    · rcases hp.dvd_or_dvd hleft with h3 | hs
      · exact hp3 h3
      · exact hps hs
    · exact hpc hright
  · obtain ⟨q,hq,hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hg0 hp.irreducible hpg
    have hqs : q ∈ s := Multiset.mem_filter.mpr ⟨hq,(fun hqa => hpa <| hpq.dvd.trans hqa)⟩
    have hps := hpq.dvd.trans <| Multiset.dvd_prod hqs
    have hpa' : p ∣ a := by
      convert dvd_sub hpnew <| dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hps 3) c using 1 ; ring
    exact hpa hpa'

lemma symbol_three_shift (c a t : O) (ha : lambda ^ 2 ∣ a-1) (hc : (3 : O) ∣ c) :
    symbol c (a+3*t*c) = symbol c a := by
  apply symbol_denominator_congr c (a+3*t*c) a (primary_add_multiple_three a c t ha) ha
  · obtain ⟨c0,hc0⟩ := hc
    refine ⟨t*c0,?_⟩
    rw [hc0]
    ring
  simp

theorem kubota_mul (a b c d e f g h : O)
    (hdet : a*d-b*c=1) (hdet' : e*h-f*g=1)
    (ha : lambda ^ 2 ∣ a-1) (he : lambda ^ 2 ∣ e-1)
    (hb : (3 : O) ∣ b) (hc : (3 : O) ∣ c) (hg : (3 : O) ∣ g) :
    symbol (c*e+d*g) (a*e+b*g) = symbol c a * symbol g e := by
  by_cases hg0 : g = 0
  · have he1 := A3_primary_unit_eq_one e (IsUnit.of_mul_eq_one h <| by simpa only [hg0,mul_zero,sub_zero] using hdet') he
    simp [*]
  obtain ⟨t,ht⟩ := exists_coprime_three_shift a c g ha (by
    refine ⟨d,-b,?_⟩
    linear_combination hdet) hg0
  have hdetShift : (a+3*t*c)*d-(b+3*t*d)*c=1 := by linear_combination hdet
  have hcalc := kubota_mul_of_isCoprime (a+3*t*c) (b+3*t*d) c d e g
    hdetShift (primary_add_multiple_three a c t ha) he (dvd_add hb <| dvd_mul_of_dvd_left (dvd_mul_right 3 t) d) hg ht
  have hC :=
    dvd_add (dvd_mul_of_dvd_left hc e) <| dvd_mul_of_dvd_right hg d
  calc
    _ =
        symbol (c*e+d*g) (a*e+b*g+3*t*(c*e+d*g)) :=
      symbol_three_shift _ _ _ (by
        have hh := dvd_add (primary_mul a e ha he)
          <| dvd_mul_of_dvd_left (lambda_sq_dvd_three.trans hb) g
        convert hh using 1 ; ring) hC |>.symm
    _ = symbol c (a+3*t*c) * symbol g e := by
      convert hcalc using 1 ; congr 1 ; ring
    _ = _ := by rw [symbol_three_shift c a t ha hc]

end CubicJacobiGlobal
open scoped MatrixGroups

namespace CubicJacobiGlobal
open CubicRamified

theorem symbol_cube_of_isCoprime (x a : O) (ha : lambda ^ 2 ∣ a-1)
    (hcop : IsCoprime x a) : symbol x a ^ 3 = 1 := by
  classical
  have hI0 : (⟮a⟯ : Ideal O) ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr <| primary_ne_zero a ha
  rw [symbol, idealSymbol, ite_eq_right hI0, ← Multiset.prod_map_pow]
  apply Multiset.prod_eq_one
  intro y hy
  obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hy
  have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let : P.IsMaximal := Ideal.isPrime_of_prime hprime |>.isMaximal hprime.ne_zero
  have hle := Ideal.mem_normalizedFactors_iff hI0 |>.mp hP |>.2
  have haP : a ∈ P := hle <| Ideal.subset_span <| by simp
  have hg := primary_maximal_divisor_good a ha P haP
  have hxP : x ∉ P := by
    intro hxP
    obtain ⟨r,t,hrt⟩ := hcop
    have hmem := P.add_mem (P.mul_mem_left r hxP) <| P.mul_mem_left t haP
    rw [hrt] at hmem
    exact Ideal.IsMaximal.ne_top (inferInstance : P.IsMaximal)
      <| Ideal.eq_top_iff_one P |>.mpr hmem
  rw [primeValue_eq P hg]
  exact cubicValue_cube P hg x hxP

end CubicJacobiGlobal

namespace CubicKubota

abbrev O := ActualEisensteinCubic.O

open CubicJacobiGlobal CubicRamified

def levelThree : Subgroup (SL(2, O)) :=
  Matrix.SpecialLinearGroup.map (n := Fin 2)
    (Ideal.Quotient.mk ⟮(3 : O)⟯) |>.ker

section
variable (M : levelThree)

lemma levelThree_entry (i j : Fin 2) :
    (3 : O) ∣ (M : SL(2,O)) i j - (if i=j then 1 else 0) := by
  have h := congrArg (· i j) M.property
  change Ideal.Quotient.mk ⟮(3 : O)⟯ ((M : SL(2,O)) i j) =
    (1 : Matrix (Fin 2) (Fin 2) (O ⧸ ⟮(3 : O)⟯)) i j at h
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.mp
  simpa only [Matrix.one_apply, apply_ite, map_one, map_zero] using h

lemma levelThree_primary :
    lambda ^ 2 ∣ (M : SL(2,O)) 0 0 - 1 := lambda_sq_dvd_three.trans <| levelThree_entry M 0 0

lemma levelThree_upper : (3 : O) ∣ (M : SL(2,O)) 0 1 := by
  simpa using levelThree_entry M 0 1

lemma levelThree_lower : (3 : O) ∣ (M : SL(2,O)) 1 0 := by
  simpa using levelThree_entry M 1 0

def value : O :=
  symbol ((M : SL(2,O)) 1 0) <| (M : SL(2,O)) 0 0

end

theorem value_mul (M N : levelThree) : value (M*N) = value M * value N := by
  have hM : (M : SL(2,O)) 0 0 * (M : SL(2,O)) 1 1 -
      (M : SL(2,O)) 0 1 * (M : SL(2,O)) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (M : SL(2,O)).property
  have hh := kubota_mul ((M : SL(2,O)) 0 0) ((M : SL(2,O)) 0 1)
    ((M : SL(2,O)) 1 0) ((M : SL(2,O)) 1 1)
    ((N : SL(2,O)) 0 0) ((N : SL(2,O)) 0 1)
    ((N : SL(2,O)) 1 0) ((N : SL(2,O)) 1 1) hM (by
      simpa only [Matrix.det_fin_two] using (N : SL(2,O)).property)
    (levelThree_primary M) (levelThree_primary N)
    (levelThree_upper M) (levelThree_lower M) <| levelThree_lower N
  change symbol (((M : SL(2,O)) * (N : SL(2,O))) 1 0)
    (((M : SL(2,O)) * (N : SL(2,O))) 0 0) = _
  simpa only [value, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using hh

@[simp] theorem value_one : value 1 = 1 := by
  exact symbol_one 0

def character : levelThree →* O where
  toFun := value
  map_one' := value_one
  map_mul' := value_mul

theorem value_zero_lower_left (M : levelThree) (hc : (M : SL(2,O)) 1 0 = 0) :
    value M = 1 := by
  have ha := A3_primary_unit_eq_one _ (IsUnit.of_mul_eq_one _ <| by
    have hd := (M : SL(2,O)).property
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using hd) <| levelThree_primary M
  simp only [value, hc, ha, symbol_one]

theorem value_cube (M : levelThree) : value M ^ 3 = 1 := by
  apply symbol_cube_of_isCoprime _ _ <| levelThree_primary M
  have hd : (M : SL(2,O)) 0 0 * (M : SL(2,O)) 1 1 -
      (M : SL(2,O)) 0 1 * (M : SL(2,O)) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (M : SL(2,O)).property
  refine ⟨-(M : SL(2,O)) 0 1, (M : SL(2,O)) 1 1, ?_⟩
  linear_combination hd

def complexCharacter : levelThree →* ℂ :=
  ConcreteTraceCRT.eisEmbedding.toMonoidHom.comp character

theorem complexCharacter_cube (M : levelThree) : complexCharacter M ^ 3 = 1 := by
  change ConcreteTraceCRT.eisEmbedding (value M) ^ 3 = 1
  rw [← map_pow, value_cube, map_one]

theorem norm_complexCharacter (M : levelThree) : ‖complexCharacter M‖ = 1 := by
  apply pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0) |>.mp
  simpa only [norm_pow, norm_one] using congrArg norm <| complexCharacter_cube M

end CubicKubota

end OAI
