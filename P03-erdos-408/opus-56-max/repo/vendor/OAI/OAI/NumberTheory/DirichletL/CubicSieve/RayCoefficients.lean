module

public import OAI.NumberTheory.DirichletL.CubicSieve.FirstPassage

@[expose] public noncomputable section

namespace OAI

open MulChar AddChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding Ideal NumberField RingOfIntegers Set

open scoped Classical

namespace SecondPassArithmetic

section

open MixedCrossSeparation (columnG columnPrimeCoprime)

open FirstCauchyArithmetic (supportMobius activeGaussRowFactor)

open RayFourExpansion (RayCharacter rayCharacter gCoeff crossCoeff)

section
variable (χ : RayCharacter)

def rayMonoid : O →* ℂ where
  toFun := rayCharacter χ
  map_one' := by simp [rayCharacter]
  map_mul' := RayFourExpansion.rayCharacter_mul χ

def conjugateRayMonoid : O →* ℂ :=
  (starRingEnd ℂ).toMonoidHom.comp (rayMonoid χ)

section
variable (a : O)

@[simp] theorem rayMonoid_apply :
    rayMonoid χ a = rayCharacter χ a := rfl

@[simp] theorem conjugateRayMonoid_apply :
    conjugateRayMonoid χ a = star (rayCharacter χ a) := rfl

end

end

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, lambda ∉ Ideal.span {p i})

theorem columnG_eq_ray_sum
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (S) :
    columnG p hp hcop hg S = ∑ χ : RayCharacter, gCoeff χ * rayCharacter χ (∏ i ∈ S, p i) := by
  have h := RayFourExpansion.canonicalProductG_character_expansion
    (fun i : S => p i.val) (fun i => hp i.val) (columnPrimeCoprime p hcop S)
    (fun i => hg i.val) (fun i => hc i.val) (fun i => hpr i.val)
  simpa only [columnG, Finset.prod_coe_sort] using h

def secondInputCoefficient (Ψ : O →* ℂ) (m c d : O)
    (H : Finset ι → ℂ) (S)  :=
  Ψ (∏ i ∈ S, p i) * rowCoprimeMask (fun i => Ideal.span {p i}) S m *
    finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S c ^ 4 *
    finiteSquarefreeRow (fun i => Ideal.span {p i}) hg S d * H S

section
variable (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2) (hpr : ∀ i, lambda ^ 2 ∣ p i - 1) (Ψ : O →* ℂ) (m c d e k : O) (H : Finset ι → ℂ) (S : Finset ι)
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
  simp only [secondColumnPlus, columnG_eq_ray_sum p hp hcop hg hc hpr,
    star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ hχ
  simp only [secondPreColumn, secondInputCoefficient, MonoidHom.mul_apply, conjugateRayMonoid_apply, by simpa  using finiteSquarefreeRow_mul (fun i => Ideal.span {p i}) hg S (-1) k]
  ring

end

theorem second_gauss_ray_expansion
    (hinj : Function.Injective (fun i => Ideal.span {p i}))
    (hc : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hpr : ∀ i, lambda ^ 2 ∣ p i - 1)
    (Ψ₁ Ψ₂) (m c d e k : O) (H₁ H₂)
    (S T) (hd : Disjoint S T) :
    star (supportMobius (fun i => Ideal.span {p i}) S * secondInputCoefficient p hg Ψ₁ m c d H₁ S) *
      (supportMobius (fun i => Ideal.span {p i}) T * secondInputCoefficient p hg Ψ₂ m c d H₂ T) *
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

open RayFourExpansion (RayCharacter gCoeff crossCoeff)

abbrev SecondRayIndex := (RayCharacter × RayCharacter) × RayCharacter × RayCharacter

def secondRayCoefficient (r : SecondRayIndex)  :=
  crossCoeff r.2.1 r.2.2 * gCoeff r.1.2 * star (gCoeff r.1.1)

section
variable (Ψ : O →* ℂ) (r : SecondRayIndex)

def secondRayMinus  :=
  conjugateRayMonoid r.2.2 * (conjugateRayMonoid r.1.2 * Ψ)

def secondRayPlus  :=
  rayMonoid r.2.1 * (conjugateRayMonoid r.1.1 * Ψ)

end

variable {ι : Type*} [DecidableEq ι]
  (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
  (hg : ∀ i, lambda ∉ Ideal.span {p i})

def secondTotalWeight (Ψ₁ Ψ₂) (m r c d e k)
    (z : SecondRayIndex × Finset ι)  :=
  secondRayCoefficient z.1 *
    secondCommonWeight p hp hcop hg (secondRayMinus Ψ₁ z.1) (secondRayPlus Ψ₂ z.1)
      m r c d e k (-k) z.2

end

end SecondPassArithmetic

namespace CubicJacobiGlobal

open CompletedGauss CubicRamified

theorem symbol_ne_zero_of_isCoprime (x a : O) (ha : lambda ^ 2 ∣ a-1)
    (hcop : IsCoprime x a) : symbol x a ≠ 0 := by
  classical
  have ha0 := primary_ne_zero a ha
  have hI0 : Ideal.span {a} ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr ha0
  rw [symbol, idealSymbol, ite_eq_right hI0]
  apply Multiset.prod_ne_zero
  intro hzero
  obtain ⟨P,hP,hzero⟩ := Multiset.mem_map.mp hzero
  have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let : P.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
  have hle := ((Ideal.mem_normalizedFactors_iff hI0).mp hP).2
  have haP : a ∈ P := hle (Ideal.subset_span (by simp))
  have hg := primary_maximal_divisor_good a ha P haP
  rw [primeValue_eq P hg] at hzero
  exact cubicValue_ne_zero P hg x (by
      intro hxP
      obtain ⟨r,s,hrs⟩ := hcop
      have hmem := P.add_mem (P.mul_mem_left r hxP) (P.mul_mem_left s haP)
      rw [hrs] at hmem
      exact (Ideal.IsMaximal.ne_top inferInstance)
        ((Ideal.eq_top_iff_one P).mpr hmem)) hzero

section
variable (a : O)

theorem primary_mul (b : O) (ha : lambda ^ 2 ∣ a-1) (hb : lambda ^ 2 ∣ b-1) :
    lambda ^ 2 ∣ a*b-1 := by
  convert dvd_add (dvd_mul_of_dvd_left ha b) hb using 1 ; ring

theorem primary_add_multiple_three (c t : O) (ha : lambda ^ 2 ∣ a-1) :
    lambda ^ 2 ∣ a+3*t*c -1 := by
  convert dvd_add ha (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left lambda_sq_dvd_three t) c) using 1 ; ring

theorem kubota_mul_of_isCoprime (b c d e g : O)
    (hdet : a*d-b*c=1) (ha : lambda ^ 2 ∣ a-1) (he : lambda ^ 2 ∣ e-1)
    (hb : 3 ∣ b) (hg : 3 ∣ g) (hag : IsCoprime a g) :
    symbol (c*e+d*g) (a*e+b*g) = symbol c a * symbol g e := by
  let productA := a*e+b*g
  let productC := c*e+d*g
  have hA : lambda ^ 2 ∣ productA-1 := by
    have h := dvd_add (primary_mul a e ha he)
      (dvd_mul_of_dvd_left (lambda_sq_dvd_three.trans hb) g)
    grind
  have hrelation : a*productC-c*productA=g := by
    grind
  have hnonzero := symbol_ne_zero_of_isCoprime a productA hA (by
      obtain ⟨r,s,hrs⟩ := hag
      refine ⟨r+s*productC,-s*c,?_⟩
      grind)
  have h1 : symbol a productA * symbol productC productA = symbol g productA := by
    rw [← symbol_mul_numerator _ _ productA hA]
    exact symbol_congr ⟨c, by linear_combination hrelation⟩
  have h2 : symbol a productA * symbol c a = symbol g a := by
    rw [symbol_reciprocity a productA (primary_ne_zero a ha) (primary_ne_zero productA hA) ha hA,
      ← symbol_mul_numerator _ _ a ha]
    calc
      _ = _ := by
        apply symbol_congr
        refine ⟨productC,?_⟩
        linear_combination -hrelation
      _ = _ := symbol_neg_numerator g a ha
  have h3 : symbol g productA = symbol g a * symbol g e := by
    rw [← symbol_mul_denominator]
    apply symbol_denominator_congr g productA (a*e) hA (primary_mul a e ha he)
    · obtain ⟨b0,hb0⟩ := hb
      obtain ⟨g0,hg0⟩ := hg
      refine ⟨b0*g0,?_⟩
      grind
    · exact ⟨b,by ring⟩
  apply mul_left_cancel₀ hnonzero
  grind

lemma three_dvd_primary_sub_one (ha : lambda ^ 2 ∣ a-1) : 3 ∣ a-1 := by
  obtain ⟨A,B,rfl⟩ := exists_primaryCoord a ha
  rw [primaryCoord_eq]
  exact ⟨A+B*omega,by ring⟩

theorem exists_coprime_three_shift (c g)
    (ha : lambda ^ 2 ∣ a-1) (hac : IsCoprime a c) (hg0 : g ≠ 0) :
    ∃ t, IsCoprime (a+3*t*c) g := by
  classical
  let : StrongNormalizationMonoid O := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := (UniqueFactorizationMonoid.normalizedFactors g).filter (fun p => ¬p ∣ a)
  refine ⟨s.prod, ?_⟩
  apply IsCoprime.symm
  apply isCoprime_of_prime_dvd (by grind)
  intro p hp hpg hpnew
  by_cases hpa : p ∣ a
  · have hpc : ¬p ∣ c := by
      intro hpc
      exact hp.not_isUnit (hac.isUnit_of_dvd' hpa hpc)
    have hps : ¬p ∣ s.prod := by
      intro hdiv
      obtain ⟨q,hqs,hpq⟩ := hp.exists_mem_multiset_dvd hdiv
      have hqs' := Multiset.mem_filter.mp hqs
      exact hqs'.2 (((hp.associated_of_dvd (UniqueFactorizationMonoid.prime_of_normalized_factor q hqs'.1) hpq).dvd').trans hpa)
    rcases hp.dvd_or_dvd (show p ∣ 3*s.prod*c by
        convert dvd_sub hpnew hpa using 1
        ring) with hleft | hright
    · rcases hp.dvd_or_dvd hleft with h3 | hs
      · exact (show ¬p ∣ 3 by
          intro h3
          exact hp.not_dvd_one (by
              convert dvd_sub hpa (h3.trans (three_dvd_primary_sub_one a ha)) using 1
              ring)) h3
      grind
    grind
  · obtain ⟨q,hq,hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hg0 hp.irreducible hpg
    exact hpa (by
        convert dvd_sub hpnew (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show p ∣ s.prod from hpq.dvd.trans (Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hq,fun hqa => hpa (hpq.dvd.trans hqa)⟩))) 3) c) using 1
        ring)

end

lemma symbol_three_shift (c a t : O) (ha : lambda ^ 2 ∣ a-1) (hc : 3 ∣ c) :
    symbol c (a+3*t*c) = symbol c a := by
  apply symbol_denominator_congr c (a+3*t*c) a (primary_add_multiple_three a c t ha) ha
  · obtain ⟨c0,hc0⟩ := hc
    refine ⟨t*c0,?_⟩
    grind
  simp

theorem kubota_mul (a b c d e f g h : O)
    (hdet : a*d-b*c=1) (hdet' : e*h-f*g=1)
    (ha : lambda ^ 2 ∣ a-1) (he : lambda ^ 2 ∣ e-1)
    (hb : 3 ∣ b) (hc : 3 ∣ c) (hg : 3 ∣ g) :
    symbol (c*e+d*g) (a*e+b*g) = symbol c a * symbol g e := by
  by_cases hg0 : g = 0
  · simp only [hg0,show e=1 from A3_primary_unit_eq_one e (IsUnit.of_mul_eq_one h (by grind)) he,mul_one,mul_zero,add_zero,symbol_one]
  obtain ⟨t,ht⟩ := exists_coprime_three_shift a c g ha (by
      refine ⟨d,-b,?_⟩
      linear_combination hdet) hg0
  have hcalc := kubota_mul_of_isCoprime _ _ c d e g
    (by linear_combination hdet) (primary_add_multiple_three a c t ha) he (dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_right 3 t) d)) hg ht
  have hA : lambda ^ 2 ∣ a*e+b*g -1 := by
    have hh := dvd_add (primary_mul a e ha he)
      (dvd_mul_of_dvd_left (lambda_sq_dvd_three.trans hb) g)
    grind
  calc
    _ =
        symbol (c*e+d*g) (a*e+b*g +3*t*(c*e+d*g)) :=
      (symbol_three_shift _ _ _ hA (dvd_add (dvd_mul_of_dvd_left hc e) (dvd_mul_of_dvd_right hg d))).symm
    _ = symbol c (a+3*t*c) * symbol g e := by
      grind
    _ = _ := by rw [symbol_three_shift c a t ha hc]

end CubicJacobiGlobal

open scoped MatrixGroups

namespace CubicJacobiGlobal

open CubicRamified

theorem symbol_cube_of_isCoprime (x a : O) (ha : lambda ^ 2 ∣ a-1)
    (hcop : IsCoprime x a) : symbol x a ^ 3 = 1 := by
  classical
  have hI0 : Ideal.span {a} ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr (primary_ne_zero a ha)
  rw [symbol, idealSymbol, ite_eq_right hI0, ← Multiset.prod_map_pow]
  apply Multiset.prod_eq_one
  intro y hy
  obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp hy
  have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  let : P.IsMaximal := (Ideal.isPrime_of_prime hprime).isMaximal hprime.ne_zero
  have hle := ((Ideal.mem_normalizedFactors_iff hI0).mp hP).2
  have haP : a ∈ P := hle (Ideal.subset_span (by simp))
  have hg := primary_maximal_divisor_good a ha P haP
  rw [primeValue_eq P hg]
  exact cubicValue_cube P hg x (by
      intro hxP
      obtain ⟨r,t,hrt⟩ := hcop
      have hmem := P.add_mem (P.mul_mem_left r hxP) (P.mul_mem_left t haP)
      rw [hrt] at hmem
      exact (Ideal.IsMaximal.ne_top inferInstance)
        ((Ideal.eq_top_iff_one P).mpr hmem))

end CubicJacobiGlobal

namespace CubicKubota

abbrev O := ActualEisensteinCubic.O

open CubicJacobiGlobal CubicRamified

def levelThree  :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2)
    (Ideal.Quotient.mk (Ideal.span {(3 : O)}))).ker

section
variable (M : levelThree)

lemma levelThree_entry (i j) :
    3 ∣ (M : SL(2,O)) i j - if i=j then 1 else 0 := by
  have hm : Matrix.SpecialLinearGroup.map (n := Fin 2)
      (Ideal.Quotient.mk (Ideal.span {(3 : O)})) (M : SL(2,O)) = 1 := M.property
  have h := congrArg (fun N : SL(2, O ⧸ Ideal.span {(3 : O)}) => N i j) hm
  change (Ideal.Quotient.mk (Ideal.span {(3 : O)})) ((M : SL(2,O)) i j) =
    (1 : Matrix (Fin 2) (Fin 2) (O ⧸ Ideal.span {(3 : O)})) i j at h
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  simpa only [Matrix.one_apply, apply_ite, map_one, map_zero] using h

lemma levelThree_primary :
    lambda ^ 2 ∣ (M : SL(2,O)) 0 0 - 1 := lambda_sq_dvd_three.trans (by simpa using levelThree_entry M 0 0)

lemma levelThree_upper : 3 ∣ (M : SL(2,O)) 0 1 := by
  simpa using levelThree_entry M 0 1

lemma levelThree_lower : 3 ∣ (M : SL(2,O)) 1 0 := by
  simpa using levelThree_entry M 1 0

def value : O :=
  symbol ((M : SL(2,O)) 1 0) ((M : SL(2,O)) 0 0)

theorem value_mul (N) : value (M*N) = value M * value N := by
  have hM : (M : SL(2,O)) 0 0 * (M : SL(2,O)) 1 1 -
      (M : SL(2,O)) 0 1 * (M : SL(2,O)) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (M : SL(2,O)).property
  have hN : (N : SL(2,O)) 0 0 * (N : SL(2,O)) 1 1 -
      (N : SL(2,O)) 0 1 * (N : SL(2,O)) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (N : SL(2,O)).property
  have hh := kubota_mul ((M : SL(2,O)) 0 0) ((M : SL(2,O)) 0 1)
    ((M : SL(2,O)) 1 0) ((M : SL(2,O)) 1 1)
    ((N : SL(2,O)) 0 0) ((N : SL(2,O)) 0 1)
    ((N : SL(2,O)) 1 0) ((N : SL(2,O)) 1 1) hM hN
    (levelThree_primary M) (levelThree_primary N)
    (levelThree_upper M) (levelThree_lower M) (levelThree_lower N)
  change symbol (((M : SL(2,O)) * (N : SL(2,O))) 1 0)
    (((M : SL(2,O)) * (N : SL(2,O))) 0 0) = _
  simpa only [value, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using hh

end

@[simp] theorem value_one : value 1 = 1 := by
  exact symbol_one 0

def character : levelThree →* O where
  toFun := value
  map_one' := value_one
  map_mul' := value_mul

section
variable (M : levelThree)

theorem value_zero_lower_left (hc : (M : SL(2,O)) 1 0 = 0) :
    value M = 1 := by
  simp only [value, hc, A3_primary_unit_eq_one _ (IsUnit.of_mul_eq_one _ (by
          simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using (M : SL(2,O)).property)) (levelThree_primary M), symbol_one]

theorem value_cube : value M ^ 3 = 1 := by
  apply symbol_cube_of_isCoprime _ _ (levelThree_primary M)
  have hd : (M : SL(2,O)) 0 0 * (M : SL(2,O)) 1 1 -
      (M : SL(2,O)) 0 1 * (M : SL(2,O)) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (M : SL(2,O)).property
  refine ⟨-(M : SL(2,O)) 0 1, (M : SL(2,O)) 1 1, ?_⟩
  linear_combination hd

end

def complexCharacter : levelThree →* ℂ :=
  ConcreteTraceCRT.eisEmbedding.toMonoidHom.comp character

variable (M : levelThree)

theorem complexCharacter_cube : complexCharacter M ^ 3 = 1 := by
  change ConcreteTraceCRT.eisEmbedding (value M) ^ 3 = 1
  rw [← map_pow, value_cube, map_one]

theorem norm_complexCharacter : ‖complexCharacter M‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : 3 ≠ 0)).mp
  simpa  using congrArg norm (complexCharacter_cube M)
