module

public import OAI.NumberTheory.DirichletL.Arithmetic.IdealMobius

@[expose] public noncomputable section

namespace OAI
open MulChar
open scoped Topology FourierTransform
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open Set

namespace CompletedGauss

section
variable (Ψ : O →* ℂ) (W : ℝ → ℂ)

def expandedTerm (X : ℝ) (I H J : Ideal O) : ℂ :=
  (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ (H * J) *
    (columnWeight Ψ I / (Real.sqrt 𝒩 I : ℂ) *
      Vstar W (𝒩 I * 𝒩 H ^ 3 *
        𝒩 J ^ 3 / X))

theorem finite_support_expandedTerm
    (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X) :
    Function.support (fun p : Ideal O × Ideal O × Ideal O =>
      expandedTerm Ψ W X p.1 p.2.1 p.2.2) |>.Finite := by
  apply finite_support_norm_triple W hW X hX
  · intro I H J hz
    rcases hz with rfl | rfl | rfl <;> simp [expandedTerm]
  · intro I H J hw
    simp [expandedTerm, Vstar, hw]

theorem expandedTerm_scale (X : ℝ) (I H J : Ideal O) :
    (UniqueFactorizationMonoid.moebius H : ℂ) * cubeWeight Ψ H *
      summand Ψ W (X / 𝒩 H ^ 3) I J = expandedTerm Ψ W X I H J := by
  have harg : 𝒩 I * 𝒩 J ^ 3 /
      (X / 𝒩 H ^ 3) =
      𝒩 I * 𝒩 H ^ 3 *
        𝒩 J ^ 3 / X := by
    rw [div_div_eq_mul_div]
    ring
  simp only [summand, expandedTerm, harg, map_mul]
  ring

theorem expandedTerm_one (X : ℝ) (I J : Ideal O) :
    expandedTerm Ψ W X I 1 J = summand Ψ W X I J := by
  simp only [expandedTerm, summand, UniqueFactorizationMonoid.moebius_one, Int.cast_one,
    one_mul, map_one, Nat.cast_one, one_pow, mul_one]
  ring

section
variable (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X)
include hW hX

theorem completedT_finite_support :
    Function.support (fun p : Ideal O × Ideal O => summand Ψ W X p.1 p.2) |>.Finite := by
  have hf := finite_support_expandedTerm Ψ W hW X hX
  have hinj : Function.Injective fun p : Ideal O × Ideal O => (p.1, (1 : Ideal O), p.2) := fun a b hab => Prod.ext (Prod.mk.inj hab).1 (Prod.mk.inj (Prod.mk.inj hab).2).2
  have hp := Set.Finite.preimage hinj.injOn hf
  change Function.support (fun p : Ideal O × Ideal O => expandedTerm Ψ W X p.1 1 p.2) |>.Finite at hp
  simpa only [expandedTerm_one] using hp

theorem completedT_summable :
    Summable fun p : Ideal O × Ideal O => summand Ψ W X p.1 p.2 :=
  summable_of_hasFiniteSupport <| completedT_finite_support Ψ W hW X hX

end

theorem vstar_source_normalization (X : ℝ) (hX : 0 < X) (I : Ideal O) :
    columnWeight Ψ I / (Real.sqrt 𝒩 I : ℂ) *
      Vstar W (𝒩 I / X) =
      (Real.sqrt X : ℂ)⁻¹ * columnWeight Ψ I * W (𝒩 I / X) := by
  by_cases hI : I = 0
  · subst I; simp
  have hN := lt_of_lt_of_le zero_lt_one <| norm_at_least_one I hI
  have hsN : (Real.sqrt 𝒩 I : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_pos.2 hN |>.ne'
  have hsX : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_pos.2 hX |>.ne'
  rw [Vstar, Real.sqrt_div hN.le, Complex.ofReal_div]
  field_simp

end

variable {ι : Type*} [Fintype ι] (p : ι → O)

theorem normalizedFactors_product [∀ i, Ideal.span {p i} |>.IsMaximal] :
    UniqueFactorizationMonoid.normalizedFactors (Ideal.span {∏ i, p i}) =
      Finset.univ.val.map (Ideal.span {p ·}) := by
  have hp (i : ι) : Prime <| Ideal.span {p i} :=
    Ideal.prime_of_isPrime (NeZero.ne _) inferInstance
  have h := UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
    (m := Finset.univ.val.map (Ideal.span {p ·})) <| by
      intro P hP
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hP
      exact hp i
  rw [FiniteGaussPhase.span_finset_prod]
  exact h

theorem product_primary
    (hp : ∀ i, lambda ^ 2 ∣ p i - 1) : lambda ^ 2 ∣ (∏ i, p i) - 1 := by
  apply primary_multiset_prod <| Finset.univ.val.map p
  intro r hr
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr
  exact hp i

section
variable [MaximalSpans p]

def productPrimeIndexEquiv
    (hcop : Pairwise <| Function.onFun IsCoprime fun i => ⟮p i⟯) :
    ι ≃ PrimeIndex ⟮∏ i, p i⟯ := by
  have hinj : Function.Injective fun i => (⟮p i⟯ : Ideal O) := by
    intro i j hij
    by_contra hne
    have ht := hcop hne |>.sup_eq
    rw [hij, sup_idem] at ht
    exact (inferInstance : ⟮p j⟯.IsMaximal).ne_top ht
  have hmem (i : ι) : (⟮p i⟯ : Ideal O) ∈ primeSupport ⟮∏ i, p i⟯ := by
    rw [primeSupport, normalizedFactors_product]
    exact Multiset.mem_toFinset.mpr <| Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let f : ι → PrimeIndex ⟮∏ i, p i⟯ := fun i => ⟨⟮p i⟯, hmem i⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    exact hinj <| congrArg Subtype.val hij
  · intro P
    have hm := Multiset.mem_toFinset.mp P.property
    rw [normalizedFactors_product] at hm
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
    exact ⟨i, Subtype.ext hi⟩

theorem cubicRow_product_mk
    (hcop : Pairwise (Function.onFun IsCoprime (Ideal.span {p ·})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hI : primaryGenerator (Ideal.span {∏ i, p i}) ≠ 0) (a : O) :
    cubicRow (Ideal.span {∏ i, p i}) hI (Ideal.Quotient.mk (Ideal.span {∏ i, p i}) a) =
      ∏ i, (canonicalSextic (Ideal.span {p i}) (hgood i) ^ 2)
        (Ideal.Quotient.mk (Ideal.span {p i}) a) := by
  rw [cubicRow_mk]
  symm
  exact productPrimeIndexEquiv p hcop |>.prod_comp fun P =>
    (canonicalSextic P.val (primeIndex_good _ hI P) ^ 2) <| Ideal.Quotient.mk P.val a

end

variable (hp : ∀ i, p i ≠ 0) [∀ i, Ideal.span {p i} |>.IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (Ideal.span {p ·})))
  (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1)
include hprimary

theorem gaussTwo_eq_canonicalProductGauss
    (hI : primaryGenerator ⟮∏ i, p i⟯ ≠ 0) :
    gaussTwo ⟮∏ i, p i⟯ hI =
      FiniteGaussPhase.canonicalProductGauss p hp hcop hgood (fun _ => 2) := by
  have hpall : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have hgen := primaryGenerator_span (∏ i, p i) hpall <| product_primary p hprimary
  let := finite_quotient_span hpall
  let : Fintype <| O ⧸ ⟮∏ i, p i⟯ := Fintype.ofFinite _
  let := finite_quotient_span hI
  let : Fintype <| O ⧸ ⟮primaryGenerator ⟮∏ i, p i⟯⟯ := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (primaryGenerator_spec ⟮∏ i, p i⟯ hI).1
  have hsum :
      (∑ x : O ⧸ ⟮primaryGenerator ⟮∏ i, p i⟯⟯,
        cubicRow ⟮∏ i, p i⟯ hI (e x) *
          eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
            (primaryGenerator ⟮∏ i, p i⟯) hI x) =
      (∑ x : O ⧸ ⟮∏ i, p i⟯,
        (∏ i, (canonicalSextic ⟮p i⟯ (hgood i) ^ 2)
          (FiniteGaussPhase.productElementCRT p hcop x i)) *
          eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
            (∏ i, p i) hpall x) := by
    apply Fintype.sum_equiv e.toEquiv
    intro x
    change cubicRow ⟮∏ i, p i⟯ hI (e x) *
        eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
          (primaryGenerator ⟮∏ i, p i⟯) hI x =
      (∏ i, (canonicalSextic ⟮p i⟯ (hgood i) ^ 2)
        (FiniteGaussPhase.productElementCRT p hcop (e x) i)) *
        eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
          (∏ i, p i) hpall (e x)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [e, Ideal.quotEquivOfEq_mk, cubicRow_product_mk p hcop hgood hI,
      FiniteGaussPhase.productElementCRT_mk, eisTraceModChar, IdealGaussCRT.traceModChar_mk, hgen]
  change _ / _ = _ / _
  rw [hsum, hgen]

theorem squarefreeGaussCoefficient_eq_canonicalProductCoefficient :
    squarefreeGaussCoefficient ⟮∏ i, p i⟯ =
      FiniteGaussPhase.canonicalProductCoefficient p hp hcop hgood := by
  have hpall : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  have hgen := primaryGenerator_span (∏ i, p i) hpall <| product_primary p hprimary
  have hI : primaryGenerator ⟮∏ i, p i⟯ ≠ 0 := by rwa [hgen]
  rw [squarefreeGaussCoefficient_eq _ (by
    apply UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      (Ideal.span_singleton_eq_bot.not.mpr hpall) |>.mpr
    rw [normalizedFactors_product]
    apply Multiset.Nodup.map
    · intro i j hij
      by_contra hne
      have ht := hcop hne |>.sup_eq
      rw [hij, sup_idem] at ht
      exact (inferInstance : ⟮p j⟯.IsMaximal).ne_top ht
    · exact Finset.univ.nodup) hI,
    gaussTwo_eq_canonicalProductGauss p hp hcop hgood hprimary hI, hgen]
  rfl

end CompletedGauss

namespace FiniteRayExpansion
variable {R : Type*} [CommRing R] [Fintype R]

noncomputable local instance : Fintype <| MulChar R ℂ := Fintype.ofFinite _

section
variable (f : Rˣ → ℂ)

def unitFourierCoeff (χ : MulChar R ℂ) : ℂ :=
  (∑ u : Rˣ, f u * star (χ (u : R))) / (Fintype.card Rˣ : ℂ)

theorem unit_fourier_inversion (v : Rˣ) :
    (∑ χ : MulChar R ℂ, unitFourierCoeff f χ * χ (v : R)) = f v := by
  have hN : (Fintype.card Rˣ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [unitFourierCoeff, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, FiniteRingSieve.unit_char_orthogonal]
  simp

end

section
variable (χ : MulChar R ℂ)

theorem norm_char_unit (u : Rˣ) : ‖χ (u : R)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity <| χ.apply_mem_rootsOfUnity u

theorem norm_char_le_one (r : R) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    exact norm_char_unit χ u |>.le
  · rw [MulChar.map_nonunit χ hr, norm_zero]
    norm_num

end

section
variable (f : Rˣ → ℂ)

theorem unitFourierCoeff_norm_le_average (χ : MulChar R ℂ) :
    ‖unitFourierCoeff f χ‖ ≤ (∑ u : Rˣ, ‖f u‖) / (Fintype.card Rˣ : ℝ) := by
  rw [unitFourierCoeff, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ <| by positivity
  exact le_of_le_of_eq (norm_sum_le _ _) <| by simp only [norm_mul, norm_star, norm_char_unit, mul_one]

theorem unitFourierCoeff_norm_le (B : ℝ)
    (hf : ∀ u, ‖f u‖ ≤ B) (χ : MulChar R ℂ) : ‖unitFourierCoeff f χ‖ ≤ B := by
  exact le_trans
    (unitFourierCoeff_norm_le_average f χ)
    <| le_of_le_of_eq
      (div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ => hf u) <| by positivity)
      <| by simp

end

theorem character_card_eq_units : Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
  simpa using MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ

section
variable (f : Rˣ → ℂ)

theorem unitFourierCoeff_sum_norm_le (B : ℝ)
    (hf : ∀ u, ‖f u‖ ≤ B) :
    (∑ χ : MulChar R ℂ, ‖unitFourierCoeff f χ‖) ≤ (Fintype.card Rˣ : ℝ) * B := le_of_le_of_eq (Finset.sum_le_sum fun χ _ => unitFourierCoeff_norm_le f B hf χ) <| by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, character_card_eq_units]

def zeroExtendUnits (r : R) : ℂ :=
  if hr : IsUnit r then f hr.unit else 0

@[simp] theorem zeroExtendUnits_unit (u : Rˣ) :
    zeroExtendUnits f (u : R) = f u := by
  rw [zeroExtendUnits, dite_eq_left u.isUnit]
  simp

@[simp] theorem zeroExtendUnits_nonunit (r : R) (hr : ¬ IsUnit r) :
    zeroExtendUnits f r = 0 := dite_eq_right hr

theorem zeroExtendUnits_fourier (r : R) :
    zeroExtendUnits f r = ∑ χ : MulChar R ℂ, unitFourierCoeff f χ * χ r := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    rw [zeroExtendUnits_unit]
    exact unit_fourier_inversion f u |>.symm
  · simp_all

end

theorem zeroExtendUnits_restrict (f : R → ℂ) (r : R) :
    zeroExtendUnits (fun u : Rˣ => f (u : R)) r = (if IsUnit r then 1 else 0) * f r := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    simp
  · simp [*]

section
variable (f : Rˣ → Rˣ → ℂ)

def unitTensorCoeff (χ η : MulChar R ℂ) : ℂ :=
  unitFourierCoeff (fun u => unitFourierCoeff (f u) η) χ

theorem unit_tensor_fourier_inversion (u v : Rˣ) :
    (∑ χ : MulChar R ℂ, ∑ η : MulChar R ℂ,
      unitTensorCoeff f χ η * χ (u : R) * η (v : R)) = f u v := by
  calc
    _ = ∑ η : MulChar R ℂ,
        (∑ χ : MulChar R ℂ, unitTensorCoeff f χ η * χ (u : R)) * η (v : R) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ :=
      Eq.trans (by
      apply Finset.sum_congr rfl
      intro η _
      change (∑ χ : MulChar R ℂ,
        unitFourierCoeff (fun a => unitFourierCoeff (f a) η) χ * χ (u : R)) * η (v : R) = _
      rw [unit_fourier_inversion]) <| unit_fourier_inversion (f u) v

section
variable (B : ℝ) (hf : ∀ u v, ‖f u v‖ ≤ B)
include hf

theorem unitTensorCoeff_norm_le (χ η : MulChar R ℂ) :
    ‖unitTensorCoeff f χ η‖ ≤ B :=
  unitFourierCoeff_norm_le _ B (fun u => unitFourierCoeff_norm_le (f u) B (hf u) η) χ

theorem unitTensorCoeff_sum_norm_le :
    (∑ χ : MulChar R ℂ, ∑ η : MulChar R ℂ, ‖unitTensorCoeff f χ η‖) ≤
      (Fintype.card Rˣ : ℝ) ^ 2 * B := le_of_le_of_eq (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun η _ => unitTensorCoeff_norm_le f B hf χ η) <| by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, character_card_eq_units]
      ring

end

def zeroExtendUnitPair (r s : R) : ℂ :=
  zeroExtendUnits (fun u => zeroExtendUnits (f u) s) r

theorem zeroExtendUnitPair_fourier (r s : R) :
    zeroExtendUnitPair f r s = ∑ χ : MulChar R ℂ, ∑ η : MulChar R ℂ,
      unitTensorCoeff f χ η * χ r * η s := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    by_cases hs : IsUnit s
    · obtain ⟨v, rfl⟩ := hs
      simp only [zeroExtendUnitPair, zeroExtendUnits_unit]
      exact unit_tensor_fourier_inversion f u v |>.symm
    · simp only [zeroExtendUnitPair, zeroExtendUnits_unit, zeroExtendUnits_nonunit _ _ hs,
        MulChar.map_nonunit _ hs, mul_zero, Finset.sum_const_zero]
  · simp only [zeroExtendUnitPair, zeroExtendUnits_nonunit _ _ hr,
      MulChar.map_nonunit _ hr, mul_zero, zero_mul, Finset.sum_const_zero]

end

theorem zeroExtendUnitPair_restrict (f : R → R → ℂ) (r s : R) :
    zeroExtendUnitPair (fun u v : Rˣ => f (u : R) (v : R)) r s =
      (if IsUnit r then 1 else 0) * (if IsUnit s then 1 else 0) * f r s := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    simp only [zeroExtendUnitPair, zeroExtendUnits_unit, zeroExtendUnits_restrict,
      u.isUnit, ite_true, one_mul]
  · simp only [zeroExtendUnitPair, zeroExtendUnits_nonunit _ _ hr, hr, ite_false, zero_mul]

end FiniteRayExpansion

namespace RayFourExpansion

abbrev O := ActualEisensteinCubic.O

open ActualEisensteinCoordinates QuadraticGaussRay FiniteRayExpansion

abbrev RayRing := O ⧸ ⟮(4 : O)⟯

noncomputable instance rayRingFintype : Fintype RayRing := by
  letI : Finite RayRing := finite_quotient_span (by norm_num : (4 : O) ≠ 0)
  exact Fintype.ofFinite _

abbrev RayCharacter := MulChar RayRing ℂ
noncomputable instance rayCharacterFintype : Fintype RayCharacter := Fintype.ofFinite _

section
variable (χ : RayCharacter)

def rayCharacter (a : O) : ℂ :=
  χ <| Ideal.Quotient.mk ⟮(4 : O)⟯ a

theorem rayCharacter_mul (a b : O) :
    rayCharacter χ (a * b) = rayCharacter χ a * rayCharacter χ b := by
  simp only [rayCharacter, map_mul]

theorem rayCharacter_eq_of_mod_four (a b : O) (h : (4 : O) ∣ a - b) :
    rayCharacter χ a = rayCharacter χ b := by
  unfold rayCharacter
  congr 1
  exact Ideal.Quotient.eq.mpr <| Ideal.mem_span_singleton.mpr h

end

def rayMask (a : O) : ℂ :=
  if IsUnit <| Ideal.Quotient.mk ⟮(4 : O)⟯ a then 1 else 0

theorem rayRing_card : Fintype.card RayRing = 16 := by
  have h := rational_modulus_card 4 <| by decide
  simpa using h

theorem rayUnit_card_le : Fintype.card RayRingˣ ≤ 16 := le_of_le_of_eq (Fintype.card_le_of_injective _ Units.val_injective) rayRing_card

theorem rayCharacter_card_le : Fintype.card RayCharacter ≤ 16 := by
  rw [character_card_eq_units]
  exact rayUnit_card_le

section
variable (f : RayRing → ℂ)

def phaseCoeff (χ : RayCharacter) : ℂ :=
  unitFourierCoeff (fun u : RayRingˣ => f (u : RayRing)) χ

theorem phase_expansion (a : O) :
    rayMask a * f (Ideal.Quotient.mk ⟮(4 : O)⟯ a) =
      ∑ χ : RayCharacter, phaseCoeff f χ * rayCharacter χ a := by
  rw [rayMask, ← zeroExtendUnits_restrict]
  exact zeroExtendUnits_fourier _ _

variable (B : ℝ) (hf : ∀ u : RayRingˣ, ‖f (u : RayRing)‖ ≤ B)
include hf

theorem phaseCoeff_norm_le (χ : RayCharacter) :
    ‖phaseCoeff f χ‖ ≤ B := unitFourierCoeff_norm_le _ B hf χ

theorem phaseCoeff_sum_norm_le :
    (∑ χ : RayCharacter, ‖phaseCoeff f χ‖) ≤ 16 * B := by
  exact unitFourierCoeff_sum_norm_le _ B hf |>.trans
    <| mul_le_mul_of_nonneg_right (by exact_mod_cast rayUnit_card_le) <| norm_nonneg _ |>.trans <| hf 1

end

section
variable (f : RayRing → RayRing → ℂ)

def pairCoeff (χ η : RayCharacter) : ℂ :=
  unitTensorCoeff (fun u v : RayRingˣ => f (u : RayRing) (v : RayRing)) χ η

theorem pair_phase_expansion (a b : O) :
    rayMask a * rayMask b *
      f (Ideal.Quotient.mk ⟮(4 : O)⟯ a)
        (Ideal.Quotient.mk ⟮(4 : O)⟯ b) =
      ∑ χ : RayCharacter, ∑ η : RayCharacter,
        pairCoeff f χ η * rayCharacter χ a * rayCharacter η b := by
  rw [rayMask, rayMask, ← zeroExtendUnitPair_restrict]
  exact zeroExtendUnitPair_fourier _ _ _

theorem pairCoeff_sum_norm_le (B : ℝ)
    (hf : ∀ u v : RayRingˣ, ‖f (u : RayRing) (v : RayRing)‖ ≤ B) :
    (∑ χ : RayCharacter, ∑ η : RayCharacter, ‖pairCoeff f χ η‖) ≤ 256 * B := by
  have hB := norm_nonneg _ |>.trans <| hf 1 1
  exact unitTensorCoeff_sum_norm_le _ B hf |>.trans <| mul_le_mul_of_nonneg_right (by
    have h : (Fintype.card RayRingˣ : ℝ) ≤ 16 := by exact_mod_cast rayUnit_card_le
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card RayRingˣ)]) hB

end

theorem quadraticRayValue_bounds (r : EisensteinEPrimaryPhase.Coord) :
    ‖quadraticRayValue r‖ ≤ 2 ∧ ‖(quadraticRayValue r)⁻¹‖ ≤ 1 := by
  rcases r with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [quadraticRayValue, breveGaussianFourTerms_formula, zpow_neg,
      Complex.I_sq, Complex.I_pow_three, Complex.inv_I,
      ZMod.val] <;>
    ring_nf <;> norm_num [Complex.I_sq, Complex.inv_I]

theorem fixedGQuotientValue_norm_le_two (r : RayRing) : ‖fixedGQuotientValue r‖ ≤ 2 := by
  let : Fintype <| O ⧸ cubicTwoIdeal := Fintype.ofFinite _
  let χ :=
    cubicChar cubicTwoIdeal cubicTwoIdeal_good |>.ringHomComp eisEmbedding
  let x := Ideal.Quotient.mk cubicTwoIdeal <| lift <| residueQuotientFour r
  have hc : ‖(χ x)⁻¹‖ ≤ 1 := by
    simpa only [MulChar.inv_apply_eq_inv'] using norm_char_le_one (χ⁻¹) x
  change ‖(χ x)⁻¹ * quadraticRayValue (residueQuotientFour r)‖ ≤ 2
  rw [norm_mul]
  exact le_of_le_of_eq (mul_le_mul hc (quadraticRayValue_bounds _).1 (norm_nonneg _) <| by norm_num) <| by norm_num

def gCoeff : RayCharacter → ℂ := phaseCoeff fixedGQuotientValue
theorem gCoeff_sum_norm_le : (∑ χ : RayCharacter, ‖gCoeff χ‖) ≤ 32 := phaseCoeff_sum_norm_le _ 2 (fun u => fixedGQuotientValue_norm_le_two u) |>.trans_eq <| by norm_num

theorem fixedG_character_expansion (a : O) :
    rayMask a * fixedGQuotientValue (Ideal.Quotient.mk ⟮(4 : O)⟯ a) =
      ∑ χ : RayCharacter, gCoeff χ * rayCharacter χ a := phase_expansion _ a

def crossQuotientPhase (r s : RayRing) : ℂ :=
  MixedCrossSeparation.quadraticRayPair (residueQuotientFour r) <| residueQuotientFour s

theorem crossQuotientPhase_norm_le_two (r s : RayRing) : ‖crossQuotientPhase r s‖ ≤ 2 := by
  unfold crossQuotientPhase MixedCrossSeparation.quadraticRayPair
  rw [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul]
  exact le_of_le_of_eq (mul_le_mul (quadraticRayValue_bounds _).1
        (mul_le_mul (quadraticRayValue_bounds _).2 (quadraticRayValue_bounds _).2
          (norm_nonneg _) <| by norm_num)
        (mul_nonneg (norm_nonneg _) <| norm_nonneg _) <| by norm_num) <| by norm_num

def crossCoeff : RayCharacter → RayCharacter → ℂ := pairCoeff crossQuotientPhase

theorem crossCoeff_sum_norm_le :
    (∑ χ : RayCharacter, ∑ η : RayCharacter, ‖crossCoeff χ η‖) ≤ 512 := pairCoeff_sum_norm_le _ 2 (fun u v => crossQuotientPhase_norm_le_two u v) |>.trans_eq <| by norm_num

theorem quadraticRayPair_character_expansion (a b : O) :
    rayMask a * rayMask b * MixedCrossSeparation.quadraticRayPair (residue a) (residue b) =
      ∑ χ : RayCharacter, ∑ η : RayCharacter,
        crossCoeff χ η * rayCharacter χ a * rayCharacter η b := pair_phase_expansion crossQuotientPhase a b

end RayFourExpansion

namespace RayFourExpansion
open FiniteGaussPhase QuadraticGaussRay MixedCrossSeparation

theorem prime_unit_mod_four (p : O) [⟮p⟯.IsMaximal]
    (hchar : ringChar (O ⧸ ⟮p⟯) ≠ 2) :
    IsUnit <| Ideal.Quotient.mk ⟮(4 : O)⟯ p := by
  let : Field <| O ⧸ ⟮p⟯ := Ideal.Quotient.field _
  have h2 : (2 : O) ∉ ⟮p⟯ := by
    intro hm
    have hz : (2 : O ⧸ ⟮p⟯) = 0 := by
      simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
    apply hchar
    exact Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime (O ⧸ ⟮p⟯) _)
      Nat.prime_two |>.mp <| ringChar.spec (O ⧸ ⟮p⟯) 2 |>.mp hz
  let : ⟮(2 : O)⟯.IsMaximal := by
    simpa only [cubicTwoIdeal, Ideal.span_singleton_neg] using cubicTwoIdeal_isMaximal
  have hcop : IsCoprime ⟮p⟯ ⟮(2 : O)⟯ := by
    apply Ideal.isCoprime_of_isMaximal
    intro heq
    apply h2
    rw [heq]
    exact Ideal.subset_span <| by simp
  obtain ⟨a, b, hab⟩ := IdealGaussCRT.bezout_of_principal_coprime hcop
  have hcp : IsCoprime p (2 : O) := ⟨a, b, hab⟩
  have hcp4 : IsCoprime p (4 : O) := by
    simpa only [show (2 : O) ^ 2 = 4 by norm_num] using
      (hcp.pow_right : IsCoprime p ((2 : O) ^ 2))
  obtain ⟨a, b, hab⟩ := hcp4
  have hz : Ideal.Quotient.mk ⟮(4 : O)⟯ (4 : O) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span <| by simp
  have hm := congrArg (Ideal.Quotient.mk ⟮(4 : O)⟯) hab
  simp only [map_add, map_mul, map_one, hz, mul_zero, add_zero] at hm
  exact IsUnit.of_mul_eq_one_right _ hm

variable {ι : Type*}

section
variable (p : ι → O) [MaximalSpans p]
  (hchar : ∀ i, ringChar (O ⧸ ⟮p i⟯) ≠ 2) (S : Finset ι)
include hchar

theorem prime_product_unit_mod_four :
    IsUnit <| Ideal.Quotient.mk ⟮(4 : O)⟯ <| ∏ i ∈ S, p i := by
  rw [map_prod]
  exact IsUnit.prod_iff.mpr fun i _ => prime_unit_mod_four (p i) <| hchar i

theorem rayMask_prime_product :
    rayMask (∏ i ∈ S, p i) = 1 := by
  rw [rayMask, ite_eq_left <| prime_product_unit_mod_four p hchar S]

end

theorem canonicalProductG_character_expansion [Fintype ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, Ideal.span {p i} |>.IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (Ideal.span {p ·})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1) :
    canonicalProductG p hp hcop hgood =
      ∑ χ : RayCharacter, gCoeff χ * rayCharacter χ (∏ i, p i) := by
  rw [canonicalProductG_eq_fixed_quotient p hp hcop hgood hchar hprimary]
  have h := fixedG_character_expansion <| ∏ i, p i
  rw [rayMask_prime_product p hchar Finset.univ, one_mul] at h
  exact h

theorem quadraticCrossPhase_character_expansion [DecidableEq ι] (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [∀ i, Ideal.span {p i} |>.IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (Ideal.span {p ·})))
    (hg : ∀ i, lambda ∉ Ideal.span {p i})
    (hchar : ∀ i, ringChar (O ⧸ Ideal.span {p i}) ≠ 2)
    (A B : Finset ι) (hd : Disjoint A B) :
    quadraticCrossPhase p hg A B =
      ∑ χ : RayCharacter, ∑ η : RayCharacter,
        crossCoeff χ η * rayCharacter χ (∏ i ∈ A, p i) *
          rayCharacter η (∏ i ∈ B, p i) := by
  rw [quadraticCrossPhase_eq_rayPair p hp hcop hg hchar A B hd]
  have h := quadraticRayPair_character_expansion (∏ i ∈ A, p i) <| ∏ i ∈ B, p i
  rw [rayMask_prime_product p hchar A, rayMask_prime_product p hchar B, one_mul, one_mul] at h
  exact h

end RayFourExpansion

namespace MixedCrossSeparation
open FiniteGaussPhase QuadraticGaussRay GaussGeneratorTransport

section
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (p : ι → O) (hp : ∀ i, p i ≠ 0)
  [MaximalSpans p] (hg : ∀ i, lambda ∉ ⟮p i⟯) (e : κ → ι)
  (he : Function.Injective e)
include he

theorem convertedColumnBlock_image (A : Finset κ) (inverse : Bool) :
    convertedColumnBlock (fun i => p <| e i) (fun i => hp <| e i) (fun i => hg <| e i) A inverse =
      convertedColumnBlock p hp hg (A.image e) inverse := by
  unfold convertedColumnBlock
  rw [Finset.prod_image fun a ha b hb hab => he hab]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Finset.image_erase he A i, Finset.prod_image fun a ha b hb hab => he hab]
  rfl

theorem quadraticCrossPhase_image (A B : Finset κ) :
    quadraticCrossPhase (fun i => p <| e i) (fun i => hg <| e i) A B =
      quadraticCrossPhase p hg (A.image e) (B.image e) := by
  unfold quadraticCrossPhase
  rw [Finset.prod_image fun a ha b hb hab => he hab]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.prod_image fun a ha b hb hab => he hab]
  rfl

end

variable {ι : Type*} [DecidableEq ι]

section
variable (S T : Finset ι)

private theorem negative_active_image :
    (Finset.univ.filter fun i : activeSupport S T => i.val ∈ S \ T).image Subtype.val = S \ T := by
  ext i
  constructor
  · grind
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_union_left _ hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

private theorem positive_active_image :
    (Finset.univ.filter fun i : activeSupport S T => i.val ∉ S \ T).image Subtype.val = T \ S := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    rcases Finset.mem_union.mp a.property with hleft | hright
    · exact Finset.mem_filter.mp ha |>.2 hleft |>.elim
    · exact hright
  · intro hi
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_union_right _ hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fun h => Finset.mem_sdiff.mp hi |>.2 (Finset.mem_sdiff.mp h).1)⟩, rfl⟩

end

theorem activeConvertedGauss_eq_columnBlocks (p : ι → O) (hp : ∀ i, p i ≠ 0)
    [MaximalSpans p]
    (hg : ∀ i, lambda ∉ ⟮p i⟯)
    (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1) (S T : Finset ι) :
    activeConvertedGauss p hp hg S T =
      convertedColumnBlock p hp hg (S \ T) true *
        convertedColumnBlock p hp hg (T \ S) false *
          quadraticCrossPhase p hg (S \ T) (T \ S) := by
  rw [activeConvertedGauss_separated p hp hg hprimary S T,
    convertedColumnBlock_image p hp hg Subtype.val Subtype.val_injective,
    convertedColumnBlock_image p hp hg Subtype.val Subtype.val_injective,
    quadraticCrossPhase_image p hg Subtype.val Subtype.val_injective,
    negative_active_image, positive_active_image]

end MixedCrossSeparation

namespace FirstCauchyArithmetic

section

abbrev O := ActualEisensteinCubic.O

def supportMobius {ι : Type*} (P : ι → Ideal O) (S : Finset ι) : ℂ :=
  (UniqueFactorizationMonoid.moebius <| ∏ i ∈ S, P i : ℂ)

def supportConjugateSum {ι : Type*} [DecidableEq ι]
    (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (B : Finset ι) (C : Finset ι → ℂ) (h : O) : ℂ :=
  ∑ S ∈ B.powerset, supportMobius P S * C S * star (finiteSquarefreeRow P hg S h)

theorem supportMobius_sq {ι : Type*} [DecidableEq ι]
    (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
    (hprime : ∀ i, Prime <| P i) (hinj : Function.Injective P) (S : Finset ι) :
    supportMobius P S * supportMobius P S = 1 := by
  rw [supportMobius, prime_product_moebius P hprime hinj, ← mul_pow]
  norm_num

theorem star_supportMobius {ι : Type*} (P : ι → Ideal O) (S : Finset ι) :
    star (supportMobius P S) = supportMobius P S := by
  simp [supportMobius]

end

section
open FiniteGaussPhase MixedCrossSeparation RayFourExpansion

def supportRay {ι : Type*} (p : ι → O) (χ : RayCharacter) (S : Finset ι) : ℂ :=
  rayCharacter χ <| ∏ i ∈ S, p i

end
open ConcretePrimeRowBridge

section
variable {ι : Type*}

section
variable (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]

private theorem family_prime (i : ι) :
    Prime <| P i := Ideal.prime_of_isPrime (NeZero.ne <| P i) inferInstance

private theorem family_prod_ne_zero (S : Finset ι) :
    (∏ i ∈ S, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => family_prime P i |>.ne_zero

end

variable [DecidableEq ι] (P : ι → Ideal O) [∀ i, P i |>.IsMaximal] (hinj : Function.Injective P)
include hinj

theorem family_prime_dvd_product_iff (S : Finset ι) (i : ι) :
    P i ∣ ∏ j ∈ S, P j ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hd⟩ := family_prime P i |>.dvd_finsetProd_iff P |>.mp h
    exact hinj (associated_iff_eq.mp
      <| family_prime P i |>.associated_of_dvd (family_prime P j) hd) ▸ hj
  · exact Finset.dvd_prod_of_mem P

theorem family_product_injective : Function.Injective (∏ i ∈ ·, P i) := by
  intro S T h
  change (∏ i ∈ S, P i) = (∏ i ∈ T, P i) at h
  ext i
  rw [← family_prime_dvd_product_iff P hinj S i, h, family_prime_dvd_product_iff P hinj T i]

end

def supportIdealFamily {ι : Type*} [DecidableEq ι]
    (P : ι → Ideal O) (B : Finset ι) : Finset <| Ideal O :=
  B.powerset.image fun S => ∏ i ∈ S, P i

section
variable {ι : Type*} [DecidableEq ι] (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]

theorem supportIdealFamily_pos (B : Finset ι) :
    ∀ I ∈ supportIdealFamily P B, I ≠ ⊥ := by
  intro I hI
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hI
  exact family_prod_ne_zero P S

private theorem factor_family_product_iff (S : Finset ι) (Q : Ideal O) :
    Q ∈ UniqueFactorizationMonoid.normalizedFactors (∏ i ∈ S, P i) ↔
      ∃ i ∈ S, Q = P i := by
  rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff <| family_prod_ne_zero P S]
  constructor
  · rintro ⟨hQ, hd⟩
    obtain ⟨i, hi, hdiv⟩ := hQ.dvd_finsetProd_iff P |>.mp hd
    exact ⟨i, hi, associated_iff_eq.mp <| hQ.associated_of_dvd (family_prime P i) hdiv⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨family_prime P i, Finset.dvd_prod_of_mem P hi⟩

theorem supportIdealFamily_good (hg : ∀ i, lambda ∉ P i) (B : Finset ι) :
    ∀ I ∈ supportIdealFamily P B,
      ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, goodLambda ∉ Q := by
  intro I hI Q hQ
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨i, hi, rfl⟩ := factor_family_product_iff P S Q |>.mp hQ
  exact hg i

end

def recoveredSupport {ι : Type*} [DecidableEq ι]
    (P : ι → Ideal O) (B : Finset ι) (I : Ideal O) : Finset ι :=
  B.filter fun i => P i ∣ I

variable {ι : Type*} [DecidableEq ι] (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
  (hinj : Function.Injective P)
include hinj

theorem recoveredSupport_product (B S : Finset ι) (hS : S ⊆ B) :
    recoveredSupport P B (∏ i ∈ S, P i) = S := by
  ext i
  simp only [recoveredSupport, Finset.mem_filter, family_prime_dvd_product_iff P hinj S i]
  exact and_iff_right_of_imp fun hi => hS hi

variable (hg : ∀ i, lambda ∉ P i)

theorem idealSexticRow_support_product (B S : Finset ι) (hS : S ⊆ B) (h : O) :
    idealSexticRow (supportIdealFamily P B) (supportIdealFamily_pos P B)
      (supportIdealFamily_good P hg B) (∏ i ∈ S, P i) h =
      finiteSquarefreeRow P hg S h := by
  let F := supportIdealFamily P B
  let idx (i : ι) (hi : i ∈ S) : primePool F :=
    ⟨P i, mem_primePool_iff.mpr ⟨∏ j ∈ S, P j, (Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩),
      factor_family_product_iff P S (P i) |>.mpr ⟨i, hi, rfl⟩⟩⟩
  symm
  unfold idealSexticRow finiteSquarefreeRow
  apply Finset.prod_bij idx
  · intro i hi
    exact mem_idealSupport_iff F _ (idx i hi) |>.mpr
      <| factor_family_product_iff P S (P i) |>.mpr ⟨i, hi, rfl⟩
  · grind
  · intro Q hQ
    obtain ⟨i, hi, he⟩ := factor_family_product_iff P S Q.val |>.mp <| mem_idealSupport_iff F _ Q |>.mp hQ
    exact ⟨i, hi, Subtype.ext he.symm⟩
  · intro i hi
    rfl

theorem supportConjugateSum_eq_conjugateIdealRowSum
    (B : Finset ι) (C : Finset ι → ℂ) (h : O) :
    supportConjugateSum P hg B C h =
      conjugateIdealRowSum (supportIdealFamily P B) (supportIdealFamily_pos P B)
        (supportIdealFamily_good P hg B) (fun I => C <| recoveredSupport P B I) h := by
  let f := fun I =>
    mobiusIdealColumn (fun I => C <| recoveredSupport P B I) I *
      star (idealSexticRow (supportIdealFamily P B) (supportIdealFamily_pos P B)
        (supportIdealFamily_good P hg B) I h)
  change supportConjugateSum P hg B C h =
    ∑ I ∈ B.powerset.image (∏ i ∈ ·, P i), f I
  rw [Finset.sum_image fun S hS T hT h => family_product_injective P hinj h]
  unfold supportConjugateSum
  apply Finset.sum_congr rfl
  intro S hS
  have hSB := Finset.mem_powerset.mp hS
  dsimp only [f]
  rw [idealSexticRow_support_product P hinj hg B S hSB h]
  simp only [mobiusIdealColumn, supportMobius, recoveredSupport_product P hinj B S hSB]

end FirstCauchyArithmetic

end OAI
