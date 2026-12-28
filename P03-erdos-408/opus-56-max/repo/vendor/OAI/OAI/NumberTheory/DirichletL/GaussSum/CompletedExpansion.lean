module

public import OAI.NumberTheory.DirichletL.Arithmetic.IdealMobius

@[expose] public noncomputable section

namespace OAI

open MulChar Filter Real Finset Complex ActualEisensteinCubic EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace CompletedGauss

section
variable (Ψ : O →* ℂ) (W : ℝ → ℂ)

def expandedTerm (X) (I H J)  :=
  UniqueFactorizationMonoid.moebius H * cubeWeight Ψ (H * J) *
    (columnWeight Ψ I / Real.sqrt (Ideal.absNorm I) *
      Vstar W (Ideal.absNorm I * Ideal.absNorm H ^ 3 *
        Ideal.absNorm J ^ 3 / X))

theorem finite_support_expandedTerm
    (hW : HasCompactSupport W) (X) (hX : 0 < X) :
    (Function.support (fun p : Ideal O × Ideal O × Ideal O =>
      expandedTerm Ψ W X p.1 p.2.1 p.2.2)).Finite := by
  apply finite_support_norm_triple W hW X hX
  · intro I H J hz
    rcases hz with rfl | rfl | rfl <;> simp [expandedTerm]
  · intro I H J hw
    simp [expandedTerm, Vstar, hw]

theorem expandedTerm_scale (X) (I H J) :
    UniqueFactorizationMonoid.moebius H * cubeWeight Ψ H *
      summand Ψ W (X / Ideal.absNorm H ^ 3) I J = expandedTerm Ψ W X I H J := by
  simp only [summand, expandedTerm, show Ideal.absNorm I * Ideal.absNorm J ^ 3 / (X / Ideal.absNorm H ^ 3) = Ideal.absNorm I * Ideal.absNorm H ^ 3 * Ideal.absNorm J ^ 3 / X by grind, map_mul]
  ring

theorem expandedTerm_one (X) (I J) :
    expandedTerm Ψ W X I 1 J = summand Ψ W X I J := by
  simp only [expandedTerm, summand, UniqueFactorizationMonoid.moebius_one, Int.cast_one,
    one_mul, map_one, Nat.cast_one, one_pow, mul_one]
  ring

section
variable (hW : HasCompactSupport W) (X : ℝ) (hX : 0 < X)
include hW hX

theorem completedT_finite_support :
    (Function.support (fun p : Ideal O × Ideal O => summand Ψ W X p.1 p.2)).Finite := by
  have hf := finite_support_expandedTerm Ψ W hW X hX
  have hinj : Function.Injective (fun p : Ideal O × Ideal O => (p.1, (1 : Ideal O), p.2)) := by
    intro a b hab
    grind
  have hp := Set.Finite.preimage hinj.injOn hf
  change (Function.support (fun p : Ideal O × Ideal O => expandedTerm Ψ W X p.1 1 p.2)).Finite at hp
  simpa only [expandedTerm_one] using hp

theorem completedT_summable :
    Summable (fun p : Ideal O × Ideal O => summand Ψ W X p.1 p.2) :=
  summable_of_hasFiniteSupport (completedT_finite_support Ψ W hW X hX)

end

theorem vstar_source_normalization
    (X) (hX : 0 < X) (I) :
    columnWeight Ψ I / Real.sqrt (Ideal.absNorm I) *
      Vstar W (Ideal.absNorm I / X) =
      (Real.sqrt X : ℂ)⁻¹ * columnWeight Ψ I * W (Ideal.absNorm I / X) := by
  by_cases hI : I = 0
  · subst I; simp
  have hN := lt_of_lt_of_le zero_lt_one (norm_at_least_one I hI)
  have hsN : (Real.sqrt (Ideal.absNorm I) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hN).ne'
  rw [Vstar, Real.sqrt_div hN.le, Complex.ofReal_div]
  field_simp

end

variable {ι : Type*} [Fintype ι] (p : ι → O)

theorem normalizedFactors_product [∀ i, (Ideal.span {p i}).IsMaximal] :
    UniqueFactorizationMonoid.normalizedFactors (Ideal.span {∏ i, p i}) =
      Finset.univ.val.map (fun i => Ideal.span {p i}) := by
  have hp (i : ι) : Prime (Ideal.span {p i}) :=
    Ideal.prime_of_isPrime (NeZero.ne _) inferInstance
  rw [FiniteGaussPhase.span_finset_prod]
  exact UniqueFactorizationMonoid.normalizedFactors_prod_of_prime
        (m := Finset.univ.val.map (fun i => Ideal.span {p i})) (by
          intro P hP
          obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hP
          exact hp i)

theorem product_primary
    (hp : ∀ i, lambda ^ 2 ∣ p i - 1) : lambda ^ 2 ∣ ∏ i, p i - 1 := by
  apply primary_multiset_prod (Finset.univ.val.map p)
  intro r hr
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr
  exact hp i

def productPrimeIndexEquiv [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) :
    ι ≃ PrimeIndex (Ideal.span {∏ i, p i}) := by
  have hinj : Function.Injective (fun i => (Ideal.span {p i} : Ideal O)) := by
    intro i j hij
    by_contra hne
    have ht := (hcop hne).sup_eq
    rw [hij, sup_idem] at ht
    exact (inferInstance : (Ideal.span {p j}).IsMaximal).ne_top ht
  have hmem (i : ι) : (Ideal.span {p i} : Ideal O) ∈ primeSupport (Ideal.span {∏ i, p i}) := by
    rw [primeSupport, normalizedFactors_product]
    simp
  let f : ι → PrimeIndex (Ideal.span {∏ i, p i}) := fun i => ⟨Ideal.span {p i}, hmem i⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    exact hinj (congrArg Subtype.val hij)
  · intro P
    have hm := Multiset.mem_toFinset.mp P.property
    rw [normalizedFactors_product] at hm
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
    grind

theorem cubicRow_product_mk [∀ i, (Ideal.span {p i}).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i})))
    (hgood : ∀ i, lambda ∉ Ideal.span {p i})
    (hI : primaryGenerator (Ideal.span {∏ i, p i}) ≠ 0) (a) :
    cubicRow (Ideal.span {∏ i, p i}) hI (Ideal.Quotient.mk (Ideal.span {∏ i, p i}) a) =
      ∏ i, (canonicalSextic (Ideal.span {p i}) (hgood i) ^ 2)
        (Ideal.Quotient.mk (Ideal.span {p i}) a) := by
  rw [cubicRow_mk]
  symm
  exact (productPrimeIndexEquiv p hcop).prod_comp (fun P =>
    (canonicalSextic P.val (primeIndex_good _ hI P) ^ 2) (Ideal.Quotient.mk P.val a))

variable (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal] (hcop : Pairwise (Function.onFun IsCoprime (fun i => Ideal.span {p i}))) (hgood : ∀ i, lambda ∉ Ideal.span {p i}) (hprimary : ∀ i, lambda ^ 2 ∣ p i - 1)
include hprimary

theorem gaussTwo_eq_canonicalProductGauss
    (hI : primaryGenerator (Ideal.span {∏ i, p i}) ≠ 0) :
    gaussTwo (Ideal.span {∏ i, p i}) hI =
      FiniteGaussPhase.canonicalProductGauss p hp hcop hgood (fun _ => 2) := by
  have hpall : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hgen := primaryGenerator_span (∏ i, p i) hpall (product_primary p hprimary)
  let : Finite (O ⧸ Ideal.span {∏ i, p i}) := finite_quotient_span hpall
  let : Fintype (O ⧸ Ideal.span {∏ i, p i}) := Fintype.ofFinite _
  let : Finite (O ⧸ Ideal.span {primaryGenerator (Ideal.span {∏ i, p i})}) := finite_quotient_span hI
  let : Fintype (O ⧸ Ideal.span {primaryGenerator (Ideal.span {∏ i, p i})}) := Fintype.ofFinite _
  let e := Ideal.quotEquivOfEq (primaryGenerator_spec (Ideal.span {∏ i, p i}) hI).1
  have hsum :
      ∑ x : O ⧸ Ideal.span {primaryGenerator (Ideal.span {∏ i, p i})},
        cubicRow (Ideal.span {∏ i, p i}) hI (e x) *
          eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
            (primaryGenerator (Ideal.span {∏ i, p i})) hI x =
      ∑ x : O ⧸ Ideal.span {∏ i, p i},
        (∏ i, (canonicalSextic (Ideal.span {p i}) (hgood i) ^ 2)
          (FiniteGaussPhase.productElementCRT p hcop x i)) *
          eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
            (∏ i, p i) hpall x := by
    apply Fintype.sum_equiv e.toEquiv
    intro x
    change cubicRow (Ideal.span {∏ i, p i}) hI (e x) *
        eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
          (primaryGenerator (Ideal.span {∏ i, p i})) hI x =
      (∏ i, (canonicalSextic (Ideal.span {p i}) (hgood i) ^ 2)
        (FiniteGaussPhase.productElementCRT p hcop (e x) i)) *
        eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
          (∏ i, p i) hpall (e x)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [e, Ideal.quotEquivOfEq_mk, cubicRow_product_mk p hcop hgood hI,
      FiniteGaussPhase.productElementCRT_mk, eisTraceModChar, IdealGaussCRT.traceModChar_mk, hgen]
  change _ / _ = _ / _
  grind

theorem squarefreeGaussCoefficient_eq_canonicalProductCoefficient :
    squarefreeGaussCoefficient (Ideal.span {∏ i, p i}) =
      FiniteGaussPhase.canonicalProductCoefficient p hp hcop hgood := by
  have hpall : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hgen := primaryGenerator_span (∏ i, p i) hpall (product_primary p hprimary)
  have hI : primaryGenerator (Ideal.span {∏ i, p i}) ≠ 0 := by grind
  rw [squarefreeGaussCoefficient_eq _ (by
      apply (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
        (Ideal.span_singleton_eq_bot.not.mpr hpall)).mpr
      rw [normalizedFactors_product]
      apply Multiset.Nodup.map
      · intro i j hij
        by_contra hne
        have ht := (hcop hne).sup_eq
        rw [hij, sup_idem] at ht
        exact (inferInstance : (Ideal.span {p j}).IsMaximal).ne_top ht
      · exact Finset.univ.nodup) hI,
    gaussTwo_eq_canonicalProductGauss p hp hcop hgood hprimary hI, hgen]
  rfl

end CompletedGauss

namespace FiniteRayExpansion

variable {R : Type*} [CommRing R] [Fintype R]

noncomputable local instance : Fintype (MulChar R ℂ) := Fintype.ofFinite _

def unitFourierCoeff (f : Rˣ → ℂ) (χ : MulChar R ℂ)  :=
  (∑ u : Rˣ, f u * star (χ u)) / Fintype.card Rˣ

theorem unit_fourier_inversion (f : Rˣ → ℂ) (v : Rˣ) :
    ∑ χ : MulChar R ℂ, unitFourierCoeff f χ * χ (v : R) = f v := by
  simp_rw [unitFourierCoeff, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, FiniteRingSieve.unit_char_orthogonal]
  simp

section
variable (χ : MulChar R ℂ)

theorem norm_char_unit (u : Rˣ) : ‖χ (u : R)‖ = 1 := by
  simpa  using
    Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)

theorem norm_char_le_one (r) : ‖χ r‖ ≤ 1 := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    exact (norm_char_unit χ u).le
  · rw [MulChar.map_nonunit χ hr, norm_zero]
    norm_num

end

section
variable (f : Rˣ → ℂ)

theorem unitFourierCoeff_norm_le_average (χ) :
    ‖unitFourierCoeff f χ‖ ≤ (∑ u : Rˣ, ‖f u‖) / Fintype.card Rˣ := by
  rw [unitFourierCoeff, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ = _ := by simp only [norm_mul, norm_star, norm_char_unit, mul_one]

theorem unitFourierCoeff_norm_le (B)
    (hf : ∀ u, ‖f u‖ ≤ B) (χ) : ‖unitFourierCoeff f χ‖ ≤ B := by
  calc
    _ ≤ _ := unitFourierCoeff_norm_le_average f χ
    _ ≤ _ :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun u _ => hf u)) (by positivity)
    _ = B := by simp

end

theorem character_card_eq_units : Fintype.card (MulChar R ℂ) = Fintype.card Rˣ := by
  simpa  using
    MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity R ℂ

theorem unitFourierCoeff_sum_norm_le (f : Rˣ → ℂ) (B : ℝ)
    (hf : ∀ u, ‖f u‖ ≤ B) :
    ∑ χ : MulChar R ℂ, ‖unitFourierCoeff f χ‖ ≤ (Fintype.card Rˣ : ℝ) * B := by
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun χ _ => unitFourierCoeff_norm_le f B hf χ)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, character_card_eq_units]

section
variable (f : Rˣ → ℂ)

def zeroExtendUnits (r)  :=
  if hr : IsUnit r then f hr.unit else 0

@[simp] theorem zeroExtendUnits_unit (u : Rˣ) :
    zeroExtendUnits f (u : R) = f u := by
  rw [zeroExtendUnits, dite_eq_left u.isUnit]
  congr 1
  exact Units.ext u.isUnit.unit_spec

@[simp] theorem zeroExtendUnits_nonunit (r : R) (hr : ¬ IsUnit r) :
    zeroExtendUnits f r = 0 := dite_eq_right hr

end

theorem zeroExtendUnits_fourier (f : Rˣ → ℂ) (r : R) :
    zeroExtendUnits f r = ∑ χ : MulChar R ℂ, unitFourierCoeff f χ * χ r := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    rw [zeroExtendUnits_unit]
    exact (unit_fourier_inversion f u).symm
  · rw [zeroExtendUnits_nonunit f r hr]
    simp only [MulChar.map_nonunit _ hr, mul_zero, Finset.sum_const_zero]

theorem zeroExtendUnits_restrict (f : R → ℂ) (r) :
    zeroExtendUnits (fun u : Rˣ => f (u : R)) r = (if IsUnit r then 1 else 0) * f r := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    simp
  grind [zeroExtendUnits_nonunit]

def unitTensorCoeff (f : Rˣ → Rˣ → ℂ) (χ η)  :=
  unitFourierCoeff (fun u => unitFourierCoeff (f u) η) χ

theorem unit_tensor_fourier_inversion (f : Rˣ → Rˣ → ℂ) (u v : Rˣ) :
    ∑ χ : MulChar R ℂ, ∑ η : MulChar R ℂ,
      unitTensorCoeff f χ η * χ (u : R) * η (v : R) = f u v := by
  calc
    _ = ∑ η : MulChar R ℂ,
        (∑ χ : MulChar R ℂ, unitTensorCoeff f χ η * χ u) * η v := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro η _
      change (∑ χ : MulChar R ℂ,
        unitFourierCoeff (fun a => unitFourierCoeff (f a) η) χ * χ u) * η _ = _
      rw [unit_fourier_inversion]
    _ = _ := unit_fourier_inversion _ v

theorem unitTensorCoeff_norm_le (f : Rˣ → Rˣ → ℂ) (B)
    (hf : ∀ u v, ‖f u v‖ ≤ B) (χ η) :
    ‖unitTensorCoeff f χ η‖ ≤ B :=
  unitFourierCoeff_norm_le _ B (fun u => unitFourierCoeff_norm_le (f u) B (hf u) η) χ

theorem unitTensorCoeff_sum_norm_le (f : Rˣ → Rˣ → ℂ) (B : ℝ)
    (hf : ∀ u v, ‖f u v‖ ≤ B) :
    ∑ χ : MulChar R ℂ, ∑ η : MulChar R ℂ, ‖unitTensorCoeff f χ η‖ ≤
      (Fintype.card Rˣ : ℝ) ^ 2 * B := by
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun χ _ => Finset.sum_le_sum (fun η _ => unitTensorCoeff_norm_le f B hf χ η))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, character_card_eq_units]
      ring

def zeroExtendUnitPair (f : Rˣ → Rˣ → ℂ) (r s)  :=
  zeroExtendUnits (fun u => zeroExtendUnits (f u) s) r

theorem zeroExtendUnitPair_fourier (f : Rˣ → Rˣ → ℂ) (r s : R) :
    zeroExtendUnitPair f r s = ∑ χ : MulChar R ℂ, ∑ η : MulChar R ℂ,
      unitTensorCoeff f χ η * χ r * η s := by
  by_cases hr : IsUnit r
  · obtain ⟨u, rfl⟩ := hr
    by_cases hs : IsUnit s
    · obtain ⟨v, rfl⟩ := hs
      simp only [zeroExtendUnitPair, zeroExtendUnits_unit]
      exact (unit_tensor_fourier_inversion f u v).symm
    · simp only [zeroExtendUnitPair, zeroExtendUnits_unit, zeroExtendUnits_nonunit _ _ hs,
        MulChar.map_nonunit _ hs, mul_zero, Finset.sum_const_zero]
  · simp only [zeroExtendUnitPair, zeroExtendUnits_nonunit _ _ hr,
      MulChar.map_nonunit _ hr, mul_zero, zero_mul, Finset.sum_const_zero]

theorem zeroExtendUnitPair_restrict (f : R → R → ℂ) (r s) :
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

abbrev RayRing := O ⧸ Ideal.span {(4 : O)}

noncomputable instance rayRingFintype : Fintype RayRing := by
  letI : Finite RayRing := finite_quotient_span (by norm_num : (4 : O) ≠ 0)
  exact Fintype.ofFinite _

abbrev RayCharacter := MulChar RayRing ℂ

noncomputable instance rayCharacterFintype : Fintype RayCharacter := Fintype.ofFinite _

section
variable (χ : RayCharacter) (a : O)

def rayCharacter  :=
  χ (Ideal.Quotient.mk (Ideal.span {(4 : O)}) a)

section
variable (b : O)

theorem rayCharacter_mul :
    rayCharacter χ (a * b) = rayCharacter χ a * rayCharacter χ b := by
  simp only [rayCharacter, map_mul]

theorem rayCharacter_eq_of_mod_four (h : 4 ∣ a - b) :
    rayCharacter χ a = rayCharacter χ b := by
  unfold rayCharacter
  congr 1
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)

end

end

def rayMask (a : O) : ℂ :=
  if IsUnit (Ideal.Quotient.mk (Ideal.span { 4 }) a) then 1 else 0

theorem rayRing_card : Fintype.card RayRing = 16 := by
  simpa  using rational_modulus_card 4 (by decide)

theorem rayUnit_card_le : Fintype.card RayRingˣ ≤ 16 := by
  calc
    _ ≤ _ := Fintype.card_le_of_injective _ Units.val_injective
    _ = 16 := rayRing_card

theorem rayCharacter_card_le : Fintype.card RayCharacter ≤ 16 := by
  rw [character_card_eq_units]
  exact rayUnit_card_le

section
variable (f : RayRing → ℂ)

def phaseCoeff (χ : RayCharacter)  :=
  unitFourierCoeff (fun u : RayRingˣ => f u) χ

theorem phase_expansion (a) :
    rayMask a * f (Ideal.Quotient.mk (Ideal.span {(4 : O)}) a) =
      ∑ χ : RayCharacter, phaseCoeff f χ * rayCharacter χ a := by
  rw [rayMask, ← zeroExtendUnits_restrict]
  exact zeroExtendUnits_fourier _ _

section
variable (B : ℝ) (hf : ∀ u : RayRingˣ, ‖f (u : RayRing)‖ ≤ B)
include hf

theorem phaseCoeff_norm_le (χ) :
    ‖phaseCoeff f χ‖ ≤ B := unitFourierCoeff_norm_le _ B hf χ

theorem phaseCoeff_sum_norm_le :
    ∑ χ : RayCharacter, ‖phaseCoeff f χ‖ ≤ 16 * B := (unitFourierCoeff_sum_norm_le _ B hf).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast rayUnit_card_le) ((norm_nonneg _).trans (hf 1)))

end

end

section
variable (f : RayRing → RayRing → ℂ)

def pairCoeff (χ η : RayCharacter)  :=
  unitTensorCoeff (fun u v : RayRingˣ => f u v) χ η

theorem pair_phase_expansion (a b) :
    rayMask a * rayMask b *
      f (Ideal.Quotient.mk (Ideal.span {(4 : O)}) a)
        (Ideal.Quotient.mk (Ideal.span {(4 : O)}) b) =
      ∑ χ : RayCharacter, ∑ η : RayCharacter,
        pairCoeff f χ η * rayCharacter χ a * rayCharacter η b := by
  rw [rayMask, rayMask, ← zeroExtendUnitPair_restrict]
  exact zeroExtendUnitPair_fourier _ _ _

theorem pairCoeff_sum_norm_le (B)
    (hf : ∀ u v : RayRingˣ, ‖f u (v : RayRing)‖ ≤ B) :
    ∑ χ : RayCharacter, ∑ η : RayCharacter, ‖pairCoeff f χ η‖ ≤ 256 * B := (unitTensorCoeff_sum_norm_le _ B hf).trans (mul_le_mul_of_nonneg_right (by
      have h : (Fintype.card RayRingˣ : ℝ) ≤ 16 := by exact_mod_cast rayUnit_card_le
      nlinarith) ((norm_nonneg _).trans (hf 1 1)))

end

theorem quadraticRayValue_bounds (r) :
    ‖quadraticRayValue r‖ ≤ 2 ∧ ‖(quadraticRayValue r)⁻¹‖ ≤ 1 := by
  rcases r with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [quadraticRayValue, breveGaussianFourTerms_formula, zpow_neg,
      Complex.I_sq, Complex.I_pow_three, Complex.inv_I,
      ZMod.val] <;>
    ring_nf <;> norm_num [Complex.I_sq, Complex.inv_I]

theorem fixedGQuotientValue_norm_le_two (r : RayRing) : ‖fixedGQuotientValue r‖ ≤ 2 := by
  let : Fintype (O ⧸ cubicTwoIdeal) := Fintype.ofFinite _
  let χ : MulChar (O ⧸ cubicTwoIdeal) ℂ :=
    (cubicChar cubicTwoIdeal cubicTwoIdeal_good).ringHomComp eisEmbedding
  let x := Ideal.Quotient.mk cubicTwoIdeal (lift (residueQuotientFour r))
  change ‖(χ x)⁻¹ * quadraticRayValue (residueQuotientFour r)‖ ≤ 2
  rw [norm_mul]
  calc
    _ ≤ _ := mul_le_mul (by simpa only [MulChar.inv_apply_eq_inv'] using norm_char_le_one χ⁻¹ x) (quadraticRayValue_bounds _).1 (norm_nonneg _) (by norm_num)
    _ = 2 := by norm_num

def gCoeff  := phaseCoeff fixedGQuotientValue

theorem gCoeff_sum_norm_le : ∑ χ : RayCharacter, ‖gCoeff χ‖ ≤ 32 := (phaseCoeff_sum_norm_le _ 2 (fun u => fixedGQuotientValue_norm_le_two u)).trans_eq (by norm_num)

theorem fixedG_character_expansion (a) :
    rayMask a * fixedGQuotientValue (Ideal.Quotient.mk (Ideal.span {(4 : O)}) a) =
      ∑ χ : RayCharacter, gCoeff χ * rayCharacter χ a := phase_expansion _ a

section
variable (r s : RayRing)

def crossQuotientPhase  :=
  MixedCrossSeparation.quadraticRayPair (residueQuotientFour r) (residueQuotientFour s)

theorem crossQuotientPhase_norm_le_two : ‖crossQuotientPhase r s‖ ≤ 2 := by
  unfold crossQuotientPhase MixedCrossSeparation.quadraticRayPair
  rw [div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (quadraticRayValue_bounds _).1
        (mul_le_mul (quadraticRayValue_bounds _).2 (quadraticRayValue_bounds _).2
          (norm_nonneg _) (by norm_num))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = 2 := by norm_num

end

def crossCoeff  := pairCoeff crossQuotientPhase

theorem crossCoeff_sum_norm_le :
    ∑ χ : RayCharacter, ∑ η : RayCharacter, ‖crossCoeff χ η‖ ≤ 512 := (pairCoeff_sum_norm_le _ 2 (fun u v => crossQuotientPhase_norm_le_two u v)).trans_eq (by norm_num)

theorem quadraticRayPair_character_expansion (a b) :
    rayMask a * rayMask b * MixedCrossSeparation.quadraticRayPair (residue a) (residue b) =
      ∑ χ : RayCharacter, ∑ η : RayCharacter,
        crossCoeff χ η * rayCharacter χ a * rayCharacter η b := by
  simpa only [crossCoeff, crossQuotientPhase, residueQuotientFour_mk] using
    pair_phase_expansion crossQuotientPhase a b
