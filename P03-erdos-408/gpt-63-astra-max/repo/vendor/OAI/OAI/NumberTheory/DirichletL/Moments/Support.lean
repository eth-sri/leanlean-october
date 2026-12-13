module

public import OAI.NumberTheory.DirichletL.Moments.Canonical
public import OAI.NumberTheory.DirichletL.Moments.Mask

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonSupport
open scoped Classical
open CenteredMomentCorrelation
variable {A : Type*} [CommRing A]

abbrev Residue (d : A) := A ⧸ ⟮d⟯

section
variable (d a : A) (h : IsCoprime d a)

def principalCRT :
    Residue (d * a) ≃+* Residue d × Residue a :=
  Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton d a).symm |>.trans
    <| Ideal.quotientMulEquivQuotientProd ⟮d⟯ ⟮a⟯
      <| Ideal.isCoprime_span_singleton_iff d a |>.mpr h

@[simp] theorem principalCRT_mk (x : A) :
    principalCRT d a h (Ideal.Quotient.mk _ x) =
      (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x) := rfl

end

lemma coprime_mul_dvd_iff (d a n : A) (h : IsCoprime d a) :
    d * a ∣ n ↔ d ∣ n ∧ a ∣ n := by
  constructor
  · intro hn
    exact ⟨dvd_mul_right d a |>.trans hn, dvd_mul_left a d |>.trans hn⟩
  · rintro ⟨hd, ha⟩
    exact h.mul_dvd hd ha

theorem full_product_congruence (D E a b n : A)
    (ha : IsCoprime (D * E) a) (hb : IsCoprime (D * E) b) (hab : IsCoprime a b) :
    D * a * (E * b) ∣ n ↔ D * E ∣ n ∧ a ∣ n ∧ b ∣ n := by
  rw [show D * a * (E * b) = D * E * (a * b) by ring, coprime_mul_dvd_iff _ _ _ <| ha.mul_right hb, coprime_mul_dvd_iff _ _ _ hab]

theorem isUnit_residue_of_coprime (d a : A) (h : IsCoprime d a) :
    IsUnit <| Ideal.Quotient.mk ⟮d⟯ a := by
  obtain ⟨u, v, huv⟩ := h
  apply IsUnit.of_mul_eq_one <| Ideal.Quotient.mk ⟮d⟯ v
  simpa only [map_add, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span <| Set.mem_singleton d, mul_zero, zero_mul, zero_add, mul_comm] using (congrArg (Ideal.Quotient.mk ⟮d⟯) huv)

lemma residue_eq_zero_iff_dvd (d n : A) :
    Ideal.Quotient.mk ⟮d⟯ n = 0 ↔ d ∣ n := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem full_congruence_split (D E a b x y j : A)
    (ha : IsCoprime (D * E) a) (hb : IsCoprime (D * E) b) (hab : IsCoprime a b) :
    D * a * (E * b) ∣ E * b * x - D * a * y - j ↔
      D * E ∣ E * (b * x) - D * (a * y) - j ∧
      Ideal.Quotient.mk ⟮a⟯ (E * b * x) = Ideal.Quotient.mk _ j ∧
      Ideal.Quotient.mk ⟮b⟯ (D * a * y) = Ideal.Quotient.mk _ (-j) := by
  rw [full_product_congruence D E a b _ ha hb hab]
  refine and_congr (by rw [show E * b * x - D * a * y - j = E * (b * x) - D * (a * y) - j by ring]) <| and_congr ?_ ?_
  · rw [← residue_eq_zero_iff_dvd]
    simp only [map_sub, map_mul, residue_eq_zero_iff_dvd a a |>.mpr dvd_rfl, mul_zero, zero_mul, sub_zero]
    exact sub_eq_zero
  · rw [← residue_eq_zero_iff_dvd]
    simp only [map_sub, map_mul, residue_eq_zero_iff_dvd b b |>.mpr dvd_rfl, mul_zero, zero_mul, zero_sub, map_neg]
    constructor <;> intro h <;> linear_combination -h

theorem sum_residual_constraints
    {X Y S T : Type*} [Fintype X] [Fintype Y] [CommRing S] [CommRing T]
    [Fintype S] [Fintype T]
    (p : X → Y → Prop) [∀ x y, Decidable <| p x y]
    (f : X → ℂ) (g : Y → ℂ) (α : S → ℂ) (β : T → ℂ)
    (a : Sˣ) (b : Tˣ) (j : S) (k : T) :
    (∑ x : X × S, ∑ y : Y × T,
      if p x.1 y.1 ∧ (a : S) * x.2 = j ∧ (b : T) * y.2 = k
      then f x.1 * α x.2 * star (g y.1 * β y.2) else 0) =
    (∑ x : X, ∑ y : Y, if p x y then f x * star (g y) else 0) *
      α ((↑a⁻¹ : S) * j) * star (β <| (↑b⁻¹ : T) * k) := by
  have ha (x : S) : (a : S) * x = j ↔ x = (↑a⁻¹ : S) * j := by
    constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      simp [*]
  have hb (y : T) : (b : T) * y = k ↔ y = (↑b⁻¹ : T) * k := by
    constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      simp [*]
  simp only [Fintype.sum_prod_type, ha, hb]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : p x y
  · simp only [h, true_and, star_mul]
    simp [ite_and, Finset.sum_ite_eq', mul_assoc, mul_left_comm, mul_comm]
  · simp [h]

theorem fullCorrelation_unit_change
    {X Y R : Type*} [CommRing X] [CommRing Y] [CommRing R]
    [Fintype X] [Fintype Y]
    (left : X → R) (right : Y → R) (χ : MulChar X ℂ) (ψ : MulChar Y ℂ)
    (u : Xˣ) (v : Yˣ) (j : R) :
    fullCorrelation (fun x => left <| (u : X) * x) (fun y => right <| (v : Y) * y) χ ψ j =
      χ (↑u⁻¹ : X) * star (ψ (↑v⁻¹ : Y)) * fullCorrelation left right χ ψ j := by
  have hχ (x : X) : χ x = χ (↑u⁻¹ : X) * χ ((u : X) * x) := by
    rw [← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
  have hψ (y : Y) : ψ y = ψ (↑v⁻¹ : Y) * ψ ((v : Y) * y) := by
    rw [← map_mul, ← mul_assoc, Units.inv_mul, one_mul]
  unfold fullCorrelation
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv u.mulLeft
  intro x
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv v.mulLeft
  intro y
  simp only [Units.mulLeft_apply]
  by_cases h : left ((u : X) * x) - right ((v : Y) * y) = j
  · simp only [h, ite_true]
    rw [hχ x, hψ y, star_mul]
    ring
  · simp only [h, ite_false, mul_zero]

lemma character_unit_inverse {X : Type*} [CommRing X] [Fintype X]
    (χ : MulChar X ℂ) (u : Xˣ) : χ (↑u⁻¹ : X) = star (χ (u : X)) := by
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]

section
variable (d a : A) (h : IsCoprime d a)

def residueUnit : (Residue d)ˣ :=
  isUnit_residue_of_coprime d a h |>.unit

@[simp] theorem residueUnit_coe :
    (residueUnit d a h : Residue d) = Ideal.Quotient.mk _ a :=
  isUnit_residue_of_coprime d a h |>.unit_spec

end

variable (D E a b : A)

section
variable (hDb : IsCoprime D b) (hEa : IsCoprime E a) [Fintype <| Residue D] [Fintype <| Residue E]
  (χD : MulChar (Residue D) ℂ) (χE : MulChar (Residue E) ℂ) (j : A)

def scaledCommonCorrelation : ℂ :=
  fullCorrelation
    (fun x => scaledResidue D E (D * E) rfl <| Ideal.Quotient.mk _ b * x)
    (fun y => scaledResidue E D (D * E) (mul_comm _ _) <| Ideal.Quotient.mk _ a * y)
    χD χE <| Ideal.Quotient.mk _ j

include hDb hEa in
theorem scaledCommonCorrelation_eq :
    scaledCommonCorrelation D E a b χD χE j =
      star (χD <| Ideal.Quotient.mk _ b) * χE (Ideal.Quotient.mk _ a) *
        fullModulusCorrelation D E χD χE j := by
  simpa only [residueUnit_coe, character_unit_inverse, star_star,
    scaledCommonCorrelation, fullModulusCorrelation] using (fullCorrelation_unit_change
      (scaledResidue D E (D * E) rfl) (scaledResidue E D (D * E) <| mul_comm _ _)
      χD χE (residueUnit D b hDb) (residueUnit E a hEa) <| Ideal.Quotient.mk _ j)

end

variable (ha : IsCoprime (D * E) a) (hb : IsCoprime (D * E) b) (hab : IsCoprime a b)
  [Fintype <| Residue D] [Fintype <| Residue E] [Fintype <| Residue a] [Fintype <| Residue b]
  [Fintype <| Residue <| D * a] [Fintype <| Residue <| E * b] (χD : MulChar (Residue D) ℂ)
  (χE : MulChar (Residue E) ℂ) (χa : MulChar (Residue a) ℂ) (χb : MulChar (Residue b) ℂ)
  (χDa : MulChar (Residue <| D * a) ℂ) (χEb : MulChar (Residue <| E * b) ℂ)
  (hχDa : ∀ x : A, χDa (Ideal.Quotient.mk _ x) =
    χD (Ideal.Quotient.mk _ x) * χa (Ideal.Quotient.mk _ x))
  (hχEb : ∀ x : A, χEb (Ideal.Quotient.mk _ x) =
    χE (Ideal.Quotient.mk _ x) * χb (Ideal.Quotient.mk _ x))
  (j : A)
include ha hb hab hχDa hχEb

theorem fullModulusCorrelation_extract :
    let α := residueUnit a (E * b) <| (IsCoprime.mul_left_iff.mp ha |>.2.symm).mul_right hab
    let β := residueUnit b (D * a) <| (IsCoprime.mul_left_iff.mp hb |>.1.symm).mul_right hab.symm
    fullModulusCorrelation (D * a) (E * b) χDa χEb j =
      scaledCommonCorrelation D E a b χD χE j *
        χa ((↑α⁻¹ : Residue a) * Ideal.Quotient.mk _ j) *
        star (χb <| (↑β⁻¹ : Residue b) * Ideal.Quotient.mk _ (-j)) := by
  dsimp only
  let e₁ := principalCRT D a (IsCoprime.mul_left_iff.mp ha).1
  let e₂ := principalCRT E b (IsCoprime.mul_left_iff.mp hb).2
  let α := residueUnit a (E * b) <| (IsCoprime.mul_left_iff.mp ha |>.2.symm).mul_right hab
  let β := residueUnit b (D * a) <| (IsCoprime.mul_left_iff.mp hb |>.1.symm).mul_right hab.symm
  let p := fun x : Residue D => fun y : Residue E =>
    scaledResidue D E (D * E) rfl (Ideal.Quotient.mk _ b * x) -
      scaledResidue E D (D * E) (mul_comm _ _) (Ideal.Quotient.mk _ a * y) =
        Ideal.Quotient.mk _ j
  have hextract : fullModulusCorrelation (D * a) (E * b) χDa χEb j =
      ∑ x : Residue D × Residue a, ∑ y : Residue E × Residue b,
        if p x.1 y.1 ∧ (α : Residue a) * x.2 = Ideal.Quotient.mk _ j ∧
          (β : Residue b) * y.2 = Ideal.Quotient.mk _ (-j)
        then χD x.1 * χa x.2 * star (χE y.1 * χb y.2) else 0 := by
    unfold fullModulusCorrelation fullCorrelation
    apply Fintype.sum_equiv e₁.toEquiv
    intro x
    apply Fintype.sum_equiv e₂.toEquiv
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [e₁, e₂, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, principalCRT_mk,
      hχDa, hχEb, p, α, β, residueUnit_coe, ← map_mul]
    rw [scaledResidue_congruence, scaledResidue_congruence,
      full_congruence_split D E a b x y j ha hb hab]
    split_ifs <;> rfl
  rw [hextract, sum_residual_constraints]
  rfl

theorem fullModulusCorrelation_complete_support :
    fullModulusCorrelation (D * a) (E * b) χDa χEb j =
      fullModulusCorrelation D E χD χE j *
        (χE (Ideal.Quotient.mk _ a) * star (χa <| Ideal.Quotient.mk _ E)) *
        (χb (Ideal.Quotient.mk _ D) * star (χD <| Ideal.Quotient.mk _ b)) *
        (χb (Ideal.Quotient.mk _ a) * star (χa <| Ideal.Quotient.mk _ b)) *
        χa (Ideal.Quotient.mk _ j) * star (χb <| Ideal.Quotient.mk _ <| -j) := by
  rw [fullModulusCorrelation_extract D E a b ha hb hab χD χE χa χb χDa χEb hχDa hχEb j,
    scaledCommonCorrelation_eq D E a b (IsCoprime.mul_left_iff.mp hb).1
    (IsCoprime.mul_left_iff.mp ha).2 χD χE j]
  simp only [map_mul, character_unit_inverse, residueUnit_coe, star_mul, star_star]
  ring

end OAI.SevenEighths.CenteredMomentCommonSupport

namespace OAI.SevenEighths.CenteredMomentSupportedCorrelation
open scoped Classical
open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentCorrelation
open CenteredMomentCommonSupport

section
variable (d : Eis) (hd : Supported ⟮d⟯)

def supportedModulusCharacter :
    MulChar (Residue d) ℂ where
  toFun x := Quotient.liftOn' x (fun z => idealRowHom z ⟮d⟯) <| by
    intro x y hxy
    exact idealRowHom_congr_mod _ x y <| ⟮d⟯.quotientRel_def.mp hxy
  map_one' := idealRowHom_one_supported _ hd
  map_mul' := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact idealRowHom_argument_mul x y _
  map_nonunit' := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change idealRowHom x ⟮d⟯ = 0
    by_contra hn
    have hm := idealRowHom_sixth_mask x ⟮d⟯ hd
    rw [idealRowHom_argument_pow x 6 _ hd, Ideal.isCoprime_span_singleton_iff] at hm
    have hcop : IsCoprime d x := by
      by_contra h
      rw [ite_eq_right h] at hm
      exact pow_ne_zero 6 hn hm
    exact hx <| isUnit_residue_of_coprime d x hcop

@[simp] theorem supportedModulusCharacter_mk (x : Eis) :
    supportedModulusCharacter d hd (Ideal.Quotient.mk _ x) = idealRowHom x ⟮d⟯ := rfl

end

section
variable (d a : Eis) (hd : Supported ⟮d⟯) (ha : Supported ⟮a⟯)
include hd ha

lemma supported_mul_elements :
    Supported ⟮d * a⟯ := by
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact supported_mul_iff _ _ |>.mpr ⟨hd, ha⟩

theorem supportedModulusCharacter_mul (x : Eis) :
    supportedModulusCharacter (d * a) (supported_mul_elements d a hd ha) (Ideal.Quotient.mk _ x) =
      supportedModulusCharacter d hd (Ideal.Quotient.mk _ x) *
        supportedModulusCharacter a ha (Ideal.Quotient.mk _ x) := by
  simp only [supportedModulusCharacter_mk, ← Ideal.span_singleton_mul_span_singleton, map_mul]

end

section
variable (a b : Eis)

lemma sexticReciprocityPhase_symm :
    sexticReciprocityPhase a b = sexticReciprocityPhase b a := congrArg (fun z : ℤ => (z : ℂ)) <| QuadraticAllOddCRT.quadraticRaySign_symm _ _

@[simp] lemma star_sexticReciprocityPhase :
    star (sexticReciprocityPhase a b) = sexticReciprocityPhase a b := by
  simp only [sexticReciprocityPhase, star_intCast]

theorem supported_opposite_phase
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (hpa : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a - 1)
    (hpb : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b - 1)
    (hcop : IsCoprime a b) [Fintype <| Residue a] :
    idealRowHom a ⟮b⟯ * star (idealRowHom b ⟮a⟯) =
      sexticReciprocityPhase a b := by
  rw [idealRowHom_primary_reciprocity b a hpb hpa hb ha,
    sexticReciprocityPhase_symm b a, mul_assoc]
  have hn := supportedModulusCharacter a ha |>.apply_ne_zero_iff.mpr <| isUnit_residue_of_coprime a b hcop
  have heq : idealRowHom b ⟮a⟯ * star (idealRowHom b ⟮a⟯) = 1 := by
    change supportedModulusCharacter a ha (Ideal.Quotient.mk _ b) *
      star (supportedModulusCharacter a ha <| Ideal.Quotient.mk _ b) = 1
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    exact mul_inv_cancel₀ hn
  rw [heq, mul_one]

end

def supportedCorrelation (u v : Eis)
    (hu : Supported ⟮u⟯) (hv : Supported ⟮v⟯)
    [Fintype <| Residue u] [Fintype <| Residue v] (j : Eis) : ℂ :=
  fullModulusCorrelation u v (supportedModulusCharacter u hu) (supportedModulusCharacter v hv) j

theorem supported_complete_common_support (D E a b : Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (hpD : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ D - 1)
    (hpE : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ E - 1)
    (hpa : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a - 1)
    (hpb : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b - 1)
    (hcopA : IsCoprime (D * E) a) (hcopB : IsCoprime (D * E) b) (hab : IsCoprime a b)
    [Fintype <| Residue D] [Fintype <| Residue E]
    [Fintype <| Residue a] [Fintype <| Residue b]
    [Fintype <| Residue <| D * a] [Fintype <| Residue <| E * b] (j : Eis) :
    supportedCorrelation (D * a) (E * b)
      (supported_mul_elements D a hD ha) (supported_mul_elements E b hE hb) j =
      supportedCorrelation D E hD hE j * sexticReciprocityPhase a E *
        star (sexticReciprocityPhase b D) * sexticReciprocityPhase a b *
        idealRowHom j ⟮a⟯ * star (idealRowHom (-j) ⟮b⟯) := by
  unfold supportedCorrelation
  rw [fullModulusCorrelation_complete_support D E a b hcopA hcopB hab
    (supportedModulusCharacter D hD) (supportedModulusCharacter E hE)
    (supportedModulusCharacter a ha) (supportedModulusCharacter b hb)
    (supportedModulusCharacter (D * a) <| supported_mul_elements D a hD ha)
    (supportedModulusCharacter (E * b) <| supported_mul_elements E b hE hb)
    (supportedModulusCharacter_mul D a hD ha) (supportedModulusCharacter_mul E b hE hb) j]
  simp only [supportedModulusCharacter_mk]
  rw [supported_opposite_phase a E ha hE hpa hpE (IsCoprime.mul_left_iff.mp hcopA).2.symm,
    supported_opposite_phase D b hD hb hpD hpb (IsCoprime.mul_left_iff.mp hcopB).1,
    supported_opposite_phase a b ha hb hpa hpb hab,
    sexticReciprocityPhase_symm D b, star_sexticReciprocityPhase]

lemma supported_element_ne_zero (d : Eis) (hd : Supported ⟮d⟯) : d ≠ 0 := fun h => hd.1 <| by simp [h]

def actualCorrelation (u v : Eis)
    (hu : Supported ⟮u⟯) (hv : Supported ⟮v⟯) (j : Eis) : ℂ := by
  letI := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero u hu
  letI := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero v hv
  letI : Fintype <| Residue u := Fintype.ofFinite _
  letI : Fintype <| Residue v := Fintype.ofFinite _
  exact supportedCorrelation u v hu hv j

def completeSupportExtension (D E : Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (j a b : Eis) : ℂ :=
  actualCorrelation D E hD hE j * sexticReciprocityPhase a E *
    star (sexticReciprocityPhase b D) * sexticReciprocityPhase a b *
    idealRowHom j ⟮a⟯ * star (idealRowHom (-j) ⟮b⟯)

theorem actual_complete_common_support (D E a b : Eis)
    (hD : Supported ⟮D⟯) (hE : Supported ⟮E⟯)
    (ha : Supported ⟮a⟯) (hb : Supported ⟮b⟯)
    (hpD : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ D - 1)
    (hpE : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ E - 1)
    (hpa : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a - 1)
    (hpb : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b - 1)
    (hcopA : IsCoprime (D * E) a) (hcopB : IsCoprime (D * E) b) (hab : IsCoprime a b)
    (j : Eis) :
    actualCorrelation (D * a) (E * b)
      (supported_mul_elements D a hD ha) (supported_mul_elements E b hE hb) j =
      completeSupportExtension D E hD hE j a b := by
  let := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero D hD
  let := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero E hE
  let := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero a ha
  let := ConcreteTraceCRT.finite_quotient_span <| supported_element_ne_zero b hb
  let := ConcreteTraceCRT.finite_quotient_span
    <| mul_ne_zero (supported_element_ne_zero D hD) <| supported_element_ne_zero a ha
  let := ConcreteTraceCRT.finite_quotient_span
    <| mul_ne_zero (supported_element_ne_zero E hE) <| supported_element_ne_zero b hb
  let : Fintype <| Residue D := Fintype.ofFinite _
  let : Fintype <| Residue E := Fintype.ofFinite _
  let : Fintype <| Residue a := Fintype.ofFinite _
  let : Fintype <| Residue b := Fintype.ofFinite _
  let : Fintype <| Residue <| D * a := Fintype.ofFinite _
  let : Fintype <| Residue <| E * b := Fintype.ofFinite _
  exact supported_complete_common_support D E a b hD hE ha hb hpD hpE hpa hpb hcopA hcopB hab j

end OAI.SevenEighths.CenteredMomentSupportedCorrelation

namespace OAI.SevenEighths.CenteredMomentSupport
open scoped Classical
open UniqueFactorizationMonoid IdealMobiusDivisorSum CanonicalQuadraticSieve

section
variable (I : EisIdeal)

section
variable (S : EisIdeals)

def supportExtract : EisIdeal :=
  normalizedFactors I |>.filter (fun P => P ∈ S) |>.prod

def supportResidual : EisIdeal :=
  normalizedFactors I |>.filter (fun P => P ∉ S) |>.prod

theorem supportExtract_factors :
    normalizedFactors (supportExtract I S) = (normalizedFactors I).filter (· ∈ S) :=
  normalizedFactors_prod_eq_self_of_subset fun _ h => Multiset.mem_filter.mp h |>.1

theorem supportResidual_factors :
    normalizedFactors (supportResidual I S) = (normalizedFactors I).filter (· ∉ S) :=
  normalizedFactors_prod_eq_self_of_subset fun _ h => Multiset.mem_filter.mp h |>.1

theorem supportExtract_ne_zero : supportExtract I S ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors fun _ h => Multiset.mem_filter.mp h |>.1

theorem supportResidual_ne_zero : supportResidual I S ≠ 0 :=
  prod_ne_zero_of_subset_normalizedFactors fun _ h => Multiset.mem_filter.mp h |>.1

end

theorem support_reconstruct (hI : I ≠ 0) (S : EisIdeals) :
    supportExtract I S * supportResidual I S = I := by
  rw [supportExtract, supportResidual, ← Multiset.prod_add, Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self hI

variable (S : EisIdeals)

theorem supportExtract_support :
    primeSupport (supportExtract I S) = primeSupport I ∩ S := by
  ext P
  simp [primeSupport, supportExtract_factors]

theorem supportResidual_support :
    primeSupport (supportResidual I S) = primeSupport I \ S := by
  ext P
  simp [primeSupport, supportResidual_factors]

end

theorem supportExtract_count (I P : EisIdeal) (S : EisIdeals) :
    (normalizedFactors <| supportExtract I S).count P =
      if P ∈ S then normalizedFactors I |>.count P else 0 := by
  rw [supportExtract_factors, Multiset.count_filter]

section
variable (I : EisIdeal) (hI : Supported I) (S : EisIdeals)
include hI

theorem supportExtract_supported :
    Supported <| supportExtract I S := by
  refine ⟨supportExtract_ne_zero I S, ?_⟩
  intro P hP
  rw [supportExtract_factors] at hP
  exact hI.2 P (Multiset.mem_filter.mp hP).1

theorem supportResidual_supported :
    Supported <| supportResidual I S := by
  refine ⟨supportResidual_ne_zero I S, ?_⟩
  intro P hP
  rw [supportResidual_factors] at hP
  exact hI.2 P (Multiset.mem_filter.mp hP).1

end

section
variable (I J : EisIdeal)

theorem extracted_residual_coprime (S : EisIdeals) :
    IsCoprime (supportExtract I S) <| supportResidual J S := by
  apply IdealCoprimeSieveOperator.primeSupport_disjoint_iff
    (supportExtract_ne_zero I S) (supportResidual_ne_zero J S) |>.mp
  rw [supportExtract_support, supportResidual_support]
  exact Finset.disjoint_left.mpr <| by
    grind

theorem common_support_residual_coprime :
    let S := primeSupport I ∩ primeSupport J
    IsCoprime (supportResidual I S) (supportResidual J S) := by
  dsimp only
  apply IdealCoprimeSieveOperator.primeSupport_disjoint_iff
    (supportResidual_ne_zero I _) (supportResidual_ne_zero J _) |>.mp
  rw [supportResidual_support, supportResidual_support]
  apply Finset.disjoint_left.mpr
  grind

variable (hI : I ≠ 0) (hJ : J ≠ 0) (S : EisIdeals)
include hI hJ

theorem supportExtract_mul :
    supportExtract (I * J) S = supportExtract I S * supportExtract J S := by
  simp only [supportExtract, normalizedFactors_mul hI hJ, Multiset.filter_add, Multiset.prod_add]

theorem supportResidual_mul :
    supportResidual (I * J) S = supportResidual I S * supportResidual J S := by
  simp only [supportResidual, normalizedFactors_mul hI hJ, Multiset.filter_add, Multiset.prod_add]

end

theorem supportExtract_prime (P : EisIdeal) (hP : Prime P) (S : EisIdeals) :
    supportExtract P S = if P ∈ S then P else 1 := by
  have hf : normalizedFactors P = {P} := by
    simpa using (normalizedFactors_prod_of_prime (m := ({P} : Multiset EisIdeal))
      <| by simp [*])
  simp only [supportExtract, hf, Multiset.filter_singleton]
  split_ifs <;> simp

section
variable {ι : Type*} (T : Finset ι) (p : ι → EisIdeal) (hp : ∀ i ∈ T, p i ≠ 0)
  (S : EisIdeals)
include hp

theorem supportExtract_prod :
    supportExtract (∏ i ∈ T, p i) S = ∏ i ∈ T, supportExtract (p i) S := by
  induction T using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, supportExtract, normalizedFactors_one, Multiset.filter_zero, Multiset.prod_zero]
  | cons i T hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      supportExtract_mul _ _ (hp i <| Finset.mem_cons_self _ _)
        (Finset.prod_ne_zero_iff.mpr fun j hj => hp j <| Finset.mem_cons_of_mem hj) S,
      ih fun j hj => hp j <| Finset.mem_cons_of_mem hj]

theorem supportResidual_prod :
    supportResidual (∏ i ∈ T, p i) S = ∏ i ∈ T, supportResidual (p i) S := by
  induction T using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty, supportResidual, normalizedFactors_one, Multiset.filter_zero, Multiset.prod_zero]
  | cons i T hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      supportResidual_mul _ _ (hp i <| Finset.mem_cons_self _ _)
        (Finset.prod_ne_zero_iff.mpr fun j hj => hp j <| Finset.mem_cons_of_mem hj) S,
      ih fun j hj => hp j <| Finset.mem_cons_of_mem hj]

end
open CompletedGauss hiding primeSupport
open CenteredMomentSupportedCorrelation

def idealCorrelation (I J : EisIdeal) (hI : Supported I) (hJ : Supported J) (j : Eis) : ℂ :=
  actualCorrelation (primaryGenerator I) (primaryGenerator J)
    (supported_span_primaryGenerator_iff I |>.mpr hI) (supported_span_primaryGenerator_iff J |>.mpr hJ) j

end OAI.SevenEighths.CenteredMomentSupport
