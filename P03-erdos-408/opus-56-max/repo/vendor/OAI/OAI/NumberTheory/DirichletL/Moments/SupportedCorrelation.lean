module

public import OAI.NumberTheory.DirichletL.Moments.CommonSupport
public import OAI.NumberTheory.DirichletL.Moments.Mask

@[expose] public noncomputable section

namespace OAI

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentSupportedCorrelation

open CanonicalRowCompletion CanonicalQuadraticSieve CenteredMomentCorrelation CenteredMomentCommonSupport

section
variable (d : O) (hd : Supported (Ideal.span {d}))

def supportedModulusCharacter :
    MulChar (Residue d) ℂ where
  toFun x := Quotient.liftOn' x (fun z => idealRowHom z (Ideal.span {d})) (by
    intro x y hxy
    exact idealRowHom_congr_mod _ x y ((Ideal.span {d}).quotientRel_def.mp hxy))
  map_one' := idealRowHom_one_supported _ hd
  map_mul' := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact idealRowHom_argument_mul x y _
  map_nonunit' := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change idealRowHom x (Ideal.span {d}) = 0
    by_contra hn
    have hm := idealRowHom_sixth_mask x (Ideal.span {d}) hd
    rw [idealRowHom_argument_pow x 6 _ hd, Ideal.isCoprime_span_singleton_iff] at hm
    have hcop : IsCoprime d x := by
      grind
    exact hx (isUnit_residue_of_coprime d x hcop)

@[simp] theorem supportedModulusCharacter_mk (x : O) :
    supportedModulusCharacter d hd (Ideal.Quotient.mk _ x) = idealRowHom x (Ideal.span {d}) := rfl

end

section
variable (d a : O) (hd : Supported (Ideal.span {d})) (ha : Supported (Ideal.span {a}))
include hd ha

lemma supported_mul_elements :
    Supported (Ideal.span {d * a}) := by
  rw [← Ideal.span_singleton_mul_span_singleton]
  exact (supported_mul_iff _ _).mpr ⟨hd, ha⟩

theorem supportedModulusCharacter_mul (x) :
    supportedModulusCharacter (d * a) (supported_mul_elements d a hd ha) (Ideal.Quotient.mk _ x) =
      supportedModulusCharacter d hd (Ideal.Quotient.mk _ x) *
        supportedModulusCharacter a ha (Ideal.Quotient.mk _ x) := by
  simp only [supportedModulusCharacter_mk, ← Ideal.span_singleton_mul_span_singleton, map_mul]

end

section
variable (a b : O)

lemma sexticReciprocityPhase_symm :
    sexticReciprocityPhase a b = sexticReciprocityPhase b a := congrArg (fun z : ℤ => (z : ℂ)) (QuadraticAllOddCRT.quadraticRaySign_symm _ _)

@[simp] lemma star_sexticReciprocityPhase :
    star (sexticReciprocityPhase a b) = sexticReciprocityPhase a b := by
  simp only [sexticReciprocityPhase, star_intCast]

theorem supported_opposite_phase
    (ha : Supported (Ideal.span {a})) (hb : Supported (Ideal.span {b}))
    (hpa : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a - 1)
    (hpb : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b - 1)
    (hcop : IsCoprime a b) [Fintype (Residue a)] :
    idealRowHom a (Ideal.span {b}) * star (idealRowHom b (Ideal.span {a})) =
      sexticReciprocityPhase a b := by
  rw [idealRowHom_primary_reciprocity b a hpb hpa hb ha,
    sexticReciprocityPhase_symm b a, mul_assoc]
  have hn := (supportedModulusCharacter a ha).apply_ne_zero_iff.mpr (isUnit_residue_of_coprime a b hcop)
  have heq : idealRowHom b (Ideal.span {a}) * star (idealRowHom b (Ideal.span {a})) = 1 := by
    change supportedModulusCharacter a ha (Ideal.Quotient.mk _ b) *
      star (supportedModulusCharacter a ha (Ideal.Quotient.mk _ b)) = 1
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    exact mul_inv_cancel₀ hn
  grind

end

def supportedCorrelation (u v : O)
    (hu : Supported (Ideal.span {u})) (hv : Supported (Ideal.span {v}))
    [Fintype (Residue u)] [Fintype (Residue v)] (j)  :=
  fullModulusCorrelation u v (supportedModulusCharacter u hu) (supportedModulusCharacter v hv) j

lemma supported_element_ne_zero (d : O) (hd : Supported (Ideal.span {d})) : d ≠ 0 := by
  intro h
  exact hd.1 (by simp [h])

def actualCorrelation (u v : O)
    (hu : Supported (Ideal.span {u})) (hv : Supported (Ideal.span {v})) (j : O) : ℂ := by
  letI := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero u hu)
  letI := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero v hv)
  letI : Fintype (Residue u) := Fintype.ofFinite _
  letI : Fintype (Residue v) := Fintype.ofFinite _
  exact supportedCorrelation u v hu hv j

variable (D E : O)

def completeSupportExtension
    (hD : Supported (Ideal.span {D})) (hE : Supported (Ideal.span {E}))
    (j a b)  :=
  actualCorrelation D E hD hE j * sexticReciprocityPhase a E *
    star (sexticReciprocityPhase b D) * sexticReciprocityPhase a b *
    idealRowHom j (Ideal.span {a}) * star (idealRowHom (-j) (Ideal.span {b}))

theorem actual_complete_common_support (a b : O)
    (hD : Supported (Ideal.span {D})) (hE : Supported (Ideal.span {E}))
    (ha : Supported (Ideal.span {a})) (hb : Supported (Ideal.span {b}))
    (hpD : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ D - 1)
    (hpE : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ E - 1)
    (hpa : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ a - 1)
    (hpb : ConcretePrimeRowBridge.goodLambda ^ 2 ∣ b - 1)
    (hcopA : IsCoprime (D * E) a) (hcopB : IsCoprime (D * E) b) (hab : IsCoprime a b)
    (j) :
    actualCorrelation (D * a) (E * b)
      (supported_mul_elements D a hD ha) (supported_mul_elements E b hE hb) j =
      completeSupportExtension D E hD hE j a b := by
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero D hD)
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero E hE)
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero a ha)
  let := ConcreteTraceCRT.finite_quotient_span (supported_element_ne_zero b hb)
  let := ConcreteTraceCRT.finite_quotient_span
    (mul_ne_zero (supported_element_ne_zero D hD) (supported_element_ne_zero a ha))
  let := ConcreteTraceCRT.finite_quotient_span
    (mul_ne_zero (supported_element_ne_zero E hE) (supported_element_ne_zero b hb))
  let : Fintype (Residue D) := Fintype.ofFinite _
  let : Fintype (Residue E) := Fintype.ofFinite _
  let : Fintype (Residue a) := Fintype.ofFinite _
  let : Fintype (Residue b) := Fintype.ofFinite _
  let : Fintype (Residue (D * a)) := Fintype.ofFinite _
  let : Fintype (Residue (E * b)) := Fintype.ofFinite _
  exact show supportedCorrelation (D * a) (E * b) (supported_mul_elements D a hD ha) (supported_mul_elements E b hE hb) j = supportedCorrelation D E hD hE j * sexticReciprocityPhase a E * star (sexticReciprocityPhase b D) * sexticReciprocityPhase a b * idealRowHom j (Ideal.span {a}) * star (idealRowHom (-j) (Ideal.span {b})) by
      unfold supportedCorrelation
      rw [show fullModulusCorrelation (D * a) (E * b) (supportedModulusCharacter (D * a) (supported_mul_elements D a hD ha)) (supportedModulusCharacter (E * b) (supported_mul_elements E b hE hb)) j = fullModulusCorrelation D E (supportedModulusCharacter D hD) (supportedModulusCharacter E hE) j * ((supportedModulusCharacter E hE) (Ideal.Quotient.mk _ a) * star ((supportedModulusCharacter a ha) (Ideal.Quotient.mk _ E))) * ((supportedModulusCharacter b hb) (Ideal.Quotient.mk _ D) * star ((supportedModulusCharacter D hD) (Ideal.Quotient.mk _ b))) * ((supportedModulusCharacter b hb) (Ideal.Quotient.mk _ a) * star ((supportedModulusCharacter a ha) (Ideal.Quotient.mk _ b))) * (supportedModulusCharacter a ha) (Ideal.Quotient.mk _ j) * star ((supportedModulusCharacter b hb) (Ideal.Quotient.mk _ (-j))) by
          rw [fullModulusCorrelation_extract D E a b hcopA hcopB hab (supportedModulusCharacter D hD) (supportedModulusCharacter E hE) (supportedModulusCharacter a ha) (supportedModulusCharacter b hb) (supportedModulusCharacter (D * a) (supported_mul_elements D a hD ha)) (supportedModulusCharacter (E * b) (supported_mul_elements E b hE hb)) (supportedModulusCharacter_mul D a hD ha) (supportedModulusCharacter_mul E b hE hb) j, show scaledCommonCorrelation D E a b (supportedModulusCharacter D hD) (supportedModulusCharacter E hE) j = star ((supportedModulusCharacter D hD) (Ideal.Quotient.mk _ b)) * (supportedModulusCharacter E hE) (Ideal.Quotient.mk _ a) * fullModulusCorrelation D E (supportedModulusCharacter D hD) (supportedModulusCharacter E hE) j by
              simpa only [residueUnit_coe, character_unit_inverse, star_star,
                scaledCommonCorrelation, fullModulusCorrelation] using fullCorrelation_unit_change
                      (scaledResidue D E (D * E) rfl) (scaledResidue E D (D * E) (mul_comm _ _))
                      (supportedModulusCharacter D hD) (supportedModulusCharacter E hE) (residueUnit D b ((IsCoprime.mul_left_iff.mp hcopB).1)) (residueUnit E a ((IsCoprime.mul_left_iff.mp hcopA).2)) (Ideal.Quotient.mk _ j)]
          simp only [map_mul, character_unit_inverse, residueUnit_coe, star_mul, star_star]
          ring]
      simp only [supportedModulusCharacter_mk]
      rw [supported_opposite_phase a E ha hE hpa hpE (IsCoprime.mul_left_iff.mp hcopA).2.symm,
        supported_opposite_phase D b hD hb hpD hpb (IsCoprime.mul_left_iff.mp hcopB).1,
        supported_opposite_phase a b ha hb hpa hpb hab,
        sexticReciprocityPhase_symm D b, star_sexticReciprocityPhase]
