module

public import OAI.NumberTheory.DirichletL.Hecke.StripActual
public import OAI.NumberTheory.DirichletL.CharacterTransport

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckePresentation

open HeckeFamily

def generator (η : Character) : O := ConcretePrimeRowBridge.idealGenerator η.modulus

instance (η : Character) : NeZero (generator η) :=
  ⟨ConcretePrimeRowBridge.idealGenerator_ne_zero η.modulus η.modulus_ne_bot⟩

section
variable (η : Character)

theorem span_generator : Ideal.span {generator η} = η.modulus :=
  ConcretePrimeRowBridge.span_idealGenerator η.modulus

def quotientEquiv : O ⧸ Ideal.span {generator η} ≃+* O ⧸ η.modulus :=
  Ideal.quotEquivOfEq (span_generator η)

def principalResidue  :=
  CharacterTransport.pullback (quotientEquiv η) η.residue

@[simp] theorem principalResidue_mk (z : O) :
    principalResidue η (Ideal.Quotient.mk (Ideal.span {generator η}) z) =
      elementCoeff η z := by
  simp only [principalResidue, CharacterTransport.pullback_apply, quotientEquiv,
    Ideal.quotEquivOfEq_mk, elementCoeff]

theorem principalResidue_unit (u : Oˣ) :
    principalResidue η (Ideal.Quotient.mk (Ideal.span {generator η}) (u : O)) = 1 := by
  rw [principalResidue_mk]
  exact η.unit_trivial u

def principalCharacter  :=
  HeckePrimitive.character (generator η) (principalResidue η) (principalResidue_unit η)

@[simp] theorem principalCharacter_elementCoeff (z : O) :
    elementCoeff (principalCharacter η) z = elementCoeff η z := principalResidue_mk η z

theorem principalResidue_primitive
    (hp : FiniteFourier.IsPrimitiveOnIdeals η.residue) :
    FiniteFourier.IsPrimitiveOnIdeals (principalResidue η) :=
  CharacterTransport.primitive_pullback (quotientEquiv η) η.residue hp

end

private theorem pullback_one {R S } [CommRing R] [CommRing S] (e : R ≃+* S) :
    CharacterTransport.pullback e (1 : MulChar S ℂ) = 1 := by
  apply MulChar.ext'
  intro x
  rw [CharacterTransport.pullback_apply]
  by_cases hx : IsUnit x
  · rw [MulChar.one_apply (show IsUnit (e x) from hx.map e.toMonoidHom), MulChar.one_apply hx]
  · rw [MulChar.map_nonunit _ (by
        intro h
        apply hx
        simpa using h.map e.symm.toMonoidHom), MulChar.map_nonunit _ hx]

variable (η : Character) (hη : η.residue ≠ 1)
include hη

theorem principalResidue_ne_one :
    principalResidue η ≠ 1 := by
  intro h
  have he := congrArg (CharacterTransport.pullback (quotientEquiv η).symm) h
  rw [principalResidue, CharacterTransport.pullback_symm, pullback_one] at he
  exact hη he

theorem LFunction_principalCharacter (s) :
    LFunction (principalCharacter η) s = LFunction η s := congr_fun (by
      apply (Complex.analyticOnNhd_univ_iff_differentiable.mpr (LFunction_entire_nonprincipal (principalCharacter η) (principalResidue_ne_one η hη))).eq_of_eventuallyEq
        (Complex.analyticOnNhd_univ_iff_differentiable.mpr (LFunction_entire_nonprincipal η hη)) (z₀ := 2)
      filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds (by norm_num)] with z hz
      unfold LFunction
      congr 1
      apply continuedLattice_eq_of_elementCoeff_eq _ _ (principalCharacter_elementCoeff η)
        (by linarith) (by intro h; norm_num [h] at hz)) s
