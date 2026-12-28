module

public import OAI.NumberTheory.DirichletL.Hecke.Theta
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeFamily

abbrev K := CyclotomicField 3 ℚ

abbrev O := NumberField.RingOfIntegers K

instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ

def omega : O := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

def coordinateElement (x y : ℤ)  := x + y * omega

structure Character where
  modulus : Ideal O
  modulus_ne_bot : modulus ≠ ⊥
  residue : MulChar (O ⧸ modulus) ℂ
  unit_trivial : ∀ u : Oˣ, residue (Ideal.Quotient.mk modulus (u : O)) = 1
  period : ℕ
  period_pos : 0 < period
  period_mem : (period : O) ∈ modulus

def Character.ofResidue (M : Ideal O) (hM : M ≠ ⊥)
    (χ : MulChar (O ⧸ M) ℂ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) : Character := by
  letI : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient hM
  letI : Fintype (O ⧸ M) := Fintype.ofFinite _
  exact {
    modulus := M
    modulus_ne_bot := hM
    residue := χ
    unit_trivial := hu
    period := Fintype.card (O ⧸ M)
    period_pos := Fintype.card_pos
    period_mem := Ideal.Quotient.eq_zero_iff_mem.mp (by
      simp) }

instance (χ : Character) : NeZero χ.period := ⟨Nat.ne_of_gt χ.period_pos⟩

variable (χ : Character)

def elementCoeff (z)  := χ.residue (Ideal.Quotient.mk χ.modulus z)

def coefficients (a : Fin χ.period × Fin χ.period)  :=
  elementCoeff χ (coordinateElement a.1 a.2)

@[simp] theorem elementCoeff_one : elementCoeff χ 1 = 1 := by
  simp [elementCoeff]

theorem elementCoeff_mul (z w) :
    elementCoeff χ (z * w) = elementCoeff χ z * elementCoeff χ w := by
  simp [elementCoeff, map_mul]

theorem elementCoeff_unit_mul (u : Oˣ) (z) :
    elementCoeff χ ((u : O) * z) = elementCoeff χ z := by
  rw [elementCoeff_mul]
  have hu : elementCoeff χ u = 1 := χ.unit_trivial u
  grind

theorem quotient_period :
    Ideal.Quotient.mk χ.modulus χ.period = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr χ.period_mem

theorem elementCoeff_add_period_mul (z w) :
    elementCoeff χ (z + χ.period * w) = elementCoeff χ z := by
  simp [elementCoeff, map_add, map_mul, quotient_period χ]

theorem periodicCoeff_eq_elementCoeff (n) :
    HeckeTheta.periodicCoeff (coefficients χ) n =
      elementCoeff χ (coordinateElement n.1 n.2) := by
  obtain ⟨p, rfl⟩ := (HeckeTheta.residueEquiv χ.period).symm.surjective n
  simp only [HeckeTheta.periodicCoeff, Equiv.apply_symm_apply, coefficients]
  change elementCoeff χ (coordinateElement p.1.1 p.1.2) =
    elementCoeff χ (coordinateElement (p.2.1 * χ.period + p.1.1)
      (p.2.2 * χ.period + p.1.2))
  rw [show coordinateElement (p.2.1 * χ.period + p.1.1) (p.2.2 * χ.period + p.1.2) = coordinateElement p.1.1 p.1.2 + χ.period * (p.2.1 + p.2.2 * omega) by
      unfold coordinateElement
      push_cast
      ring, elementCoeff_add_period_mul]

def continuedLattice  := HeckeTheta.latticeL (coefficients χ)

theorem continuedLattice_differentiableAt {s }
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ ∑ a, (coefficients χ) a = 0) :
    DifferentiableAt ℂ (continuedLattice χ) s :=
  HeckeTheta.latticeL_differentiableAt (coefficients χ) hs₀ hs₁
