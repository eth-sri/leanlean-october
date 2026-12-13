/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement

/-! Counting intermediate fields and Hilbert 90 for an involution. -/

@[expose] public section

namespace IntermediateField
open Module Polynomial

theorem card_le_two_pow_finrank (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    Nat.card (IntermediateField F E) ≤ 2 ^ Module.finrank F E := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  let f : E[X] := (minpoly F α).map (algebraMap F E)
  have hf : f ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero_of_finite F α)
  let ι := algebraMap E (AlgebraicClosure E)
  let P := ((f.map ι).roots.powerset).toFinset
  let e : IntermediateField F E → ↥P := fun K =>
    ⟨(((minpoly K α).map (algebraMap K E)).map ι).roots, Multiset.mem_toFinset.mpr <|
      Multiset.mem_powerset.mpr <| Polynomial.roots.le_of_dvd (Polynomial.map_ne_zero hf) <|
        Polynomial.map_dvd ι <| by
          convert Polynomial.map_dvd (algebraMap K E) (minpoly.dvd_map_of_isScalarTower F K α)
          rw [Polynomial.map_map]; rfl⟩
  have he : Function.Injective e := fun K K' h => by
    have heq : (minpoly K α).map (algebraMap K E) = (minpoly K' α).map (algebraMap K' E) :=
      Polynomial.map_injective ι ι.injective <| by
        have hr : (((minpoly K α).map (algebraMap K E)).map ι).roots =
            (((minpoly K' α).map (algebraMap K' E)).map ι).roots := congrArg Subtype.val h
        rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (((minpoly.monic (.of_finite K α)).map _).map ι),
          (IsAlgClosed.splits _).eq_prod_roots_of_monic (((minpoly.monic (.of_finite K' α)).map _).map ι), hr]
    apply_fun fun p : E[X] => adjoin F (p.coeffs : Set E) at heq
    simpa only [adjoin_minpoly_coeff_of_exists_primitive_element F hα] using heq
  have hdeg : f.natDegree = Module.finrank F E := by
    rw [Polynomial.natDegree_map]; exact (Field.primitive_element_iff_minpoly_natDegree_eq F α).mp hα
  calc Nat.card (IntermediateField F E) ≤ Nat.card ↥P := Nat.card_le_card_of_injective e he
    _ = P.card := by simp
    _ ≤ (f.map ι).roots.powerset.card := Multiset.toFinset_card_le _
    _ = 2 ^ (f.map ι).roots.card := Multiset.card_powerset _
    _ ≤ 2 ^ Module.finrank F E := hdeg ▸ Nat.pow_le_pow_right (by omega) (Polynomial.card_roots_map_le_natDegree _)

end IntermediateField

namespace RingEquiv

theorem exists_invariant_of_involutive {K A : Type*} [Field K] [CommGroup A]
    (σ : K ≃+* K) (hσ : Function.Involutive σ) (hσne : σ ≠ RingEquiv.refl K)
    (τ : A →* A) (P : Kˣ →* A) (hcompat : ∀ b : Kˣ, τ (P b) = P (Units.map σ.toMonoidHom b))
    (I : A) (a : Kˣ) (hI : τ I = P a * I) (ha : (a : K) * σ (a : K) = 1) :
    ∃ b : Kˣ, τ (P b * I) = P b * I := by
  have hb : ∃ b : K, b ≠ 0 ∧ (a : K) * σ b = b := by
    by_cases h : 1 + (a : K) = 0
    · have ha' : (a : K) = -1 := by linear_combination h
      obtain ⟨z, hz⟩ : ∃ z : K, σ z ≠ z := by_contra fun hn => by push Not at hn; exact hσne (RingEquiv.ext hn)
      refine ⟨z - σ z, sub_ne_zero.mpr hz.symm, ?_⟩
      rw [ha', map_sub]; change -1 * (σ z - σ (σ z)) = z - σ z; rw [hσ]; ring
    · exact ⟨1 + a, h, by rw [map_add, map_one, mul_add, mul_one, ha, add_comm]⟩
  obtain ⟨b, hb0, hab⟩ := hb
  refine ⟨Units.mk0 b hb0, ?_⟩
  rw [map_mul, hcompat, hI, ← mul_assoc, mul_comm (P _), ← map_mul,
    show a * Units.map σ.toMonoidHom (Units.mk0 b hb0) = Units.mk0 b hb0 from Units.ext hab]

end RingEquiv
