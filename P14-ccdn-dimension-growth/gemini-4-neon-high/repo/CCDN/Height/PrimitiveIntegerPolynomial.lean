/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Primitive integer multivariate equations, denominator clearing, and reflection of divisibility. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def PrimitiveIntegerPolynomial {σ : Type*} (f : MvPolynomial σ ℤ) : Prop :=
  ∀ c : ℤ, (∀ m, c ∣ f.coeff m) → IsUnit c

lemma PrimitiveIntegerPolynomial.irreducible_of_rational_map {σ : Type*}
    {f : MvPolynomial σ ℤ} (hf : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f)) : Irreducible f := by
  have hu : ∀ {g : MvPolynomial σ ℤ}, g ∣ f → IsUnit (MvPolynomial.map (Int.castRingHom ℚ) g) → IsUnit g := fun {g} hg hu => by
    have hc := totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_map_of_injective Int.cast_injective g).symm.trans (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
    rw [hc] at hg ⊢; exact (hf _ ((C_dvd_iff_dvd_coeff _ f).mp hg)).map C
  refine ⟨fun h => hir.not_isUnit (h.map (MvPolynomial.map (Int.castRingHom ℚ))), fun g h he => ?_⟩
  exact (hir.isUnit_or_isUnit (by rw [he, map_mul])).imp (hu ⟨h, he⟩) (hu ⟨g, by rw [he, mul_comm]⟩)

theorem mvPolynomial_integer_multiple {σ : Type*} (f : MvPolynomial σ ℚ) :
    ∃ (b : ℤ) (g : MvPolynomial σ ℤ), b ≠ 0 ∧
      MvPolynomial.map (Int.castRingHom ℚ) g = C (b : ℚ) * f := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i : f.support => f.coeff i.1
  choose v hv using hb
  refine ⟨b.1, ∑ i : f.support, monomial i.1 (v i), nonZeroDivisors.coe_ne_zero b, ?_⟩
  conv_rhs => rw [f.as_sum, ← Finset.sum_coe_sort f.support (fun m => monomial m (f.coeff m)), Finset.mul_sum]
  simp only [map_sum, map_monomial, C_mul_monomial]
  exact Finset.sum_congr rfl fun i _ => congrArg (monomial i.1) (by simpa [Algebra.smul_def] using hv i)

theorem PrimitiveIntegerPolynomial.rational_map_dvd_iff {σ : Type*}
    {f g : MvPolynomial σ ℤ} (hf : PrimitiveIntegerPolynomial f) :
    MvPolynomial.map (Int.castRingHom ℚ) f ∣ MvPolynomial.map (Int.castRingHom ℚ) g ↔ f ∣ g := by
  refine ⟨?_, map_dvd (MvPolynomial.map (Int.castRingHom ℚ))⟩
  rintro ⟨q, hq⟩
  obtain ⟨b, u, hb, hu⟩ := mvPolynomial_integer_multiple q
  have he : C b * g = f * u := map_injective (Int.castRingHom ℚ) Int.cast_injective <| by
    rw [map_mul, map_mul, map_C, hu, hq]; simp only [Int.coe_castRingHom]; ring
  have hrel : IsRelPrime f (C b) := fun q hqf hqc => by
    obtain ⟨a, _, rfl⟩ := (dvd_C_iff_exists hb).mp hqc
    exact (hf a ((C_dvd_iff_dvd_coeff a f).mp hqf)).map C
  exact hrel.dvd_of_dvd_mul_left ⟨u, he⟩

theorem exists_primitive_integer_factor {σ : Type*} (f : MvPolynomial σ ℤ) (hf : f ≠ 0) :
    ∃ (c : ℤ) (g : MvPolynomial σ ℤ), c ≠ 0 ∧ PrimitiveIntegerPolynomial g ∧ f = C c * g := by
  classical
  obtain ⟨v, hv, hvprim⟩ := f.support.extract_gcd f.coeff (MvPolynomial.support_nonempty.mpr hf)
  let g : MvPolynomial σ ℤ := ∑ m ∈ f.support, monomial m (v m)
  have he : f = C (f.support.gcd f.coeff) * g := by
    nth_rw 1 [f.as_sum]; simp only [g, Finset.mul_sum, C_mul_monomial]
    exact Finset.sum_congr rfl fun m hm => by rw [hv m hm]
  refine ⟨f.support.gcd f.coeff, g, fun h => hf (by rw [he, h, C_0, zero_mul]), fun c hc => ?_, he⟩
  refine isUnit_iff_dvd_one.mpr (hvprim ▸ Finset.dvd_gcd fun m hm => ?_)
  simpa [g, coeff_monomial, hm] using hc m

end
end CCDN
