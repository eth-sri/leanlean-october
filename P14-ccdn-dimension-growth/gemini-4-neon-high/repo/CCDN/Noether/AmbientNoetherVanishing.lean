/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Noether.AmbientNoetherForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CCDN.Noether.EulerPairSpecialization
import CCDN.Noether.EulerProductVanishing
import CCDN.Noether.UniversalPlaneBadWitness
import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma universalPlanePolynomial_totalDegree_le {R σ : Type*} [CommRing R] (f : MvPolynomial σ R) :
    bivariateTotalDegree (universalPlanePolynomial f) ≤ f.totalDegree := by
  simpa only [universalPlanePolynomial, bivariateTotalDegree, AlgEquiv.symm_apply_apply] using
    universalPlaneMap_planeDegree_le f

theorem ambientEuler_minor_eq_zero_of_product {R σ : Type*} [CommRing R]
    (k a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = k + 2)
    (g h : MvPolynomial σ R) (hg : g.totalDegree ≤ a) (hh : h.totalDegree ≤ b)
    (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ) (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) :
    ((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial (g * h))).submatrix rows cols).det = 0 := by
  rw [show universalPlanePolynomial (g * h) = universalPlanePolynomial g * universalPlanePolynomial h by
    simp only [universalPlanePolynomial, map_mul]]
  exact eulerClosedForm_minor_eq_zero_of_product k a b ha hb hab _ _
    ((universalPlanePolynomial_totalDegree_le g).trans hg)
    ((universalPlanePolynomial_totalDegree_le h).trans hh) rows cols

lemma ambientEuler_minor_map {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ) (f : MvPolynomial σ R)
    (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ) (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) :
    MvPolynomial.map φ (((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial f)).submatrix rows cols).det) =
      ((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial (MvPolynomial.map φ f))).submatrix rows cols).det := by
  rw [eulerClosedForm_minor_map, ← universalPlanePolynomial_map]

theorem ambientNoetherForm_eq_zero_of_not_absolutely_irreducible
    {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (k : ℕ) (f : MvPolynomial σ K) (hf : f.IsHomogeneous (k + 2))
    (hred : ¬Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f))
    (rows : Fin ((k + 2) ^ 2 - 1) → ℕ × ℕ)
    (cols : Fin ((k + 2) ^ 2 - 1) → EulerColumns k) (m : PlaneParameters σ →₀ ℕ) :
    homogeneousCoefficientSpecialization (k + 2) f (ambientNoetherForm σ k rows cols m) = 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  let f' := MvPolynomial.map φ f
  have hz : ((eulerClosedFormCoefficientMatrix k (universalPlanePolynomial f')).submatrix rows cols).det = 0 := by
    by_cases hf0 : f' = 0
    · simpa only [hf0, zero_mul] using ambientEuler_minor_eq_zero_of_product (σ := σ) k 1 (k + 1)
        (by omega) (by omega) (by omega) (0 : MvPolynomial σ (AlgebraicClosure K)) 0 (by simp) (by simp) rows cols
    · have hd : f'.totalDegree = k + 2 := (hf.map φ).totalDegree hf0
      obtain ⟨g, h, hgu, hhu, he⟩ := (irreducible_or_factor (p := f') fun hu => by
        have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega).resolve_left hred
      have ⟨hg0, hh0⟩ := mul_ne_zero_iff.mp (he ▸ hf0)
      rw [he]
      exact ambientEuler_minor_eq_zero_of_product k _ _ (totalDegree_pos_of_ne_zero_of_not_isUnit hg0 hgu)
        (totalDegree_pos_of_ne_zero_of_not_isUnit hh0 hhu)
        (by rw [he, totalDegree_mul_of_isDomain hg0 hh0] at hd; exact hd) g h le_rfl le_rfl rows cols
  exact φ.injective (by
    rw [map_zero, ambientNoetherForm_specialize k f hf rows cols m, ← coeff_map, ambientEuler_minor_map, hz]; rfl)

end
end CCDN
