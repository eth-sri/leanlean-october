/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CCDN.Algebra.HomogeneousLinearDescent
import CCDN.ForMathlib.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma map_homogeneousComponent {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : ℕ) (f : MvPolynomial σ R) :
    map φ (homogeneousComponent d f) = homogeneousComponent d (map φ f) := by
  classical
  ext m; simp only [coeff_map, coeff_homogeneousComponent]; split_ifs <;> simp

theorem map_degree_and_irreducible_of_top_irreducible
    {R K σ : Type*} [CommRing R] [Field K]
    (φ : R →+* K) (f : MvPolynomial σ R)
    (hir : Irreducible (map φ (homogeneousComponent f.totalDegree f))) :
    (map φ f).totalDegree = f.totalDegree ∧ Irreducible (map φ f) := by
  have htop : Irreducible (homogeneousComponent f.totalDegree (map φ f)) := by
    rwa [map_homogeneousComponent] at hir
  have he : (map φ f).totalDegree = f.totalDegree := le_antisymm (totalDegree_map_le _ _)
    (by by_contra h; exact htop.ne_zero (homogeneousComponent_eq_zero _ _ (by omega)))
  rw [← he] at htop
  refine ⟨he, ?_, ?_⟩
  · intro hu
    have hd := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    apply htop.not_isUnit; rw [hd, homogeneousComponent_zero]
    rwa [totalDegree_eq_zero_iff_eq_C.mp hd] at hu
  · intro g h hgh
    have hne : map φ f ≠ 0 := fun hz => htop.ne_zero (by rw [hz, map_zero])
    have hg : g ≠ 0 := fun hz => hne (by rw [hgh, hz, zero_mul])
    have hh : h ≠ 0 := fun hz => hne (by rw [hgh, hz, mul_zero])
    have hu_of {q : MvPolynomial σ K} (hu : IsUnit (homogeneousComponent q.totalDegree q)) : IsUnit q := by
      have hqd : q.totalDegree = 0 := by
        have := (homogeneousComponent_isHomogeneous q.totalDegree q).totalDegree hu.ne_zero
        have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega
      rw [hqd, homogeneousComponent_zero] at hu; rwa [totalDegree_eq_zero_iff_eq_C.mp hqd]
    exact (htop.isUnit_or_isUnit (by rw [hgh, totalDegree_mul_of_isDomain hg hh, top_homogeneousComponent_mul])).imp hu_of hu_of

end
end CCDN
