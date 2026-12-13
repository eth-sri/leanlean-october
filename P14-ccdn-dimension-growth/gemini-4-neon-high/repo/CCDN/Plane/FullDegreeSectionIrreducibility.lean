/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.FiniteFieldBadPlanes
import CCDN.ForMathlib.MvPolynomial
import CCDN.Plane.SectionBounds
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! An irreducible section retaining the full total degree forces the original equation to be irreducible. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem irreducible_of_full_degree_map {K σ τ : Type*} [Field K]
    (ψ : MvPolynomial σ K →+* MvPolynomial τ K)
    (hψ : ∀ g, (ψ g).totalDegree ≤ g.totalDegree)
    (f : MvPolynomial σ K) (hir : Irreducible (ψ f)) (hdeg : (ψ f).totalDegree = f.totalDegree) :
    Irreducible f := by
  refine ⟨fun hu => hir.not_isUnit (hu.map ψ), fun a b he => ?_⟩
  have he' : ψ f = ψ a * ψ b := by rw [he, map_mul]
  have ha : ψ a ≠ 0 := left_ne_zero_of_mul (he' ▸ hir.ne_zero)
  have hb : ψ b ≠ 0 := right_ne_zero_of_mul (he' ▸ hir.ne_zero)
  have ha0 : a ≠ 0 := fun hz => ha (by rw [hz, map_zero])
  have hb0 : b ≠ 0 := fun hz => hb (by rw [hz, map_zero])
  have ht := totalDegree_mul_of_isDomain ha0 hb0
  have ht' := totalDegree_mul_of_isDomain ha hb
  rw [← he] at ht; rw [← he', hdeg] at ht'
  have hda := hψ a; have hdb := hψ b
  have hu0 (g : MvPolynomial σ K) (hg : g ≠ 0) (hd : g.totalDegree = 0) : IsUnit g :=
    by_contra fun hu => (totalDegree_pos_of_ne_zero_of_not_isUnit hg hu).ne' hd
  rcases hir.isUnit_or_isUnit he' with hu | hu
  · exact Or.inl (hu0 a ha0 (by have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega))
  · exact Or.inr (hu0 b hb0 (by have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega))

def planeSectionPolynomialHom {K σ : Type*} [CommRing K] (v : PlaneParameters σ → K) :
    MvPolynomial σ K →+* MvPolynomial (Fin 2) K :=
  (bivariatePolynomialEquiv K).symm.toRingHom.comp
    ((bivariateMap (eval v)).comp ((bivariatePolynomialEquiv _).toRingHom.comp (universalPlaneMap K σ).toRingHom))

theorem irreducible_of_full_degree_planeSection {K σ : Type*} [Field K]
    (f : MvPolynomial σ K) (v : PlaneParameters σ → K)
    (hir : Irreducible (universalPlaneSection f v))
    (hdeg : bivariateTotalDegree (universalPlaneSection f v) = f.totalDegree) : Irreducible f :=
  irreducible_of_full_degree_map (planeSectionPolynomialHom v) (fun g => planeSectionPolynomial_totalDegree g v)
    f ((MulEquiv.irreducible_iff (f := (bivariatePolynomialEquiv K).symm)).mpr hir) hdeg

end
end CCDN
