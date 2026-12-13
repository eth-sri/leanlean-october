/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.HypersurfacePositioning
public import CCDN.Determinant.GenericPlaneSmoothness
public import CCDN.Noether.UniversalPlane
import CCDN.Determinant.ClosedFormIntegerMinor
import CCDN.Noether.ClosedFormScaling
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def genericTransverseDirection (K F σ : Type*) [Field K] [Field F]
    [Algebra (MvPolynomial σ K) F] : Option σ → F :=
  fun i => Option.elim i 0 (fun j => algebraMap (MvPolynomial σ K) F (X j))

lemma normalized_genericPlane_universal_specialization
    {K F σ : Type*} [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    [IsScalarTower K (MvPolynomial σ K) F]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K) :
    bivariateMap (algebraMap (MvPolynomial σ K) F)
      (genericPlanePolynomial (normalizedHypersurfaceCoordinates a b hb f)) =
      algebraMap K F (eval b (homogeneousComponent f.totalDegree f))⁻¹ •
        bivariateMap (planeParameterEval (algebraMap K F)
          (algebraMap K F ∘ a) (algebraMap K F ∘ b) (genericTransverseDirection K F σ))
          (universalPlanePolynomial f) := by
  have haff : genericPlaneMap K F σ (hypersurfaceAffineCoordinates a b hb f) =
      MvPolynomial.map (planeParameterEval (algebraMap K F)
        (algebraMap K F ∘ a) (algebraMap K F ∘ b) (genericTransverseDirection K F σ))
        (universalPlaneMap K (Option σ) f) := by
    rw [universalPlaneMap_specialize]
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (genericPlaneMap K F σ).toRingHom.comp (hypersurfaceAffineCoordinates a b hb).toRingHom)
      (g := eval₂Hom (C.comp (algebraMap K F)) (fun i => C (algebraMap K F (a i)) + C (algebraMap K F (b i)) * X 0 + C (genericTransverseDirection K F σ i) * X 1))
      (fun r => by
        change genericPlaneMap K F σ (hypersurfaceAffineCoordinates a b hb (C r)) = _
        rw [← algebraMap_eq, (hypersurfaceAffineCoordinates a b hb).commutes]; simp [genericPlaneMap])
      (fun i => by
        change genericPlaneMap K F σ (hypersurfaceAffineCoordinates a b hb (X i)) = _
        rw [hypersurfaceAffineCoordinates_X]; cases i <;> simp [genericPlaneMap, genericTransverseDirection])) f
  rw [← genericPlaneMap_bivariate, normalizedHypersurfaceCoordinates, map_mul, haff, map_mul,
    bivariate_smul_eq_constant_mul, universalPlanePolynomial, bivariatePolynomialEquiv_map]
  congr 1; simp [genericPlaneMap, bivariatePolynomialEquiv_C]

theorem exists_universalPlane_minor
    {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
    (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hpos : 0 < f.totalDegree) (hchar : CharZeroOrGT K (2 * f.totalDegree ^ 2)) :
    (closedFormCoefficientMatrix f.totalDegree (universalPlanePolynomial f)).HasNonzeroMinor
      (2 * f.totalDegree ^ 2 - 1) := by
  obtain ⟨a, b, hb, _, rows, cols, hdet⟩ := exists_positioned_genericPlane_minor f hf hpos hchar
  have hne := (map_ne_zero_iff (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))
    (IsFractionRing.injective _ _)).mpr hdet
  rw [closedForm_minor_map, normalized_genericPlane_universal_specialization, closedForm_minor_smul, ← closedForm_minor_map] at hne
  exact ⟨rows, cols, fun he => hne (by rw [he, map_zero, mul_zero])⟩

end
end CCDN
