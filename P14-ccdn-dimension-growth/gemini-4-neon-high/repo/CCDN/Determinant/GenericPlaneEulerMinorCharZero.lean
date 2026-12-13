/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.HypersurfacePositioning
public import CCDN.Noether.EulerPairBasis
import CCDN.Determinant.GenericPlaneMinor
import CCDN.Noether.EulerPairBasisValues
import CCDN.Noether.EulerPairSpecialization
import CCDN.Noether.ShearNormalization

@[expose] public section
namespace CCDN
noncomputable section
open Polynomial Matrix MvPolynomial

theorem exists_positioned_genericPlane_euler_minor_charZero
    {K σ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype σ]
    (k : ℕ) (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hd : f.totalDegree = k + 2) :
    ∃ (a b : Option σ → K) (hb : b none ≠ 0),
      eval b (homogeneousComponent f.totalDegree f) ≠ 0 ∧
      (eulerClosedFormCoefficientMatrix k
        (genericPlanePolynomial (normalizedHypersurfaceCoordinates a b hb f))).HasNonzeroMinor
          ((k + 2) ^ 2 - 1) := by
  obtain ⟨a, b, hb, hdir, hg⟩ := exists_monic_smooth_hypersurface_coordinates f hf (by omega) (.of_charZero _)
  let F := FractionRing (MvPolynomial σ K)
  let L := AlgebraicClosure F
  let φ : F →+* L := algebraMap F L
  obtain ⟨hgi, hgz, hgs, hgm, hgd⟩ := genericPlaneMap_smooth_monic (k + 2) (by omega) _ hg.irreducible hg.monic
    (hd ▸ hg.natDegree_eq) hg.eval_zero hg.pderiv_ne_zero
  let q := genericPlaneMap K F σ (normalizedHypersurfaceCoordinates a b hb f)
  let g := bivariateMap φ (bivariatePolynomialEquiv F q)
  have hgir : Irreducible g := by
    dsimp only [g]; rw [bivariatePolynomialEquiv_map, MulEquiv.irreducible_iff (f := bivariatePolynomialEquiv L)]
    exact irreducible_map_of_smooth_plane_point q hgi 0 0 hgz hgs
  obtain ⟨r, c, hdet⟩ := exists_eulerClosedForm_nonzero_minor k g hgir 1 one_ne_zero
    (by simpa using (bivariateMap_monic φ hgm).leadingCoeff) (by rw [bivariateMap_natDegree_of_monic φ hgm, hgd])
  exact ⟨a, b, hb, hdir, r, c, fun he => hdet (by
    rw [show g = bivariateMap (φ.comp (algebraMap (MvPolynomial σ K) F))
      (genericPlanePolynomial (normalizedHypersurfaceCoordinates a b hb f)) by
      dsimp only [g, q]; rw [genericPlaneMap_bivariate]; ext i j; simp,
      ← eulerClosedForm_minor_map, he, map_zero])⟩

end
end CCDN
