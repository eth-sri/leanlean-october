/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.CharZeroOrGT
public import CCDN.AuxiliaryPolynomial.HypersurfaceAffineCoordinates
public import CCDN.ForMathlib.Matrix
public import CCDN.Noether.GenericPlaneIrreducibility
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CCDN.AuxiliaryPolynomial.HypersurfaceFullOuterDegree
import CCDN.AuxiliaryPolynomial.HypersurfaceGoodDirection
import CCDN.Determinant.GenericPlaneMinor
import CCDN.Determinant.HypersurfaceSmoothPoint

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def normalizedHypersurfaceCoordinates {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K) :
    MvPolynomial (Option σ) K :=
  C (eval b (homogeneousComponent f.totalDegree f))⁻¹ * hypersurfaceAffineCoordinates a b hb f

lemma normalizedHypersurfaceCoordinates_monic {K σ : Type*} [Field K]
    (a b : Option σ → K) (hb : b none ≠ 0) (f : MvPolynomial (Option σ) K)
    (hdir : eval b (homogeneousComponent f.totalDegree f) ≠ 0) :
    (optionEquivLeft K σ (normalizedHypersurfaceCoordinates a b hb f)).Monic := by
  unfold normalizedHypersurfaceCoordinates
  rw [map_mul, optionEquivLeft_C]
  refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
  rw [Polynomial.leadingCoeff, hypersurfaceAffineCoordinates_full_outer_degree a b hb f hdir,
    hypersurfaceAffineCoordinates_top_coefficient, ← map_mul, inv_mul_cancel₀ hdir, map_one]

structure IsMonicSmoothAtOrigin {K σ : Type*} [Field K] (g : MvPolynomial (Option σ) K)
    (d : ℕ) : Prop where
  irreducible : Irreducible g
  monic : (optionEquivLeft K σ g).Monic
  natDegree_eq : (optionEquivLeft K σ g).natDegree = d
  totalDegree_le : g.totalDegree ≤ d
  eval_zero : eval (0 : Option σ → K) g = 0
  pderiv_ne_zero : eval (0 : Option σ → K) (pderiv none g) ≠ 0

theorem exists_monic_smooth_hypersurface_coordinates
    {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
    (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hpos : 0 < f.totalDegree) (hchar : CharZeroOrGT K f.totalDegree) :
    ∃ (a b : Option σ → K) (hb : b none ≠ 0),
      eval b (homogeneousComponent f.totalDegree f) ≠ 0 ∧
      IsMonicSmoothAtOrigin (normalizedHypersurfaceCoordinates a b hb f) f.totalDegree := by
  obtain ⟨a, j, ha, hj⟩ := exists_smooth_hypersurface_point_of_degree_lt_char f hf hpos hchar
  obtain ⟨b, hb, hdir, ht⟩ := exists_good_hypersurface_direction_with_coordinate f hf.ne_zero a j hj none
  have hu : IsUnit (C (eval b (homogeneousComponent f.totalDegree f))⁻¹ : MvPolynomial (Option σ) K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hdir)).map C
  refine ⟨a, b, hb, hdir, (irreducible_isUnit_mul hu).mpr ((MulEquiv.irreducible_iff (f := hypersurfaceAffineCoordinates a b hb)).mpr hf),
    normalizedHypersurfaceCoordinates_monic a b hb f hdir, ?_, ?_, ?_, ?_⟩
  · unfold normalizedHypersurfaceCoordinates
    rw [map_mul, optionEquivLeft_C, Polynomial.natDegree_C_mul_of_isUnit ((isUnit_iff_ne_zero.mpr (inv_ne_zero hdir)).map C)]
    exact hypersurfaceAffineCoordinates_full_outer_degree a b hb f hdir
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hypersurfaceAffineCoordinates_totalDegree_le a b hb f)
  · rw [normalizedHypersurfaceCoordinates, map_mul, hypersurfaceAffineCoordinates_eval_zero, ha, mul_zero]
  · rw [normalizedHypersurfaceCoordinates, pderiv_C_mul, map_mul, eval_C, hypersurfaceAffineCoordinates_partial_zero]
    exact mul_ne_zero (inv_ne_zero hdir) ht

theorem exists_positioned_genericPlane_minor
    {K σ : Type*} [Field K] [IsAlgClosed K] [Fintype σ]
    (f : MvPolynomial (Option σ) K) (hf : Irreducible f)
    (hpos : 0 < f.totalDegree) (hchar : CharZeroOrGT K (2 * f.totalDegree ^ 2)) :
    ∃ (a b : Option σ → K) (hb : b none ≠ 0),
      eval b (homogeneousComponent f.totalDegree f) ≠ 0 ∧
      (closedFormCoefficientMatrix f.totalDegree
        (genericPlanePolynomial (normalizedHypersurfaceCoordinates a b hb f))).HasNonzeroMinor
          (2 * f.totalDegree ^ 2 - 1) := by
  obtain ⟨a, b, hb, hdir, hg⟩ := exists_monic_smooth_hypersurface_coordinates f hf hpos
    (hchar.mono (by nlinarith [Nat.le_mul_self f.totalDegree]))
  exact ⟨a, b, hb, hdir, exists_genericPlane_minor f.totalDegree hpos _ hg.irreducible hg.monic
    hg.natDegree_eq hg.totalDegree_le hchar hg.eval_zero hg.pderiv_ne_zero⟩

end
end CCDN
