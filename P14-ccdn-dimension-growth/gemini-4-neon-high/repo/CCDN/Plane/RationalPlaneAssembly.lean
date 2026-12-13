/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.AffineNonzeroConstant
import CCDN.Algebra.PrimitiveNormalization
import CCDN.Plane.AffinePlaneAssembly

/-! Rational equations and the coefficient-uniform affine plane bound. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

def PlaneResidueBound (C : ℝ) : Prop :=
  ∀ f : MvPolynomial (Fin 2) ℤ, 0 < f.totalDegree → PlaneResidueCountBound C f.totalDegree f

lemma rational_scalar_model_irreducible_charZero {F σ : Type*} [Field F] [CharZero F]
    {f : MvPolynomial σ ℚ} {g : MvPolynomial σ ℤ} {a : ℚ} (ha : a ≠ 0)
    (he : MvPolynomial.map (Int.castRingHom ℚ) g = C a * f)
    (hf : Irreducible (MvPolynomial.map (algebraMap ℚ F) f)) :
    Irreducible (MvPolynomial.map (Int.castRingHom F) g) := by
  have hh := congrArg (MvPolynomial.map (algebraMap ℚ F)) he
  rw [map_map, map_mul, map_C, show (algebraMap ℚ F).comp (Int.castRingHom ℚ) = Int.castRingHom F by ext; simp] at hh
  rw [hh]
  exact (irreducible_isUnit_mul (((isUnit_iff_ne_zero.mpr ha).map (algebraMap ℚ F)).map C)).mpr hf

theorem count_rational_plane_of_residue_bound
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (f : MvPolynomial (Fin 2) ℚ)
    (hir : Irreducible (MvPolynomial.map (algebraMap ℚ F) f)) (hd : 0 < f.totalDegree)
    {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (hres : PlaneResidueBound C) :
    (count (zeroLocus f) B : ℝ) ≤ (2 * Real.exp 1 * affineNonzeroConstantBound C) * curveBound f.totalDegree B := by
  have hf0 : f ≠ 0 := fun h => hir.ne_zero (by simp [h])
  obtain ⟨g, a, hg, ha, he⟩ := exists_primitive_integer_model f hf0
  have hdeg := rational_scalar_model_degree ha hf0 he
  have hgd : 0 < g.totalDegree := by rwa [hdeg]
  have hzero : zeroLocus (MvPolynomial.map (Int.castRingHom ℚ) g) = zeroLocus f :=
    Set.ext fun x => rational_scalar_model_zero_iff ha he x
  have h := count_plane_of_residue_bound g hg (rational_scalar_model_irreducible_charZero ha he hir) hgd hB hC (hres g hgd)
  rwa [hzero, hdeg] at h

end
end CCDN
