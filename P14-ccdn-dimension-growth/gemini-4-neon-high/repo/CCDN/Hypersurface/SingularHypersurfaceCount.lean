/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CCDN.Determinant.PlaneSingularities
import CCDN.Determinant.SingularDeterminant
import CCDN.ForMathlib.MvPolynomial
import CCDN.ForMathlib.MvPolynomialDerivative
import CCDN.Hypersurface.NonabsoluteHypersurfaceCount

/-! Codimension-two integer point bound for the singular locus of an irreducible rational hypersurface. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def singularHypersurfaceLocus {n : ℕ} (f : MvPolynomial (Fin n) ℚ) : Set (RatPoint n) :=
  {x | eval x f = 0 ∧ ∀ j, eval x (pderiv j f) = 0}

theorem singular_hypersurface_dimension_growth {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℚ) (hir : Irreducible f) {B : ℝ} (hB : 1 ≤ B) :
    (count (singularHypersurfaceLocus f) B : ℝ) ≤
      (3 * (n + 2) : ℝ) ^ n * (f.totalDegree : ℝ) ^ 2 * B ^ n := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero (MvPolynomial.totalDegree_pos_of_irreducible hir)
    fun m hm _ => Nat.cast_ne_zero.mpr hm.ne'
  have hh := (Nat.cast_le.mpr (count_mono
      (show singularHypersurfaceLocus f ⊆ zeroLocus f ∩ zeroLocus (pderiv j f) from fun _ hx => ⟨hx.1, hx.2 j⟩) le_rfl)).trans
    (proper_intersection_count_le_box f (pderiv j f) hir.prime
      (not_dvd_pderiv_of_pderiv_ne_zero hir.ne_zero hj) le_rfl (by have := pderiv_totalDegree_le f j; omega) (by linarith))
  exact (hh.trans (by gcongr; linarith : _ ≤ (n + 2 : ℝ) ^ n * (f.totalDegree : ℝ) ^ 2 * (3 * B) ^ n)).trans_eq
    (by simp only [mul_pow]; ring)

end
end CCDN
