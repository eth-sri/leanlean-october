/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Height.Box
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Ideal.Height
import CCDN.Algebra.PolynomialSection
import CCDN.Hypersurface.IntegerHyperplaneSlices
import CCDN.Hilbert.PrimeComponentTranscendence

/-! The elementary linear box bound for prime curves in affine
three-space. A transcendental coordinate has fibers of size at most the
affine Hilbert degree, and the integer box has only 2 floor(B)+1 values
of that coordinate. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- CCDN's elementary degree-times-box-side bound, for rational
prime curves in affine three-space. -/
theorem curve_count_le_degree_mul_box_side
    (I : Ideal (CoordinatePolynomial 3)) [I.IsPrime]
    (hheight : I.height = 2) {d : ℕ} (hdegree : HasAffineCurveDegree I d)
    {B : ℝ} (hB : 0 ≤ B) :
    (count (idealZeroLocus I) B : ℝ) ≤ (d : ℝ) * (2 * B + 1) := by
  classical
  let S := integralPoints (idealZeroLocus I) B
  obtain ⟨j, hj⟩ := height_two_transcendental_coordinate I hheight
  have hproper (t : ℚ) : X j - C t ∉ I := by
    intro ht
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr ht
    have hscalar : (Ideal.Quotient.mk I) (X j) =
        algebraMap ℚ (CoordinatePolynomial 3 ⧸ I) t := by
      simpa only [map_sub, Ideal.Quotient.algebraMap_eq] using sub_eq_zero.mp he
    apply hj
    rw [hscalar]
    exact isAlgebraic_algebraMap t
  have hfiber (t : ℤ) :
      (S.filter (fun x => x j = t)).card ≤ d := by
    let T := S.filter (fun x => x j = t)
    have hpoints : Function.Injective (fun x : T => rationalPoint x.val) := by
      intro x y h
      apply Subtype.ext
      funext k
      exact Int.cast_injective (congrFun h k)
    have hh := polynomial_section_card_le_degree I d hdegree
      (X j - C (t : ℚ)) (hproper t) 1
      ((totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; decide))
      (fun x : T => rationalPoint x.val) hpoints
      (by
        intro x
        exact (mem_integralPoints.mp (Finset.mem_filter.mp x.property).1).2)
      (by
        intro x
        have ht := (Finset.mem_filter.mp x.property).2
        simp only [map_sub, eval_X, eval_C, rationalPoint, ht, sub_self])
    simpa only [Fintype.card_coe, Nat.mul_one] using hh
  apply card_le_of_integer_fibers S (fun x => x j) hB (by positivity)
    (fun x hx => (mem_integralPoints.mp hx).1 j)
  intro t
  exact_mod_cast hfiber t

end
end CCDN
