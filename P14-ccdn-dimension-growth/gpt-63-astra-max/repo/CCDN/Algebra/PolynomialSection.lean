/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Hilbert.FilteredIntersection
import CCDN.Algebra.PointSeparation
import CCDN.Algebra.SectionImageRank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Algebra.Pi

/-! A sharp affine curve intersection bound from the Hilbert function.
Bounds intersections with arbitrary section polynomials. No projective intersection theorem or
point-counting axiom is used. -/

@[expose] public section
namespace CCDN
/-- A proper polynomial section of a prime curve contains at most the product
of the curve's affine Hilbert degree and the section degree many distinct points. -/
theorem polynomial_section_card_le_degree {K σ ι : Type*} [Field K] [Fintype σ]
    [Fintype ι] [DecidableEq ι]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (d : ℕ)
    (hdegree : HasFilteredCurveDegree p d)
    (l : MvPolynomial σ K) (hl : l ∉ p) (m : ℕ) (hld : l.totalDegree ≤ m)
    (z : ι → σ → K) (hz : Function.Injective z)
    (hzp : ∀ i, z i ∈ idealZeroLocus p) (hzl : ∀ i, MvPolynomial.eval (z i) l = 0) :
    Fintype.card ι ≤ d * m := by
  obtain ⟨h, hs⟩ := exists_point_separators z hz
  let φ := AlgHom.pi (fun i => coordinatePoint p (z i) (hzp i))
  refine section_image_rank_le p d hdegree φ h ?_ l hl m hld ?_
  · convert (Pi.basisFun K ι).linearIndependent using 1
    aesop
  · funext i
    simp [φ, hzl]

end CCDN
