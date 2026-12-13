/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousMonomials
public import CCDN.Determinant.HeightDeterminant
public import CCDN.Height.CountingHypotheses
import CCDN.Algebra.HomogeneousRankDichotomy
import CCDN.Determinant.HomogeneousDeterminantComparison

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix Real

lemma eval_polynomial_coordinate_map {R : Type*} [CommRing R] {n m : ℕ}
    (τ : Fin m → MvPolynomial (Fin n) R) (g : MvPolynomial (Fin m) R) (z : Fin n → R) :
    eval z (aeval τ g) = eval (fun j => eval z (τ j)) g := by
  change eval z (eval₂ C τ g) = _; rw [← eval_assoc]; rfl

theorem polynomial_map_no_auxiliary_height_comparison
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {d M t : ℕ}
    (order : MonomialOrder (Fin 3)) (f : MvPolynomial (Fin 3) ℤ)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hd : 0 < d) (hdM : d ≤ M)
    {q : MvPolynomial (Fin 2) ℤ} {H : ℝ} (hq : IsBoundedPlaneCurve F q d H)
    (τ : Fin 3 → MvPolynomial (Fin 2) ℤ) (z : Fin t → Fin 2 → ℤ) (hz : ∀ i, eval (z i) q = 0)
    {B C : ℝ} (himage : IsBoxZeroFamily f B (fun i j => eval (z i) (τ j))) (hC : 0 ≤ C)
    (hrel : ∀ g : MvPolynomial (Fin 3) ℤ, g.IsHomogeneous M →
      (∀ i, eval (fun j => eval (z i) (τ j)) g = 0) → f ∣ g)
    (hcount : PlaneResidueCountBound C d q) :
    ∃ s : ℕ, 0 < s ∧ s + (2 + (M - d)).choose (M - d) = (2 + M).choose M ∧
      2 * s + d ^ 2 = d * (2 * M + 3) ∧
      (s : ℝ) ^ 2 / 2 * (Real.log s - 4 * Real.log d -
        Real.log (1 + Real.log H / (d : ℝ) ^ 2) - heightDeterminantError C) ≤
        Real.log (s.factorial : ℝ) / 2 + (s : ℝ) / 2 * Real.log ((2 + M).choose M) +
          s * M * Real.log B -
          (((2 + M).choose M : ℝ) - s) * Real.log |((order.leadingCoeff f : ℤ) : ℝ)| := by
  obtain ⟨s, a, _, _, hr, hi, hupper⟩ :=
    homogeneous_no_auxiliary_box_comparison order f hf hf0 hdM
      (fun i j => eval (z i) (τ j)) himage.eval_eq_zero himage.one_le_radius himage.abs_le hrel
  have hs := (plane_homogeneous_rank_bounds hd hdM hr).1
  let g := fun k => aeval τ (monomial (homogeneousMonomials 2 M k) (1 : ℤ))
  have he : (Matrix.of fun i k => eval ((z ∘ a) i) (g k)) =
      evaluationMatrix (homogeneousMonomials 2 M) (fun i j => eval ((z ∘ a) i) (τ j)) := Matrix.ext fun i k => by
    simpa only [Matrix.of_apply, g, evaluationMatrix, eval_monomial, one_mul] using
      eval_polynomial_coordinate_map τ (monomial (homogeneousMonomials 2 M k) (1 : ℤ)) ((z ∘ a) i)
  have hlower := singular_determinant_log_lower_height hs q (hq.totalDegree_eq ▸ hd) hq.irreducible H
    hq.one_le_height hq.coeff_le g (z ∘ a) (fun i => hz (a i)) (he.symm ▸ hi) hC (hq.totalDegree_eq.symm ▸ hcount)
  rw [hq.totalDegree_eq, he] at hlower
  exact ⟨s, hs, hr, plane_homogeneous_rank_identity hdM hr, hlower.trans hupper⟩

end
end CCDN
