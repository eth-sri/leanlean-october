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
import CCDN.Algebra.PolynomialLinearDescent
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hypersurface.CurveBoxDegreeBound
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! CCDN Corollary 4.1.4 for irreducible affine hypersurfaces in three variables. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem nonabsolute_affine_auxiliary {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (hir : Irreducible f)
    (hred : ¬ Irreducible (map (algebraMap k K) f)) :
    ∃ q : MvPolynomial (Fin n) k, q ≠ 0 ∧ q.totalDegree ≤ f.totalDegree ∧ ¬ f ∣ q ∧
      ∀ x : Fin n → k, eval x f = 0 → eval x q = 0 := by
  have hd := totalDegree_pos_of_ne_zero_of_not_isUnit hir.ne_zero hir.not_isUnit
  have hmap0 : map (algebraMap k K) f ≠ 0 := fun he =>
    hir.ne_zero (map_injective (algebraMap k K) (algebraMap k K).injective (by simpa using he))
  have hmapd : (map (algebraMap k K) f).totalDegree = f.totalDegree :=
    totalDegree_map_of_injective (algebraMap k K).injective _
  have hmapu : ¬ IsUnit (map (algebraMap k K) f) := fun hu => by
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2; omega
  obtain ⟨g, h, hfac, hgu, hhu⟩ : ∃ g h : MvPolynomial (Fin n) K,
      map (algebraMap k K) f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra! hn; exact hred ⟨hmapu, fun g h he => by by_cases hu : IsUnit g; exact Or.inl hu; exact Or.inr (hn g h he hu)⟩
  have hg0 : g ≠ 0 := fun he => hmap0 (by simp [hfac, he])
  have hh0 : h ≠ 0 := fun he => hmap0 (by simp [hfac, he])
  have hgd := totalDegree_pos_of_ne_zero_of_not_isUnit hg0 hgu
  have hhd := totalDegree_pos_of_ne_zero_of_not_isUnit hh0 hhu
  rw [hfac, totalDegree_mul_of_isDomain hg0 hh0] at hmapd
  obtain ⟨g₀, hg₀, hgd₀, hgz⟩ := exists_nonzero_polynomial_linear_descent (k := k) g hg0
  obtain ⟨h₀, hh₀, hhd₀, hhz⟩ := exists_nonzero_polynomial_linear_descent (k := k) h hh0
  refine ⟨g₀ * h₀, mul_ne_zero hg₀ hh₀, by rw [totalDegree_mul_of_isDomain hg₀ hh₀]; omega, fun hdiv => ?_, fun x hx => ?_⟩
  · rcases hir.prime.dvd_or_dvd hdiv with hdvd | hdvd
    · have := totalDegree_le_of_dvd_of_isDomain hdvd hg₀; omega
    · have := totalDegree_le_of_dvd_of_isDomain hdvd hh₀; omega
  · have he := congrArg (algebraMap k K) hx
    rw [map_eval, hfac, eval_mul, map_zero] at he
    rw [eval_mul]
    rcases mul_eq_zero.mp he with hz | hz
    · rw [hgz x hz, zero_mul]
    · rw [hhz x hz, mul_zero]

theorem finite_curve_union_count_le_box_side
    (S : Finset (Ideal (CoordinatePolynomial 3))) (d : Ideal (CoordinatePolynomial 3) → ℕ)
    (hcurve : ∀ P ∈ S, P.IsPrime ∧ P.height = 2 ∧ HasAffineCurveDegree P (d P))
    {B : ℝ} (hB : 0 ≤ B) :
    (count (⋃ P ∈ S, idealZeroLocus P) B : ℝ) ≤ (∑ P ∈ S, (d P : ℝ)) * (2 * B + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [count, integralPoints]
  | @insert P S hPS ih =>
    have hP := hcurve P (Finset.mem_insert_self _ _)
    have : P.IsPrime := hP.1
    rw [Finset.set_biUnion_insert, Finset.sum_insert hPS, add_mul]
    exact (by exact_mod_cast count_union_le (idealZeroLocus P) (⋃ Q ∈ S, idealZeroLocus Q) B :
      (count (idealZeroLocus P ∪ ⋃ Q ∈ S, idealZeroLocus Q) B : ℝ) ≤ _).trans
      (add_le_add (curve_count_le_degree_mul_box_side P hP.2.1 hP.2.2 hB)
        (ih fun Q hQ => hcurve Q (Finset.mem_insert_of_mem hQ)))

end
end CCDN
