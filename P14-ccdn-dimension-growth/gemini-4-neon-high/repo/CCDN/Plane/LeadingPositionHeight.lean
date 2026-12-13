/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
public import CCDN.Algebra.HomogeneousTranslation
public import CCDN.Height.IntegerCoefficientHeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import CCDN.Algebra.HomogeneousEvaluation
import CCDN.Algebra.HomogeneousRankDichotomy
import CCDN.ForMathlib.Log
import CCDN.Plane.GridHeight
import CCDN.Plane.HomogeneousLeadingCoefficient

/-! The bounded leading-coefficient translation has logarithmic height loss at most 14d². -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

def leadingPositionHeightFactor (d : ℕ) : ℝ :=
  ((d : ℝ) + 1) ^ (4 * (d + 1)) * ((d : ℝ) + 2) ^ 2 * (2 * (d : ℝ) + 1) ^ d

lemma leadingPositionHeightFactor_one_le (d : ℕ) : 1 ≤ leadingPositionHeightFactor d :=
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))
    (one_le_pow₀ (by linarith))

lemma leadingPositionHeightFactor_log_le {d : ℕ} (hd : 0 < d) :
    Real.log (leadingPositionHeightFactor d) ≤ 14 * (d : ℝ) ^ 2 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : Real.log ((d : ℝ) + 1) ≤ d := Real.log_add_one_le_self d.cast_nonneg
  have h₂ : Real.log ((d : ℝ) + 2) ≤ d + 1 := by
    rw [show (d : ℝ) + 2 = (d + 1) + 1 by ring]; exact Real.log_add_one_le_self (by positivity)
  have h₃ : Real.log (2 * (d : ℝ) + 1) ≤ 2 * d := Real.log_add_one_le_self (by positivity)
  unfold leadingPositionHeightFactor
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  calc _ ≤ 4 * ((d : ℝ) + 1) * d + 2 * ((d : ℝ) + 1) + d * (2 * d) := by gcongr
    _ ≤ _ := by nlinarith

theorem homogeneousTranslation_chart_coefficient_bound {d : ℕ}
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d)
    (a : Fin 2 → ℤ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ d)
    {L : ℝ} (hL : 0 ≤ L) (hcoeff : CoefficientHeightLE f (((d : ℝ) + 1) ^ (2 * (d + 1)) * L))
    (m : Fin 2 →₀ ℕ) :
    |((affineChart 2 (homogeneousTranslation ℤ a f)).coeff m : ℝ)| ≤ leadingPositionHeightFactor d * L := by
  classical
  let K := ((d : ℝ) + 1) ^ (2 * (d + 1))
  let V := ((d : ℝ) + 2) ^ 2 * (K * L) * (2 * (d : ℝ) + 1) ^ d
  have hcho : ((2 + d).choose d : ℝ) ≤ ((d : ℝ) + 2) ^ 2 := by
    have h : 2 * ((2 + d).choose d : ℝ) = ((d : ℝ) + 2) * (d + 1) := by exact_mod_cast ternary_homogeneous_dimension d
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have heval (x y : ℕ) (hx : x ≤ d) (hy : y ≤ d) :
      |(eval ![(x : ℤ), (y : ℤ)] (affineChart 2 (homogeneousTranslation ℤ a f)) : ℝ)| ≤ V := by
    let z : Fin 2 → ℤ := ![(x : ℤ), (y : ℤ)]
    have hbox : InBox (Fin.cons 1 (z + a)) (2 * (d : ℝ) + 1) := fun j =>
      Fin.cases (by simp only [Fin.cons_zero, Int.cast_one, abs_one]; linarith [Nat.cast_nonneg (α := ℝ) d])
        (fun k => by
          have hz : (0 : ℝ) ≤ z k ∧ (z k : ℝ) ≤ d := by
            fin_cases k
            · dsimp [z]; exact ⟨by positivity, by exact_mod_cast hx⟩
            · dsimp [z]; exact ⟨by positivity, by exact_mod_cast hy⟩
          have ha0 : (0 : ℝ) ≤ a k := by exact_mod_cast (ha k).1
          have had : (a k : ℝ) ≤ d := by exact_mod_cast (ha k).2
          simp only [Fin.cons_succ, Pi.add_apply, Int.cast_add, abs_of_nonneg (by linarith : (0 : ℝ) ≤ z k + a k)]
          linarith) j
    rw [affineChart_eval, homogeneousTranslation_eval_chart]
    have h1 : |(eval (Fin.cons 1 (z + a)) f : ℝ)| ≤ ((2 + d).choose d : ℝ) * (K * L) * (2 * (d : ℝ) + 1) ^ d := by
      conv_lhs => rw [homogeneous_eq_sum_coeff f hf]
      simp only [map_sum, eval_monomial, Int.cast_sum, Int.cast_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ => K * L * (2 * (d : ℝ) + 1) ^ d) fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hcoeff _) (abs_monomial_value_le _ _ (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hbox (homogeneousMonomials_degree 2 d j).le) (abs_nonneg _) (by positivity)).trans_eq (by simp [mul_assoc])
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcho (by positivity)) (by positivity))
  have h := integer_plane_coefficient_bound_of_grid (affineChart 2 (homogeneousTranslation ℤ a f))
    ((affineChart_totalDegree_le _).trans (homogeneousTranslation_homogeneous a hf).totalDegree_le)
    (by dsimp [V, K]; positivity) heval m
  exact h.trans_eq (by
    dsimp only [leadingPositionHeightFactor, V, K]
    rw [show 4 * (d + 1) = 2 * (d + 1) + 2 * (d + 1) by omega, pow_add]; ring)

theorem exists_translated_coefficient_position {d : ℕ} (hd : 0 < d)
    (f : MvPolynomial (Fin 3) ℤ) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    ∃ (a : Fin 2 → ℤ) (H : ℝ), (∀ j, 0 ≤ a j ∧ a j ≤ d) ∧ 1 ≤ H ∧
      CoefficientHeightLE (affineChart 2 (homogeneousTranslation ℤ a f)) H ∧
      Real.log |((MonomialOrder.lex.leadingCoeff (homogeneousTranslation ℤ a f) : ℤ) : ℝ)| ≤ Real.log H ∧
      Real.log H ≤ Real.log |((MonomialOrder.lex.leadingCoeff (homogeneousTranslation ℤ a f) : ℤ) : ℝ)| +
        14 * (d : ℝ) ^ 2 := by
  obtain ⟨a, ha, hne, hcoeff⟩ := exists_bounded_leading_coefficient_translation f hf hf0
  let L := |((MonomialOrder.lex.leadingCoeff (homogeneousTranslation ℤ a f) : ℤ) : ℝ)|
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast Int.one_le_abs hne
  have hP := leadingPositionHeightFactor_one_le d
  refine ⟨a, leadingPositionHeightFactor d * L, ha, one_le_mul_of_one_le_of_one_le hP hL,
    homogeneousTranslation_chart_coefficient_bound f hf a ha (by linarith) hcoeff,
    Real.log_le_log (by linarith) (by nlinarith),
    by rw [Real.log_mul (by linarith) (by linarith)]; linarith [leadingPositionHeightFactor_log_le hd]⟩

end
end CCDN
