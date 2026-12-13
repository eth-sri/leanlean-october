/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Height.Box
public import CCDN.Projection.CurvePrimitivePair
public import Mathlib.Data.Fin.VecNotation

/-! Integral evaluation and height control for the two moment coordinates. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma momentCoordinate_eval {K : Type*} [CommRing K] {n : ℕ} (k : ℕ) (z : Fin n → K) :
    eval z (momentCoordinate K n k) = ∑ j : Fin n, (k : K) ^ j.val * z j := by
  simp only [momentCoordinate, map_sum, map_mul, eval_C, eval_X]

def degreeProjection (n k₀ k₁ : ℕ) (z : IntPoint n) : IntPoint 2 :=
  ![eval z (momentCoordinate ℤ n k₀), eval z (momentCoordinate ℤ n k₁)]

def projectionBoxFactor (n d : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ((((n : ℝ) + 1) * ((d : ℝ) + 1)) ^ 2) ^ n

lemma projectionBoxFactor_one_le (n d : ℕ) : 1 ≤ projectionBoxFactor n d := by
  unfold projectionBoxFactor
  have hn : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : (1 : ℝ) ≤ d + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  exact one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hn hd)))

lemma degreeProjection_box {n d k₀ k₁ : ℕ} (hk₀ : k₀ ≤ n ^ 2 * d) (hk₁ : k₁ ≤ n * d ^ 2)
    {B : ℝ} (hB : 0 ≤ B) {z : IntPoint n} (hz : z ∈ integerBox n B) :
    degreeProjection n k₀ k₁ z ∈ integerBox 2 (projectionBoxFactor n d * B) := by
  let M : ℝ := (((n : ℝ) + 1) * ((d : ℝ) + 1)) ^ 2
  have hn : (0 : ℝ) ≤ n := by positivity
  have hd : (0 : ℝ) ≤ d := by positivity
  have hM : 1 ≤ M := one_le_pow₀ (by nlinarith)
  have hstep {k : ℕ} (hk : (k : ℝ) ≤ M) : |(eval z (momentCoordinate ℤ n k) : ℝ)| ≤ projectionBoxFactor n d * B := by
    rw [momentCoordinate_eval, Int.cast_sum]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    have h1 : |∑ j : Fin n, (k : ℝ) ^ j.val * (z j : ℝ)| ≤ n * M ^ n * B :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum (g := fun _ => M ^ n * B) fun j _ => by
          rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hk _).trans (pow_le_pow_right₀ hM j.isLt.le))
            (mem_integerBox.mp hz j) (abs_nonneg _) (by positivity)).trans_eq (by simp [mul_assoc])
    exact h1.trans (by unfold projectionBoxFactor; dsimp [M]; gcongr; norm_num)
  have hk₀M : (k₀ : ℝ) ≤ M :=
    (show (k₀ : ℝ) ≤ (n : ℝ) ^ 2 * d by exact_mod_cast hk₀).trans <|
      (mul_le_mul (show (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 by nlinarith)
        (show (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 by nlinarith) hd (by positivity)).trans_eq (by dsimp [M]; ring)
  have hk₁M : (k₁ : ℝ) ≤ M :=
    (show (k₁ : ℝ) ≤ (n : ℝ) * d ^ 2 by exact_mod_cast hk₁).trans <|
      (mul_le_mul (show (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 by nlinarith)
        (show (d : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 by nlinarith) (by positivity) (by positivity)).trans_eq (by dsimp [M]; ring)
  exact mem_integerBox.mpr fun j => by fin_cases j <;> exact hstep ‹_›

lemma rationalPoint_moment_eval {n : ℕ} (k : ℕ) (z : IntPoint n) :
    (eval z (momentCoordinate ℤ n k) : ℚ) = eval (rationalPoint z) (momentCoordinate ℚ n k) := by
  simp [momentCoordinate_eval, rationalPoint]

lemma rationalPoint_degreeProjection {n k₀ k₁ : ℕ} (z : IntPoint n) :
    rationalPoint (degreeProjection n k₀ k₁ z) =
      ![eval (rationalPoint z) (momentCoordinate ℚ n k₀), eval (rationalPoint z) (momentCoordinate ℚ n k₁)] :=
  funext fun j => by fin_cases j <;> exact rationalPoint_moment_eval _ _

end
end CCDN
