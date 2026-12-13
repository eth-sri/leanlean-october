/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public noncomputable section

namespace GaussianFields

open scoped BigOperators

/-!
# GaussianFields.Ambient/Euclidean

Port of the corresponding GaussianFields source module.
-/

/-- The standalone model of `R^d` for Gaussian fields. -/
abbrev Vec (d : Nat) := Fin d → ℝ

/-- The Euclidean dot product on `Vec d`. -/
def euclideanDot {d : Nat} (x y : Vec d) : ℝ :=
  ∑ i, x i * y i

/-- The squared Euclidean norm on `Vec d`. -/
def euclideanNormSq {d : Nat} (x : Vec d) : ℝ :=
  euclideanDot x x

/-- The Euclidean norm on `Vec d`. -/
def euclideanNorm {d : Nat} (x : Vec d) : ℝ :=
  Real.sqrt (euclideanNormSq x)

theorem euclideanNormSq_eq_sum {d : Nat} (x : Vec d) :
    euclideanNormSq x = ∑ i, x i * x i :=
  rfl

theorem euclideanNorm_nonneg {d : Nat} (x : Vec d) :
    0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

/-- The local Euclidean norm is continuous. -/
theorem continuous_euclideanNorm {d : Nat} :
    Continuous (fun x : Vec d => euclideanNorm x) := by
  exact Real.continuous_sqrt.comp (by
      unfold euclideanNormSq euclideanDot
      fun_prop)

/-- The local Euclidean norm is bounded by the coordinate `L^1` norm. -/
theorem euclideanNorm_le_sum_abs {d : Nat} (x : Vec d) :
    euclideanNorm x ≤ ∑ i : Fin d, |x i| := by
  unfold euclideanNorm euclideanNormSq euclideanDot
  rw [Real.sqrt_le_iff]
  constructor
  · exact Finset.sum_nonneg fun i _hi => abs_nonneg _
  · refine le_of_eq_of_le ?_ (Finset.sum_sq_le_sq_sum_of_nonneg
     
      (fun i _hi => abs_nonneg _))
    grind

/-- Each coordinate is bounded by the local Euclidean norm. -/
theorem abs_apply_le_euclideanNorm {d : Nat} (x : Vec d) (i : Fin d) :
    |x i| ≤ euclideanNorm x := by
  unfold euclideanNorm euclideanNormSq euclideanDot
  refine Real.abs_le_sqrt ?_
  refine le_of_eq_of_le ?_ (Finset.single_le_sum
   
    (fun j _hj => by nlinarith)
    (Finset.mem_univ i))
  ring_nf

/-- Mathlib's finite-product sup norm is bounded by the local Euclidean norm. -/
theorem norm_le_euclideanNorm {d : Nat} (x : Vec d) :
    ‖x‖ ≤ euclideanNorm x := by
  rw [pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg x)]
  intro i
  exact abs_apply_le_euclideanNorm x i

/-- The local Euclidean norm is bounded by `d` times Mathlib's finite-product sup norm. -/
theorem euclideanNorm_le_card_mul_norm {d : Nat} (x : Vec d) :
    euclideanNorm x ≤ d * ‖x‖ := by
  refine le_trans (euclideanNorm_le_sum_abs x) ?_
  refine le_of_le_of_eq (Pi.sum_norm_apply_le_norm (f := x)) ?_
  simp

theorem euclideanNormSq_smul {d : Nat} (c : ℝ) (x : Vec d) :
    euclideanNormSq (c • x) = c ^ 2 * euclideanNormSq x := by
  rw [euclideanNormSq_eq_sum, euclideanNormSq_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _hi
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem euclideanNorm_smul {d : Nat} (c : ℝ) (x : Vec d) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  rw [euclideanNorm, euclideanNorm, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

theorem euclideanNormSq_neg {d : Nat} (x : Vec d) :
    euclideanNormSq (-x) = euclideanNormSq x := by
  rw [← neg_one_smul ℝ x, euclideanNormSq_smul]
  norm_num

theorem euclideanNorm_neg {d : Nat} (x : Vec d) :
    euclideanNorm (-x) = euclideanNorm x := by
  simp [euclideanNorm, euclideanNormSq_neg]

theorem euclideanNormSq_sub_comm {d : Nat} (x y : Vec d) :
    euclideanNormSq (x - y) = euclideanNormSq (y - x) := by
  rw [show x - y = -(y - x) by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring,
    euclideanNormSq_neg]

theorem euclideanNorm_sub_comm {d : Nat} (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  simp [euclideanNorm, euclideanNormSq_sub_comm]

theorem euclideanNorm_inv_smul {d : Nat} (x : Vec d) (r : ℝ) :
    euclideanNorm (r⁻¹ • x) = |r⁻¹| * euclideanNorm x :=
  euclideanNorm_smul r⁻¹ x

end GaussianFields
