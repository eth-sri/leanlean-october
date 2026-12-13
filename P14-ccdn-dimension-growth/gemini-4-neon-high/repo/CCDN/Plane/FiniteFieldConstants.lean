/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The prime cutoff `27 d⁴` and the absolute constants of the finite-field point counts. -/

@[expose] public section
namespace CCDN
noncomputable section

def stepanovThreshold {R : Type*} [Semiring R] (d : R) : R := 27 * d ^ 4

@[simp, norm_cast] lemma Nat.cast_stepanovThreshold {R : Type*} [Semiring R] (d : ℕ) :
    ((stepanovThreshold d : ℕ) : R) = stepanovThreshold (d : R) := by simp [stepanovThreshold]

@[gcongr] lemma stepanovThreshold_le_stepanovThreshold {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    stepanovThreshold a ≤ stepanovThreshold b := by
  unfold stepanovThreshold; have : (0 : R) ≤ 27 := Nat.ofNat_nonneg 27; gcongr

def planeResidueConstant : ℝ := 161
def projectivePlaneResidueConstant : ℝ := 162
def projectivePlaneDeterminantConstant : ℝ := 164

lemma planeResidueConstant_eq : planeResidueConstant = 161 := rfl
lemma projectivePlaneResidueConstant_eq : projectivePlaneResidueConstant = 162 := rfl
lemma projectivePlaneDeterminantConstant_eq : projectivePlaneDeterminantConstant = 164 := rfl

lemma planeResidueConstant_pos : 0 < planeResidueConstant := by norm_num [planeResidueConstant]
lemma projectivePlaneDeterminantConstant_pos : 0 < projectivePlaneDeterminantConstant := by norm_num [projectivePlaneDeterminantConstant]

end
end CCDN
