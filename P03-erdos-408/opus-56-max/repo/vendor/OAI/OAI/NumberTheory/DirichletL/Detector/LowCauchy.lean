module

public import OAI.NumberTheory.DirichletL.Detector.LowSeparated
public import OAI.NumberTheory.DirichletL.Moments.Cauchy

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

def lowNumeratorWeight (C) (Ω : ℝ→ℂ) (X Y) (m) (v : ℝ)  :=
  Ω (elementNorm m/lowPhysicalScale C X Y)*C.residueMonoid m*
    (elementNorm m/lowPhysicalScale C X Y:ℝ) ^(-(v *Complex.I))

lemma lowOuterCutoff_norm (a b x) : ‖lowOuterCutoff a b x‖≤1 := by
  rw [lowOuterCutoff,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _),abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
