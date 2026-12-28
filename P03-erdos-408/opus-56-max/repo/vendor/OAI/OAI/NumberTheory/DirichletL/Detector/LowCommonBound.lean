module

public import OAI.NumberTheory.DirichletL.Detector.LowGaussianSum
public import OAI.NumberTheory.DirichletL.Detector.RayPoolDisjoint

public section

namespace OAI.SevenEighths.ProbePhysical

local notation "O" => ActualEisensteinCubic.O

lemma low_window_log_support (W : ℝ→ℂ) (a b) (ha : 0<a)
    (hW : Function.support W⊆Set.Icc a b) (y) (hy : W (Real.exp y)≠0) :
    |y|≤|Real.log a|+|Real.log b| := by
  have hs := hW hy
  have hlo := Real.log_le_log ha hs.1
  have hhi := Real.log_le_log (Real.exp_pos y) hs.2
  rw [Real.log_exp] at hlo hhi
  grind
