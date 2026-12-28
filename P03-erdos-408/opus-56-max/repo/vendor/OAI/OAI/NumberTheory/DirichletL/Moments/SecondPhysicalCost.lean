module

public import OAI.NumberTheory.DirichletL.Moments.SecondPhysicalBlock

public section

namespace OAI.SevenEighths.CenteredMomentSecondPhysicalCost

lemma logb_sqrt (Z x) (hx:0<x) : Real.logb Z (Real.sqrt x)=Real.logb Z x/2 := by
  rw [Real.sqrt_eq_rpow,Real.logb_rpow_eq_mul_logb_of_pos hx]
  ring
