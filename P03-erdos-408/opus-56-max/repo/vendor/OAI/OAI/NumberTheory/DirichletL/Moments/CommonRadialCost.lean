module

public import OAI.NumberTheory.DirichletL.Moments.CommonRadialData

public section

namespace OAI.SevenEighths.CenteredMomentCommonRadialCost

lemma sqrt_nat_le_add_one (n:ℕ) : Real.sqrt n ≤ n +1 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  nlinarith
