module

public import OAI.NumberTheory.DirichletL.Moments.AmplificationSourceError
public import OAI.NumberTheory.DirichletL.Moments.AmplificationErrorPool

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationErrorEnergy

local notation "O" => ActualEisensteinCubic.O

variable (p : O) (n : ℕ)

def localErrorCost  :=
  if n=5 then (1-(Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹)^2
  else (Ideal.absNorm (Ideal.span {p}):ℝ)⁻¹

theorem localErrorCost_nonneg : 0≤localErrorCost p n := by
  unfold localErrorCost
  positivity
