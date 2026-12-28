module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationPrimePool

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeInverseAmplification

def amplificationPower (c r : ℝ)  := max 0 (((1+c)*r-1)/6)

def sourceExponent (r : ℝ)  := max 1 ((1+5*r)/6)

variable (c r : ℝ)

theorem amplificationPower_upper (R) (hc : c≤1) (hr : 0≤r)
    (hrR : r≤R) : amplificationPower c r≤R/3 := by
  apply max_le (by linarith)
  nlinarith

theorem amplified_exponent :
    1+5*amplificationPower c r=max 1 ((1+5*(1+c)*r)/6) := by
  unfold amplificationPower
  grind
