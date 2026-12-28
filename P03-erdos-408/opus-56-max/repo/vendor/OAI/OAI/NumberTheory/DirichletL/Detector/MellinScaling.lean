module

public import OAI.NumberTheory.DirichletL.Detector.RadialMellin
public import OAI.NumberTheory.DirichletL.Detector.Physical

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

open EisensteinSchwartzPoisson

def sourceMellinWeight (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (x w z)  :=
  X ^(1/2-z)* Z ^(x+z-1)* Y ^(w-1)*
    Complex.exp ((x+z-1)^2)*mellin (paperRadialFourier W0) z*mellin W1 w
