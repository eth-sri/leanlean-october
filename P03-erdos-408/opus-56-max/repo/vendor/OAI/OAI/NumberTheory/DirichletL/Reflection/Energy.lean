module

public import OAI.NumberTheory.DirichletL.Reflection.ActualBounds
public import OAI.NumberTheory.DirichletL.Reflection.FamilyFactorization
public import OAI.NumberTheory.DirichletL.Descent.Sharp

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CubicEisenstein CanonicalQuadraticSieve

open scoped Classical

noncomputable section

variable {φ : Type*} [Fintype φ] {a c : Eis} {mode : Bool}

def actualRowPhaseExtension (F) (jF : φ → ℕ)
    (s : FixedCuspShape (ControlledStratumArithmetic.fixedCusp a c mode))
    (u) (m) (K : Ideal Eis)  :=
  if hK : Admissible K then actualRowPhase F K hK jF s u m else 0
