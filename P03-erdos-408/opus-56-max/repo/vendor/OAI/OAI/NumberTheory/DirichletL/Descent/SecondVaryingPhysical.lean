module

public import OAI.NumberTheory.DirichletL.Descent.SecondModeIntegral
public import OAI.NumberTheory.DirichletL.Descent.SecondVaryingBalanced

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open scoped Classical

noncomputable section

local instance inverseSecondVaryingPhysicalUnits : Fintype Eisˣ := @Fintype.ofFinite _ PrimaryIdealUnitReindex.finite_units

universe u₁ u₂
