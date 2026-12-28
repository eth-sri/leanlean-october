module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceFiberEnergy
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedUniform
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicGeometry

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeDetectorInverseMarkedField

open HeckeFamily

variable (M:Ideal O)[NeZero M]

local instance:Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)

local instance:Fintype (Sum Bool (RayQuotient.Characters M H)):=Fintype.ofFinite _
