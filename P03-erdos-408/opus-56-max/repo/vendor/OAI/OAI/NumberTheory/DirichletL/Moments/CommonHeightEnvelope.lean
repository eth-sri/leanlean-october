module

public import OAI.NumberTheory.DirichletL.Moments.CommonRadialPointwise

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonHeightEnvelope

open HeckeFamily CenteredMomentCommonRadialData CenteredMomentCommonRadialPointwise

local notation "O" => ActualEisensteinCubic.O

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι)

def withHeight (η) (t)  := {s with η:=η,t:=t}

def envelope (C L:Ideal O) (C0 Z δ E:ℝ)  :=
  C0*Z^δ*(profileCost s*E)*(s.X₁*s.X₂*∏i,s.P i)/(Ideal.absNorm C *Ideal.absNorm L)
