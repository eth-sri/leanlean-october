module

public import OAI.NumberTheory.DirichletL.Moments.CommonRadialSource
public import OAI.NumberTheory.DirichletL.Moments.CommonRadialCost
public import OAI.NumberTheory.DirichletL.Moments.RadialPointwiseUniform

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonRadialPointwise

open CenteredMomentCommonRadialData

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

variable (s : Input ι)

def profileCost  :=
  (∏i,s.M i)^2* max 1 s.upper ^Fintype.card ι *s.toData.profileFactor

omit [DecidableEq ι] in
lemma profileCost_nonneg : 0≤profileCost s :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) s.toData.profile_nonneg
