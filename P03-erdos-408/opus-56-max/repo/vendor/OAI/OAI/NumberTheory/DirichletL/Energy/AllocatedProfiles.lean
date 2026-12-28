module

public import OAI.NumberTheory.DirichletL.Energy.Profiles

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyAllocatedProfiles

open CenteredMomentFiniteProfileExceptional

def retainedPair (a b)(ha:0<a)(p:Profiles a b)
    (U:Fin 2→ℝ)(hU:∀i,0<U i)(t:ℝ):Profiles (a/max 1 b) b where
  profile:=fun i=>(sourcePlain a b ha (p.profile i) (p.support i)).profile (U i) (hU i) t
  support:=fun i=>sourcePlain_support a b ha (p.profile i) (p.support i) (U i) (hU i) t
