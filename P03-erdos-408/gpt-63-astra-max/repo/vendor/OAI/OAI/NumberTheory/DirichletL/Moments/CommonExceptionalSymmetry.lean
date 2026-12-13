module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalMass
public import OAI.NumberTheory.DirichletL.Moments.FiniteProfileExceptionalCommonGates

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalSymmetry
open scoped Classical
universe u
variable {ι:Type u} [Fintype ι] [DecidableEq ι]

lemma same_raw_better_cap (r c d:ℝ):
    max (max (r-c) 0) (max (r-d) 0)=max (r-min c d) 0:=by
  grind

end OAI.SevenEighths.CenteredMomentCommonExceptionalSymmetry
