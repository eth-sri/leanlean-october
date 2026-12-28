module

public import OAI.NumberTheory.DirichletL.Moments.CommonExceptionalSource

public section

namespace OAI.SevenEighths.CenteredMomentCommonExceptionalSymmetry

universe u

lemma same_raw_better_cap (r c d:ℝ):
    max (max (r-c) 0) (max (r-d) 0)=max (r-min c d) 0:=by
  grind
