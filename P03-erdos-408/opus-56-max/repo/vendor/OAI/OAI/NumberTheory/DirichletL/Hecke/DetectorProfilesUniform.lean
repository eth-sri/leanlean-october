module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorProfilesBounds

public section

namespace OAI.SevenEighths.HeckeDetectorProfiles

lemma logSource_support (Ω V T) (A B C) :
    tsupport (logSourceFun Ω V T A B C) ⊆ tsupport Ω :=
  tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans tsupport_mul_subset_left)
