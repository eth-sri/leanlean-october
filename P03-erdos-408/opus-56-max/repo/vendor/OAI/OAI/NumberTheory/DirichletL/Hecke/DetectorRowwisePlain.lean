module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRowwiseMarked

public section

namespace OAI

open Complex

namespace SevenEighths.HeckeDetectorRowwisePlain

lemma norm_sum_sq_le (u v : ℂ) : ‖u+v‖^2≤2*(‖u‖^2+‖v‖^2) := by
  nlinarith [norm_nonneg (u+v), sq_nonneg (‖u‖-‖v‖), norm_add_le u v]
