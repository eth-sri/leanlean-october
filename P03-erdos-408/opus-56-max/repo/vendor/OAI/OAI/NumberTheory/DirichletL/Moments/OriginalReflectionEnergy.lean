module

public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionApproximation

public section

namespace OAI.SevenEighths.CenteredMomentOriginalReflectionEnergy

lemma norm_sq_comparison (a b : ℂ) : ‖a‖^2≤2*‖b‖^2+2*‖a-b‖^2 := by
  have hh : ‖a‖≤‖b‖+‖a-b‖ := by nth_rw 1 [show a=b+(a-b) by ring];exact norm_add_le _ _
  nlinarith [norm_nonneg a, sq_nonneg (‖b‖-‖a-b‖)]
