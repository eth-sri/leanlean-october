module

public import QPBT.Combining.ExtendedLineGame.StateTransport

@[expose] public section

open scoped BigOperators MatrixOrder ComplexOrder

set_option synthInstance.maxSize 400

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

theorem CombinedPointsWitness.delta_nonneg {P : AdmissibleParams} {epsilon deltaQ : ℝ}
    {setting : ProjectiveSetting P epsilon} (points : CombinedPointsWitness setting deltaQ) :
    0 ≤ deltaQ :=
  (DistanceCalculus.opFamilyDistSq_nonneg _ _ _ _).trans (points.self_consistent .AA' .BA'' trivial)

theorem ExtendedLinesWitness.delta_nonneg {P : AdmissibleParams} {epsilon deltaQ deltaL : ℝ}
    {setting : ProjectiveSetting P epsilon} {points : CombinedPointsWitness setting deltaQ}
    (lines : ExtendedLinesWitness setting points deltaL) : 0 ≤ deltaL := by
  refine le_trans ?_ lines.consistent_alice
  refine Finset.sum_nonneg fun sample _ => mul_nonneg ((directLinePointDist P.extendedDirectLd).nonnegative sample) ?_
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, if_false, DistanceCalculus.consistency_term_eq_stateQForm]
    rw [← ExtendedLineGame.stateQForm_pairState_eq_AA'_BA'' setting _ _
      (DistanceCalculus.measurement_effect_hermitian _ _)
      (DistanceCalculus.measurement_effect_hermitian _ _)]
    exact DistanceCalculus.stateQForm_nonneg _ (kronecker_nonneg
      (((lines.Qline .alice sample.1).postprocess _).pos a)
      (((points.Q .bob _ _).postprocess _).pos b))

end

end MIPStarRE.QPBT
