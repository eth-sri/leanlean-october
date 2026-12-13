module
public import QPBT.Games.Defs
public import QPBT.Upstream
public import MIPStarRE.Quantum.FiniteMatrix.Basic
public import MIPStarRE.LDT.MakingMeasurementsProjective.NaimarkFull
public import MIPStarRE.LDT.Preliminaries.Completion
public import MIPStarRE.LDT.Test.StrategyBiProj.DirectSum

/-! # Strategy classes and symmetric games

This module defines projective, commuting, consistent, PCC, and SPCC strategy
predicates from blueprint `def:projective-strategy-general`,
`def:symmetric-game`, `def:comm-strategy`, `def:consistent-measurement`,
`def:consistent-strategy`, and `def:spcc`, with source definitions in
`references/qpbt-paper/06_nonlocal_games_and_mipstar.tex:68-180`.
-/
@[expose] public section
namespace MIPStarRE.QPBT

universe u

open scoped BigOperators Matrix MatrixOrder ComplexOrder

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

open MIPStarRE.LDT.MakingMeasurementsProjective
open MIPStarRE.LDT.Preliminaries

/-- Choose the one-measurement Naimark dilation data for a POVM. -/
def oneMeasData
    {α I : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (M : MIPStarRE.Quantum.Measurement α I) : OneMeasNaimarkData α I :=
  Classical.choose (oneMeasNaimark M.toSubmeasurement)

/-- The source submeasurement of the chosen Naimark data is the original POVM. -/
theorem oneMeasData_source_effect
    {α I : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (M : MIPStarRE.Quantum.Measurement α I) :
    (oneMeasData M).source.effect = M.effect := congrArg MIPStarRE.Quantum.Submeasurement.effect
                                                  (Classical.choose_spec (oneMeasNaimark M.toSubmeasurement))

/-- Complete the Naimark projectors at one outcome to obtain a projective POVM. -/
def dilatedMeasurement
    {α I : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (a₀ : α) (M : MIPStarRE.Quantum.Measurement α I) :
    MIPStarRE.Quantum.Measurement α (I × Option α) :=
  let P := completeAtOutcomeProj (oneMeasData M).toProjSubMeas a₀
  MIPStarRE.Quantum.Measurement.ofSumEqOne P.outcome P.outcome_pos <| by
    rw [P.sum_eq_total, P.total_eq_one]

/-- Every effect of the completed Naimark measurement is a projection. -/
theorem dilatedMeasurement_isProjective
    {α I : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (a₀ : α) (M : MIPStarRE.Quantum.Measurement α I) :
    MIPStarRE.QPBT.Measurement.IsProjective (dilatedMeasurement a₀ M) := by
  intro a
  let P := completeAtOutcomeProj (oneMeasData M).toProjSubMeas a₀
  exact
    { isIdempotentElem := P.proj a
      isSelfAdjoint :=
        (Matrix.nonneg_iff_posSemidef.mp (P.outcome_pos a)).isHermitian.eq }

/-- Compressing a completed Naimark effect to the distinguished ancilla
coordinate recovers the original POVM effect. -/
theorem dilatedMeasurement_compression
    {α I : Type} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I]
    (a₀ a : α) (M : MIPStarRE.Quantum.Measurement α I) (i j : I) :
    (dilatedMeasurement a₀ M).effect a (i, none) (j, none) = M.effect a i j := by
  let D := oneMeasData M
  let P := D.toProjSubMeas
  have hcompress (b : α) : P.outcome b (i, none) (j, none) = M.effect b i j := by
    change D.liftedEffect (some b) (i, none) (j, none) = _
    rw [D.compression_none_none]
    exact congrArg (fun X : Op I => X i j)
      (congrFun (oneMeasData_source_effect M) b)
  have htotal : P.total (i, none) (j, none) = (1 : Op I) i j := by
    rw [← P.sum_eq_total]
    simp_rw [Matrix.sum_apply, hcompress]
    simpa [Matrix.sum_apply] using congrArg (fun X : Op I => X i j) M.sum_eq_one
  simp [dilatedMeasurement, MIPStarRE.Quantum.Measurement.ofSumEqOne]
  change ((completeAtOutcomeProj P a₀).toMeasurement).outcome a
      (i, none) (j, none) = M.effect a i j
  rw [completeAtOutcomeProj_toMeasurement]
  simp only [completeAtOutcome]
  by_cases ha : a = a₀
  · subst a
    rw [dif_pos rfl,
      Matrix.add_apply, hcompress, Matrix.sub_apply, Matrix.one_apply, htotal]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · rw [dif_neg ha]
    exact hcompress a

end

end MIPStarRE.QPBT
