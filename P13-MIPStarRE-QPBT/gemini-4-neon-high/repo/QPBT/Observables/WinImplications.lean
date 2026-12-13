module

public import QPBT.Observables.WinImplications.Interchange
public import QPBT.Test.MagicSquareTheorems.Rigidity.Reflections

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

namespace WinImplications

open MagicSquareRigidity

local instance pauliEdgeNonemptyWI : Nonempty PauliEdge := pauliEdge_nonempty

/-! ## Shared algebraic utilities -/

theorem heteroKron_left_sum_smul {α ιA ιB : Type*} [Fintype α]
    (c : α → ℂ) (A : α → Op ιA) (B : Op ιB) :
    heteroKron (∑ a, c a • A a) B = ∑ a, c a • heteroKron (A a) B := by
  ext i j
  simp only [heteroKron, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem heteroKron_right_sum_smul {α ιA ιB : Type*} [Fintype α]
    (c : α → ℂ) (A : Op ιA) (B : α → Op ιB) :
    heteroKron A (∑ a, c a • B a) = ∑ a, c a • heteroKron A (B a) := by
  ext i j
  simp only [heteroKron, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem norm_phaseSign (t : ZMod 2) : ‖phaseSign t‖ = 1 := by
  by_cases ht : t = 0 <;> simp [phaseSign, ht]

theorem heteroKron_smul_left {ιA ιB : Type*} (c : ℂ) (M : Op ιA) (B : Op ιB) :
    heteroKron (c • M) B = c • heteroKron M B := by
  ext i j; simp [heteroKron, Matrix.kronecker, mul_assoc]

theorem applyOperatorToState_smul_op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (M : Op ι) (v : EuclideanSpace ℂ ι) :
    applyOperatorToState (c • M) v = c • applyOperatorToState M v := by
  unfold applyOperatorToState; rw [map_smul, LinearMap.smul_apply]

theorem heteroKron_conjTranspose {ιA ιB : Type*} (A : Op ιA) (B : Op ιB) :
    (heteroKron A B)ᴴ = heteroKron Aᴴ Bᴴ := Matrix.conjTranspose_kronecker A B

theorem heteroKron_left_isometry {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    [Fintype ιA] [Fintype ιB] (A : Op ιA) (hA : Aᴴ * A = 1) :
    (heteroKron A (1 : Op ιB))ᴴ * heteroKron A 1 = 1 := by
  rw [heteroKron_conjTranspose, heteroKron_mul, hA, Matrix.conjTranspose_one, one_mul, heteroKron_one_one]

theorem heteroKron_right_isometry {ιA ιB : Type*} [DecidableEq ιA] [DecidableEq ιB]
    [Fintype ιA] [Fintype ιB] (B : Op ιB) (hB : Bᴴ * B = 1) :
    (heteroKron (1 : Op ιA) B)ᴴ * heteroKron 1 B = 1 := by
  rw [heteroKron_conjTranspose, heteroKron_mul, hB, Matrix.conjTranspose_one, one_mul, heteroKron_one_one]

theorem opDistSq_eq_avgOver {X ι : Type*} [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] (μ : Distribution X) (M N : X → Op ι) (ψ : EuclideanSpace ℂ ι) :
    opDistSq μ M N ψ = avgOver μ (fun x => ‖applyOperatorToState (M x - N x) ψ‖ ^ 2) := by
  simp [opDistSq, opFamilyDistSq]

theorem strategy_value_le_one {G : Game} (S : Strategy G) : S.value ≤ 1 := Strategy.value_le_one S

theorem mul_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Op ι} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
  rw [Matrix.conjTranspose_mul]
  calc Bᴴ * Aᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by noncomm_ring
    _ = 1 := by rw [hA, mul_one, hB]

/-! ## Commuting-tuple winning implications -/

private def selectedPairBit : PauliKind → ZMod 2 × ZMod 2 → ZMod 2
  | .X, bits => bits.1
  | .Z, bits => bits.2

private def selectedTuplePoint {P : AdmissibleParams} : PauliKind → PauliTuple P → Fin P.m → PauliScalar P
  | .X, ω => ω.1
  | .Z, ω => ω.2.1

private def selectedTupleScalar {P : AdmissibleParams} : PauliKind → PauliTuple P → PauliScalar P
  | .X, ω => ω.2.2.1
  | .Z, ω => ω.2.2.2

private def selectedMsVar : PauliKind → Fin 9 | .X => 0 | .Z => 4

private def pointMsImplicationEdge : PauliKind → PauliEdge
  | .X => ⟨(.point .X, .ms (.var 0)), by simp [pauliEdges]⟩
  | .Z => ⟨(.point .Z, .ms (.var 4)), by simp [pauliEdges]⟩

private theorem win_comm_explicit {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)
    (W : PauliKind) :
    consistencyDefect (commTupleDist P)
        (fun ω a => heteroKron ((S.pairWMeas .alice W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).effect a) 1)
        (fun ω a => heteroKron 1 ((S.pairComponentMeas .bob W ω).effect a)) S.toStrategy.ψ ≤
      2 * (Fintype.card PauliEdge : ℝ) * ε := by
  let qA : PauliTuple P → PauliQuestion P := fun ω => ProjectiveSetting.pairWQuestion P W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let qB : PauliTuple P → PauliQuestion P := fun ω => ProjectiveSetting.pairQuestion P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let fA : PauliTuple P → PauliAnswer P → ZMod 2 := fun _ => ProjectiveSetting.pairWAnswerOrZero
  let fB : PauliTuple P → PauliAnswer P → ZMod 2 := fun _ B => selectedPairBit W (ProjectiveSetting.pairAnswerOrZero B)
  have hcm : consistencyDefect (commTupleDist P)
        (fun ω a => heteroKron ((S.pairWMeas .alice W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).effect a) 1)
        (fun ω a => heteroKron 1 ((S.pairComponentMeas .bob W ω).effect a)) S.toStrategy.ψ =
      avgOver (commTupleDist P) (fun ω => outcomeEventWeight S.toStrategy (qA ω) (qB ω) (fun A B => fA ω A ≠ fB ω B)) := by
    rw [← consistencyDefect_postprocess_eq_mismatch (commTupleDist P) S.toStrategy qA qB fA fB]
    refine consistencyDefect_congr _ _ _ _ _ _ (fun _ _ => rfl) fun ω c => ?_
    congr 1; unfold ProjectiveSetting.pairComponentMeas ProjectiveSetting.pairMeas qB fB
    rw [Measurement.postprocess_comp]; cases W <;> rfl
  rw [hcm]
  refine (avgOver_comm_le_two_mul_gated P _ fun _ => outcome_event_weight_nonneg _ _ _ _).trans ?_
  rw [← avgOver_pauliTuple_uniform, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((avgOver_mono _ _ (pauliRejectionAt S.toStrategy (pairWPairEdge W)) fun z => ?_).trans
    (fixedEdgeRejection_le_error S _)) (by norm_num)
  by_cases hcomm : IsCommuting (pauliSharedSplit P z).1
  · simp only [if_pos hcomm]
    have hqA : pauliCL P (.pairW W) z = ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) :=
      pauliCL_shared_eq P (.pairW W) rfl z
    have hqB : pauliCL P .pair z = ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) :=
      pauliCL_shared_eq P .pair rfl z
    have hA' : qA (pauliSharedSplit P z).1 = (.pairW W, pauliCL P (.pairW W) z) := by
      dsimp only [qA, pauliSharedSplit, ProjectiveSetting.pairWQuestion]; exact congrArg _ hqA.symm
    have hB' : qB (pauliSharedSplit P z).1 = (.pair, pauliCL P .pair z) := by
      dsimp only [qB, pauliSharedSplit, ProjectiveSetting.pairQuestion]; exact congrArg _ hqB.symm
    rw [hA', hB']
    refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => Bool.eq_false_iff.mpr fun hwin => hne ?_
    change pauliWinPredicate P (.pairW W, pauliCL P (.pairW W) z) (.pair, pauliCL P .pair z) A B = true at hwin
    rw [hqA, hqB] at hwin
    cases A <;> cases B <;>
      simp only [pauliWinPredicate, validPauliAnswer, Bool.and_true, Bool.and_self, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_eq_true_eq] at hwin
    have hg : pauliPairGamma P (ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z)
        (pauliRXBlock z) (pauliRZBlock z)) = 0 := hcomm
    cases W <;> simp only [pauliPairCondition, hg, ne_eq, not_true_eq_false, false_or, selectedPairBit,
      fA, fB, ProjectiveSetting.pairWAnswerOrZero, ProjectiveSetting.pairAnswerOrZero] at hwin ⊢ <;> exact hwin.symm
  · simp only [if_neg hcomm]; exact pauliRejectionAt_nonneg S.toStrategy _ z

private theorem win_comm_cons_explicit {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)
    (W : PauliKind) :
    consistencyDefect (commTupleDist P)
        (fun ω a => heteroKron ((S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω)).effect a) 1)
        (fun ω a => heteroKron 1 ((S.pairWMeas .bob W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).effect a)) S.toStrategy.ψ ≤
      2 * (Fintype.card PauliEdge : ℝ) * ε := by
  let qA : PauliTuple P → PauliQuestion P := fun ω => ProjectiveSetting.pointQuestion P W (selectedTuplePoint W ω)
  let qB : PauliTuple P → PauliQuestion P := fun ω => ProjectiveSetting.pairWQuestion P W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let fA : PauliTuple P → PauliAnswer P → ZMod 2 := fun ω A =>
    fixedBinTrace P.model (ProjectiveSetting.pointAnswerOrZero A * selectedTupleScalar W ω)
  let fB : PauliTuple P → PauliAnswer P → ZMod 2 := fun _ => ProjectiveSetting.pairWAnswerOrZero
  have hcm : consistencyDefect (commTupleDist P)
        (fun ω a => heteroKron ((S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω)).effect a) 1)
        (fun ω a => heteroKron 1 ((S.pairWMeas .bob W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).effect a)) S.toStrategy.ψ =
      avgOver (commTupleDist P) (fun ω => outcomeEventWeight S.toStrategy (qA ω) (qB ω) (fun A B => fA ω A ≠ fB ω B)) := by
    rw [← consistencyDefect_postprocess_eq_mismatch (commTupleDist P) S.toStrategy qA qB fA fB]
    refine consistencyDefect_congr _ _ _ _ _ _ (fun ω c => ?_) (fun _ _ => rfl)
    congr 1; unfold ProjectiveSetting.pointTraceMeas ProjectiveSetting.pointMeas qA fA
    rw [Measurement.postprocess_comp]; rfl
  rw [hcm]
  refine (avgOver_comm_le_two_mul_gated P _ fun _ => outcome_event_weight_nonneg _ _ _ _).trans ?_
  rw [← avgOver_pauliTuple_uniform, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((avgOver_mono _ _ (pauliRejectionAt S.toStrategy (pointPairWEdge W)) fun z => ?_).trans
    (fixedEdgeRejection_le_error S _)) (by norm_num)
  by_cases hcomm : IsCommuting (pauliSharedSplit P z).1
  · simp only [if_pos hcomm]
    have hpt : (pauliToLd P W z).point = selectedTuplePoint W (pauliSharedSplit P z).1 := by funext i; cases W <;> rfl
    have hqA : pauliCL P (.point W) z = ProjectiveSetting.contentOfPoint P W (selectedTuplePoint W (pauliSharedSplit P z).1) := by
      rw [pauliCL_point_eq, hpt]
    have hqB : pauliCL P (.pairW W) z = ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) :=
      pauliCL_shared_eq P (.pairW W) rfl z
    have hA' : qA (pauliSharedSplit P z).1 = (.point W, pauliCL P (.point W) z) := by
      dsimp only [qA, ProjectiveSetting.pointQuestion]; exact congrArg _ hqA.symm
    have hB' : qB (pauliSharedSplit P z).1 = (.pairW W, pauliCL P (.pairW W) z) := by
      dsimp only [qB, pauliSharedSplit, ProjectiveSetting.pairWQuestion]; exact congrArg _ hqB.symm
    rw [hA', hB']
    refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => Bool.eq_false_iff.mpr fun hwin => hne ?_
    change pauliWinPredicate P (.point W, pauliCL P (.point W) z) (.pairW W, pauliCL P (.pairW W) z) A B = true at hwin
    rw [hqA, hqB] at hwin
    cases A <;> cases B <;>
      simp only [pauliWinPredicate, validPauliAnswer, Bool.and_true, Bool.and_self, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_eq_true_eq] at hwin
    have hg : pauliPairGamma P (ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z)
        (pauliRXBlock z) (pauliRZBlock z)) = 0 := hcomm
    cases W <;> simp only [pauliPointPairCondition, hg, ne_eq, not_true_eq_false, false_or,
      fA, fB, selectedTupleScalar, pauliSharedSplit, ProjectiveSetting.pointAnswerOrZero,
      ProjectiveSetting.pairWAnswerOrZero] at hwin ⊢ <;> exact hwin
  · simp only [if_neg hcomm]; exact pauliRejectionAt_nonneg S.toStrategy _ z

private theorem pairW_self_consistency_comm_le {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (W : PauliKind) :
    consistencyDefect (commTupleDist P)
        (fun ω a => heteroKron ((S.pairWMeas .alice W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).effect a) 1)
        (fun ω a => heteroKron 1 ((S.pairWMeas .bob W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2).effect a)) S.toStrategy.ψ ≤
      2 * (Fintype.card PauliEdge : ℝ) * ε := by
  let q : PauliTuple P → PauliQuestion P := fun ω => ProjectiveSetting.pairWQuestion P W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let f : PauliTuple P → PauliAnswer P → ZMod 2 := fun _ => ProjectiveSetting.pairWAnswerOrZero
  change consistencyDefect (commTupleDist P)
    (fun ω c => heteroKron (((S.toStrategy.A (q ω)).postprocess (f ω)).effect c) 1)
    (fun ω c => heteroKron 1 (((S.toStrategy.B (q ω)).postprocess (f ω)).effect c)) S.toStrategy.ψ ≤ _
  rw [consistencyDefect_postprocess_eq_mismatch]
  refine (avgOver_comm_le_two_mul_gated P _ fun _ => outcome_event_weight_nonneg _ _ _ _).trans ?_
  rw [← avgOver_pauliTuple_uniform, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((avgOver_mono _ _ (pauliRejectionAt S.toStrategy (pauliLoopEdge (.pairW W))) fun z => ?_).trans
    (fixedEdgeRejection_le_error S _)) (by norm_num)
  by_cases hcomm : IsCommuting (pauliSharedSplit P z).1
  · simp only [if_pos hcomm]
    have hs := (outcome_event_weight_mono S.toStrategy _ _
      (fun A B => f (pauliSharedSplit P z).1 A ≠ f (pauliSharedSplit P z).1 B)
      (fun A B => A ≠ B) fun A B hne hAB => hne (by rw [hAB])).trans
      (loopMismatch_le_rejection S (.pairW W) z)
    rw [pauliCL_shared_eq P (.pairW W) rfl] at hs
    simpa [q, f, pauliSharedSplit, ProjectiveSetting.pairWQuestion] using hs
  · simp only [if_neg hcomm]; exact pauliRejectionAt_nonneg S.toStrategy _ z

/-! ## Anticommuting-tuple Magic Square winning implications -/

private theorem win_ms_cons_explicit {P : AdmissibleParams} {ε : ℝ} (S : ProjectiveSetting P ε)
    (W : PauliKind) :
    consistencyDefect (anticommTupleDist P)
        (fun ω a => heteroKron ((S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω)).effect a) 1)
        (fun ω a => heteroKron 1 ((S.msVarBitMeas .bob (selectedMsVar W) ω).effect a)) S.toStrategy.ψ ≤
      16 * (Fintype.card PauliEdge : ℝ) * ε := by
  let qA : PauliTuple P → PauliQuestion P := fun ω => ProjectiveSetting.pointQuestion P W (selectedTuplePoint W ω)
  let qB : PauliTuple P → PauliQuestion P := fun ω =>
    ProjectiveSetting.msQuestion P (.var (selectedMsVar W)) ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let fA : PauliTuple P → PauliAnswer P → ZMod 2 := fun ω A =>
    fixedBinTrace P.model (ProjectiveSetting.pointAnswerOrZero A * selectedTupleScalar W ω)
  let fB : PauliTuple P → PauliAnswer P → ZMod 2 := fun _ => ProjectiveSetting.pairWAnswerOrZero
  have hcm : consistencyDefect (anticommTupleDist P)
        (fun ω a => heteroKron ((S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω)).effect a) 1)
        (fun ω a => heteroKron 1 ((S.msVarBitMeas .bob (selectedMsVar W) ω).effect a)) S.toStrategy.ψ =
      avgOver (anticommTupleDist P) (fun ω => outcomeEventWeight S.toStrategy (qA ω) (qB ω) (fun A B => fA ω A ≠ fB ω B)) := by
    rw [← consistencyDefect_postprocess_eq_mismatch (anticommTupleDist P) S.toStrategy qA qB fA fB]
    refine consistencyDefect_congr _ _ _ _ _ _ (fun ω c => ?_) (fun ω c => ?_)
    · congr 1; unfold ProjectiveSetting.pointTraceMeas ProjectiveSetting.pointMeas qA fA
      rw [Measurement.postprocess_comp]; rfl
    · congr 1; unfold ProjectiveSetting.msVarBitMeas ProjectiveSetting.msMeas qB fB
      rw [Measurement.postprocess_comp]
      have hmap : (fun B => msBitOrZero (ProjectiveSetting.msAnswerOrZero (P := P) (.var (selectedMsVar W)) B)) =
          ProjectiveSetting.pairWAnswerOrZero := funext fun B => by cases B <;> rfl
      rw [hmap]; rfl
  rw [hcm]
  refine (avgOver_anticomm_le_sixteen_mul_gated P _ fun _ => outcome_event_weight_nonneg _ _ _ _).trans ?_
  rw [← avgOver_pauliTuple_uniform, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((avgOver_mono _ _ (pauliRejectionAt S.toStrategy (pointMsImplicationEdge W)) fun z => ?_).trans
    (fixedEdgeRejection_le_error S _)) (by norm_num)
  by_cases hanti : IsAnticommuting (pauliSharedSplit P z).1
  · simp only [if_pos hanti]
    have hpt : (pauliToLd P W z).point = selectedTuplePoint W (pauliSharedSplit P z).1 := by funext i; cases W <;> rfl
    have hg : pauliPairGamma P (ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z)
        (pauliRXBlock z) (pauliRZBlock z)) ≠ 0 := hanti
    have hqA : pauliCL P (.point W) z = ProjectiveSetting.contentOfPoint P W (selectedTuplePoint W (pauliSharedSplit P z).1) := by
      rw [pauliCL_point_eq, hpt]
    have hqB : pauliCL P (.ms (.var (selectedMsVar W))) z =
        ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) :=
      pauliCL_shared_eq P (.ms (.var (selectedMsVar W))) rfl z
    have hA' : qA (pauliSharedSplit P z).1 = (.point W, pauliCL P (.point W) z) := by
      dsimp only [qA, ProjectiveSetting.pointQuestion]; exact congrArg _ hqA.symm
    have hB' : qB (pauliSharedSplit P z).1 = (.ms (.var (selectedMsVar W)), pauliCL P (.ms (.var (selectedMsVar W))) z) := by
      dsimp only [qB, pauliSharedSplit, ProjectiveSetting.msQuestion]; exact congrArg _ hqB.symm
    rw [hA', hB']
    cases W <;> {
      refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => Bool.eq_false_iff.mpr fun hwin => hne ?_
      dsimp only [pauliBasisTest, pauliSourceQuestions, pointMsImplicationEdge] at hwin
      dsimp only [selectedMsVar] at hqB
      rw [hqA, hqB] at hwin
      cases A <;> cases B <;>
        simp only [pauliWinPredicate, validPauliAnswer, Bool.and_true, Bool.and_self, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_eq_true_eq] at hwin
      simp only [pauliPointVariableCondition, hg, false_or, fA, fB, selectedMsVar, selectedTupleScalar,
        pauliSharedSplit, ProjectiveSetting.pointAnswerOrZero, ProjectiveSetting.pairWAnswerOrZero] at hwin ⊢
      rcases hwin with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · first | contradiction | exact h2
      · first | contradiction | exact h2 }
  · simp only [if_neg hanti]; exact pauliRejectionAt_nonneg S.toStrategy _ z

private theorem win_magic_square_defect_le {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) :
    avgOver (anticommTupleDist P) (fun ω => 1 - S.msValueAt ω) ≤
      16 * (Fintype.card PauliEdge : ℝ) * ε := by
  let ν := graphDistribution msEdges msEdges_nonempty
  let rej : PauliTuple P → MsType × MsType → ℝ := fun ω xy =>
    outcomeEventWeight (S.msStrategyAt ω) xy.1 xy.2 (fun a b => msWinPredicate xy.1 xy.2 a b = false)
  have hpt (ω : PauliTuple P) : 1 - S.msValueAt ω = avgOver ν (rej ω) :=
    (rejectionEventAverage_eq_one_sub_value (S.msStrategyAt ω)).symm
  rw [avgOver_congr _ _ _ hpt]
  refine (avgOver_anticomm_le_sixteen_mul_gated P _ fun ω => avgOver_nonneg ν _ fun _ =>
    outcome_event_weight_nonneg _ _ _ _).trans ?_
  have hswap : avgOver (uniformDistribution (PauliTuple P)) (fun ω => if IsAnticommuting ω then avgOver ν (rej ω) else 0) =
      avgOver ν (fun xy => avgOver (uniformDistribution (PauliTuple P))
        (fun ω => if IsAnticommuting ω then rej ω xy else 0)) := by
    rw [← avgOver_comm]
    exact avgOver_congr _ _ _ fun ω => by by_cases h : IsAnticommuting ω <;> simp [h, avgOver_zero]
  rw [hswap]
  refine (mul_le_mul_of_nonneg_left ((avgOver_mono_on_support ν _ (fun _ => (Fintype.card PauliEdge : ℝ) * ε)
    fun xy hxy => ?_).trans (le_of_eq (avgOver_const_of_isProbability ν (graphDistribution_isProbability _ _) _)))
    (by norm_num)).trans (le_of_eq (by ring))
  have hedge : Sym2.mk xy.1 xy.2 ∈ msEdges := (Finset.mem_filter.mp hxy).2
  let e : PauliEdge := ⟨(.ms xy.1, .ms xy.2), by
    simp only [pauliEdges, Finset.union_assoc, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk,
      Finset.union_insert, Finset.union_singleton, Finset.insert_union, Finset.mem_insert,
      Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, reduceCtorEq, PauliType.ms.injEq, false_and,
      Prod.swap_prod_mk, and_false, or_self, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, and_self, exists_const, Finset.mem_filter, Prod.exists, false_or]
    exact Or.inr ⟨xy.1, xy.2, hedge, Or.inl ⟨rfl, rfl⟩⟩⟩
  rw [← avgOver_pauliTuple_uniform]
  refine (avgOver_mono _ _ (pauliRejectionAt S.toStrategy e) fun z => ?_).trans (fixedEdgeRejection_le_error S e)
  by_cases hanti : IsAnticommuting (pauliSharedSplit P z).1
  · simp only [if_pos hanti]
    let ω := (pauliSharedSplit P z).1
    let qx := ProjectiveSetting.msQuestion P xy.1 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    let qy := ProjectiveSetting.msQuestion P xy.2 ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
    let fA := ProjectiveSetting.msAnswerOrZero (P := P) xy.1
    let fB := ProjectiveSetting.msAnswerOrZero (P := P) xy.2
    have hrej_eq : rej ω xy = outcomeEventWeight S.toStrategy qx qy (fun A B => msWinPredicate xy.1 xy.2 (fA A) (fB B) = false) := by
      have hmass (a b : MsAnswer) : outcomeWeight (S.msStrategyAt ω) xy.1 xy.2 a b =
          ∑ A ∈ Finset.univ.filter (fun A => fA A = a), ∑ B ∈ Finset.univ.filter (fun B => fB B = b),
            outcomeWeight S.toStrategy qx qy A B := by
        change DistanceCalculus.stateQForm S.toStrategy.ψ
          (heteroKron (((S.toStrategy.A qx).postprocess fA).effect a) (((S.toStrategy.B qy).postprocess fB).effect b)) = _
        simp only [Measurement.postprocess_effect]
        rw [DistanceCalculus.heteroKron_finset_sum_left, DistanceCalculus.stateQForm_finset_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [DistanceCalculus.heteroKron_finset_sum_right, DistanceCalculus.stateQForm_finset_sum]; rfl
      unfold rej outcomeEventWeight; simp_rw [hmass]; symm
      calc
        (∑ A, ∑ B, if msWinPredicate xy.1 xy.2 (fA A) (fB B) = false then outcomeWeight S.toStrategy qx qy A B else 0)
            = ∑ a, ∑ A ∈ Finset.univ.filter (fun A => fA A = a),
                ∑ B, if msWinPredicate xy.1 xy.2 a (fB B) = false then outcomeWeight S.toStrategy qx qy A B else 0 := by
              rw [← Finset.sum_fiberwise Finset.univ fA]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
        _ = ∑ a, ∑ A ∈ Finset.univ.filter (fun A => fA A = a),
              ∑ b, ∑ B ∈ Finset.univ.filter (fun B => fB B = b),
                if msWinPredicate xy.1 xy.2 a b = false then outcomeWeight S.toStrategy qx qy A B else 0 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun A _ => by
                rw [← Finset.sum_fiberwise Finset.univ fB]
                exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_filter.mp hB).2]
        _ = _ := Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => by by_cases h : msWinPredicate xy.1 xy.2 a b = false <;> simp [h]
    rw [hrej_eq]
    have hqA : pauliCL P (.ms xy.1) z = ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) :=
      pauliCL_shared_eq P (.ms xy.1) rfl z
    have hqB : pauliCL P (.ms xy.2) z = ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) :=
      pauliCL_shared_eq P (.ms xy.2) rfl z
    have hA' : qx = (.ms xy.1, pauliCL P (.ms xy.1) z) := by
      dsimp only [qx, ω, pauliSharedSplit, ProjectiveSetting.msQuestion]; exact congrArg _ hqA.symm
    have hB' : qy = (.ms xy.2, pauliCL P (.ms xy.2) z) := by
      dsimp only [qy, ω, pauliSharedSplit, ProjectiveSetting.msQuestion]; exact congrArg _ hqB.symm
    rw [hA', hB']
    refine outcome_event_weight_mono _ _ _ _ _ fun A B hreject => ?_
    change pauliWinPredicate P (.ms xy.1, pauliCL P (.ms xy.1) z) (.ms xy.2, pauliCL P (.ms xy.2) z) A B = false
    rw [hqA, hqB]
    rcases Finset.mem_image.mp hedge with ⟨ik, _, heq⟩
    have hg : pauliPairGamma P (ProjectiveSetting.contentOfTuple P (pauliXBlock z) (pauliZBlock z)
        (pauliRXBlock z) (pauliRZBlock z)) ≠ 0 := hanti
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hxy' : xy = (.constraint ik.1, .var (msConstraintVars ik.1 ik.2)) := Prod.ext h1.symm h2.symm
      clear h1 h2 heq; subst xy; cases A <;> cases B <;>
        simp_all only [Finset.mem_univ, ne_eq, ProjectiveSetting.msAnswerOrZero, pauliWinPredicate,
          validPauliAnswer, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, PauliType.ms.injEq, reduceCtorEq, exists_apply_eq_apply, or_self, decide_false, fA, fB]
    · have hxy' : xy = (.var (msConstraintVars ik.1 ik.2), .constraint ik.1) := Prod.ext h2.symm h1.symm
      clear h1 h2 heq; subst xy; cases A <;> cases B <;>
        simp_all only [Finset.mem_univ, ne_eq, ProjectiveSetting.msAnswerOrZero, pauliWinPredicate,
          validPauliAnswer, Bool.and_self, Bool.and_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, PauliType.ms.injEq, reduceCtorEq, exists_apply_eq_apply, or_self, decide_false, fA, fB]
  · simp only [if_neg hanti]; exact pauliRejectionAt_nonneg S.toStrategy _ z

/-! ## Point observables and commuting half -/

private theorem pointObs_eq_traceMeas_obs {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    S.pointObs side W r u = ∑ b : ZMod 2, phaseSign b • (S.pointTraceMeas side W u r).effect b := by
  classical
  rw [ProjectiveSetting.pointObs, ← Finset.sum_fiberwise Finset.univ
    (fun a : PauliScalar P => fixedBinTrace P.model (a * r))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ProjectiveSetting.pointTraceMeas, Measurement.postprocess_effect, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

private theorem pointObs_eq_obsOf {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    S.pointObs side W r u = obsOf (S.pointTraceMeas side W u r) := by
  rw [pointObs_eq_traceMeas_obs, sum_zmod_two, obsOf]; simp [phaseSign, sub_eq_add_neg]

private theorem pointObs_eq_one_sub_two_smul {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    S.pointObs side W r u = 1 - (2 : ℂ) • (S.pointTraceMeas side W u r).effect 1 := by
  have hsum : (S.pointTraceMeas side W u r).effect 0 + (S.pointTraceMeas side W u r).effect 1 = 1 := by
    simpa [sum_zmod_two] using (S.pointTraceMeas side W u r).sum_eq_one
  rw [pointObs_eq_obsOf, obsOf, show (S.pointTraceMeas side W u r).effect 0 =
    1 - (S.pointTraceMeas side W u r).effect 1 by rw [← hsum]; abel, two_smul]; abel

private theorem point_obs_commutator_comm_le_alice_explicit {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (hε : 0 ≤ ε) :
    avgOver (commTupleDist P) (fun ω =>
      ‖applyOperatorToState
        (heteroKron (S.pointObs .alice .X ω.2.2.1 ω.1 * S.pointObs .alice .Z ω.2.2.2 ω.2.1) (1 : Op S.toStrategy.ιB) -
          heteroKron (S.pointObs .alice .Z ω.2.2.2 ω.2.1 * S.pointObs .alice .X ω.2.2.1 ω.1) (1 : Op S.toStrategy.ιB))
        S.toStrategy.ψ‖ ^ 2) ≤
      (1024 * (2 * (Fintype.card PauliEdge : ℝ)) + 1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))) *
        (ε + Real.sqrt ε) := by
  classical
  let MX := fun ω : PauliTuple P => S.pointTraceMeas .alice .X ω.1 ω.2.2.1
  let MZ := fun ω : PauliTuple P => S.pointTraceMeas .alice .Z ω.2.1 ω.2.2.2
  let N := fun ω : PauliTuple P => S.pairMeas .bob ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  let c := 2 * (Fintype.card PauliEdge : ℝ) * ε
  let δ := 2 * (c + 2 * Real.sqrt (c + c))
  have hchain (W : PauliKind) :
      opFamilyDistSq (commTupleDist P)
          (fun ω b => heteroKron ((S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω)).effect b) 1)
          (fun ω b => heteroKron 1 ((S.pairComponentMeas .bob W ω).effect b)) S.toStrategy.ψ ≤ δ :=
    opFamilyDistSq_placed_le_of_consistencyDefect_le _ _ _ _ <|
      consistencyDefect_trans_le (commTupleDist P)
        (fun ω => DistanceCalculus.leftPlacedMeasurement (S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω)))
        (fun ω => DistanceCalculus.rightPlacedMeasurement (S.pairWMeas .bob W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
        (fun ω => DistanceCalculus.leftPlacedMeasurement (S.pairWMeas .alice W ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
        (fun ω => DistanceCalculus.rightPlacedMeasurement (S.pairComponentMeas .bob W ω))
        S.toStrategy.ψ c c c (commTupleDist_isProbability P) S.toStrategy.ψ_norm
        (win_comm_cons_explicit S W) (pairW_self_consistency_comm_le S W) (win_comm_explicit S W)
  let A := fun ω : PauliTuple P => (MX ω).postprocess (fun b => ((), b))
  let D := fun ω : PauliTuple P => (MZ ω).postprocess (fun c => ((), c))
  let B := fun ω : PauliTuple P => (N ω).postprocess (fun bits => (((), bits.1), bits.2))
  have hunit : ∀ (M : Measurement (ZMod 2) S.toStrategy.ιA) (b : ZMod 2),
      (M.postprocess (fun b' => ((), b'))).effect ((), b) = M.effect b := fun M b => by
    rw [Measurement.postprocess_effect]
    rw [show Finset.univ.filter (fun b' : ZMod 2 => ((), b') = ((), b)) = {b} by ext; simp]
    exact Finset.sum_singleton _ _
  have hdist_unit : ∀ (M : PauliTuple P → ZMod 2 → Op (S.toStrategy.ιA × S.toStrategy.ιB))
      (M' : PauliTuple P → ZMod 2 → Op (S.toStrategy.ιA × S.toStrategy.ιB)),
      opFamilyDistSq (commTupleDist P) (fun ω (ub : Unit × ZMod 2) => M ω ub.2)
        (fun ω (ub : Unit × ZMod 2) => M' ω ub.2) S.toStrategy.ψ =
      opFamilyDistSq (commTupleDist P) M M' S.toStrategy.ψ := fun M M' => by
    unfold opFamilyDistSq; refine avgOver_congr _ _ _ fun ω => by simp [Fintype.sum_prod_type]
  have hAB : opFamilyDistSq (commTupleDist P) (fun ω ab => heteroKron ((A ω).effect ab) 1)
      (fun ω ab => heteroKron 1 (((B ω).postprocess (fun abc => abc.1)).effect ab)) S.toStrategy.ψ ≤ δ := by
    refine (le_of_eq ?_).trans ((hdist_unit _ _).le.trans (hchain .X))
    congr 1 <;> funext ω ⟨⟨⟩, b⟩
    · rw [hunit]; rfl
    · congr 1; rw [Measurement.postprocess_comp, Measurement.postprocess_effect]
      unfold ProjectiveSetting.pairComponentMeas; rw [Measurement.postprocess_effect]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hDB : opFamilyDistSq (commTupleDist P) (fun ω ac => heteroKron ((D ω).effect ac) 1)
      (fun ω ac => heteroKron 1 (((B ω).postprocess (fun abc => (abc.1.1, abc.2))).effect ac)) S.toStrategy.ψ ≤ δ := by
    refine (le_of_eq ?_).trans ((hdist_unit _ _).le.trans (hchain .Z))
    congr 1 <;> funext ω ⟨⟨⟩, b⟩
    · rw [hunit]; rfl
    · congr 1; rw [Measurement.postprocess_comp, Measurement.postprocess_effect]
      unfold ProjectiveSetting.pairComponentMeas; rw [Measurement.postprocess_effect]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hproj : avgOver (commTupleDist P) (fun ω =>
      ‖applyOperatorToState (heteroKron ((MX ω).effect 1 * (MZ ω).effect 1 - (MZ ω).effect 1 * (MX ω).effect 1) 1)
        S.toStrategy.ψ‖ ^ 2) ≤ 16 * δ := by
    refine (avgOver_mono _ _ _ fun ω => ?_).trans (op_dist_sq_commutator_le_explicit (commTupleDist P) A B D
      S.toStrategy.ψ δ (fun ω => SandwichProduct.postprocess_isProjective _
        (SandwichProduct.postprocess_isProjective _ (S.isProjective.2 _) _) _) hAB hDB)
    simp only [sub_zero]
    refine (le_of_eq ?_).trans (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ (((), 1), 1)))
    simp only [A, D, hunit]
  have hcongr : avgOver (commTupleDist P) (fun ω =>
        ‖applyOperatorToState
          (heteroKron (S.pointObs .alice .X ω.2.2.1 ω.1 * S.pointObs .alice .Z ω.2.2.2 ω.2.1) (1 : Op S.toStrategy.ιB) -
            heteroKron (S.pointObs .alice .Z ω.2.2.2 ω.2.1 * S.pointObs .alice .X ω.2.2.1 ω.1) (1 : Op S.toStrategy.ιB))
          S.toStrategy.ψ‖ ^ 2) =
      16 * avgOver (commTupleDist P) (fun ω =>
        ‖applyOperatorToState (heteroKron ((MX ω).effect 1 * (MZ ω).effect 1 - (MZ ω).effect 1 * (MX ω).effect 1) 1)
          S.toStrategy.ψ‖ ^ 2) := by
    rw [← avgOver_const_mul]
    refine avgOver_congr _ _ _ fun ω => ?_
    have href : ∀ X Y : Op S.toStrategy.ιA,
        (1 - (2 : ℂ) • X) * (1 - (2 : ℂ) • Y) - (1 - (2 : ℂ) • Y) * (1 - (2 : ℂ) • X) = (4 : ℂ) • (X * Y - Y * X) :=
      fun X Y => by
        rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul, two_smul, two_smul, two_smul]; noncomm_ring
    rw [← heteroKron_sub_left, pointObs_eq_one_sub_two_smul, pointObs_eq_one_sub_two_smul, href,
      heteroKron_smul_left, applyOperatorToState_smul_op, norm_smul, show ‖(4 : ℂ)‖ = 4 by norm_num]; ring
  rw [hcongr]
  have hK : Real.sqrt (c + c) = Real.sqrt (4 * (Fintype.card PauliEdge : ℝ)) * Real.sqrt ε := by
    rw [show c + c = (4 * (Fintype.card PauliEdge : ℝ)) * ε by dsimp [c]; ring]
    exact Real.sqrt_mul (by positivity) ε
  have h16 := mul_le_mul_of_nonneg_left hproj (show (0 : ℝ) ≤ 16 by norm_num)
  have hsq : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsqK : 0 ≤ Real.sqrt (4 * (Fintype.card PauliEdge : ℝ)) := Real.sqrt_nonneg _
  dsimp only [δ, c] at h16 hK
  rw [hK] at h16
  nlinarith

/-! ## Anticommuting half via projective Magic Square rigidity -/

private def msConstraintBit (k : Fin 3) : MsAnswer → ZMod 2 | .triple β => β k | .bit _ => 0

private lemma msProjective_bob_anticomm (S : Strategy msGame)
    (hA : ∀ x, MIPStarRE.QPBT.Measurement.IsProjective (S.A x))
    (hB : ∀ y, MIPStarRE.QPBT.Measurement.IsProjective (S.B y))
    {ε : ℝ} (hε : 0 ≤ ε) (hwin : 1 - ε ≤ S.value) :
    ‖applyOperatorToState
      (heteroKron (1 : Op S.ιA)
        (obsOf ((S.B (.var 0)).postprocess msBitOrZero) * obsOf ((S.B (.var 4)).postprocess msBitOrZero) +
         obsOf ((S.B (.var 4)).postprocess msBitOrZero) * obsOf ((S.B (.var 0)).postprocess msBitOrZero)))
      S.ψ‖ ^ 2 ≤ 1183680 * ε := by
  classical
  have hrej_le (i : Fin 6) (k : Fin 3) :
      MagicSquareRigidity.outcomeEventWeight S (.constraint i) (.var (msConstraintVars i k))
        (fun a b => msWinPredicate (.constraint i) (.var (msConstraintVars i k)) a b = false) ≤ 36 * ε := by
    have hcard : ((Finset.univ : Finset (MsType × MsType)).filter fun ab => Sym2.mk ab.1 ab.2 ∈ msEdges).card = 36 := by decide
    have hmem : (.constraint i, .var (msConstraintVars i k)) ∈ msGame.μ.support := by
      simp [msGame, graphDistribution, Distribution.uniformOnFinset_support]
      exact Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩
    have hwt : msGame.μ.weight (.constraint i, .var (msConstraintVars i k)) = 1 / 36 := by
      have hm : (.constraint i, .var (msConstraintVars i k)) ∈
          (Finset.univ : Finset (MsType × MsType)).filter (fun ab => Sym2.mk ab.1 ab.2 ∈ msEdges) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩⟩
      simp [msGame, graphDistribution, Distribution.uniformOnFinset_weight, hm, hcard]
    have hval : avgOver msGame.μ (fun xy => MagicSquareRigidity.outcomeEventWeight S xy.1 xy.2
        (fun a b => msWinPredicate xy.1 xy.2 a b = false)) = 1 - S.value :=
      rejectionEventAverage_eq_one_sub_value S
    have hterm := Finset.single_le_sum (f := fun xy => msGame.μ.weight xy *
        MagicSquareRigidity.outcomeEventWeight S xy.1 xy.2 (fun a b => msWinPredicate xy.1 xy.2 a b = false))
      (fun xy _ => mul_nonneg (msGame.μ.nonnegative xy) (outcome_event_weight_nonneg S _ _ _)) hmem
    rw [← avgOver, hval, hwt] at hterm; linarith
  have hbit4 (a b : ZMod 2) : (bitSign a - bitSign b) ^ 2 ≤ 4 := by
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
      norm_num [bitSign, ZMod.val_one]
  let δ := 12 * Real.sqrt ε
  have hδ0 : 0 ≤ δ := by positivity
  have hδsq : δ ^ 2 = 144 * ε := by dsimp [δ]; rw [mul_pow, Real.sq_sqrt hε]; ring
  let C (i : Fin 6) (k : Fin 3) : Op (S.ιA × S.ιB) :=
    heteroKron (signObs (S.A (.constraint i)) (msConstraintBit k)) (1 : Op S.ιB)
  let B (j : Fin 9) : Op (S.ιA × S.ιB) :=
    heteroKron (1 : Op S.ιA) (signObs (S.B (.var j)) msBitOrZero)
  have hC_bin (i : Fin 6) (k : Fin 3) : IsBinaryObservable (C i k) :=
    isBinaryObservable_heteroKron_one (isBinaryObservable_signObs _ (hA _) _)
  have hB_bin (j : Fin 9) : IsBinaryObservable (B j) :=
    isBinaryObservable_one_heteroKron (isBinaryObservable_signObs _ (hB _) _)
  have hCB_comm (i : Fin 6) (k : Fin 3) (j : Fin 9) : C i k * B j = B j * C i k := heteroKron_comm _ _
  have hC_comm (i : Fin 6) (k l : Fin 3) : C i k * C i l = C i l * C i k := by
    simp only [C, heteroKron_mul, mul_one]; rw [signObs_comm _ (hA _)]
  have hclose_CB (i : Fin 6) (k : Fin 3) : NormCloseOn S.ψ δ (C i k) (B (msConstraintVars i k)) := by
    let x : msGame.QuestionA := .constraint i
    let y : msGame.QuestionB := .var (msConstraintVars i k)
    have hdiff : C i k - B (msConstraintVars i k) = ∑ a, ∑ b,
        (((bitSign (msConstraintBit k a) - bitSign (msBitOrZero b) : ℝ) : ℂ)) •
          heteroKron ((S.A x).effect a) ((S.B y).effect b) := by
      have h1 : C i k = ∑ a, ∑ b, (bitSign (msConstraintBit k a) : ℂ) • heteroKron ((S.A x).effect a) ((S.B y).effect b) := by
        dsimp only [C]; rw [signObs, show (1 : Op S.ιB) = ∑ b, (1 : ℂ) • (S.B y).effect b by
          simpa using smul_one_eq_sum_smul_effect (S.B y) 1]
        simpa [x, y] using joint_expand S x y (fun a => (bitSign (msConstraintBit k a) : ℂ)) (fun _ => 1)
      have h2 : B (msConstraintVars i k) = ∑ a, ∑ b, (bitSign (msBitOrZero b) : ℂ) • heteroKron ((S.A x).effect a) ((S.B y).effect b) := by
        dsimp only [B]; rw [signObs, show (1 : Op S.ιA) = ∑ a, (1 : ℂ) • (S.A x).effect a by
          simpa using smul_one_eq_sum_smul_effect (S.A x) 1]
        simpa [x, y] using joint_expand S x y (fun _ => 1) (fun b => (bitSign (msBitOrZero b) : ℂ))
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [← sub_smul]; push_cast; rfl
    have hinj : ∀ (i : Fin 6) (k k' : Fin 3), msConstraintVars i k' = msConstraintVars i k → k' = k := by decide
    have hsq := norm_apply_joint_defect_sq_le S x y (hA x) (hB y)
      (fun a b => bitSign (msConstraintBit k a) - bitSign (msBitOrZero b))
      (fun a b => msWinPredicate x y a b = false) (fun _ _ => hbit4 _ _) fun a b h => by
        have ht := Bool.eq_true_of_not_eq_false h
        cases a <;> cases b <;> simp only [x, y, msWinPredicate, decide_eq_true_eq, Bool.false_eq_true] at ht
        obtain ⟨_, k', hk', hβ⟩ := ht; have hk'' := hinj i k k' hk'; subst hk''
        simp [msConstraintBit, msBitOrZero, hβ]
    rw [NormCloseOn, hdiff]
    have hsq2 : ‖applyOperatorToState (∑ a, ∑ b, (((bitSign (msConstraintBit k a) - bitSign (msBitOrZero b) : ℝ) : ℂ)) •
        heteroKron ((S.A x).effect a) ((S.B y).effect b)) S.ψ‖ ^ 2 ≤ δ ^ 2 :=
      hsq.trans (by linarith [hrej_le i k])
    nlinarith [norm_nonneg (applyOperatorToState (∑ a, ∑ b,
      (((bitSign (msConstraintBit k a) - bitSign (msBitOrZero b) : ℝ) : ℂ)) •
      heteroKron ((S.A x).effect a) ((S.B y).effect b)) S.ψ)]
  have hprod_C (i : Fin 6) :
      NormCloseOn S.ψ δ (C i 0 * C i 1 * C i 2) ((bitSign (msParity i) : ℂ) • (1 : Op (S.ιA × S.ιB))) := by
    let x : msGame.QuestionA := .constraint i
    let y : msGame.QuestionB := .var (msConstraintVars i 0)
    let f : MsAnswer → ZMod 2 := fun a => msConstraintBit 0 a + msConstraintBit 1 a + msConstraintBit 2 a
    have hdiff : C i 0 * C i 1 * C i 2 - (bitSign (msParity i) : ℂ) • (1 : Op (S.ιA × S.ιB)) =
        ∑ a, ∑ b, (((bitSign (f a) - bitSign (msParity i) : ℝ) : ℂ)) • heteroKron ((S.A x).effect a) ((S.B y).effect b) := by
      have hb : (1 : Op S.ιB) = ∑ b, (1 : ℂ) • (S.B y).effect b := by simpa using smul_one_eq_sum_smul_effect (S.B y) 1
      have h1 : C i 0 * C i 1 * C i 2 = ∑ a, ∑ b, (bitSign (f a) : ℂ) • heteroKron ((S.A x).effect a) ((S.B y).effect b) := by
        rw [show C i 0 * C i 1 * C i 2 = heteroKron (signObs (S.A x) f) (1 : Op S.ιB) by
            simp only [C, x, f, heteroKron_mul, mul_one, signObs_mul _ (hA _)], signObs, hb]
        simpa using joint_expand S x y (fun a => (bitSign (f a) : ℂ)) (fun _ => 1)
      have h2 : (bitSign (msParity i) : ℂ) • (1 : Op (S.ιA × S.ιB)) =
          ∑ a, ∑ b, (bitSign (msParity i) : ℂ) • heteroKron ((S.A x).effect a) ((S.B y).effect b) := by
        rw [← heteroKron_one_one, ← heteroKron_smul_left, smul_one_eq_sum_smul_effect (S.A x), hb]
        simpa using joint_expand S x y (fun _ => (bitSign (msParity i) : ℂ)) (fun _ => 1)
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by rw [← sub_smul]; push_cast; rfl
    have hsq := norm_apply_joint_defect_sq_le S x y (hA x) (hB y)
      (fun a _ => bitSign (f a) - bitSign (msParity i))
      (fun a b => msWinPredicate x y a b = false) (fun _ _ => hbit4 _ _) fun a b h => by
        have ht := Bool.eq_true_of_not_eq_false h
        cases a <;> cases b <;> simp only [x, y, msWinPredicate, decide_eq_true_eq, Bool.false_eq_true] at ht
        simp [f, msConstraintBit, show _ + _ + _ = msParity i by simpa [Fin.sum_univ_three] using ht.1]
    rw [NormCloseOn, hdiff]
    have hsq2 : ‖applyOperatorToState (∑ a, ∑ b, (((bitSign (f a) - bitSign (msParity i) : ℝ) : ℂ)) •
        heteroKron ((S.A x).effect a) ((S.B y).effect b)) S.ψ‖ ^ 2 ≤ δ ^ 2 :=
      hsq.trans (by linarith [hrej_le i 0])
    nlinarith [norm_nonneg (applyOperatorToState (∑ a, ∑ b,
      (((bitSign (f a) - bitSign (msParity i) : ℝ) : ℂ)) •
      heteroKron ((S.A x).effect a) ((S.B y).effect b)) S.ψ)]
  have htriple (i : Fin 6) (a b c : Fin 3) (hperm : C i b * C i a * C i c = C i 0 * C i 1 * C i 2) :
      NormCloseOn S.ψ (4 * δ) (B (msConstraintVars i a) * B (msConstraintVars i b))
        ((bitSign (msParity i) : ℂ) • B (msConstraintVars i c)) := by
    have h1 := NormCloseOn.isometry_mul (hB_bin (msConstraintVars i a)).isometry (hclose_CB i b).symm
    have h2 : NormCloseOn S.ψ δ (B (msConstraintVars i a) * C i b) (C i b * C i a) := by
      rw [← hCB_comm]; exact NormCloseOn.isometry_mul (hC_bin i b).isometry (hclose_CB i a).symm
    have h3 : NormCloseOn S.ψ δ (C i b * C i a) ((bitSign (msParity i) : ℂ) • C i c) := by
      have hmul : C i c * (C i b * C i a * C i c) = C i b * C i a := by
        calc C i c * (C i b * C i a * C i c) = (C i c * C i b) * (C i a * C i c) := by simp only [mul_assoc]
          _ = (C i b * C i c) * (C i c * C i a) := by rw [hC_comm i c b, hC_comm i a c]
          _ = C i b * (C i c * C i c * C i a) := by simp only [mul_assoc]
          _ = C i b * C i a := by rw [(hC_bin i c).2, one_mul]
      have := NormCloseOn.isometry_mul (hC_bin i c).isometry (hprod_C i)
      rwa [← hperm, hmul, Matrix.mul_smul, mul_one] at this
    have h4 := NormCloseOn.smul (c := (bitSign (msParity i) : ℂ))
      (by rw [Complex.norm_real]; rcases zmod_two_eq_zero_or_one (msParity i) with h | h <;>
        norm_num [h, bitSign, ZMod.val_one]) (hclose_CB i c)
    exact (((h1.trans h2).trans h3).trans h4).mono (by linarith)
  have hrmul {X Y : Op (S.ιA × S.ιB)} {r : ℝ} (hXY : NormCloseOn S.ψ r X Y)
      (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (i : Fin 6) (k : Fin 3)
      (hcX : X * C i k = C i k * X) (hcY : Y * C i k = C i k * Y) :
      NormCloseOn S.ψ (r + 2 * δ) (X * B (msConstraintVars i k)) (Y * B (msConstraintVars i k)) :=
    (NormCloseOn.mul_left_subst hXY (hclose_CB i k).symm hX hY (hC_bin i k).isometry hcX hcY).mono (by linarith)
  have hBmul_iso (j₁ j₂ : Fin 9) : (B j₁ * B j₂)ᴴ * (B j₁ * B j₂) = 1 :=
    mul_conjTranspose_mul_self (hB_bin j₁).isometry (hB_bin j₂).isometry
  have hBmul_comm (j₁ j₂ : Fin 9) (i : Fin 6) (k : Fin 3) : (B j₁ * B j₂) * C i k = C i k * (B j₁ * B j₂) := by
    rw [mul_assoc, ← hCB_comm, ← mul_assoc, ← hCB_comm, mul_assoc]
  have hs0 : (bitSign (msParity 0) : ℂ) = 1 := by simp [msParity, bitSign]
  have hs1 : (bitSign (msParity 1) : ℂ) = 1 := by simp [msParity, bitSign]
  have hs2 : (bitSign (msParity 2) : ℂ) = 1 := by simp [msParity, bitSign]
  have hs3 : (bitSign (msParity 3) : ℂ) = 1 := by simp [msParity, bitSign]
  have hs4 : (bitSign (msParity 4) : ℂ) = 1 := by simp [msParity, bitSign]
  have hs5 : (bitSign (msParity 5) : ℂ) = -1 := by norm_num [msParity, bitSign, ZMod.val_one]
  have r1 : NormCloseOn S.ψ (4 * δ) (B 3 * B 5) (B 4) := by
    simpa [msConstraintVars, hs1] using htriple 1 0 2 1 (by rw [hC_comm 1 2 0, mul_assoc, hC_comm 1 2 1, ← mul_assoc])
  have r3 : NormCloseOn S.ψ (4 * δ) (B 0 * B 3) (B 6) := by
    simpa [msConstraintVars, hs3] using htriple 3 0 1 2 (by rw [hC_comm 3 1 0])
  have r5 : NormCloseOn S.ψ (4 * δ) (B 8 * B 2) (-(B 5)) := by
    simpa [msConstraintVars, hs5] using htriple 5 2 0 1 (by rw [mul_assoc, hC_comm 5 2 1, ← mul_assoc])
  have r2 : NormCloseOn S.ψ (4 * δ) (B 6 * B 8) (B 7) := by
    simpa [msConstraintVars, hs2] using htriple 2 0 2 1 (by rw [hC_comm 2 2 0, mul_assoc, hC_comm 2 2 1, ← mul_assoc])
  have r0 : NormCloseOn S.ψ (4 * δ) (B 1 * B 0) (B 2) := by
    simpa [msConstraintVars, hs0] using htriple 0 1 0 2 rfl
  have r4 : NormCloseOn S.ψ (4 * δ) (B 7 * B 1) (B 4) := by
    simpa [msConstraintVars, hs4] using htriple 4 2 0 1 (by rw [mul_assoc, hC_comm 4 2 1, ← mul_assoc])
  have s1 : NormCloseOn S.ψ (4 * δ) (B 0 * B 4) ((B 0 * B 3) * B 5) := by
    rw [mul_assoc]; exact NormCloseOn.isometry_mul (hB_bin 0).isometry r1.symm
  have s2 : NormCloseOn S.ψ (6 * δ) ((B 0 * B 3) * B 5) (B 6 * B 5) := by
    simpa [msConstraintVars] using (hrmul r3 (hBmul_iso 0 3) (hB_bin 6).isometry 1 2 (hBmul_comm 0 3 1 2)
      (hCB_comm 1 2 6).symm).mono (by linarith : 4 * δ + 2 * δ ≤ 6 * δ)
  have s3 : NormCloseOn S.ψ (4 * δ) (B 6 * B 5) (-((B 6 * B 8) * B 2)) := by
    simpa [mul_neg, mul_assoc] using NormCloseOn.isometry_mul (hB_bin 6).isometry r5.neg.symm
  have s4 : NormCloseOn S.ψ (6 * δ) (-((B 6 * B 8) * B 2)) (-(B 7 * B 2)) :=
    NormCloseOn.neg (by simpa [msConstraintVars] using (hrmul r2 (hBmul_iso 6 8) (hB_bin 7).isometry 0 2 (hBmul_comm 6 8 0 2)
      (hCB_comm 0 2 7).symm).mono (by linarith : 4 * δ + 2 * δ ≤ 6 * δ))
  have s5 : NormCloseOn S.ψ (4 * δ) (-(B 7 * B 2)) (-((B 7 * B 1) * B 0)) := by
    rw [mul_assoc]; exact (NormCloseOn.isometry_mul (hB_bin 7).isometry r0.symm).neg
  have s6 : NormCloseOn S.ψ (6 * δ) (-((B 7 * B 1) * B 0)) (-(B 4 * B 0)) :=
    NormCloseOn.neg (by simpa [msConstraintVars] using (hrmul r4 (hBmul_iso 7 1) (hB_bin 4).isometry 0 0 (hBmul_comm 7 1 0 0)
      (hCB_comm 0 0 4).symm).mono (by linarith : 4 * δ + 2 * δ ≤ 6 * δ))
  have hall : NormCloseOn S.ψ (30 * δ) (B 0 * B 4) (-(B 4 * B 0)) :=
    (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).mono (by linarith)
  have heq : B 0 * B 4 - -(B 4 * B 0) = heteroKron (1 : Op S.ιA)
      (obsOf ((S.B (.var 0)).postprocess msBitOrZero) * obsOf ((S.B (.var 4)).postprocess msBitOrZero) +
       obsOf ((S.B (.var 4)).postprocess msBitOrZero) * obsOf ((S.B (.var 0)).postprocess msBitOrZero)) := by
    simp only [B, signObs_eq_obsOf_postprocess, heteroKron_mul, one_mul, sub_neg_eq_add, ← heteroKron_add_right]
  rw [NormCloseOn, heq] at hall
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hall
  have hval : (30 * δ) ^ 2 = 129600 * ε := by rw [mul_pow, hδsq]; ring
  linarith

private theorem point_obs_anticommutator_anticomm_le_explicit {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) :
    avgOver (anticommTupleDist P) (fun ω =>
      ‖applyOperatorToState
        (heteroKron (S.pointObs .alice .X ω.2.2.1 ω.1 * S.pointObs .alice .Z ω.2.2.2 ω.2.1) (1 : Op S.toStrategy.ιB) +
          heteroKron (S.pointObs .alice .Z ω.2.2.2 ω.2.1 * S.pointObs .alice .X ω.2.2.1 ω.1) (1 : Op S.toStrategy.ιB))
        S.toStrategy.ψ‖ ^ 2) ≤
      (96 * (16 * (Fintype.card PauliEdge : ℝ)) + 3551040 * (16 * (Fintype.card PauliEdge : ℝ))) * ε := by
  classical
  simp only [pointObs_eq_obsOf]
  have hobsIso (M : Measurement (ZMod 2) S.toStrategy.ιB)
      (hM : Measurement.IsProjective M) : (obsOf M)ᴴ * obsOf M = 1 := by
    have hsum : M.effect 0 + M.effect 1 = 1 := by simpa [sum_zmod_two] using M.sum_eq_one
    have hherm : (obsOf M)ᴴ = obsOf M := by
      rw [obsOf, Matrix.conjTranspose_sub, (Matrix.nonneg_iff_posSemidef.mp (M.pos 0)).isHermitian.eq,
        (Matrix.nonneg_iff_posSemidef.mp (M.pos 1)).isHermitian.eq]
    rw [hherm, obsOf, sub_mul, mul_sub, mul_sub,
      DistanceCalculus.projective_effect_mul_effect_eq_zero M hM (by decide : (0 : ZMod 2) ≠ 1),
      DistanceCalculus.projective_effect_mul_effect_eq_zero M hM (by decide : (1 : ZMod 2) ≠ 0),
      (hM 0).isIdempotentElem.eq, (hM 1).isIdempotentElem.eq]; simpa using hsum
  have hdist (W : PauliKind) :
      avgOver (anticommTupleDist P) (fun ω => ‖applyOperatorToState
        (heteroKron (obsOf (S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω))) (1 : Op S.toStrategy.ιB) -
          heteroKron (1 : Op S.toStrategy.ιA) (obsOf (S.msVarBitMeas .bob (selectedMsVar W) ω))) S.toStrategy.ψ‖ ^ 2) ≤
        4 * ((16 * (Fintype.card PauliEdge : ℝ)) * ε) := by
    let A := fun ω => DistanceCalculus.leftPlacedMeasurement (ιB := S.toStrategy.ιB)
      (S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω))
    let B := fun ω => DistanceCalculus.rightPlacedMeasurement (ιA := S.toStrategy.ιA)
      (S.msVarBitMeas .bob (selectedMsVar W) ω)
    have hfam := opFamilyDistSq_placed_le_of_consistencyDefect_le (anticommTupleDist P)
      (fun ω => S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω))
      (fun ω => S.msVarBitMeas .bob (selectedMsVar W) ω) S.toStrategy.ψ (win_ms_cons_explicit S W)
    have hobs := povm_to_obs_of_measurements (anticommTupleDist P) A B phaseSign norm_phaseSign S.toStrategy.ψ
    have hsum_obs : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Measurement (ZMod 2) ι),
        ∑ b : ZMod 2, phaseSign b • M.effect b = obsOf M := fun M => by
      rw [sum_zmod_two, obsOf]; simp [phaseSign, sub_eq_add_neg]
    have hL : (fun ω => ∑ b : ZMod 2, phaseSign b • (A ω).effect b) =
        fun ω => heteroKron (obsOf (S.pointTraceMeas .alice W (selectedTuplePoint W ω) (selectedTupleScalar W ω))) 1 :=
      funext fun ω => by
        simp only [A, DistanceCalculus.leftPlacedMeasurement, Measurement.ofSumEqOne]
        rw [← heteroKron_left_sum_smul, hsum_obs]
    have hR : (fun ω => ∑ b : ZMod 2, phaseSign b • (B ω).effect b) =
        fun ω => heteroKron 1 (obsOf (S.msVarBitMeas .bob (selectedMsVar W) ω)) :=
      funext fun ω => by
        simp only [B, DistanceCalculus.rightPlacedMeasurement, Measurement.ofSumEqOne]
        rw [← heteroKron_right_sum_smul, hsum_obs]
    rw [hL, hR, opDistSq_eq_avgOver, show (Fintype.card (ZMod 2) : ℝ) = 2 by simp] at hobs
    have hfam' : opFamilyDistSq (anticommTupleDist P) (fun ω b => (A ω).effect b) (fun ω b => (B ω).effect b)
        S.toStrategy.ψ ≤ 2 * (16 * (Fintype.card PauliEdge : ℝ) * ε) := hfam
    linarith
  have hmsavg : avgOver (anticommTupleDist P) (fun ω => ‖applyOperatorToState
        (heteroKron (1 : Op S.toStrategy.ιA)
          (obsOf (S.msVarBitMeas .bob 0 ω) * obsOf (S.msVarBitMeas .bob 4 ω) +
            obsOf (S.msVarBitMeas .bob 4 ω) * obsOf (S.msVarBitMeas .bob 0 ω))) S.toStrategy.ψ‖ ^ 2) ≤
      1183680 * ((16 * (Fintype.card PauliEdge : ℝ)) * ε) := by
    calc
      _ ≤ avgOver (anticommTupleDist P) (fun ω => 1183680 * (1 - S.msValueAt ω)) :=
          avgOver_mono _ _ _ fun ω => msProjective_bob_anticomm (S.msStrategyAt ω)
            (fun _ => SandwichProduct.postprocess_isProjective _ (S.isProjective.1 _) _)
            (fun _ => SandwichProduct.postprocess_isProjective _ (S.isProjective.2 _) _)
            (by change 0 ≤ 1 - (S.msStrategyAt ω).value; linarith [strategy_value_le_one (S.msStrategyAt ω)])
            (by change 1 - (1 - (S.msStrategyAt ω).value) ≤ (S.msStrategyAt ω).value; linarith)
      _ = 1183680 * avgOver (anticommTupleDist P) (fun ω => 1 - S.msValueAt ω) := avgOver_const_mul _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (win_magic_square_defect_le S) (by norm_num)
  let OX (ω : PauliTuple P) := obsOf (S.pointTraceMeas .alice .X ω.1 ω.2.2.1)
  let OZ (ω : PauliTuple P) := obsOf (S.pointTraceMeas .alice .Z ω.2.1 ω.2.2.2)
  let V0 (ω : PauliTuple P) := obsOf (S.msVarBitMeas .bob 0 ω)
  let V4 (ω : PauliTuple P) := obsOf (S.msVarBitMeas .bob 4 ω)
  have hptr (A C : Op S.toStrategy.ιA) (B D : Op S.toStrategy.ιB)
      (hA : Aᴴ * A = 1) (hD : Dᴴ * D = 1) :
      ‖applyOperatorToState (heteroKron (A * C) (1 : Op S.toStrategy.ιB) - heteroKron 1 (D * B)) S.toStrategy.ψ‖ ≤
        ‖applyOperatorToState (heteroKron C (1 : Op S.toStrategy.ιB) - heteroKron 1 D) S.toStrategy.ψ‖ +
        ‖applyOperatorToState (heteroKron A (1 : Op S.toStrategy.ιB) - heteroKron 1 B) S.toStrategy.ψ‖ := by
    have hsplit : heteroKron (A * C) (1 : Op S.toStrategy.ιB) - heteroKron 1 (D * B) =
        heteroKron A 1 * (heteroKron C (1 : Op S.toStrategy.ιB) - heteroKron 1 D) +
          heteroKron 1 D * (heteroKron A (1 : Op S.toStrategy.ιB) - heteroKron 1 B) := by
      simp only [mul_sub, heteroKron_mul, mul_one, one_mul]; abel
    rw [hsplit, applyOperatorToState_add_op]
    exact (norm_add_le _ _).trans (by
      rw [norm_applyOperatorToState_isometry_mul (heteroKron_left_isometry _ hA),
        norm_applyOperatorToState_isometry_mul (heteroKron_right_isometry _ hD)])
  have hpoint (ω : PauliTuple P) :
      ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) +
          heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ‖ ^ 2 ≤
        12 * ‖applyOperatorToState (heteroKron (OX ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V0 ω)) S.toStrategy.ψ‖ ^ 2 +
        12 * ‖applyOperatorToState (heteroKron (OZ ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V4 ω)) S.toStrategy.ψ‖ ^ 2 +
        3 * ‖applyOperatorToState (heteroKron (1 : Op S.toStrategy.ιA) (V0 ω * V4 ω + V4 ω * V0 ω)) S.toStrategy.ψ‖ ^ 2 := by
    have hOX : (OX ω)ᴴ * OX ω = 1 := by
      dsimp only [OX]; rw [← pointObs_eq_obsOf, (S.pointObs_isHermitian .alice .X _ _).eq, S.pointObs_sq_eq_one]
    have hOZ : (OZ ω)ᴴ * OZ ω = 1 := by
      dsimp only [OZ]; rw [← pointObs_eq_obsOf, (S.pointObs_isHermitian .alice .Z _ _).eq, S.pointObs_sq_eq_one]
    have hV0 : (V0 ω)ᴴ * V0 ω = 1 := hobsIso _ (SandwichProduct.postprocess_isProjective _
      (SandwichProduct.postprocess_isProjective _ (S.isProjective.2 _) _) _)
    have hV4 : (V4 ω)ᴴ * V4 ω = 1 := hobsIso _ (SandwichProduct.postprocess_isProjective _
      (SandwichProduct.postprocess_isProjective _ (S.isProjective.2 _) _) _)
    have h1 := hptr (OX ω) (OZ ω) (V0 ω) (V4 ω) hOX hV4
    have h2 := hptr (OZ ω) (OX ω) (V4 ω) (V0 ω) hOZ hV0
    have hdec : heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) + heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB) =
        (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V4 ω * V0 ω)) +
        (heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V0 ω * V4 ω)) +
        heteroKron (1 : Op S.toStrategy.ιA) (V0 ω * V4 ω + V4 ω * V0 ω) := by
      rw [heteroKron_add_right]; abel
    have htri : ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) +
          heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ‖ ≤
        ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V4 ω * V0 ω)) S.toStrategy.ψ‖ +
        ‖applyOperatorToState (heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V0 ω * V4 ω)) S.toStrategy.ψ‖ +
        ‖applyOperatorToState (heteroKron (1 : Op S.toStrategy.ιA) (V0 ω * V4 ω + V4 ω * V0 ω)) S.toStrategy.ψ‖ := by
      rw [hdec, applyOperatorToState_add_op, applyOperatorToState_add_op]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    set n0 := ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) +
      heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ‖
    set a := ‖applyOperatorToState (heteroKron (OX ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V0 ω)) S.toStrategy.ψ‖
    set b := ‖applyOperatorToState (heteroKron (OZ ω) (1 : Op S.toStrategy.ιB) - heteroKron 1 (V4 ω)) S.toStrategy.ψ‖
    set c := ‖applyOperatorToState (heteroKron (1 : Op S.toStrategy.ιA) (V0 ω * V4 ω + V4 ω * V0 ω)) S.toStrategy.ψ‖
    have hn0 : 0 ≤ n0 := norm_nonneg _; have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _; have hc0 : 0 ≤ c := norm_nonneg _
    nlinarith [sq_nonneg (a - b), sq_nonneg (2 * a - c), sq_nonneg (2 * b - c)]
  have havg := avgOver_mono (anticommTupleDist P) _ _ hpoint
  rw [avgOver_add, avgOver_add, avgOver_const_mul, avgOver_const_mul, avgOver_const_mul] at havg
  have hX := hdist .X; have hZ := hdist .Z
  dsimp only [selectedTuplePoint, selectedTupleScalar, selectedMsVar] at hX hZ
  dsimp only [OX, OZ, V0, V4] at havg
  linarith

/-! ## Twisted commutation on Alice's and Bob's factors -/

theorem point_obs_twisted_commutation_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε), 0 ≤ ε →
      opDistSq (uniformDistribution (PauliTuple P))
        (fun ω => heteroKron (S.pointObs .alice .X ω.2.2.1 ω.1 * S.pointObs .alice .Z ω.2.2.2 ω.2.1) 1)
        (fun ω => phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) •
          heteroKron (S.pointObs .alice .Z ω.2.2.2 ω.2.1 * S.pointObs .alice .X ω.2.2.1 ω.1) 1)
        S.toStrategy.ψ ≤
          (2 * (1024 * (2 * (Fintype.card PauliEdge : ℝ)) +
              1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))) +
            (96 * (16 * (Fintype.card PauliEdge : ℝ)) +
              3551040 * (16 * (Fintype.card PauliEdge : ℝ))) + 4) * Real.sqrt ε := by
  classical
  intro P ε S hε
  rw [opDistSq_eq_avgOver]
  let OX (ω : PauliTuple P) := S.pointObs .alice .X ω.2.2.1 ω.1
  let OZ (ω : PauliTuple P) := S.pointObs .alice .Z ω.2.2.2 ω.2.1
  let f (ω : PauliTuple P) : ℝ :=
    ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) -
      phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) • heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB))
      S.toStrategy.ψ‖ ^ 2
  have hfnn : ∀ ω, 0 ≤ f ω := fun _ => sq_nonneg _
  have hcbound : avgOver (commTupleDist P) f ≤
      (1024 * (2 * (Fintype.card PauliEdge : ℝ)) + 1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))) *
        (ε + Real.sqrt ε) :=
    (le_of_eq (avgOver_congr_on_support _ _ _ fun ω hω => by
      have hIs : IsCommuting ω := (Finset.mem_filter.mp (by rwa [commTupleDist, Distribution.uniformOnFinset_support] at hω)).2
      simp only [f, OX, OZ, show gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 = 0 from hIs, phaseSign, ↓reduceIte, one_smul])).trans
      (point_obs_commutator_comm_le_alice_explicit S hε)
  have habound : avgOver (anticommTupleDist P) f ≤
      (96 * (16 * (Fintype.card PauliEdge : ℝ)) + 3551040 * (16 * (Fintype.card PauliEdge : ℝ))) * ε :=
    (le_of_eq (avgOver_congr_on_support _ _ _ fun ω hω => by
      have hIs : IsAnticommuting ω := (Finset.mem_filter.mp (by rwa [anticommTupleDist, Distribution.uniformOnFinset_support] at hω)).2
      have h1 : gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 = 1 := by
        have h : gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ≠ 0 := hIs
        revert h; generalize gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 = t; revert t; decide
      simp only [f, OX, OZ, h1, phaseSign, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, neg_one_smul, sub_neg_eq_add])).trans
      (point_obs_anticommutator_anticomm_le_explicit S)
  have hne_c : (Finset.univ.filter (@IsCommuting P)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsCommuting, gammaValue, fixedBinTrace, binTrace, dotProduct]⟩⟩
  have hne_a : (Finset.univ.filter (@IsAnticommuting P)).Nonempty := by
    by_contra h
    have hp := anticommTupleDist_isProbability P
    unfold anticommTupleDist Distribution.IsProbability Distribution.totalWeight at hp
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hp; simp at hp
  have hgate : ∀ (p : PauliTuple P → Prop) [DecidablePred p] (hp : (Finset.univ.filter p).Nonempty) {K : ℝ},
      avgOver (Distribution.uniformOnFinset (Finset.univ.filter p)) f ≤ K →
      avgOver (uniformDistribution (PauliTuple P)) (fun ω => if p ω then f ω else 0) ≤ K := by
    intro p _ hp K hK
    rw [← cardRatio_mul_avgOver_filter p hp f]
    have hr : ((Finset.univ.filter p).card : ℝ) / Fintype.card (PauliTuple P) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast Fintype.card_pos)]; exact_mod_cast Finset.card_le_univ _
    nlinarith [avgOver_nonneg (Distribution.uniformOnFinset (Finset.univ.filter p)) f hfnn,
      show (0 : ℝ) ≤ ((Finset.univ.filter p).card : ℝ) / Fintype.card (PauliTuple P) by positivity]
  have hsplit : avgOver (uniformDistribution (PauliTuple P)) f =
      avgOver (uniformDistribution (PauliTuple P)) (fun ω => if IsCommuting ω then f ω else 0) +
      avgOver (uniformDistribution (PauliTuple P)) (fun ω => if IsAnticommuting ω then f ω else 0) := by
    rw [← avgOver_add]
    exact avgOver_congr _ _ _ fun ω => by
      by_cases h : IsCommuting ω
      · simp [h, show ¬ IsAnticommuting ω from not_not.mpr h]
      · simp [h, show IsAnticommuting ω from h]
  have hmain := hsplit.le.trans (add_le_add (hgate _ hne_c hcbound) (hgate _ hne_a habound))
  have htriv : avgOver (uniformDistribution (PauliTuple P)) f ≤ 4 := by
    refine (avgOver_mono _ _ (fun _ => (4 : ℝ)) fun ω => ?_).trans
      (le_of_eq (avgOver_const_of_isProbability _ (uniformDistribution_isProbability _) 4))
    have hOX : (OX ω)ᴴ * OX ω = 1 := by rw [(S.pointObs_isHermitian .alice .X _ _).eq, S.pointObs_sq_eq_one]
    have hOZ : (OZ ω)ᴴ * OZ ω = 1 := by rw [(S.pointObs_isHermitian .alice .Z _ _).eq, S.pointObs_sq_eq_one]
    have h1 : ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ‖ = 1 := by
      rw [MagicSquareRigidity.norm_applyOperatorToState_of_isometry
        (heteroKron_left_isometry _ (mul_conjTranspose_mul_self hOX hOZ)), S.toStrategy.ψ_norm]
    have h2 : ‖applyOperatorToState (phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) •
        heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ‖ = 1 := by
      rw [applyOperatorToState_smul_op, norm_smul, norm_phaseSign,
        MagicSquareRigidity.norm_applyOperatorToState_of_isometry
          (heteroKron_left_isometry _ (mul_conjTranspose_mul_self hOZ hOX)), S.toStrategy.ψ_norm, one_mul]
    have hsub : ‖applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) -
        phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) •
          heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ‖ ≤ 2 := by
      rw [MagicSquareRigidity.applyOperatorToState_sub_op]
      exact (norm_sub_le _ _).trans (by rw [h1, h2]; norm_num)
    nlinarith [norm_nonneg (applyOperatorToState (heteroKron (OX ω * OZ ω) (1 : Op S.toStrategy.ιB) -
      phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) •
        heteroKron (OZ ω * OX ω) (1 : Op S.toStrategy.ιB)) S.toStrategy.ψ)]
  set Cc := 1024 * (2 * (Fintype.card PauliEdge : ℝ)) + 1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))
  set Ca := 96 * (16 * (Fintype.card PauliEdge : ℝ)) + 3551040 * (16 * (Fintype.card PauliEdge : ℝ))
  have hCc : 0 ≤ Cc := by positivity
  have hCa : 0 ≤ Ca := by positivity
  by_cases hle : ε ≤ 1
  · have hεsq : ε ≤ Real.sqrt ε := by nlinarith [Real.sq_sqrt hε, Real.sqrt_nonneg ε]
    nlinarith [mul_le_mul_of_nonneg_left hεsq hCc, mul_le_mul_of_nonneg_left hεsq hCa, Real.sqrt_nonneg ε]
  · have hone : (1 : ℝ) ≤ Real.sqrt ε := by nlinarith [Real.sq_sqrt hε, Real.sqrt_nonneg ε, not_le.mp hle]
    nlinarith

theorem point_obs_twisted_commutation_interchanged_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε), 0 ≤ ε →
      opDistSq (uniformDistribution (PauliTuple P))
        (fun ω => heteroKron 1 (S.pointObs .bob .X ω.2.2.1 ω.1 * S.pointObs .bob .Z ω.2.2.2 ω.2.1))
        (fun ω => phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2) •
          heteroKron 1 (S.pointObs .bob .Z ω.2.2.2 ω.2.1 * S.pointObs .bob .X ω.2.2.1 ω.1))
        S.toStrategy.ψ ≤
          (2 * (1024 * (2 * (Fintype.card PauliEdge : ℝ)) +
              1024 * Real.sqrt (4 * (Fintype.card PauliEdge : ℝ))) +
            (96 * (16 * (Fintype.card PauliEdge : ℝ)) +
              3551040 * (16 * (Fintype.card PauliEdge : ℝ))) + 4) * Real.sqrt ε := fun P ε S hε =>
  (opDistSq_smul_swappedState (uniformDistribution (PauliTuple P))
    (fun ω => phaseSign (gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2))
    (fun ω => S.pointObs .bob .X ω.2.2.1 ω.1 * S.pointObs .bob .Z ω.2.2.2 ω.2.1)
    (fun ω => S.pointObs .bob .Z ω.2.2.2 ω.2.1 * S.pointObs .bob .X ω.2.2.1 ω.1)
    S.toStrategy.ψ).symm.trans_le
    (point_obs_twisted_commutation_explicit P ε S.swap hε)

end WinImplications

end

end MIPStarRE.QPBT
