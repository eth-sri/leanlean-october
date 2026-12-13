module

public import QPBT.Combining.DirectLowDegree.Transport.Strategy
public import QPBT.Combining.DirectLowDegree.GameValue
public import MIPStarRE.LDT.Test.StrategyBiProj.Measurements

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

instance instNeZeroNatQ (D : DirectLdParams) : NeZero D.q :=
  ⟨Nat.ne_of_gt D.toLDTParameters.hq⟩

def directRejectedMass (D : DirectLdParams) (S : Strategy (directLdGame D))
    (x y : DirectLdQuestion D) : ℝ :=
  ∑ a : DirectLdAnswer D, ∑ b : DirectLdAnswer D,
    if directLdWinPredicate D x y a b then 0 else outcomeWeight S x y a b

theorem directRejectedMass_nonneg (D : DirectLdParams)
    (S : Strategy (directLdGame D)) (x y : DirectLdQuestion D) :
    0 ≤ directRejectedMass D S x y :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
    split_ifs; exacts [le_rfl, outcomeWeight_nonneg S x y a b]

theorem directLdBranchRejectionProbability_eq_avgOver (D : DirectLdParams)
    (S : Strategy (directLdGame D)) (types : LdType × LdType) :
    directLdBranchRejectionProbability D S types =
      avgOver (uniformDistribution (DirectLdSpace D)) fun sample =>
        directRejectedMass D S
          (types.1, directLdMap D types.1 sample)
          (types.2, directLdMap D types.2 sample) := rfl

theorem qBipartiteConsDefect_le_directRejectedMass
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (hS : S.IsProjective)
    {Outcome : Type*} [Fintype Outcome] (x y : DirectLdQuestion D)
    (readA readB : DirectLdAnswer D → Outcome)
    (hwin : ∀ a b, directLdWinPredicate D x y a b = true → readA a = readB b) :
    qBipartiteConsDefect (strategyQuantumState S)
        (ProjMeas.postprocess
          (matrixMeasurementToLDTProjMeas (S.A x) (hS.1 x)) readA).toSubMeas
        (ProjMeas.postprocess
          (matrixMeasurementToLDTProjMeas (S.B y) (hS.2 y)) readB).toSubMeas ≤
      directRejectedMass D S x y := by
  classical
  have hmatch :
      qBipartiteMatchMass (strategyQuantumState S)
          (ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (S.A x) (hS.1 x)) readA).toSubMeas
          (ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (S.B y) (hS.2 y)) readB).toSubMeas =
        ∑ a, ∑ b, if readA a = readB b then outcomeWeight S x y a b else 0 := by
    unfold qBipartiteMatchMass
    trans ∑ c : Outcome, ∑ a, if readA a = c then ∑ b, if readB b = c then outcomeWeight S x y a b else 0 else 0
    · refine Finset.sum_congr rfl fun c _ => ?_
      simpa [Finset.sum_filter] using directPostprocessBornWeight D S hS x y readA readB c c
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun b _ => by by_cases h : readA a = readB b <;> simp [h, eq_comm]
  have htotal :
      ev (strategyQuantumState S)
        (opTensor
          (ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (S.A x) (hS.1 x)) readA).toSubMeas.total
          (ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (S.B y) (hS.2 y)) readB).toSubMeas.total) = 1 := by
    change ev (strategyQuantumState S) (Matrix.kroneckerMap (· * ·) (1 : Op S.ιA) (1 : Op S.ιB)) = 1
    rw [Matrix.one_kronecker_one]
    exact ev_one_of_isNormalized _ (strategyQuantumState_isNormalized S)
  simp only [qBipartiteConsDefect]
  refine max_le (directRejectedMass_nonneg D S x y) ?_
  rw [htotal, hmatch, ← outcomeWeight_sum_eq_one S x y, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have hw := outcomeWeight_nonneg S x y a b
  by_cases hacc : directLdWinPredicate D x y a b = true
  · simp [hacc, hwin a b hacc]
  · rw [if_neg hacc]; split_ifs <;> linarith

private lemma directLdWinPredicate_swap (D : DirectLdParams)
    (x y : DirectLdQuestion D) (a b : DirectLdAnswer D) :
    directLdWinPredicate D x y a b = directLdWinPredicate D y x b a := by
  rcases x with ⟨tx, qx⟩; rcases y with ⟨ty, qy⟩
  cases tx <;> cases ty <;> cases a <;> cases b <;>
    simp [directLdWinPredicate, validDirectLdAnswer, eq_comm]

theorem directPointAnswerReadout_eq_of_win (D : DirectLdParams) (r : Fin D.k)
    (p : Fin D.m → DirectScalarQ D) (a b : DirectLdAnswer D)
    (hwin : directLdWinPredicate D (directLdPointQuestionOf D p)
      (directLdPointQuestionOf D p) a b = true) :
    letI := D.toLDTFieldModel
    directPointAnswerReadout D r a = directPointAnswerReadout D r b := by
  letI := D.toLDTFieldModel
  cases a <;> cases b <;>
    simp [directLdWinPredicate, directLdPointQuestionOf, validDirectLdAnswer] at hwin
  subst hwin; rfl

private theorem directAxisAnswerReadout_zeroCoord_eq_of_win (D : DirectLdParams)
    (r : Fin D.k) (line : AxisParallelLine D.toLDTParameters)
    (a b : DirectLdAnswer D)
    (hwin : directLdWinPredicate D (directAxisQuestionOf D line)
      (directPointQuestionOf D line.base) a b = true) :
    letI := D.toLDTFieldModel
    directAxisAnswerReadout D r line a zeroCoord = directPointAnswerReadout D r b := by
  letI := D.toLDTFieldModel
  cases a <;> cases b <;>
    simp only [directLdWinPredicate, directAxisQuestionOf, directPointQuestionOf,
      directLdPointQuestionOf, validDirectLdAnswer, Bool.and_self, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hwin
  rename_i f c
  have hcond := @of_decide_eq_true _ (Classical.propDecidable _) hwin
  have heval := hcond (directAxisRebaseParameter D line)
    (directLineRepParameter_spec (coordinateDirection (Fin.rev line.direction))
      (ldtPointToDirect D line.base)) r
  simp only [directAxisAnswerReadout, directPointAnswerReadout,
    AxisLinePolynomial.reparamAt_apply_zero, directAxisAnswerEquiv_apply, heval]

theorem directDiagonalAnswerReadout_zeroCoord_eq_of_win (D : DirectLdParams)
    (r : Fin D.k) (line : DiagonalLine D.toLDTParameters)
    (a b : DirectLdAnswer D)
    (hwin : directLdWinPredicate D (directDiagonalQuestionOf D line)
      (directPointQuestionOf D line.base) a b = true) :
    letI := D.toLDTFieldModel
    directDiagonalAnswerReadout D r line a zeroCoord = directPointAnswerReadout D r b := by
  letI := D.toLDTFieldModel
  cases a <;> cases b <;>
    simp only [directLdWinPredicate, directDiagonalQuestionOf, directPointQuestionOf,
      directLdPointQuestionOf, validDirectLdAnswer, Bool.and_self, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hwin
  rename_i f c
  have hcond := @of_decide_eq_true _ (Classical.propDecidable _) hwin
  by_cases hdir : ldtPointToDirect D line.direction = 0
  · have hspec := directLineRepParameter_spec (ldtPointToDirect D line.direction)
      (ldtPointToDirect D line.base)
    rw [hdir, smul_zero, add_zero] at hspec
    rw [hdir] at hcond
    have heval : evalCoefficient (f r) 0 = c r :=
      hcond 0 (by simpa using hspec) r
    simp only [directDiagonalAnswerReadout, hdir, if_true, constantDiagonalAnswer_apply,
      directPointAnswerReadout, heval]
  · have heval := hcond (directDiagonalRebaseParameter D line)
      (directLineRepParameter_spec (ldtPointToDirect D line.direction)
        (ldtPointToDirect D line.base)) r
    simp only [directDiagonalAnswerReadout, hdir, if_false,
      DiagonalLinePolynomial.reparamAt_apply_zero, directDiagonalAnswerEquiv_apply,
      directPointAnswerReadout, heval]

theorem directPointAnswerReadout_eq_diagonal_zeroCoord_of_win (D : DirectLdParams)
    (r : Fin D.k) (line : DiagonalLine D.toLDTParameters)
    (a b : DirectLdAnswer D)
    (hwin : directLdWinPredicate D (directPointQuestionOf D line.base)
      (directDiagonalQuestionOf D line) a b = true) :
    letI := D.toLDTFieldModel
    directPointAnswerReadout D r a = directDiagonalAnswerReadout D r line b zeroCoord :=
  (directDiagonalAnswerReadout_zeroCoord_eq_of_win D r line b a
    (by rwa [directLdWinPredicate_swap])).symm

def directLdSpaceSplitEquiv (D : DirectLdParams) :
    DirectLdSpace D ≃
      ((Fin D.m → DirectScalarQ D) × Fin D.m) × (Fin D.m → DirectScalarQ D) where
  toFun s := ((s.point, s.index), s.direction)
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv _ := rfl

section PointAxisBranches

variable (D : DirectLdParams) (S : Strategy (directLdGame D))
  (hS : S.IsProjective) (r : Fin D.k)

theorem directCoordinate_point_agreement_le :
    letI := D.toLDTFieldModel
    (directCoordinateProjStrat D S hS r).pointAgreementFailureProbability ≤
      directLdBranchRejectionProbability D S (.point, .point) := by
  letI := D.toLDTFieldModel
  refine le_trans (avgOver_mono _ _ _ fun u =>
    qBipartiteConsDefect_le_directRejectedMass D S hS
      (directPointQuestionOf D u) (directPointQuestionOf D u)
      (directPointAnswerReadout D r) (directPointAnswerReadout D r)
      (fun a b => directPointAnswerReadout_eq_of_win D r (ldtPointToDirect D u) a b))
    (le_of_eq ?_)
  rw [directLdBranchRejectionProbability_eq_avgOver]
  let f : (Fin D.m → DirectScalarQ D) → ℝ := fun p =>
    directRejectedMass D S (directLdPointQuestionOf D p) (directLdPointQuestionOf D p)
  exact (avgOver_uniform_equiv (directPointEquiv D) f).symm.trans <|
    (avgOver_uniform_fst f).symm.trans
      (avgOver_uniform_equiv_fst (directLdSpaceSplitEquiv D) (fun pi => f pi.1)).symm

private lemma avgOver_axis_sample_eq (f : (Fin D.m → DirectScalarQ D) × Fin D.m → ℝ) :
    avgOver (uniformDistribution (AxisParallelTestSample D.toLDTParameters))
        (fun s => f (ldtPointToDirect D s.1, Fin.rev s.2)) =
      avgOver (uniformDistribution (DirectLdSpace D)) (fun s => f (s.point, s.index)) :=
  (avgOver_uniform_equiv ((directPointEquiv D).prodCongr Fin.revPerm) f).symm.trans
    (avgOver_uniform_equiv_fst (directLdSpaceSplitEquiv D) f).symm

theorem directCoordinate_axis_line_point_le :
    letI := D.toLDTFieldModel
    (directCoordinateProjStrat D S hS r).axisParallelLineLeftPointRightFailureProbability ≤
      directLdBranchRejectionProbability D S (.aline, .point) := by
  letI := D.toLDTFieldModel
  refine le_trans (avgOver_mono _ _ _ fun s => ?_) (le_of_eq (avgOver_axis_sample_eq D fun pi =>
    directRejectedMass D S
      (.aline, ⟨lineRepMap (coordinateDirection pi.2) pi.1, pi.2, 0⟩)
      (directLdPointQuestionOf D pi.1)))
  simpa only [ProjStrat.axisParallelLineAnswerFamilyA, ProjStrat.axisParallelPointAnswerFamilyB,
    directCoordinateProjStrat, directCoordinatePointMeasurement,
    directAxisQuestionOf, directPointQuestionOf,
    ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp] using
    qBipartiteConsDefect_le_directRejectedMass D S hS
      (directAxisQuestionOf D ⟨s.1, s.2⟩) (directPointQuestionOf D s.1)
      (fun a => directAxisAnswerReadout D r ⟨s.1, s.2⟩ a zeroCoord)
      (directPointAnswerReadout D r)
      (fun a b => directAxisAnswerReadout_zeroCoord_eq_of_win D r ⟨s.1, s.2⟩ a b)

theorem directCoordinate_axis_point_line_le :
    letI := D.toLDTFieldModel
    (directCoordinateProjStrat D S hS r).axisParallelPointLeftLineRightFailureProbability ≤
      directLdBranchRejectionProbability D S (.point, .aline) := by
  letI := D.toLDTFieldModel
  refine le_trans (avgOver_mono _ _ _ fun s => ?_) (le_of_eq (avgOver_axis_sample_eq D fun pi =>
    directRejectedMass D S
      (directLdPointQuestionOf D pi.1)
      (.aline, ⟨lineRepMap (coordinateDirection pi.2) pi.1, pi.2, 0⟩)))
  simpa only [ProjStrat.axisParallelPointAnswerFamilyA, ProjStrat.axisParallelLineAnswerFamilyB,
    directCoordinateProjStrat, directCoordinatePointMeasurement,
    directAxisQuestionOf, directPointQuestionOf,
    ProjMeas.postprocess_toSubMeas, SubMeas.postprocess_comp] using
    qBipartiteConsDefect_le_directRejectedMass D S hS
      (directPointQuestionOf D s.1) (directAxisQuestionOf D ⟨s.1, s.2⟩)
      (directPointAnswerReadout D r)
      (fun b => directAxisAnswerReadout D r ⟨s.1, s.2⟩ b zeroCoord)
      (fun a b h => (directAxisAnswerReadout_zeroCoord_eq_of_win D r ⟨s.1, s.2⟩ b a
        (by rwa [directLdWinPredicate_swap])).symm)

end PointAxisBranches

end

end MIPStarRE.QPBT
