module

public import MIPStarRE.LDT.Test.StrategyRole.Algebra
public import QPBT.Combining.DirectLowDegree.Transport.Strategy
public import QPBT.Games.DistanceTheorems.TensorSupport

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum

noncomputable section

theorem directPolynomialRename_degreeOf_le
    (D : DirectLdParams) (p : MvPolynomial (Fin D.m) (DirectScalarQ D))
    (hp : ∀ i, MvPolynomial.degreeOf i p ≤ D.d) (i : Fin D.m) :
    MvPolynomial.degreeOf i (MvPolynomial.rename Fin.rev p) ≤ D.d := by
  rw [← Fin.rev_rev i, MvPolynomial.degreeOf_rename_of_injective Fin.rev_injective]
  exact hp (Fin.rev i)

def directPolyEquivPolynomial (D : DirectLdParams) :
    letI := D.toLDTFieldModel
    PolyIndex D.m (DirectScalarQ D) D.d ≃ MIPStarRE.LDT.Polynomial D.toLDTParameters :=
  letI := D.toLDTFieldModel
  { toFun := fun g =>
      ⟨MvPolynomial.rename Fin.rev g.1,
        directPolynomialRename_degreeOf_le D g.1 (degreeOf_le_of_mem_polyFunc g.2)⟩
    invFun := fun g =>
      ⟨MvPolynomial.rename Fin.rev g.poly, by
        rw [MvPolynomial.mem_restrictDegree]
        intro s hs i
        exact (MvPolynomial.degreeOf_le_iff.mp
          (directPolynomialRename_degreeOf_le D g.poly g.lowIndividualDegree i)) s hs⟩
    left_inv := fun g => Subtype.ext <| by
      change MvPolynomial.rename Fin.rev (MvPolynomial.rename Fin.rev g.1) = g.1
      rw [MvPolynomial.rename_rename, show Fin.rev ∘ Fin.rev = id by funext i; simp,
        MvPolynomial.rename_id_apply]
    right_inv := fun ⟨p, hp⟩ => by
      dsimp only
      have h : MvPolynomial.rename Fin.rev (MvPolynomial.rename Fin.rev p) = p := by
        rw [MvPolynomial.rename_rename, show Fin.rev ∘ Fin.rev = id by funext i; simp,
          MvPolynomial.rename_id_apply]
      congr }

@[simp] theorem directPolyEquivPolynomial_apply
    (D : DirectLdParams) (g : PolyIndex D.m (DirectScalarQ D) D.d)
    (u : Fin D.m → DirectScalarQ D) :
    letI := D.toLDTFieldModel
    directPolyEquivPolynomial D g (directPointEquiv D u) =
      directScalarEquiv D (MvPolynomial.eval u g.1) := by
  letI := D.toLDTFieldModel
  unfold MIPStarRE.LDT.Polynomial.toFun evalPolynomialModel decodePoint
  change directScalarEquiv D (MvPolynomial.eval _ (MvPolynomial.rename Fin.rev g.1)) = _
  rw [MvPolynomial.eval_rename]
  congr 1; refine congrArg (fun v => MvPolynomial.eval v g.1) (funext fun i => ?_)
  simp only [Function.comp_apply, directPointEquiv_apply, Fin.rev_rev]
  exact (directScalarEquiv D).symm_apply_apply (u i)

def directPolynomialMeasurement (D : DirectLdParams) :
    letI := D.toLDTFieldModel
    {iota : Type*} → [Fintype iota] → [DecidableEq iota] →
      ProjMeas (MIPStarRE.LDT.Polynomial D.toLDTParameters) iota →
        PolyMeas D.m (DirectScalarQ D) D.d iota :=
  letI := D.toLDTFieldModel
  fun G => matrixMeasurementTransport (directPolyEquivPolynomial D).symm
    (MIPStarRE.Quantum.Measurement.ofSumEqOne G.outcome G.outcome_pos (G.sum_eq_total.trans G.total_eq_one))

private lemma directPolynomialMeasurement_evaluation_effect (D : DirectLdParams) :
    letI := D.toLDTFieldModel
    ∀ {iota : Type*} [Fintype iota] [DecidableEq iota]
      (G : ProjMeas (MIPStarRE.LDT.Polynomial D.toLDTParameters) iota)
      (u : Fin D.m → DirectScalarQ D) (a : DirectScalarQ D),
      ((directPolynomialMeasurement D G).postprocess (fun g => MvPolynomial.eval u g.1)).effect a =
        (ProjMeas.postprocess G (fun g => g (directPointEquiv D u))).outcome (directScalarEquiv D a) := by
  letI := D.toLDTFieldModel
  intro iota _ _ G u a; classical
  rw [MIPStarRE.Quantum.Measurement.postprocess_effect, ProjMeas.postprocess, SubMeas.postprocess_outcome]
  refine Finset.sum_bij (fun g _ => directPolyEquivPolynomial D g)
    (fun g hg => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      simpa only [directPolyEquivPolynomial_apply] using congrArg (directScalarEquiv D) hg)
    (fun _ _ _ _ h => (directPolyEquivPolynomial D).injective h)
    (fun g hg => ⟨(directPolyEquivPolynomial D).symm g, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have heval := directPolyEquivPolynomial_apply D ((directPolyEquivPolynomial D).symm g) u
      rw [(directPolyEquivPolynomial D).apply_symm_apply] at heval
      exact (directScalarEquiv D).injective (heval.symm.trans hg),
      (directPolyEquivPolynomial D).apply_symm_apply g⟩)
    (fun _ _ => rfl)

instance directLdtPointNonempty (D : DirectLdParams) :
    Nonempty (Point D.toLDTParameters) :=
  ⟨fun _ => ⟨0, D.toLDTParameters.hq⟩⟩

theorem strategyConsRel_consistencyDefect_le
    {G : Game} (S : Strategy G)
    {Question Outcome : Type*} [Fintype Question] [DecidableEq Question]
    [Fintype Outcome] [DecidableEq Outcome]
    (mu : Distribution Question) (hmu : mu.IsProbability)
    (A : Question → ProjMeas Outcome S.ιA) (B : Question → ProjMeas Outcome S.ιB) (delta : ℝ)
    (h : ConsRel (strategyQuantumState S) mu
      (fun x => (A x).toSubMeas) (fun x => (B x).toSubMeas) delta) :
    consistencyDefect mu
      (fun x a => heteroKron ((A x).outcome a) 1)
      (fun x a => heteroKron 1 ((B x).outcome a)) S.ψ ≤ delta := by
  letI : Nonempty (S.ιA × S.ιB) := strategy_carrier_nonempty S
  let pure : PureState (S.ιA × S.ιB) := strategyPureState S
  let AM : Question → MIPStarRE.Quantum.Measurement Outcome (S.ιA × S.ιB) := fun x =>
    DistanceCalculus.leftPlacedMeasurement
      (MIPStarRE.Quantum.Measurement.ofSumEqOne (A x).outcome (A x).outcome_pos
        ((A x).sum_eq_total.trans (A x).total_eq_one))
  let BM : Question → MIPStarRE.Quantum.Measurement Outcome (S.ιA × S.ιB) := fun x =>
    DistanceCalculus.rightPlacedMeasurement
      (MIPStarRE.Quantum.Measurement.ofSumEqOne (B x).outcome (B x).outcome_pos
        ((B x).sum_eq_total.trans (B x).total_eq_one))
  have hv : DistanceCalculus.pureStateEuclideanVector pure = S.ψ :=
    (EuclideanSpace.equiv (S.ιA × S.ιB) ℂ).injective rfl
  have hdef : consistencyDefect mu (fun x a => heteroKron ((A x).outcome a) 1)
        (fun x a => heteroKron 1 ((B x).outcome a)) S.ψ =
      bipartiteConsError (pure : QuantumState (S.ιA × S.ιB)) mu
        (fun x => (A x).toSubMeas) (fun x => (B x).toSubMeas) := by
    rw [← hv]
    calc consistencyDefect mu (fun x a => heteroKron ((A x).outcome a) 1)
          (fun x a => heteroKron 1 ((B x).outcome a)) (DistanceCalculus.pureStateEuclideanVector pure)
        = 1 - avgOver mu (fun x => ∑ a, DistanceCalculus.stateQForm
            (DistanceCalculus.pureStateEuclideanVector pure) ((AM x).effect a * (BM x).effect a)) :=
          DistanceCalculus.consistencyDefect_eq_one_sub_overlap mu AM BM _ hmu
            (DistanceCalculus.pureStateEuclideanVector_norm pure)
      _ = avgOver mu (fun x => 1 - ∑ a, DistanceCalculus.stateQForm
            (DistanceCalculus.pureStateEuclideanVector pure) ((AM x).effect a * (BM x).effect a)) := by
          rw [avgOver_sub, avgOver_const_of_isProbability mu hmu]
      _ = _ := avgOver_congr _ _ _ fun x => by
          rw [qBipartiteConsDefect_of_measurements (pure : QuantumState (S.ιA × S.ιB))
            (A x).toMeasurement (B x).toMeasurement,
            ev_one_of_isNormalized _ pure.toQuantumState_isNormalized]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          change DistanceCalculus.stateQForm _
            (heteroKron ((A x).outcome a) 1 * heteroKron 1 ((B x).outcome a)) = _
          rw [DistanceCalculus.placed_product_stateQForm_eq]
          exact DistanceCalculus.pureState_stateQForm_eq_ev pure
            (opTensor ((A x).outcome a) ((B x).outcome a))
  rw [hdef]; exact h.offDiagonalBound

private lemma directCoordinatePointMeasurement_effect_eq
    (D : DirectLdParams) (r : Fin D.k) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : DirectLdQuestion D → MIPStarRE.Quantum.Measurement (DirectLdAnswer D) ι)
    (hM : ∀ q, MIPStarRE.QPBT.Measurement.IsProjective (M q))
    (u : Fin D.m → DirectScalarQ D) (a : DirectScalarQ D) :
    letI := D.toLDTFieldModel
    (directCoordinatePointMeasurement D r M hM (directPointEquiv D u)).outcome (directScalarEquiv D a) =
      ((M (directLdPointQuestionOf D u)).postprocess
        (fun answer => directLdPointValuesOrZero D answer r)).effect a := by
  letI := D.toLDTFieldModel; classical
  have hq : directPointQuestionOf D (directPointEquiv D u) = directLdPointQuestionOf D u := by
    simp [directPointQuestionOf, ldtPointToDirect]
  simp only [directCoordinatePointMeasurement, ProjMeas.postprocess, SubMeas.postprocess_outcome,
    matrixMeasurementToLDTProjMeas_outcome, hq, MIPStarRE.Quantum.Measurement.postprocess_effect]
  congr 1; ext ans
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hr : directPointAnswerReadout D r ans = directScalarEquiv D (directLdPointValuesOrZero D ans r) := by
    cases ans <;> rfl
  rw [hr, (directScalarEquiv D).injective.eq_iff]

theorem directPointPolynomial_consistencyDefect_le
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (hS : S.IsProjective) (r : Fin D.k) :
    letI := D.toLDTFieldModel
    ∀ (G : ProjMeas (MIPStarRE.LDT.Polynomial D.toLDTParameters) S.ιB) (delta : ℝ),
      ConsRel (directCoordinateProjStrat D S hS r).state
          (uniformDistribution (Point D.toLDTParameters))
          (IdxProjMeas.toIdxSubMeas (directCoordinateProjStrat D S hS r).pointMeasurementA)
          (polynomialEvaluationFamily D.toLDTParameters G.toSubMeas) delta →
        consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u a => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
            (fun ans => directLdPointValuesOrZero D ans r)).effect a) 1)
          (fun u a => heteroKron 1 (((directPolynomialMeasurement D G).postprocess
            (fun g => MvPolynomial.eval u g.1)).effect a)) S.ψ ≤ delta := by
  letI := D.toLDTFieldModel
  intro G delta h
  refine le_trans (le_of_eq ?_) (strategyConsRel_consistencyDefect_le S
    (uniformDistribution (Point D.toLDTParameters))
    (uniformDistribution_isProbability _)
    (directCoordinateProjStrat D S hS r).pointMeasurementA
    (fun u => ProjMeas.postprocess G (fun g => g u)) delta h)
  refine (consistencyDefect_congr _ _
    (fun u a => heteroKron (((directCoordinateProjStrat D S hS r).pointMeasurementA (directPointEquiv D u)).outcome (directScalarEquiv D a)) 1) _
    (fun u a => heteroKron 1 ((ProjMeas.postprocess G (fun g => g (directPointEquiv D u))).outcome (directScalarEquiv D a))) S.ψ
    (fun u a => congrArg (heteroKron · 1)
      (directCoordinatePointMeasurement_effect_eq D r S.A hS.1 u a).symm)
    (fun u a => congrArg (heteroKron 1 ·)
      (directPolynomialMeasurement_evaluation_effect D G u a))).trans ?_
  exact consistencyDefect_uniform_question_outcome_equiv (directPointEquiv D) (directScalarEquiv D)
    (fun u a => heteroKron (((directCoordinateProjStrat D S hS r).pointMeasurementA u).outcome a) 1)
    (fun u a => heteroKron 1 ((ProjMeas.postprocess G (fun g => g u)).outcome a)) S.ψ

theorem directPolynomialPoint_consistencyDefect_le
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (hS : S.IsProjective) (r : Fin D.k) :
    letI := D.toLDTFieldModel
    ∀ (G : ProjMeas (MIPStarRE.LDT.Polynomial D.toLDTParameters) S.ιA) (delta : ℝ),
      ConsRel (directCoordinateProjStrat D S hS r).state
          (uniformDistribution (Point D.toLDTParameters))
          (polynomialEvaluationFamily D.toLDTParameters G.toSubMeas)
          (IdxProjMeas.toIdxSubMeas (directCoordinateProjStrat D S hS r).pointMeasurementB) delta →
        consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u a => heteroKron (((directPolynomialMeasurement D G).postprocess
            (fun g => MvPolynomial.eval u g.1)).effect a) 1)
          (fun u a => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
            (fun ans => directLdPointValuesOrZero D ans r)).effect a)) S.ψ ≤ delta := by
  letI := D.toLDTFieldModel
  intro G delta h
  refine le_trans (le_of_eq ?_) (strategyConsRel_consistencyDefect_le S
    (uniformDistribution (Point D.toLDTParameters))
    (uniformDistribution_isProbability _)
    (fun u => ProjMeas.postprocess G (fun g => g u))
    (directCoordinateProjStrat D S hS r).pointMeasurementB delta h)
  refine (consistencyDefect_congr _ _
    (fun u a => heteroKron ((ProjMeas.postprocess G (fun g => g (directPointEquiv D u))).outcome (directScalarEquiv D a)) 1) _
    (fun u a => heteroKron 1 (((directCoordinateProjStrat D S hS r).pointMeasurementB (directPointEquiv D u)).outcome (directScalarEquiv D a))) S.ψ
    (fun u a => congrArg (heteroKron · 1)
      (directPolynomialMeasurement_evaluation_effect D G u a))
    (fun u a => congrArg (heteroKron 1 ·)
      (directCoordinatePointMeasurement_effect_eq D r S.B hS.2 u a).symm)).trans ?_
  exact consistencyDefect_uniform_question_outcome_equiv (directPointEquiv D) (directScalarEquiv D)
    (fun u a => heteroKron ((ProjMeas.postprocess G (fun g => g u)).outcome a) 1)
    (fun u a => heteroKron 1 (((directCoordinateProjStrat D S hS r).pointMeasurementB u).outcome a)) S.ψ

theorem directPolynomialPolynomial_consistencyDefect_le
    (D : DirectLdParams) (S : Strategy (directLdGame D)) :
    letI := D.toLDTFieldModel
    ∀ (GA : ProjMeas (MIPStarRE.LDT.Polynomial D.toLDTParameters) S.ιA)
      (GB : ProjMeas (MIPStarRE.LDT.Polynomial D.toLDTParameters) S.ιB) (delta : ℝ),
      ConsRel (strategyQuantumState S) (uniformDistribution Unit)
          (constSubMeasFamily GA.toSubMeas) (constSubMeasFamily GB.toSubMeas) delta →
        consistencyDefect (uniformDistribution Unit)
          (fun _ g => heteroKron ((directPolynomialMeasurement D GA).effect g) 1)
          (fun _ g => heteroKron 1 ((directPolynomialMeasurement D GB).effect g)) S.ψ ≤ delta := by
  letI := D.toLDTFieldModel
  intro GA GB delta h
  exact le_of_eq (consistencyDefect_outcome_equiv (uniformDistribution Unit)
    (directPolyEquivPolynomial D) (fun _ g => heteroKron (GA.outcome g) 1)
    (fun _ g => heteroKron 1 (GB.outcome g)) S.ψ) |>.trans
    (strategyConsRel_consistencyDefect_le S (uniformDistribution Unit)
      (uniformDistribution_isProbability Unit) (fun _ => GA) (fun _ => GB) delta h)

def averageDiagonalBlock {iota block : Type*} [Fintype iota] [Fintype block]
    (A : Op (iota × block)) : Op iota :=
  (Fintype.card block : ℝ)⁻¹ • ∑ r, A.submatrix (fun i => (i, r)) (fun i => (i, r))

def seedFiberCompressPolyMeasTuple
    (L : LdParams) {iota : Type*} [Fintype iota] [DecidableEq iota]
    (G : DirectPolyMeasTuple L.toDirectLdParams (iota × Fin (L.q / L.m))) :
    PolyMeasTuple L iota :=
  letI : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  MIPStarRE.Quantum.Measurement.ofSumEqOne
    (fun a => averageDiagonalBlock (G.effect a))
    (fun a => smul_nonneg (by positivity) (Finset.sum_nonneg fun r _ =>
      Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp (G.pos a)).submatrix (fun i => (i, r)))))
    (by
      classical
      ext i j
      simp only [averageDiagonalBlock, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
      rw [← Finset.smul_sum, Finset.sum_comm]
      have h1 : ∀ r, ∑ a, G.effect a (i, r) (j, r) = (1 : Op (iota × Fin (L.q / L.m))) (i, r) (j, r) :=
        fun r => by simpa only [Matrix.sum_apply] using congrFun (congrFun G.sum_eq_one (i, r)) (j, r)
      simp [h1, Matrix.one_apply, Nat.ne_of_gt L.seedFiberCard_pos])

private lemma averageDiagonalBlock_finset_sum
    {α ι block : Type*} [Fintype ι] [Fintype block] (s : Finset α) (A : α → Op (ι × block)) :
    averageDiagonalBlock (∑ a ∈ s, A a) = ∑ a ∈ s, averageDiagonalBlock (A a) := by
  classical
  ext i j
  simp only [averageDiagonalBlock, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    Finset.smul_sum]
  exact Finset.sum_comm

private lemma seedFiberPointMeasurement (L : LdParams) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : LdQuestion L → MIPStarRE.Quantum.Measurement (LdAnswer L) ι) (u : Fin L.m → ScalarQ L) :
    (blockDiagonalMeasurement fun r => matrixMeasurementTransport (ldDirectAnswerEquiv L)
        (M (seededLdQuestion L (directLdPointQuestionOf L.toDirectLdParams u) r))).postprocess
        (directLdPointValuesOrZero L.toDirectLdParams) =
      blockDiagonalMeasurement fun _ => (M (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L) := by
  classical
  apply MIPStarRE.Quantum.Measurement.ext; intro b; ext ⟨i, r⟩ ⟨j, s⟩
  simp only [MIPStarRE.Quantum.Measurement.postprocess_effect, blockDiagonalMeasurement_effect,
    Matrix.sum_apply, Matrix.blockDiagonal_apply]
  by_cases hrs : r = s
  · subst s; simp only [↓reduceIte]
    refine Finset.sum_bij (fun a _ => (ldDirectAnswerEquiv L).symm a)
      (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rwa [show ldPointValuesOrZero L ((ldDirectAnswerEquiv L).symm a) =
          directLdPointValuesOrZero L.toDirectLdParams a by cases a <;> rfl])
      (fun _ _ _ _ h => (ldDirectAnswerEquiv L).symm.injective h)
      (fun a ha => ⟨ldDirectAnswerEquiv L a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rwa [show directLdPointValuesOrZero L.toDirectLdParams (ldDirectAnswerEquiv L a) =
          ldPointValuesOrZero L a by cases a <;> rfl],
        (ldDirectAnswerEquiv L).symm_apply_apply a⟩)
      (fun _ _ => rfl)
  · simp [hrs]

theorem ldStrategyToDirect_pointMeasurementA
    (L : LdParams) (S : Strategy (ldGame L)) (u : Fin L.m → ScalarQ L) :
    (((ldStrategyToDirect L S).A (directLdPointQuestionOf L.toDirectLdParams u)).postprocess
      (directLdPointValuesOrZero L.toDirectLdParams)) =
      blockDiagonalMeasurement fun _ =>
        (S.A (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L) :=
  seedFiberPointMeasurement L S.A u

theorem ldStrategyToDirect_pointMeasurementB
    (L : LdParams) (S : Strategy (ldGame L)) (u : Fin L.m → ScalarQ L) :
    (((ldStrategyToDirect L S).B (directLdPointQuestionOf L.toDirectLdParams u)).postprocess
      (directLdPointValuesOrZero L.toDirectLdParams)) =
      blockDiagonalMeasurement fun _ =>
        (S.B (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L) :=
  seedFiberPointMeasurement L S.B u

private lemma seedFiberLiftedState_compress_left
    {G : Game} (S : Strategy G) (L : LdParams)
    (A : Op (S.ιA × Fin (L.q / L.m))) (B : Op S.ιB) :
    DistanceCalculus.stateQForm (seedFiberLiftedState S L)
        (heteroKron A (Matrix.blockDiagonal fun _ => B)) =
      DistanceCalculus.stateQForm S.ψ (heteroKron (averageDiagonalBlock A) B) := by
  classical
  let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  unfold DistanceCalculus.stateQForm applyOperatorToState heteroKron Matrix.kronecker averageDiagonalBlock
  refine congrArg Complex.re ?_
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec]
  simp_rw [← Finset.univ_product_univ, Finset.sum_product]
  suffices h :
      (∑ i : S.ιA, ∑ r : Fin (L.q / L.m), ∑ j : S.ιB, ∑ i' : S.ιA, ∑ j' : S.ιB,
          (starRingEnd ℂ) (Real.sqrt (Fintype.card (Fin (L.q / L.m)) : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ) (S.ψ (i, j)) *
              (B j j' * (A (i, r) (i', r) *
                ((Real.sqrt (Fintype.card (Fin (L.q / L.m)) : ℝ) : ℂ)⁻¹ * S.ψ (i', j'))))) =
        ∑ i : S.ιA, ∑ j : S.ιB, ∑ i' : S.ιA, ∑ j' : S.ιB, ∑ r : Fin (L.q / L.m),
            (starRingEnd ℂ) (S.ψ (i, j)) * (S.ψ (i', j') *
              (B j j' * ((Fintype.card (Fin (L.q / L.m)) : ℂ)⁻¹ * A (i, r) (i', r)))) by
    simpa [seedFiberLiftedState_apply, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
      apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      map_mul, Matrix.submatrix, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_comm] using h
  refine Fintype.sum_congr _ _ fun i => ?_; rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_; rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun i' => ?_; rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j' => Fintype.sum_congr _ _ fun r => ?_
  ring_nf; rw [inv_sqrt_natCast_mul_conj (Fintype.card (Fin (L.q / L.m)))]; ring

private lemma seedFiberLiftedState_compress_right
    {G : Game} (S : Strategy G) (L : LdParams)
    (A : Op S.ιA) (B : Op (S.ιB × Fin (L.q / L.m))) :
    DistanceCalculus.stateQForm (seedFiberLiftedState S L)
        (heteroKron (Matrix.blockDiagonal fun _ => A) B) =
      DistanceCalculus.stateQForm S.ψ (heteroKron A (averageDiagonalBlock B)) := by
  classical
  let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  unfold DistanceCalculus.stateQForm applyOperatorToState heteroKron Matrix.kronecker averageDiagonalBlock
  refine congrArg Complex.re ?_
  simp_rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec]
  simp_rw [← Finset.univ_product_univ, Finset.sum_product]
  suffices h :
      (∑ i : S.ιA, ∑ r : Fin (L.q / L.m), ∑ j : S.ιB, ∑ i' : S.ιA, ∑ j' : S.ιB,
          (starRingEnd ℂ) (Real.sqrt (Fintype.card (Fin (L.q / L.m)) : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ) (S.ψ (i, j)) *
              (A i i' * (B (j, r) (j', r) *
                ((Real.sqrt (Fintype.card (Fin (L.q / L.m)) : ℝ) : ℂ)⁻¹ * S.ψ (i', j'))))) =
        ∑ i : S.ιA, ∑ j : S.ιB, ∑ i' : S.ιA, ∑ j' : S.ιB, ∑ r : Fin (L.q / L.m),
            (starRingEnd ℂ) (S.ψ (i, j)) * (S.ψ (i', j') *
              (A i i' * ((Fintype.card (Fin (L.q / L.m)) : ℂ)⁻¹ * B (j, r) (j', r)))) by
    simpa [seedFiberLiftedState_apply, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply,
      apply_ite, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      map_mul, Matrix.submatrix, Matrix.sum_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc, mul_comm] using h
  refine Fintype.sum_congr _ _ fun i => ?_; rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j => ?_; rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun i' => ?_; rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j' => Fintype.sum_congr _ _ fun r => ?_
  ring_nf; rw [inv_sqrt_natCast_mul_conj (Fintype.card (Fin (L.q / L.m)))]; ring

theorem consistencyDefect_seedFiber_compress_right
    {G : Game} (S : Strategy G) (L : LdParams)
    {X alpha : Type*} [Fintype X] [DecidableEq X] [Fintype alpha] [DecidableEq alpha]
    (mu : Distribution X) (A : X → alpha → Op S.ιA)
    (B : X → alpha → Op (S.ιB × Fin (L.q / L.m))) :
    consistencyDefect mu
        (fun x a => heteroKron (Matrix.blockDiagonal fun _ => A x a) 1)
        (fun x a => heteroKron 1 (B x a)) (seedFiberLiftedState S L) =
      consistencyDefect mu
        (fun x a => heteroKron (A x a) 1)
        (fun x a => heteroKron 1 (averageDiagonalBlock (B x a))) S.ψ := by
  unfold consistencyDefect avgOver
  simp_rw [DistanceCalculus.consistency_term_eq_stateQForm, DistanceCalculus.placed_product_stateQForm_eq]
  refine Finset.sum_congr rfl fun x _ => congrArg _ <|
    Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => by
      split_ifs; exacts [rfl, seedFiberLiftedState_compress_right S L (A x a) (B x b)]

theorem ldStrategyToDirect_pointPolynomial_compression
    (L : LdParams) (S : Strategy (ldGame L))
    (GB : DirectPolyMeasTuple L.toDirectLdParams (S.ιB × Fin (L.q / L.m))) :
    consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
        (fun u outcome => heteroKron ((((ldStrategyToDirect L S).A
          (directLdPointQuestionOf L.toDirectLdParams u)).postprocess
            (directLdPointValuesOrZero L.toDirectLdParams)).effect outcome) 1)
        (fun u outcome => heteroKron 1 ((GB.postprocess (evalDirectPolyTupleAt u)).effect outcome))
        (ldStrategyToDirect L S).ψ =
      consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
        (fun u outcome => heteroKron (((S.A (ldPointQuestionOf L u)).postprocess
          (ldPointValuesOrZero L)).effect outcome) 1)
        (fun u outcome => heteroKron 1 (((seedFiberCompressPolyMeasTuple L GB).postprocess
          (evalPolyTupleAt u)).effect outcome)) S.ψ := by
  refine (consistencyDefect_congr _ _ _ _ _ (seedFiberLiftedState S L)
    (fun u o => by rw [ldStrategyToDirect_pointMeasurementA, blockDiagonalMeasurement_effect]; rfl)
    (fun _ _ => rfl)).trans <|
    (consistencyDefect_seedFiber_compress_right S L _ _ _).trans <|
    consistencyDefect_congr _ _ _ _ _ S.ψ (fun _ _ => rfl) fun u o => by
      simp only [MIPStarRE.Quantum.Measurement.postprocess_effect, averageDiagonalBlock_finset_sum]
      exact congrArg (heteroKron 1) (Finset.sum_congr (by ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun _ _ => rfl)

theorem ldStrategyToDirect_polynomialPoint_compression
    (L : LdParams) (S : Strategy (ldGame L))
    (GA : DirectPolyMeasTuple L.toDirectLdParams (S.ιA × Fin (L.q / L.m))) :
    consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
        (fun u outcome => heteroKron ((GA.postprocess (evalDirectPolyTupleAt u)).effect outcome) 1)
        (fun u outcome => heteroKron 1 ((((ldStrategyToDirect L S).B
          (directLdPointQuestionOf L.toDirectLdParams u)).postprocess
            (directLdPointValuesOrZero L.toDirectLdParams)).effect outcome))
        (ldStrategyToDirect L S).ψ =
      consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
        (fun u outcome => heteroKron (((seedFiberCompressPolyMeasTuple L GA).postprocess
          (evalPolyTupleAt u)).effect outcome) 1)
        (fun u outcome => heteroKron 1 (((S.B (ldPointQuestionOf L u)).postprocess
          (ldPointValuesOrZero L)).effect outcome)) S.ψ := by
  have hcomp : consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
      (fun u o => heteroKron ((GA.postprocess (evalDirectPolyTupleAt u)).effect o) 1)
      (fun u o => heteroKron 1 (Matrix.blockDiagonal fun _ =>
        ((S.B (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L)).effect o))
      (seedFiberLiftedState S L) =
    consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
      (fun u o => heteroKron (averageDiagonalBlock ((GA.postprocess (evalDirectPolyTupleAt u)).effect o)) 1)
      (fun u o => heteroKron 1 (((S.B (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L)).effect o)) S.ψ := by
    unfold consistencyDefect avgOver
    simp_rw [DistanceCalculus.consistency_term_eq_stateQForm, DistanceCalculus.placed_product_stateQForm_eq]
    refine Finset.sum_congr rfl fun x _ => congrArg _ <|
      Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => by
        split_ifs; exacts [rfl, seedFiberLiftedState_compress_left S L _ _]
  refine (consistencyDefect_congr _ _ _ _ _ (seedFiberLiftedState S L)
    (fun _ _ => rfl)
    (fun u o => by rw [ldStrategyToDirect_pointMeasurementB, blockDiagonalMeasurement_effect]; rfl)).trans
    (hcomp.trans <| consistencyDefect_congr _ _ _ _ _ S.ψ
      (fun u o => by
        simp only [MIPStarRE.Quantum.Measurement.postprocess_effect, averageDiagonalBlock_finset_sum]
        exact congrArg (heteroKron · 1) (Finset.sum_congr (by ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun _ _ => rfl))
      (fun _ _ => rfl))

end

end MIPStarRE.QPBT
