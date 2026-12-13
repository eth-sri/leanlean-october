module

public import QPBT.Combining.DirectLowDegree.Transport.Questions
public import QPBT.Combining.DirectLowDegree.Transport.SeedFiber

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

def matrixMeasurementToLDTProjMeas
    {alpha iota : Type*} [Fintype alpha] [Fintype iota] [DecidableEq iota]
    (M : MIPStarRE.Quantum.Measurement alpha iota)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) :
    MIPStarRE.LDT.ProjMeas alpha iota :=
  ⟨⟨⟨M.effect, 1, M.pos, M.sum_eq_one, le_rfl⟩, rfl⟩, fun a => (hM a).isIdempotentElem.eq⟩

@[simp] theorem matrixMeasurementToLDTProjMeas_outcome
    {alpha iota : Type*} [Fintype alpha] [Fintype iota] [DecidableEq iota]
    (M : MIPStarRE.Quantum.Measurement alpha iota)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (a : alpha) :
    (matrixMeasurementToLDTProjMeas M hM).outcome a = M.effect a := rfl

def directCoordinatePointMeasurement
    (D : DirectLdParams) (r : Fin D.k) {iota : Type*} [Fintype iota] [DecidableEq iota]
    (M : DirectLdQuestion D → MIPStarRE.Quantum.Measurement (DirectLdAnswer D) iota)
    (hM : ∀ q, MIPStarRE.QPBT.Measurement.IsProjective (M q)) :
    letI := D.toLDTFieldModel
    IdxProjMeas (Point D.toLDTParameters) (Fq D.toLDTParameters) iota :=
  letI := D.toLDTFieldModel
  fun u => ProjMeas.postprocess
    (matrixMeasurementToLDTProjMeas (M (directPointQuestionOf D u)) (hM _))
    (directPointAnswerReadout D r)

theorem postprocess_reparam_helper
    {Q L P A iota : Type*} [Fintype A] [Fintype P] [Fintype iota] [DecidableEq iota]
    (M : Q → MIPStarRE.Quantum.Measurement A iota)
    (hM : ∀ q, MIPStarRE.QPBT.Measurement.IsProjective (M q))
    (qOf : L → Q) (read : L → A → P) (rebase : L → L) (reparam : P ≃ P)
    (hq : ∀ l, qOf (rebase l) = qOf l)
    (hr : ∀ l a, read (rebase l) a = reparam (read l a)) (l : L) (f : P) :
    (ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (M (qOf (rebase l))) (hM _))
        (read (rebase l))).outcome (reparam f) =
      (ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (M (qOf l)) (hM _))
        (read l)).outcome f := by
  classical
  simp only [ProjMeas.postprocess, SubMeas.postprocess_outcome,
    matrixMeasurementToLDTProjMeas_outcome, hq, hr, reparam.injective.eq_iff]

theorem strategy_carrier_nonempty {G : Game} (S : Strategy G) :
    Nonempty (S.ιA × S.ιB) := by
  by_contra h
  letI := not_nonempty_iff.mp h
  have hnorm := S.ψ_norm
  rw [Subsingleton.elim S.ψ 0, norm_zero] at hnorm
  exact zero_ne_one hnorm

def strategyPureState {G : Game} (S : Strategy G) [Nonempty (S.ιA × S.ιB)] :
    PureState (S.ιA × S.ιB) where
  vector := S.ψ
  unit := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, S.ψ_norm]; norm_num

def strategyQuantumState {G : Game} (S : Strategy G) : QuantumState (S.ιA × S.ιB) :=
  letI : Nonempty (S.ιA × S.ιB) := strategy_carrier_nonempty S
  PureState.toQuantumState (strategyPureState S)

theorem strategyQuantumState_isNormalized {G : Game} (S : Strategy G) :
    (strategyQuantumState S).IsNormalized :=
  letI : Nonempty (S.ιA × S.ιB) := strategy_carrier_nonempty S
  PureState.toQuantumState_isNormalized (strategyPureState S)

private def vBorn {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (A : Op ιA) (B : Op ιB) : ℂ :=
  inner ℂ ψ (applyOperatorToState (heteroKron A B) ψ)

private lemma vBorn_sum_left {α ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (s : Finset α) (A : α → Op ιA) (B : Op ιB) :
    (vBorn ψ (∑ a ∈ s, A a) B).re = ∑ a ∈ s, (vBorn ψ (A a) B).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vBorn, applyOperatorToState, heteroKron, Matrix.kronecker]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, vBorn, applyOperatorToState, heteroKron, Matrix.kronecker,
        Matrix.add_kronecker, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re] at ih ⊢
      rw [ih]

private lemma vBorn_sum_right {β ιA ιB : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (A : Op ιA) (s : Finset β) (B : β → Op ιB) :
    (vBorn ψ A (∑ b ∈ s, B b)).re = ∑ b ∈ s, (vBorn ψ A (B b)).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vBorn, applyOperatorToState, heteroKron, Matrix.kronecker]
  | insert b s hb ih =>
      simp only [Finset.sum_insert hb, vBorn, applyOperatorToState, heteroKron, Matrix.kronecker,
        Matrix.kronecker_add, map_add, LinearMap.add_apply, inner_add_right, Complex.add_re] at ih ⊢
      rw [ih]

theorem directPostprocessBornWeight
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (hS : S.IsProjective)
    {alpha beta : Type*} [Fintype alpha] [DecidableEq alpha] [Fintype beta] [DecidableEq beta]
    (x y : DirectLdQuestion D)
    (readA : DirectLdAnswer D → alpha) (readB : DirectLdAnswer D → beta)
    (a : alpha) (b : beta) :
    ev (strategyQuantumState S)
        (opTensor
          ((ProjMeas.postprocess
            (matrixMeasurementToLDTProjMeas (S.A x) (hS.1 x)) readA).outcome a)
          ((ProjMeas.postprocess
            (matrixMeasurementToLDTProjMeas (S.B y) (hS.2 y)) readB).outcome b)) =
      ∑ directA ∈ Finset.univ.filter (fun answer => readA answer = a),
        ∑ directB ∈ Finset.univ.filter (fun answer => readB answer = b),
          outcomeWeight S x y directA directB := by
  have hev : ∀ (A : Op S.ιA) (B : Op S.ιB),
      ev (strategyQuantumState S) (opTensor A B) = (vBorn S.ψ A B).re := fun A B => by
    let _ : Nonempty (S.ιA × S.ιB) := strategy_carrier_nonempty S
    simp only [strategyQuantumState, PureState.ev_eq_re_inner, vBorn, applyOperatorToState,
      heteroKron, opTensor, EuclideanSpace.inner_eq_star_dotProduct, strategyPureState]
    exact congrArg Complex.re (dotProduct_comm _ _)
  rw [hev]
  simp only [ProjMeas.postprocess, SubMeas.postprocess_outcome,
    matrixMeasurementToLDTProjMeas_outcome]
  rw [vBorn_sum_left]
  exact Finset.sum_congr rfl fun _ _ => vBorn_sum_right _ _ _ _

theorem ldStrategyToDirect_bornWeight
    (L : LdParams) (S : Strategy (ldGame L))
    (x y : DirectLdQuestion L.toDirectLdParams)
    (a b : DirectLdAnswer L.toDirectLdParams) :
    outcomeWeight (ldStrategyToDirect L S) x y a b =
      (Fintype.card (Fin (L.q / L.m)) : ℝ)⁻¹ *
        ∑ residue,
          outcomeWeight S
            (seededLdQuestion L x residue) (seededLdQuestion L y residue)
            ((ldDirectAnswerEquiv L).symm a) ((ldDirectAnswerEquiv L).symm b) := by
  classical
  let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  have hamp : ∀ (A : Fin (L.q / L.m) → Op S.ιA) (B : Fin (L.q / L.m) → Op S.ιB),
      vBorn (seedFiberLiftedState S L) (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) =
        (Fintype.card (Fin (L.q / L.m)) : ℂ)⁻¹ *
          ∑ residue, vBorn S.ψ (A residue) (B residue) := fun A B => by
    unfold vBorn applyOperatorToState heteroKron Matrix.kronecker
    simp_rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Matrix.mulVec]
    simp_rw [← Finset.univ_product_univ, Finset.sum_product]
    simp [seedFiberLiftedState_apply, Matrix.blockDiagonal_apply, mul_assoc, mul_comm]
    ring_nf; simp_rw [mul_assoc, ← Finset.mul_sum]
    ring_nf; simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc]
    exact congrArg (· * _) (inv_sqrt_natCast_mul_self (L.q / L.m))
  change (vBorn (seedFiberLiftedState S L)
      (Matrix.blockDiagonal fun r => (S.A (seededLdQuestion L x r)).effect ((ldDirectAnswerEquiv L).symm a))
      (Matrix.blockDiagonal fun r => (S.B (seededLdQuestion L y r)).effect ((ldDirectAnswerEquiv L).symm b))).re = _
  rw [hamp]
  simp [Complex.mul_re, Complex.inv_re, Complex.inv_im]
  left; rfl

def directCoordinateProjStrat
    (D : DirectLdParams) (S : Strategy (directLdGame D))
    (hS : S.IsProjective) (r : Fin D.k) :
    letI := D.toLDTFieldModel
    ProjStrat D.toLDTParameters S.ιA S.ιB :=
  letI := D.toLDTFieldModel
  { state := strategyQuantumState S
    isNormalized := strategyQuantumState_isNormalized S
    pointMeasurementA := directCoordinatePointMeasurement D r S.A hS.1
    axisParallelMeasurementA := fun l => ProjMeas.postprocess
      (matrixMeasurementToLDTProjMeas (S.A (directAxisQuestionOf D l)) (hS.1 _))
      (directAxisAnswerReadout D r l)
    axisParallelReparamInvariantA := fun l t f =>
      postprocess_reparam_helper S.A hS.1 (directAxisQuestionOf D) (directAxisAnswerReadout D r)
        (fun l => l.rebaseAt t) (AxisLinePolynomial.reparamAtEquiv t)
        (fun l => directAxisQuestionOf_rebase D l t)
        (fun l a => directAxisAnswerReadout_rebase D r l t a) l f
    diagonalMeasurementA := fun l => ProjMeas.postprocess
      (matrixMeasurementToLDTProjMeas (S.A (directDiagonalQuestionOf D l)) (hS.1 _))
      (directDiagonalAnswerReadout D r l)
    diagonalReparamInvariantA := fun l t f =>
      postprocess_reparam_helper S.A hS.1 (directDiagonalQuestionOf D) (directDiagonalAnswerReadout D r)
        (fun l => l.rebaseAt t) (DiagonalLinePolynomial.reparamAtEquiv t)
        (fun l => directDiagonalQuestionOf_rebase D l t)
        (fun l a => directDiagonalAnswerReadout_rebase D r l t a) l f
    pointMeasurementB := directCoordinatePointMeasurement D r S.B hS.2
    axisParallelMeasurementB := fun l => ProjMeas.postprocess
      (matrixMeasurementToLDTProjMeas (S.B (directAxisQuestionOf D l)) (hS.2 _))
      (directAxisAnswerReadout D r l)
    axisParallelReparamInvariantB := fun l t f =>
      postprocess_reparam_helper S.B hS.2 (directAxisQuestionOf D) (directAxisAnswerReadout D r)
        (fun l => l.rebaseAt t) (AxisLinePolynomial.reparamAtEquiv t)
        (fun l => directAxisQuestionOf_rebase D l t)
        (fun l a => directAxisAnswerReadout_rebase D r l t a) l f
    diagonalMeasurementB := fun l => ProjMeas.postprocess
      (matrixMeasurementToLDTProjMeas (S.B (directDiagonalQuestionOf D l)) (hS.2 _))
      (directDiagonalAnswerReadout D r l)
    diagonalReparamInvariantB := fun l t f =>
      postprocess_reparam_helper S.B hS.2 (directDiagonalQuestionOf D) (directDiagonalAnswerReadout D r)
        (fun l => l.rebaseAt t) (DiagonalLinePolynomial.reparamAtEquiv t)
        (fun l => directDiagonalQuestionOf_rebase D l t)
        (fun l a => directDiagonalAnswerReadout_rebase D r l t a) l f }

end

end MIPStarRE.QPBT
