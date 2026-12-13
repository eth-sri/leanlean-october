module

public import QPBT.Games.StrategyClasses
public import QPBT.Games.DistanceTheorems.Support
public import QPBT.Games.Sandwich.Support
public import QPBT.Observables.LineDefs
public import QPBT.Test.PauliBasisTest

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

inductive PlayerSide where
  | alice | bob
  deriving DecidableEq, Repr, Inhabited

instance instFintypePlayerSide : Fintype PlayerSide :=
  ⟨{.alice, .bob}, fun s => by cases s <;> simp⟩

structure ProjectiveSetting (P : AdmissibleParams) (ε : ℝ) where
  toStrategy : Strategy (pauliBasisTest P)
  isProjective : toStrategy.IsProjective
  win : 1 - ε ≤ toStrategy.value

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

@[reducible] def LocalSpace (S : ProjectiveSetting P ε) : PlayerSide → Type
  | .alice => S.toStrategy.ιA
  | .bob => S.toStrategy.ιB

instance localSpaceFintype (S : ProjectiveSetting P ε) (side : PlayerSide) :
    Fintype (S.LocalSpace side) := by cases side <;> simp only [LocalSpace] <;> infer_instance

instance localSpaceDecidableEq (S : ProjectiveSetting P ε) (side : PlayerSide) :
    DecidableEq (S.LocalSpace side) := by cases side <;> simp only [LocalSpace] <;> infer_instance

def strategyMeasurement (S : ProjectiveSetting P ε) (side : PlayerSide)
    (question : PauliQuestion P) : Measurement (PauliAnswer P) (S.LocalSpace side) :=
  match side with
  | .alice => S.toStrategy.A question
  | .bob => S.toStrategy.B question

def contentOfPoint (P : AdmissibleParams) (W : PauliKind)
    (u : Fin P.m → PauliScalar P) : PauliSpace P :=
  embedLd P W fun
    | .inl (.inl j) => u j
    | .inl (.inr _) | .inr _ => 0

def contentOfLine (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) : PauliSpace P :=
  embedLd P W fun
    | .inl (.inl j) => line.base j
    | .inl (.inr _) => line.seed
    | .inr j => match line with | .axis _ _ _ => 0 | .diagonal _ _ d _ _ => d j

def contentOfTuple (P : AdmissibleParams)
    (uX uZ : Fin P.m → PauliScalar P) (rX rZ : PauliScalar P) : PauliSpace P
  | .inl (.inl (.inl (.inl (.inl j)))) => uX j
  | .inl (.inl (.inl (.inl (.inr j)))) => uZ j
  | .inl (.inl (.inl (.inr _))) => 0
  | .inl (.inl (.inr _)) => 0
  | .inl (.inr _) => rX
  | .inr _ => rZ

def pointQuestion (P : AdmissibleParams) (W : PauliKind)
    (u : Fin P.m → PauliScalar P) : PauliQuestion P :=
  (.point W, contentOfPoint P W u)

def lineQuestion (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) : PauliQuestion P :=
  match line.kind with
  | .axis => (.aline W, contentOfLine P W line)
  | .diagonal => (.dline W, contentOfLine P W line)

def pairQuestion (P : AdmissibleParams) (uX uZ : Fin P.m → PauliScalar P)
    (rX rZ : PauliScalar P) : PauliQuestion P := (.pair, contentOfTuple P uX uZ rX rZ)

def pairWQuestion (P : AdmissibleParams) (W : PauliKind) (uX uZ : Fin P.m → PauliScalar P)
    (rX rZ : PauliScalar P) : PauliQuestion P := (.pairW W, contentOfTuple P uX uZ rX rZ)

def msQuestion (P : AdmissibleParams) (t : MsType) (uX uZ : Fin P.m → PauliScalar P)
    (rX rZ : PauliScalar P) : PauliQuestion P := (.ms t, contentOfTuple P uX uZ rX rZ)

def pointAnswerOrZero {P : AdmissibleParams} : PauliAnswer P → PauliScalar P
  | .value a => a
  | _ => 0

def lineAnswerOrZero (P : AdmissibleParams) (line : LineDesc P.toLdParams) :
    PauliAnswer P → DegPoly P.toLdParams (P.m * P.d) :=
  match line with
  | .axis _ _ _ => fun
      | .alinePoly f => DegPoly.padTo (Nat.le_mul_of_pos_left P.d (Nat.zero_lt_of_lt P.one_le_m)) f
      | _ => 0
  | .diagonal _ _ _ _ _ => fun | .dlinePoly f => f | _ => 0

def pairAnswerOrZero {P : AdmissibleParams} : PauliAnswer P → ZMod 2 × ZMod 2
  | .pairBits bits => bits
  | _ => (0, 0)

def pairWAnswerOrZero {P : AdmissibleParams} : PauliAnswer P → ZMod 2
  | .bit bit => bit
  | _ => 0

def msAnswerOrZero {P : AdmissibleParams} : MsType → PauliAnswer P → MsAnswer
  | .constraint _ => fun | .msTriple bits => .triple bits | _ => .triple 0
  | .var _ => fun | .bit bit => .bit bit | _ => .bit 0

def pointMeas (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    Measurement (PauliScalar P) (S.LocalSpace side) :=
  (S.strategyMeasurement side (pointQuestion P W u)).postprocess pointAnswerOrZero

def lineMeas (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams) :
    Measurement (DegPoly P.toLdParams (P.m * P.d)) (S.LocalSpace side) :=
  (S.strategyMeasurement side (lineQuestion P W line)).postprocess (lineAnswerOrZero P line)

def lineEvalMeas (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P) :
    Measurement (Option (PauliScalar P)) (S.LocalSpace side) :=
  (S.lineMeas side W line).postprocess (evalOpt line u)

def pairMeas (S : ProjectiveSetting P ε) (side : PlayerSide)
    (uX uZ : Fin P.m → PauliScalar P) (rX rZ : PauliScalar P) :
    Measurement (ZMod 2 × ZMod 2) (S.LocalSpace side) :=
  (S.strategyMeasurement side (pairQuestion P uX uZ rX rZ)).postprocess pairAnswerOrZero

def pairWMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind)
    (uX uZ : Fin P.m → PauliScalar P) (rX rZ : PauliScalar P) :
    Measurement (ZMod 2) (S.LocalSpace side) :=
  (S.strategyMeasurement side (pairWQuestion P W uX uZ rX rZ)).postprocess pairWAnswerOrZero

def pauliMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (W : PauliKind) :
    Measurement (PauliRegister P) (S.LocalSpace side) :=
  (S.strategyMeasurement side (pauliQuestion P W)).postprocess pauliAnswerOrZero

def msMeas (S : ProjectiveSetting P ε) (side : PlayerSide) (t : MsType)
    (uX uZ : Fin P.m → PauliScalar P) (rX rZ : PauliScalar P) :
    Measurement MsAnswer (S.LocalSpace side) :=
  (S.strategyMeasurement side (msQuestion P t uX uZ rX rZ)).postprocess (msAnswerOrZero t)

def wrongFormEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : PauliType) (M : Measurement (PauliAnswer P) ι) : Op ι :=
  ∑ answer ∈ Finset.univ.filter (fun answer => validPauliAnswer t answer = false),
    M.effect answer

def pointObs (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    Op (S.LocalSpace side) :=
  ∑ a : PauliScalar P, phaseSign (fixedBinTrace P.model (a * r)) • (S.pointMeas side W u).effect a

theorem pointMeas_isProjective (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    Measurement.IsProjective (S.pointMeas side W u) :=
  SandwichProduct.postprocess_isProjective _ (by cases side; exact S.isProjective.1 _; exact S.isProjective.2 _) _

theorem pointObs_mul (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (r s : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    S.pointObs side W r u * S.pointObs side W s u = S.pointObs side W (r + s) u := by
  classical
  let M := S.pointMeas side W u
  have hM := pointMeas_isProjective S side W u
  unfold pointObs
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [(hM a).isIdempotentElem.eq, mul_add, fixedBinTrace, map_add, phaseSign_add]
  · intro b _ hba
    rw [DistanceCalculus.projective_effect_mul_effect_eq_zero M hM hba.symm, smul_zero]
  · exact fun h => (h (Finset.mem_univ a)).elim

theorem pointObs_zero (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) : S.pointObs side W 0 u = 1 := by
  classical simpa [pointObs, fixedBinTrace, phaseSign] using (S.pointMeas side W u).sum_eq_one

theorem pointObs_sq_eq_one (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    S.pointObs side W r u * S.pointObs side W r u = 1 := by
  haveI : CharP (PauliScalar P) 2 :=
    (Algebra.charP_iff (ZMod 2) (PauliScalar P) 2).mp (ZMod.charP 2)
  rw [pointObs_mul, CharTwo.add_self_eq_zero, pointObs_zero]

theorem pointObs_isHermitian (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (r : PauliScalar P) (u : Fin P.m → PauliScalar P) :
    (S.pointObs side W r u).IsHermitian := by
  classical
  rw [pointObs, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, star_phaseSign,
    (Matrix.nonneg_iff_posSemidef.mp ((S.pointMeas side W u).pos a)).isHermitian.eq]

end ProjectiveSetting

end

end MIPStarRE.QPBT
