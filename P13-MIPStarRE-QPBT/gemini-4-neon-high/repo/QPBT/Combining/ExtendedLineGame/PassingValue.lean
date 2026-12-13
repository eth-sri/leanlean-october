module

public import QPBT.Combining.ExtendedLineGame.StateTransport
public import QPBT.Combining.PassingError
public import QPBT.Combining.WitnessErrorNonneg
public import QPBT.Combining.Points.Placement
public import QPBT.Combining.DirectLowDegree.CoefficientConsistency
public import QPBT.Combining.DirectLowDegree.ExtendedCoefficientLoss
public import QPBT.Combining.DirectLowDegree.RejectionBounds
public import QPBT.Combining.DirectLowDegree.Transport.LineResampling
public import QPBT.Observables.WinImplications.Averages

/-! # Passing value of the supplied extended-line direct low-degree strategy -/

@[expose] public section

open scoped BigOperators MatrixOrder ComplexOrder

set_option synthInstance.maxSize 400

namespace MIPStarRE.QPBT.ExtendedLineGame

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum ProjectiveSetting

noncomputable section

theorem directEvalOpt_eq_some_iff {params : DirectLdParams} {degree : ℕ}
    (line : DirectLineDesc params) (point : Fin params.m → DirectScalarQ params)
    (coeffs : DirectDegPoly params degree) (answer : DirectScalarQ params) :
    directEvalOpt line point coeffs = some answer ↔
      DirectEvaluatesTo line coeffs point answer := by
  classical
  unfold directEvalOpt
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun heq => by simpa [heq] using Classical.choose_spec h, fun heval => ?_⟩
    obtain ⟨t, ht⟩ := heval.1
    exact ((Classical.choose_spec h).2 t ht).symm.trans (heval.2 t ht)
  · simp only [false_iff]; exact fun heval => h ⟨answer, heval⟩

theorem axis_degree_le (P : AdmissibleParams) : P.d + 1 ≤ P.m * P.d + 2 := by
  have := Nat.mul_le_mul_right P.d P.one_le_m; omega

theorem diagonal_degree_le (P : AdmissibleParams) :
    P.m * P.d + 2 ≤ P.extendedDirectLd.m * P.extendedDirectLd.d + 1 := by
  change P.m * P.d + 2 ≤ (2 * P.m + 2) * P.d + 1; have := P.hd; nlinarith

def axisRead (P : AdmissibleParams)
    (c : DirectDegPoly P.extendedDirectLd (P.m * P.d + 1)) :
    DirectDegPoly P.extendedDirectLd P.d :=
  fun i => c (Fin.castLE (axis_degree_le P) i)

def diagonalRead (P : AdmissibleParams)
    (c : DirectDegPoly P.extendedDirectLd (P.m * P.d + 1)) :
    DirectDegPoly P.extendedDirectLd (P.extendedDirectLd.m * P.extendedDirectLd.d) :=
  fun i => if h : i.val < P.m * P.d + 2 then c ⟨i.val, h⟩ else 0

def pointAnswer (P : AdmissibleParams) (a : PauliScalar P) :
    DirectLdAnswer P.extendedDirectLd :=
  .pointVals fun _ => (extendedDirectScalarEquiv P).symm a

def answerMeasurement {P : AdmissibleParams} {ε δQ δL : ℝ}
    {S : ProjectiveSetting P ε} {points : CombinedPointsWitness S δQ}
    (lines : ExtendedLinesWitness S points δL) (side : PlayerSide)
    (q : DirectLdQuestion P.extendedDirectLd) :
    Measurement (DirectLdAnswer P.extendedDirectLd) (S.ExpandedLocalSpace side) :=
  match q.1 with
  | .point =>
    let pt := directPointToPauli P q.2.point
    (points.extendedQ side (projX pt) (projZ pt) (pt (alphaVar P.m))
      (pt (betaVar P.m))).postprocess (pointAnswer P)
  | .aline =>
    (lines.Qline side (directALineDescOf P.extendedDirectLd q.2)).postprocess
      (fun c => .alinePolys fun _ => axisRead P c)
  | .dline =>
    (lines.Qline side (directDLineDescOf P.extendedDirectLd q.2)).postprocess
      (fun c => .dlinePolys fun _ => diagonalRead P c)

def strategy {P : AdmissibleParams} {ε δQ δL : ℝ}
    {S : ProjectiveSetting P ε} {points : CombinedPointsWitness S δQ}
    (lines : ExtendedLinesWitness S points δL) :
    Strategy (directLdGame P.extendedDirectLd) where
  ιA := S.ExpandedLocalSpace .alice
  ιB := S.ExpandedLocalSpace .bob
  ψ := pairState S
  ψ_norm := pairState_norm S
  A := answerMeasurement lines .alice
  B := answerMeasurement lines .bob

def directPointExtendedQuestionEquiv (P : AdmissibleParams) :
    (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) ≃
      ExtendedPointQuestion P :=
  (Equiv.piCongrRight fun _ => (extendedDirectScalarEquiv P).toEquiv).trans <|
    ((finCombineEquiv P.m).piCongrLeft fun _ => PauliScalar P).trans <|
      (Equiv.sumPiEquivProdPi fun _ : (Fin P.m ⊕ Fin P.m) ⊕ Fin 2 =>
        PauliScalar P).trans <|
        (Equiv.sumPiEquivProdPi fun _ : Fin P.m ⊕ Fin P.m =>
          PauliScalar P).prodCongr (piFinTwoEquiv fun _ => PauliScalar P)

theorem directPointExtendedQuestionEquiv_apply (P : AdmissibleParams)
    (u : Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) :
    directPointExtendedQuestionEquiv P u =
      ((projX (directPointToPauli P u), projZ (directPointToPauli P u)),
        (directPointToPauli P u (alphaVar P.m), directPointToPauli P u (betaVar P.m))) := by
  have hpi : ∀ j, ((finCombineEquiv P.m).piCongrLeft (fun _ => PauliScalar P))
      (fun k => extendedDirectScalarEquiv P (u k)) j =
      extendedDirectScalarEquiv P (u ((finCombineEquiv P.m).symm j)) := fun j => by
    simp only [Equiv.piCongrLeft_apply, eq_rec_constant]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · funext i; exact hpi (.inl (.inl i))
  · funext i; exact hpi (.inl (.inr i))
  · exact hpi (.inr 0)
  · exact hpi (.inr 1)

section Internals

variable {P : AdmissibleParams} {ε δQ δL : ℝ}
variable {S : ProjectiveSetting P ε} {points : CombinedPointsWitness S δQ}

private def onlyCoord : Fin P.extendedDirectLd.k := ⟨0, by change 0 < 1; decide⟩

private lemma eq_onlyCoord (i : Fin P.extendedDirectLd.k) : i = onlyCoord (P := P) :=
  Fin.ext (by have := i.isLt; change i.val < 1 at this; change i.val = 0; omega)

private def lineType (diag : Bool) : LdType := if diag then .dline else .aline

private def lineDeg (P : AdmissibleParams) (diag : Bool) : ℕ :=
  if diag then P.extendedDirectLd.m * P.extendedDirectLd.d else P.d

private def lineDescOf (P : AdmissibleParams) (diag : Bool)
    (s : DirectLdSpace P.extendedDirectLd) : DirectLineDesc P.extendedDirectLd :=
  if diag then directDLineDescOf _ s else directALineDescOf _ s

private def linePointDistOf (P : AdmissibleParams) (diag : Bool) :
    Distribution (DirectLineDesc P.extendedDirectLd ×
      (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd)) :=
  if diag then directDLinePointDist P.extendedDirectLd else directALinePointDist P.extendedDirectLd

private def lineQuestion (P : AdmissibleParams) (diag : Bool)
    (l : DirectLineDesc P.extendedDirectLd) : DirectLdQuestion P.extendedDirectLd :=
  if diag then (.dline, ⟨l.base, l.index, l.direction⟩) else (.aline, ⟨l.base, l.index, 0⟩)

private def lineRead (P : AdmissibleParams) :
    (diag : Bool) → DirectDegPoly P.extendedDirectLd (P.m * P.d + 1) →
      DirectDegPoly P.extendedDirectLd (lineDeg P diag)
  | false => axisRead P
  | true => diagonalRead P

private def lineWrap (P : AdmissibleParams) :
    (diag : Bool) → DirectDegPoly P.extendedDirectLd (lineDeg P diag) →
      DirectLdAnswer P.extendedDirectLd
  | false, c => .alinePolys fun _ => c
  | true, c => .dlinePolys fun _ => c

private def lineCoeffs (P : AdmissibleParams) :
    (diag : Bool) → DirectLdAnswer P.extendedDirectLd →
      DirectDegPoly P.extendedDirectLd (lineDeg P diag)
  | false, .alinePolys c => c onlyCoord
  | true, .dlinePolys c => c onlyCoord
  | _, _ => 0

private def pointGameRead : DirectLdAnswer P.extendedDirectLd → Option (PauliScalar P)
  | .pointVals v => some (extendedDirectScalarEquiv P (v onlyCoord))
  | _ => none

private def lineGameRead (P : AdmissibleParams) (diag : Bool)
    (s : DirectLdSpace P.extendedDirectLd) (a : DirectLdAnswer P.extendedDirectLd) :
    Option (PauliScalar P) :=
  if validDirectLdAnswer (lineType diag) a then
    (directEvalOpt (lineDescOf P diag s) s.point (lineCoeffs P diag a)).map
      (extendedDirectScalarEquiv P)
  else none

private lemma lineDescOf_canonical (diag : Bool) (s : DirectLdSpace P.extendedDirectLd) :
    lineDescOf P diag (directLdMap P.extendedDirectLd (lineType diag) s) =
      lineDescOf P diag s := by
  cases diag
  · simp only [lineDescOf, lineType, Bool.false_eq_true, ↓reduceIte, directALineDescOf,
      directLdMap, lineRepMap_apply_self]
  · have hp : directPrefixProjection s.index (directPrefixProjection s.index s.direction) =
        directPrefixProjection s.index s.direction := by
      funext i; by_cases hi : i.val < s.index.val <;> simp [directPrefixProjection, hi]
    simp only [lineDescOf, lineType, ↓reduceIte, directDLineDescOf, directLdMap, hp,
      lineRepMap_apply_self]

private lemma line_answer_effect (lines : ExtendedLinesWitness S points δL) (side : PlayerSide)
    (diag : Bool) (s : DirectLdSpace P.extendedDirectLd) :
    answerMeasurement lines side
        (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s) =
      (lines.Qline side (lineDescOf P diag s)).postprocess
        (fun c => lineWrap P diag (lineRead P diag c)) := by
  have hc := lineDescOf_canonical (P := P) diag s
  cases diag <;> simpa [answerMeasurement, lineType, lineDescOf, lineWrap, lineRead] using
    congrArg (fun l => (lines.Qline side l).postprocess _) hc

private lemma answerMeasurement_effect_eq_zero (lines : ExtendedLinesWitness S points δL)
    (side : PlayerSide) (q : DirectLdQuestion P.extendedDirectLd)
    (a : DirectLdAnswer P.extendedDirectLd) (h : validDirectLdAnswer q.1 a = false) :
    (answerMeasurement lines side q).effect a = 0 := by
  classical
  rcases q with ⟨k, q⟩
  cases k <;> cases a <;>
    simp_all [validDirectLdAnswer, answerMeasurement,
      Measurement.postprocess, Submeasurement.postprocess, pointAnswer]

private lemma outcomeWeight_eq_zero_of_invalid (lines : ExtendedLinesWitness S points δL)
    (qA qB : DirectLdQuestion P.extendedDirectLd) (aA aB : DirectLdAnswer P.extendedDirectLd)
    (h : validDirectLdAnswer qA.1 aA = false ∨ validDirectLdAnswer qB.1 aB = false) :
    outcomeWeight (strategy lines) qA qB aA aB = 0 := by
  change (inner ℂ (pairState S) (applyOperatorToState
    (heteroKron ((answerMeasurement lines .alice qA).effect aA)
      ((answerMeasurement lines .bob qB).effect aB)) (pairState S))).re = 0
  rcases h with h | h
  · rw [answerMeasurement_effect_eq_zero lines .alice qA aA h]
    simp [heteroKron, applyOperatorToState]
  · rw [answerMeasurement_effect_eq_zero lines .bob qB aB h]
    simp [heteroKron, applyOperatorToState]

private lemma lineRead_eval_of_ne_zero (lines : ExtendedLinesWitness S points δL)
    (side : PlayerSide) (diag : Bool) (s : DirectLdSpace P.extendedDirectLd)
    (c : DirectDegPoly P.extendedDirectLd (P.m * P.d + 1))
    (hne : (lines.Qline side (lineDescOf P diag s)).effect c ≠ 0)
    (t : DirectScalarQ P.extendedDirectLd) :
    evalCoefficient (lineRead P diag c) t = evalCoefficient c t := by
  cases diag
  · have hsup : ∀ i, P.d < i.val → c i = 0 := by
      by_contra h; exact hne (lines.axis_degree side _ c rfl h)
    refine Fintype.sum_of_injective (Fin.castLE (axis_degree_le P))
      (Fin.castLE_injective _) _ _ (fun i hi => ?_) (fun _ => rfl)
    have hgt : P.d < i.val := by
      by_contra h; exact hi ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
    simp [hsup i hgt]
  · symm
    refine Fintype.sum_of_injective (Fin.castLE (diagonal_degree_le P))
      (Fin.castLE_injective _) _ _ (fun i hi => ?_) (fun i => by simp [lineRead, diagonalRead, i.isLt])
    have hge : ¬ i.val < P.m * P.d + 2 := fun h => hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    simp [lineRead, diagonalRead, hge]

private lemma directEvalOpt_eq_of_eval_eq {D : DirectLdParams} {d1 d2 : ℕ}
    (l : DirectLineDesc D) (pt : Fin D.m → DirectScalarQ D)
    (c1 : DirectDegPoly D d1) (c2 : DirectDegPoly D d2)
    (heq : ∀ t, evalCoefficient c1 t = evalCoefficient c2 t) :
    directEvalOpt l pt c1 = directEvalOpt l pt c2 := by
  cases h2 : directEvalOpt l pt c2 with
  | none =>
    cases h1 : directEvalOpt l pt c1 with
    | none => rfl
    | some a =>
      have hs := (directEvalOpt_eq_some_iff _ _ _ _).1 h1
      have h2' := (directEvalOpt_eq_some_iff l pt c2 a).2
        ⟨hs.1, fun t ht => (heq t).symm.trans (hs.2 t ht)⟩
      rw [h2] at h2'; cases h2'
  | some a =>
    have hs := (directEvalOpt_eq_some_iff _ _ _ _).1 h2
    exact (directEvalOpt_eq_some_iff l pt c1 a).2
      ⟨hs.1, fun t ht => (heq t).trans (hs.2 t ht)⟩

private lemma line_read_effect (lines : ExtendedLinesWitness S points δL) (side : PlayerSide)
    (diag : Bool) (s : DirectLdSpace P.extendedDirectLd) (a : Option (PauliScalar P)) :
    (((answerMeasurement lines side
        (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)).postprocess
      (lineGameRead P diag s)).effect a) =
    ((lines.Qline side (lineDescOf P diag s)).postprocess
      (fun c => (directEvalOpt (lineDescOf P diag s) s.point c).map
        (extendedDirectScalarEquiv P))).effect a := by
  classical
  rw [line_answer_effect, Measurement.postprocess_comp]
  simp only [Measurement.postprocess_effect, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h0 : (lines.Qline side (lineDescOf P diag s)).effect c = 0
  · simp [h0]
  · have hread : lineGameRead P diag s (lineWrap P diag (lineRead P diag c)) =
        (directEvalOpt (lineDescOf P diag s) s.point c).map (extendedDirectScalarEquiv P) := by
      have hv : validDirectLdAnswer (lineType diag) (lineWrap P diag (lineRead P diag c)) = true := by
        cases diag <;> rfl
      have hlc : lineCoeffs P diag (lineWrap P diag (lineRead P diag c)) = lineRead P diag c := by
        cases diag <;> rfl
      simp only [lineGameRead, hv, ↓reduceIte, hlc]
      exact congrArg (Option.map _) (directEvalOpt_eq_of_eval_eq _ _ _ _
        (lineRead_eval_of_ne_zero lines side diag s c h0))
    rw [hread]

private lemma point_read_effect (lines : ExtendedLinesWitness S points δL) (side : PlayerSide)
    (s : DirectLdSpace P.extendedDirectLd) (a : Option (PauliScalar P)) :
    (((answerMeasurement lines side
        (.point, directLdMap P.extendedDirectLd .point s)).postprocess
      pointGameRead).effect a) =
    ((points.Q side (projX (directPointToPauli P s.point))
      (projZ (directPointToPauli P s.point))).postprocess fun v =>
        some (directPointToPauli P s.point (alphaVar P.m) * v.1 +
          directPointToPauli P s.point (betaVar P.m) * v.2)).effect a := by
  classical
  unfold answerMeasurement CombinedPointsWitness.extendedQ
  rw [Measurement.postprocess_comp, Measurement.postprocess_comp]
  rfl

private lemma line_point_win_iff (diag : Bool) (s : DirectLdSpace P.extendedDirectLd)
    (a b : DirectLdAnswer P.extendedDirectLd)
    (ha : validDirectLdAnswer (lineType diag) a = true)
    (hb : validDirectLdAnswer (D := P.extendedDirectLd) .point b = true) :
    directLdWinPredicate P.extendedDirectLd
        (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)
        (.point, directLdMap P.extendedDirectLd .point s) a b = true ↔
      lineGameRead P diag s a = pointGameRead b := by
  cases b with
  | alinePolys _ | dlinePolys _ => simp [validDirectLdAnswer] at hb
  | pointVals vals =>
    cases diag
    · cases a with
      | pointVals _ | dlinePolys _ => simp [lineType, validDirectLdAnswer] at ha
      | alinePolys coeffs =>
        let l := directALineDescOf P.extendedDirectLd s
        have hmem : s.point ∈ l.pointSet := by
          simpa [l, DirectLineDesc.pointSet, directALineDescOf, DirectLineDesc.base,
            DirectLineDesc.direction] using mem_linePoints_lineRepMap (coordinateDirection s.index) s.point
        change directLdWinPredicate P.extendedDirectLd
            (.aline, directLdMap P.extendedDirectLd .aline s)
            (.point, directLdMap P.extendedDirectLd .point s)
            (.alinePolys coeffs) (.pointVals vals) = true ↔
          (directEvalOpt l s.point (coeffs onlyCoord)).map (extendedDirectScalarEquiv P) =
            some (extendedDirectScalarEquiv P (vals onlyCoord))
        constructor
        · intro hwin
          have hc : directAlinePointCondition P.extendedDirectLd
              (directLdMap P.extendedDirectLd .aline s) (directLdMap P.extendedDirectLd .point s)
              coeffs vals := by simpa [directLdWinPredicate, validDirectLdAnswer] using hwin
          have hopt := (directEvalOpt_eq_some_iff l s.point (coeffs onlyCoord) (vals onlyCoord)).2
            ⟨hmem, fun t ht => hc t (by simpa [l, directALineDescOf, directLdMap,
              DirectLineDesc.base, DirectLineDesc.direction] using ht) onlyCoord⟩
          rw [hopt]; rfl
        · intro hr
          have hopt : directEvalOpt l s.point (coeffs onlyCoord) = some (vals onlyCoord) := by
            cases h : directEvalOpt l s.point (coeffs onlyCoord) with
            | none => simp [h] at hr
            | some v =>
              have hv : v = vals onlyCoord := (extendedDirectScalarEquiv P).injective (by simpa [h] using hr)
              subst hv; rfl
          have hev := (directEvalOpt_eq_some_iff l s.point _ _).1 hopt
          simp only [directLdWinPredicate, validDirectLdAnswer, Bool.and_self, ↓reduceIte,
            decide_eq_true_eq]
          intro t ht i; rw [eq_onlyCoord i]
          exact hev.2 t (by simpa [l, directALineDescOf, directLdMap, DirectLineDesc.base,
            DirectLineDesc.direction] using ht)
    · cases a with
      | pointVals _ | alinePolys _ => simp [lineType, validDirectLdAnswer] at ha
      | dlinePolys coeffs =>
        let l := directDLineDescOf P.extendedDirectLd s
        have hmem : s.point ∈ l.pointSet := by
          simpa [l, DirectLineDesc.pointSet, directDLineDescOf, DirectLineDesc.base,
            DirectLineDesc.direction] using
              mem_linePoints_lineRepMap (directPrefixProjection s.index s.direction) s.point
        change directLdWinPredicate P.extendedDirectLd
            (.dline, directLdMap P.extendedDirectLd .dline s)
            (.point, directLdMap P.extendedDirectLd .point s)
            (.dlinePolys coeffs) (.pointVals vals) = true ↔
          (directEvalOpt l s.point (coeffs onlyCoord)).map (extendedDirectScalarEquiv P) =
            some (extendedDirectScalarEquiv P (vals onlyCoord))
        constructor
        · intro hwin
          have hc : directDlinePointCondition P.extendedDirectLd
              (directLdMap P.extendedDirectLd .dline s) (directLdMap P.extendedDirectLd .point s)
              coeffs vals := by simpa [directLdWinPredicate, validDirectLdAnswer] using hwin
          have hopt := (directEvalOpt_eq_some_iff l s.point (coeffs onlyCoord) (vals onlyCoord)).2
            ⟨hmem, fun t ht => hc t (by simpa [l, directDLineDescOf, directLdMap,
              DirectLineDesc.base, DirectLineDesc.direction] using ht) onlyCoord⟩
          rw [hopt]; rfl
        · intro hr
          have hopt : directEvalOpt l s.point (coeffs onlyCoord) = some (vals onlyCoord) := by
            cases h : directEvalOpt l s.point (coeffs onlyCoord) with
            | none => simp [h] at hr
            | some v =>
              have hv : v = vals onlyCoord := (extendedDirectScalarEquiv P).injective (by simpa [h] using hr)
              subst hv; rfl
          have hev := (directEvalOpt_eq_some_iff l s.point _ _).1 hopt
          simp only [directLdWinPredicate, validDirectLdAnswer, Bool.and_self, ↓reduceIte,
            decide_eq_true_eq]
          intro t ht i; rw [eq_onlyCoord i]
          exact hev.2 t (by simpa [l, directDLineDescOf, directLdMap, DirectLineDesc.base,
            DirectLineDesc.direction] using ht)

private lemma rejectedMass_eq_event_of_valid_iff (lines : ExtendedLinesWitness S points δL)
    (qA qB : DirectLdQuestion P.extendedDirectLd)
    (Pev : DirectLdAnswer P.extendedDirectLd → DirectLdAnswer P.extendedDirectLd → Prop)
    [DecidableRel Pev]
    (hiff : ∀ aA aB, validDirectLdAnswer qA.1 aA = true → validDirectLdAnswer qB.1 aB = true →
      (directLdWinPredicate P.extendedDirectLd qA qB aA aB = true ↔ ¬ Pev aA aB)) :
    directRejectedMass P.extendedDirectLd (strategy lines) qA qB =
      outcomeEventWeight (strategy lines) qA qB Pev := by
  classical
  refine Finset.sum_congr rfl fun aA _ => Finset.sum_congr rfl fun aB _ => ?_
  by_cases hvA : validDirectLdAnswer qA.1 aA = true
  · by_cases hvB : validDirectLdAnswer qB.1 aB = true
    · by_cases hw : directLdWinPredicate P.extendedDirectLd qA qB aA aB = true
      · have hnp := (hiff aA aB hvA hvB).1 hw; simp [hw, hnp]
      · have hp : Pev aA aB := by_contra fun hnp => hw ((hiff aA aB hvA hvB).2 hnp)
        simp [hw, hp]
    · rw [outcomeWeight_eq_zero_of_invalid lines qA qB aA aB
        (Or.inr (Bool.eq_false_of_not_eq_true hvB))]; simp
  · rw [outcomeWeight_eq_zero_of_invalid lines qA qB aA aB
      (Or.inl (Bool.eq_false_of_not_eq_true hvA))]; simp

private lemma mixed_rejectedMass_eq (lines : ExtendedLinesWitness S points δL)
    (diag rev : Bool) (s : DirectLdSpace P.extendedDirectLd) :
    let qL := (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)
    let qP := (.point, directLdMap P.extendedDirectLd .point s)
    directRejectedMass P.extendedDirectLd (strategy lines)
        (if rev then qP else qL) (if rev then qL else qP) =
      outcomeEventWeight (strategy lines) (if rev then qP else qL) (if rev then qL else qP)
        (fun a b => (if rev then pointGameRead a else lineGameRead P diag s a) ≠
          (if rev then lineGameRead P diag s b else pointGameRead b)) := by
  intro qL qP
  refine rejectedMass_eq_event_of_valid_iff lines _ _ _ fun a b ha hb => ?_
  cases rev
  · simpa only [Bool.false_eq_true, ↓reduceIte, not_not] using line_point_win_iff diag s a b ha hb
  · have hswap : directLdWinPredicate P.extendedDirectLd qP qL a b =
        directLdWinPredicate P.extendedDirectLd qL qP b a := by
      cases diag <;> cases a <;> cases b <;> rfl
    simp only [↓reduceIte, not_not, hswap]
    exact (line_point_win_iff diag s b a hb ha).trans eq_comm

private lemma mixed_completed_defect_eq_read (lines : ExtendedLinesWitness S points δL)
    (diag rev : Bool) :
    completedLinePointDefect lines (if rev then .BB' else .AA') (if rev then .AB'' else .BA'')
        (linePointDistOf P diag) =
      consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
        (fun s a => heteroKron
          (((answerMeasurement lines .alice
            (if rev then (.point, directLdMap P.extendedDirectLd .point s)
             else (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s))).postprocess
            (if rev then pointGameRead else lineGameRead P diag s)).effect a) 1)
        (fun s a => heteroKron 1
          (((answerMeasurement lines .bob
            (if rev then (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)
             else (.point, directLdMap P.extendedDirectLd .point s))).postprocess
            (if rev then lineGameRead P diag s else pointGameRead)).effect a))
        (pairState S) := by
  have hdist : linePointDistOf P diag =
      (uniformDistribution (DirectLdSpace P.extendedDirectLd)).map
        (fun s => (lineDescOf P diag s, s.point)) := by
    cases diag <;> rfl
  let L := fun (side : PlayerSide) (s : DirectLdSpace P.extendedDirectLd) =>
    (lines.Qline side (lineDescOf P diag s)).postprocess
      (fun c => (directEvalOpt (lineDescOf P diag s) s.point c).map (extendedDirectScalarEquiv P))
  let Q := fun (side : PlayerSide) (s : DirectLdSpace P.extendedDirectLd) =>
    (points.Q side (projX (directPointToPauli P s.point))
      (projZ (directPointToPauli P s.point))).postprocess fun v =>
        some (directPointToPauli P s.point (alphaVar P.m) * v.1 +
          directPointToPauli P s.point (betaVar P.m) * v.2)
  cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : completedLinePointDefect lines .AA' .BA'' (linePointDistOf P diag) =
        consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
          (fun s a => S.place .AA' ((L .alice s).effect a))
          (fun s a => S.place .BA'' ((Q .bob s).effect a)) S.psiHat := by
      unfold completedLinePointDefect consistencyDefect
      rw [hdist, Distribution.avgOver_map]
    rw [h0, (placed_consistency_pairState S _ (L .alice) (Q .bob)).1]
    apply consistencyDefect_congr
    · intro s a; rw [line_read_effect]
    · intro s a; rw [point_read_effect]
  · simp only [↓reduceIte]
    have h0 : completedLinePointDefect lines .BB' .AB'' (linePointDistOf P diag) =
        consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
          (fun s a => S.place .BB' ((L .bob s).effect a))
          (fun s a => S.place .AB'' ((Q .alice s).effect a)) S.psiHat := by
      unfold completedLinePointDefect consistencyDefect
      rw [hdist, Distribution.avgOver_map]
    rw [h0, (placed_consistency_pairState S _ (Q .alice) (L .bob)).2]
    apply consistencyDefect_congr
    · intro s a; rw [point_read_effect]
    · intro s a; rw [line_read_effect]

private lemma mixed_rejection_eq_completed (lines : ExtendedLinesWitness S points δL)
    (diag rev : Bool) :
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
        (if rev then (.point, lineType diag) else (lineType diag, .point)) =
      completedLinePointDefect lines (if rev then .BB' else .AA') (if rev then .AB'' else .BA'')
        (linePointDistOf P diag) := by
  have hcd := mixed_completed_defect_eq_read lines diag rev
  cases rev <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcd ⊢
  · have h1 : directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
        (lineType diag, .point) =
        avgOver (uniformDistribution (DirectLdSpace P.extendedDirectLd)) (fun s =>
          outcomeEventWeight (strategy lines)
            (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)
            (.point, directLdMap P.extendedDirectLd .point s)
            (fun a b => lineGameRead P diag s a ≠ pointGameRead b)) := by
      rw [directLdBranchRejectionProbability_eq_avgOver]
      exact avgOver_congr _ _ _ fun s => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using mixed_rejectedMass_eq lines diag false s
    have h2 := (WinImplications.consistencyDefect_postprocess_eq_mismatch
      (uniformDistribution (DirectLdSpace P.extendedDirectLd)) (strategy lines)
      (fun s => (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s))
      (fun s => (.point, directLdMap P.extendedDirectLd .point s))
      (lineGameRead P diag) (fun _ => pointGameRead)).symm
    exact h1.trans (h2.trans hcd.symm)
  · have h1 : directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
        (.point, lineType diag) =
        avgOver (uniformDistribution (DirectLdSpace P.extendedDirectLd)) (fun s =>
          outcomeEventWeight (strategy lines)
            (.point, directLdMap P.extendedDirectLd .point s)
            (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)
            (fun a b => pointGameRead a ≠ lineGameRead P diag s b)) := by
      rw [directLdBranchRejectionProbability_eq_avgOver]
      exact avgOver_congr _ _ _ fun s => by
        simpa only [↓reduceIte] using mixed_rejectedMass_eq lines diag true s
    have h2 := (WinImplications.consistencyDefect_postprocess_eq_mismatch
      (uniformDistribution (DirectLdSpace P.extendedDirectLd)) (strategy lines)
      (fun s => (.point, directLdMap P.extendedDirectLd .point s))
      (fun s => (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s))
      (fun _ => pointGameRead) (lineGameRead P diag)).symm
    exact h1.trans (h2.trans hcd.symm)

private lemma completed_sums_le (lines : ExtendedLinesWitness S points δL) (rev : Bool) :
    completedLinePointDefect lines (if rev then .BB' else .AA') (if rev then .AB'' else .BA'')
        (linePointDistOf P false) +
      completedLinePointDefect lines (if rev then .BB' else .AA') (if rev then .AB'' else .BA'')
        (linePointDistOf P true) ≤ 2 * δL := by
  have hhalf : ∀ p1 p2, completedLinePointDefect lines p1 p2 (directLinePointDist P.extendedDirectLd) =
      (completedLinePointDefect lines p1 p2 (directALinePointDist P.extendedDirectLd) +
        completedLinePointDefect lines p1 p2 (directDLinePointDist P.extendedDirectLd)) / 2 := by
    intro p1 p2; unfold completedLinePointDefect consistencyDefect
    rw [directLinePointDist, WinImplications.avgOver_mix]; ring
  cases rev
  · have h : completedLinePointDefect lines .AA' .BA'' (directLinePointDist P.extendedDirectLd) ≤ δL :=
      lines.consistent_alice
    rw [hhalf] at h; dsimp [linePointDistOf]; linarith
  · have h : completedLinePointDefect lines .BB' .AB'' (directLinePointDist P.extendedDirectLd) ≤ δL :=
      lines.consistent_bob
    rw [hhalf] at h; dsimp [linePointDistOf]; linarith

private lemma mixed_rejection_le_two_mul (lines : ExtendedLinesWitness S points δL)
    (diag rev : Bool) :
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
        (if rev then (.point, lineType diag) else (lineType diag, .point)) ≤ 2 * δL := by
  have hsum := completed_sums_le lines rev
  rw [← mixed_rejection_eq_completed lines false rev,
    ← mixed_rejection_eq_completed lines true rev] at hsum
  have h0 := directLdBranchRejectionProbability_nonneg P.extendedDirectLd (strategy lines)
    (if rev then (.point, lineType (!diag)) else (lineType (!diag), .point))
  cases diag <;> simp only [Bool.not_false, Bool.not_true] at h0 <;> linarith

private lemma point_read_defect_eq_rejection (lines : ExtendedLinesWitness S points δL) :
    consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
      (fun s a => heteroKron (((answerMeasurement lines .alice
        (.point, directLdMap P.extendedDirectLd .point s)).postprocess pointGameRead).effect a) 1)
      (fun s a => heteroKron 1 (((answerMeasurement lines .bob
        (.point, directLdMap P.extendedDirectLd .point s)).postprocess pointGameRead).effect a))
      (pairState S) =
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .point) := by
  have hm := WinImplications.consistencyDefect_postprocess_eq_mismatch
    (uniformDistribution (DirectLdSpace P.extendedDirectLd)) (strategy lines)
    (fun s => (.point, directLdMap P.extendedDirectLd .point s))
    (fun s => (.point, directLdMap P.extendedDirectLd .point s))
    (fun _ => pointGameRead) (fun _ => pointGameRead)
  refine hm.trans ?_
  rw [directLdBranchRejectionProbability_eq_avgOver]
  refine avgOver_congr _ _ _ fun s => (rejectedMass_eq_event_of_valid_iff lines _ _ _ fun a b ha hb => ?_).symm
  cases a <;> cases b <;> try simp [validDirectLdAnswer] at ha hb
  simp only [directLdWinPredicate, validDirectLdAnswer, Bool.and_self, ↓reduceIte,
    decide_eq_true_eq, pointGameRead, Option.some.injEq, not_not]
  exact ⟨fun h => by rw [h], fun h => funext fun i => by
    rw [eq_onlyCoord i]; exact (extendedDirectScalarEquiv P).injective h⟩

private lemma point_point_rejection_le (lines : ExtendedLinesWitness S points δL) :
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .point) ≤ δQ := by
  rw [← point_read_defect_eq_rejection lines]
  let Qpost := fun (side : PlayerSide) (q : ExtendedPointQuestion P) =>
    (points.Q side q.1.1 q.1.2).postprocess fun v => some (q.2.1 * v.1 + q.2.2 * v.2)
  have h1 : consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
      (fun s a => heteroKron (((answerMeasurement lines .alice
        (.point, directLdMap P.extendedDirectLd .point s)).postprocess pointGameRead).effect a) 1)
      (fun s a => heteroKron 1 (((answerMeasurement lines .bob
        (.point, directLdMap P.extendedDirectLd .point s)).postprocess pointGameRead).effect a))
      (pairState S) =
      consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
        (fun q a => heteroKron ((Qpost .alice q).effect a) 1)
        (fun q a => heteroKron 1 ((Qpost .bob q).effect a)) (pairState S) := by
    have heq1 : consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
        (fun s a => heteroKron (((answerMeasurement lines .alice
          (.point, directLdMap P.extendedDirectLd .point s)).postprocess pointGameRead).effect a) 1)
        (fun s a => heteroKron 1 (((answerMeasurement lines .bob
          (.point, directLdMap P.extendedDirectLd .point s)).postprocess pointGameRead).effect a))
        (pairState S) =
        consistencyDefect (uniformDistribution (DirectLdSpace P.extendedDirectLd))
          (fun s a => heteroKron ((Qpost .alice (directPointExtendedQuestionEquiv P s.point)).effect a) 1)
          (fun s a => heteroKron 1 ((Qpost .bob (directPointExtendedQuestionEquiv P s.point)).effect a))
          (pairState S) := by
      apply consistencyDefect_congr
      · intro s a; rw [point_read_effect, directPointExtendedQuestionEquiv_apply]
      · intro s a; rw [point_read_effect, directPointExtendedQuestionEquiv_apply]
    rw [heq1, ← consistencyDefect_uniform_question_equiv (directPointExtendedQuestionEquiv P)]
    let f : (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) → ℝ := fun pt =>
      ∑ a : Option (PauliScalar P), ∑ b : Option (PauliScalar P), if a = b then 0 else
        (inner ℂ (pairState S) ((EuclideanSpace.equiv _ ℂ).symm
          ((heteroKron ((Qpost .alice (directPointExtendedQuestionEquiv P pt)).effect a) 1 *
            heteroKron 1 ((Qpost .bob (directPointExtendedQuestionEquiv P pt)).effect b)).mulVec
              (pairState S)))).re
    exact avgOver_uniform_equiv_fst (directLdSpacePointEquiv P.extendedDirectLd) f
  have h2 : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
      (fun q a => heteroKron ((Qpost .alice q).effect a) 1)
      (fun q a => heteroKron 1 ((Qpost .bob q).effect a)) (pairState S) ≤
      consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
        (fun q v => heteroKron ((points.Q .alice q.1.1 q.1.2).effect v) 1)
        (fun q v => heteroKron 1 ((points.Q .bob q.1.1 q.1.2).effect v)) (pairState S) := by
    refine avgOver_mono _ _ _ fun q => ?_
    have h := consistencyDefect_postprocess_le (uniformDistribution Unit)
      (fun _ => points.Q .alice q.1.1 q.1.2) (fun _ => points.Q .bob q.1.1 q.1.2)
      (pairState S) (fun v => some (q.2.1 * v.1 + q.2.2 * v.2))
    unfold consistencyDefect at h; simpa only [avgOver_uniform_const] using h
  have h3 : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
      (fun q v => heteroKron ((points.Q .alice q.1.1 q.1.2).effect v) 1)
      (fun q v => heteroKron 1 ((points.Q .bob q.1.1 q.1.2).effect v)) (pairState S) =
      consistencyDefect (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
        (fun xz v => (S.placedMeasurement .AA' (points.Q .alice xz.1 xz.2)).effect v)
        (fun xz v => (S.placedMeasurement .BA'' (points.Q .bob xz.1 xz.2)).effect v) S.psiHat := by
    have hfst : consistencyDefect (uniformDistribution (ExtendedPointQuestion P))
        (fun q v => heteroKron ((points.Q .alice q.1.1 q.1.2).effect v) 1)
        (fun q v => heteroKron 1 ((points.Q .bob q.1.1 q.1.2).effect v)) (pairState S) =
        consistencyDefect (uniformDistribution ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)))
          (fun xz v => heteroKron ((points.Q .alice xz.1 xz.2).effect v) 1)
          (fun xz v => heteroKron 1 ((points.Q .bob xz.1 xz.2).effect v)) (pairState S) := by
      let f : ((Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P)) → ℝ := fun xz =>
        ∑ a : PauliScalar P × PauliScalar P, ∑ b : PauliScalar P × PauliScalar P, if a = b then 0 else
          (inner ℂ (pairState S) ((EuclideanSpace.equiv _ ℂ).symm
            ((heteroKron ((points.Q .alice xz.1 xz.2).effect a) 1 *
              heteroKron 1 ((points.Q .bob xz.1 xz.2).effect b)).mulVec (pairState S)))).re
      exact avgOver_uniform_fst f
    rw [hfst, ← (placed_consistency_pairState S _
      (fun xz : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) => points.Q .alice xz.1 xz.2)
      (fun xz : (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) => points.Q .bob xz.1 xz.2)).1]
    rfl
  refine (h1.trans_le h2).trans (h3.trans_le ?_)
  exact (consistencyDefect_le_opFamilyDistSq_of_projective _ _ _ _
    (fun xz => S.placedMeasurement_isProjective .AA' _ (points.projective .alice _ _))
    (fun xz => S.placedMeasurement_isProjective .BA'' _ (points.projective .bob _ _))).trans
    (points.self_consistent .AA' .BA'' trivial)

private lemma eval_ne_imp_opt_ne_or_none {D : DirectLdParams} {deg : ℕ}
    (l : DirectLineDesc D) (cA cB : DirectDegPoly D deg) (t : DirectScalarQ D)
    (hne : evalCoefficient cA t ≠ evalCoefficient cB t) :
    directEvalOpt l (l.base + t • l.direction) cA ≠ directEvalOpt l (l.base + t • l.direction) cB ∨
      directEvalOpt l (l.base + t • l.direction) cA = none ∨
      directEvalOpt l (l.base + t • l.direction) cB = none := by
  cases hA : directEvalOpt l (l.base + t • l.direction) cA with
  | none => exact Or.inr (Or.inl rfl)
  | some vA =>
    cases hB : directEvalOpt l (l.base + t • l.direction) cB with
    | none => exact Or.inr (Or.inr rfl)
    | some vB =>
      refine Or.inl fun h => hne ?_
      exact (((directEvalOpt_eq_some_iff _ _ _ _).1 hA).2 t rfl).trans
        ((Option.some.inj h).trans (((directEvalOpt_eq_some_iff _ _ _ _).1 hB).2 t rfl).symm)

private lemma parameterEvalDefect_le_completed_add_none {G : Game} {D : DirectLdParams} {deg : ℕ}
    (St : Strategy G) (qA : G.QuestionA) (qB : G.QuestionB)
    (rA : G.AnswerA → DirectDegPoly D deg) (rB : G.AnswerB → DirectDegPoly D deg)
    (l : DirectLineDesc D) (t : DirectScalarQ D) :
    outcomeEventWeight St qA qB (fun a b => evalCoefficient (rA a) t ≠ evalCoefficient (rB b) t) ≤
      outcomeEventWeight St qA qB (fun a b =>
        directEvalOpt l (l.base + t • l.direction) (rA a) ≠
          directEvalOpt l (l.base + t • l.direction) (rB b)) +
      aliceEventWeight St qA (fun a => directEvalOpt l (l.base + t • l.direction) (rA a) = none) +
      bobEventWeight St qB (fun b => directEvalOpt l (l.base + t • l.direction) (rB b) = none) := by
  classical
  rw [← outcome_event_weight_left_eq St qA qB, ← outcome_event_weight_right_eq St qA qB]
  unfold outcomeEventWeight
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hw := outcomeWeight_nonneg St qA qB a b
  by_cases hp : evalCoefficient (rA a) t ≠ evalCoefficient (rB b) t
  · rcases eval_ne_imp_opt_ne_or_none l (rA a) (rB b) t hp with h | h | h <;>
      simp [hp, h] <;> split_ifs <;> linarith
  · simp [hp]; split_ifs <;> linarith

private lemma sameLine_rejection_le (lines : ExtendedLinesWitness S points δL) (diag : Bool) :
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
        (lineType diag, lineType diag) ≤
      6 * δL + 2 * Real.sqrt (δQ + 2 * δL) +
        (lineDeg P diag : ℝ) / (P.extendedDirectLd.q : ℝ) := by
  classical
  let qL : DirectLdSpace P.extendedDirectLd → DirectLdQuestion P.extendedDirectLd :=
    fun s => (lineType diag, directLdMap P.extendedDirectLd (lineType diag) s)
  let qP : DirectLdSpace P.extendedDirectLd → DirectLdQuestion P.extendedDirectLd :=
    fun s => (.point, directLdMap P.extendedDirectLd .point s)
  let μ := uniformDistribution (DirectLdSpace P.extendedDirectLd)
  -- Step 1: same-line rejection = coefficient-answer consistency ≤ evaluated coefficient defect + deg/q
  have h1 : directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
      (lineType diag, lineType diag) ≤
      avgOver (linePointDistOf P diag) (fun s =>
        avgOver (uniformDistribution (DirectScalarQ P.extendedDirectLd)) (fun t =>
          outcomeEventWeight (strategy lines) (lineQuestion P diag s.1) (lineQuestion P diag s.1)
            (fun a b => evalCoefficient (lineCoeffs P diag a) t ≠
              evalCoefficient (lineCoeffs P diag b) t))) +
        (lineDeg P diag : ℝ) / (P.extendedDirectLd.q : ℝ) := by
    have hrej : directLdBranchRejectionProbability P.extendedDirectLd (strategy lines)
        (lineType diag, lineType diag) =
        consistencyDefect ((linePointDistOf P diag).map Prod.fst)
          (fun l a => heteroKron
            (((lines.Qline .alice l).postprocess (fun c => lineWrap P diag (lineRead P diag c))).effect a) 1)
          (fun l a => heteroKron 1
            (((lines.Qline .bob l).postprocess (fun c => lineWrap P diag (lineRead P diag c))).effect a))
          (pairState S) := by
      have hdist : (linePointDistOf P diag).map Prod.fst =
          μ.map (lineDescOf P diag) := by
        cases diag <;> simp only [linePointDistOf, directALinePointDist,
          directDLinePointDist, Distribution.map_map, lineDescOf, μ, Bool.false_eq_true, ↓reduceIte] <;> rfl
      have hmid : avgOver μ (fun s => outcomeEventWeight (strategy lines) (qL s) (qL s) (· ≠ ·)) =
          consistencyDefect μ
            (fun s a => heteroKron (((strategy lines).A (qL s)).effect a) 1)
            (fun s a => heteroKron 1 (((strategy lines).B (qL s)).effect a)) (strategy lines).ψ := by
        unfold outcomeEventWeight consistencyDefect
        refine avgOver_congr _ _ _ fun s => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => ?_
        by_cases heq : a = b
        · simp [heq]
        · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [DistanceCalculus.consistency_term_eq_stateQForm,
            DistanceCalculus.placed_product_stateQForm_eq]
          rfl
      rw [directLdBranchRejectionProbability_eq_avgOver,
        avgOver_congr _ _ _ fun s => rejectedMass_eq_event_of_valid_iff lines (qL s) (qL s)
          (fun a b => a ≠ b) fun a b ha hb => by
            cases diag <;> cases a <;> cases b <;>
              simp_all [qL, lineType, directLdWinPredicate, validDirectLdAnswer],
        hmid]
      unfold consistencyDefect
      rw [hdist, Distribution.avgOver_map]
      exact avgOver_congr _ _ _ fun s => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by
          dsimp only [strategy]
          rw [line_answer_effect lines .alice diag s, line_answer_effect lines .bob diag s]; rfl
    have hpost : consistencyDefect ((linePointDistOf P diag).map Prod.fst)
        (fun l a => heteroKron
          (((lines.Qline .alice l).postprocess (fun c => lineWrap P diag (lineRead P diag c))).effect a) 1)
        (fun l a => heteroKron 1
          (((lines.Qline .bob l).postprocess (fun c => lineWrap P diag (lineRead P diag c))).effect a))
        (pairState S) ≤
        consistencyDefect ((linePointDistOf P diag).map Prod.fst)
          (fun l c => heteroKron (((lines.Qline .alice l).postprocess (lineRead P diag)).effect c) 1)
          (fun l c => heteroKron 1 (((lines.Qline .bob l).postprocess (lineRead P diag)).effect c))
          (pairState S) := by
      have h := consistencyDefect_postprocess_le ((linePointDistOf P diag).map Prod.fst)
        (fun l => (lines.Qline .alice l).postprocess (lineRead P diag))
        (fun l => (lines.Qline .bob l).postprocess (lineRead P diag))
        (pairState S) (lineWrap P diag)
      refine le_trans (le_of_eq ?_) h
      apply consistencyDefect_congr
      · intro l a; rw [Measurement.postprocess_comp]
      · intro l a; rw [Measurement.postprocess_comp]
    have hprob : ((linePointDistOf P diag).map Prod.fst).IsProbability := by
      cases diag
      · exact (directALinePointDist_isProbability P.extendedDirectLd).map _
      · exact (directDLinePointDist_isProbability P.extendedDirectLd).map _
    have hcoll := consistencyDefect_directCoefficients_le_evaluated_add P.extendedDirectLd
      (lineDeg P diag) ((linePointDistOf P diag).map Prod.fst)
      (fun l => (lines.Qline .alice l).postprocess (lineRead P diag))
      (fun l => (lines.Qline .bob l).postprocess (lineRead P diag))
      (pairState S) hprob (pairState_norm S)
    have htrans : consistencyDefect
        (Distribution.prod ((linePointDistOf P diag).map Prod.fst)
          (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
        (fun x v => heteroKron ((((lines.Qline .alice x.1).postprocess (lineRead P diag)).postprocess
          (fun c => evalCoefficient c x.2)).effect v) 1)
        (fun x v => heteroKron 1 ((((lines.Qline .bob x.1).postprocess (lineRead P diag)).postprocess
          (fun c => evalCoefficient c x.2)).effect v)) (pairState S) =
        avgOver (linePointDistOf P diag) (fun s =>
          avgOver (uniformDistribution (DirectScalarQ P.extendedDirectLd)) (fun t =>
            outcomeEventWeight (strategy lines) (lineQuestion P diag s.1) (lineQuestion P diag s.1)
              (fun a b => evalCoefficient (lineCoeffs P diag a) t ≠
                evalCoefficient (lineCoeffs P diag b) t))) := by
      have heff (side : PlayerSide) (s : DirectLdSpace P.extendedDirectLd) (t v : DirectScalarQ P.extendedDirectLd) :
          (((lines.Qline side (lineDescOf P diag s)).postprocess (lineRead P diag)).postprocess
            (fun c => evalCoefficient c t)).effect v =
          ((answerMeasurement lines side (qL s)).postprocess
            (fun a => evalCoefficient (lineCoeffs P diag a) t)).effect v := by
        rw [line_answer_effect, Measurement.postprocess_comp, Measurement.postprocess_comp]
        cases diag <;> rfl
      have hdist : linePointDistOf P diag = μ.map (fun s => (lineDescOf P diag s, s.point)) := by
        cases diag <;> rfl
      have hq : ∀ s, lineQuestion P diag (lineDescOf P diag s) = qL s := fun s => by cases diag <;> rfl
      have hlhs : consistencyDefect
          (Distribution.prod ((linePointDistOf P diag).map Prod.fst)
            (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
          (fun x v => heteroKron ((((lines.Qline .alice x.1).postprocess (lineRead P diag)).postprocess
            (fun c => evalCoefficient c x.2)).effect v) 1)
          (fun x v => heteroKron 1 ((((lines.Qline .bob x.1).postprocess (lineRead P diag)).postprocess
            (fun c => evalCoefficient c x.2)).effect v)) (pairState S) =
          consistencyDefect (Distribution.prod μ (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
            (fun x v => heteroKron (((answerMeasurement lines .alice (qL x.1)).postprocess
              (fun a => evalCoefficient (lineCoeffs P diag a) x.2)).effect v) 1)
            (fun x v => heteroKron 1 (((answerMeasurement lines .bob (qL x.1)).postprocess
              (fun a => evalCoefficient (lineCoeffs P diag a) x.2)).effect v)) (pairState S) := by
        unfold consistencyDefect
        simp only [SandwichProduct.avgOver_distribution_prod, hdist, Distribution.map_map,
          Distribution.avgOver_map]
        exact avgOver_congr _ _ _ fun s => avgOver_congr _ _ _ fun t =>
          Finset.sum_congr rfl fun vA _ => Finset.sum_congr rfl fun vB _ => by
            rw [heff .alice s t vA, heff .bob s t vB]
      have hmis := WinImplications.consistencyDefect_postprocess_eq_mismatch
        (Distribution.prod μ (uniformDistribution (DirectScalarQ P.extendedDirectLd)))
        (strategy lines) (fun x => qL x.1) (fun x => qL x.1)
        (fun x a => evalCoefficient (lineCoeffs P diag a) x.2)
        (fun x b => evalCoefficient (lineCoeffs P diag b) x.2)
      refine hlhs.trans (hmis.trans ?_)
      rw [SandwichProduct.avgOver_distribution_prod, hdist, Distribution.avgOver_map]
      exact avgOver_congr _ _ _ fun s => avgOver_congr _ _ _ fun t => by simp only [hq]
    rw [hrej, ← htrans]; exact hpost.trans hcoll
  -- Step 2: Resampling + parameter/completed comparison
  let sameLineDefect := consistencyDefect μ
    (fun s a => heteroKron (((answerMeasurement lines .alice (qL s)).postprocess (lineGameRead P diag s)).effect a) 1)
    (fun s a => heteroKron 1 (((answerMeasurement lines .bob (qL s)).postprocess (lineGameRead P diag s)).effect a))
    (pairState S)
  let noneA := avgOver μ fun s => aliceEventWeight (strategy lines) (qL s) (fun a => lineGameRead P diag s a = none)
  let noneB := avgOver μ fun s => bobEventWeight (strategy lines) (qL s) (fun b => lineGameRead P diag s b = none)
  have h2 : avgOver (linePointDistOf P diag) (fun s =>
        avgOver (uniformDistribution (DirectScalarQ P.extendedDirectLd)) (fun t =>
          outcomeEventWeight (strategy lines) (lineQuestion P diag s.1) (lineQuestion P diag s.1)
            (fun a b => evalCoefficient (lineCoeffs P diag a) t ≠
              evalCoefficient (lineCoeffs P diag b) t))) ≤
      sameLineDefect + noneA + noneB := by
    let F : DirectLineDesc P.extendedDirectLd × (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd) → ℝ :=
      fun s =>
        outcomeEventWeight (strategy lines) (lineQuestion P diag s.1) (lineQuestion P diag s.1)
          (fun a b => directEvalOpt s.1 s.2 (lineCoeffs P diag a) ≠ directEvalOpt s.1 s.2 (lineCoeffs P diag b)) +
        aliceEventWeight (strategy lines) (lineQuestion P diag s.1)
          (fun a => directEvalOpt s.1 s.2 (lineCoeffs P diag a) = none) +
        bobEventWeight (strategy lines) (lineQuestion P diag s.1)
          (fun b => directEvalOpt s.1 s.2 (lineCoeffs P diag b) = none)
    have hres : avgOver (linePointDistOf P diag) (fun s =>
        avgOver (uniformDistribution (DirectScalarQ P.extendedDirectLd)) (fun t =>
          F (s.1, s.1.base + t • s.1.direction))) = avgOver (linePointDistOf P diag) F := by
      cases diag
      · simpa only [linePointDistOf, Bool.false_eq_true, ↓reduceIte, Distribution.avgOver_map] using
          avgOver_directALinePointDist_resample P.extendedDirectLd F
      · simpa only [linePointDistOf, ↓reduceIte, Distribution.avgOver_map] using
          avgOver_directDLinePointDist_resample P.extendedDirectLd F
    have hle : avgOver (linePointDistOf P diag) (fun s =>
        avgOver (uniformDistribution (DirectScalarQ P.extendedDirectLd)) (fun t =>
          outcomeEventWeight (strategy lines) (lineQuestion P diag s.1) (lineQuestion P diag s.1)
            (fun a b => evalCoefficient (lineCoeffs P diag a) t ≠
              evalCoefficient (lineCoeffs P diag b) t))) ≤
        avgOver (linePointDistOf P diag) F := by
      rw [← hres]
      exact avgOver_mono _ _ _ fun s => avgOver_mono _ _ _ fun t =>
        parameterEvalDefect_le_completed_add_none (strategy lines) _ _ _ _ s.1 t
    refine hle.trans_eq ?_
    have hdist : linePointDistOf P diag = μ.map (fun s => (lineDescOf P diag s, s.point)) := by
      cases diag <;> rfl
    have hq : ∀ s, lineQuestion P diag (lineDescOf P diag s) = qL s := fun s => by cases diag <;> rfl
    have hm1 (s : DirectLdSpace P.extendedDirectLd) :
        outcomeEventWeight (strategy lines) (qL s) (qL s)
          (fun a b => directEvalOpt (lineDescOf P diag s) s.point (lineCoeffs P diag a) ≠
            directEvalOpt (lineDescOf P diag s) s.point (lineCoeffs P diag b)) =
        outcomeEventWeight (strategy lines) (qL s) (qL s)
          (fun a b => lineGameRead P diag s a ≠ lineGameRead P diag s b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hv : validDirectLdAnswer (lineType diag) a = false ∨
          validDirectLdAnswer (lineType diag) b = false
      · rw [outcomeWeight_eq_zero_of_invalid lines (qL s) (qL s) a b hv]; simp
      · push Not at hv
        have ha : validDirectLdAnswer (lineType diag) a = true := Bool.eq_true_of_not_eq_false hv.1
        have hb : validDirectLdAnswer (lineType diag) b = true := Bool.eq_true_of_not_eq_false hv.2
        simp only [lineGameRead, ha, hb, ↓reduceIte, ne_eq,
          (Option.map_injective (extendedDirectScalarEquiv P).injective).eq_iff]
    have hm2 (s : DirectLdSpace P.extendedDirectLd) :
        aliceEventWeight (strategy lines) (qL s)
          (fun a => directEvalOpt (lineDescOf P diag s) s.point (lineCoeffs P diag a) = none) =
        aliceEventWeight (strategy lines) (qL s) (fun a => lineGameRead P diag s a = none) := by
      rw [← outcome_event_weight_left_eq (strategy lines) (qL s) (qL s),
        ← outcome_event_weight_left_eq (strategy lines) (qL s) (qL s)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : validDirectLdAnswer (lineType diag) a = false
      · rw [outcomeWeight_eq_zero_of_invalid lines (qL s) (qL s) a b (Or.inl ha)]; simp
      · simp [lineGameRead, Bool.eq_true_of_not_eq_false ha]
    have hm3 (s : DirectLdSpace P.extendedDirectLd) :
        bobEventWeight (strategy lines) (qL s)
          (fun b => directEvalOpt (lineDescOf P diag s) s.point (lineCoeffs P diag b) = none) =
        bobEventWeight (strategy lines) (qL s) (fun b => lineGameRead P diag s b = none) := by
      rw [← outcome_event_weight_right_eq (strategy lines) (qL s) (qL s),
        ← outcome_event_weight_right_eq (strategy lines) (qL s) (qL s)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : validDirectLdAnswer (lineType diag) b = false
      · rw [outcomeWeight_eq_zero_of_invalid lines (qL s) (qL s) a b (Or.inr hb)]; simp
      · simp [lineGameRead, Bool.eq_true_of_not_eq_false hb]
    simp only [hdist, Distribution.avgOver_map, F, hq, hm1, hm2, hm3, avgOver_add]
    congr 2
    exact (WinImplications.consistencyDefect_postprocess_eq_mismatch μ (strategy lines) qL qL
      (lineGameRead P diag) (lineGameRead P diag)).symm
  -- Step 3: Triangle bound on sameLineDefect
  have htri : sameLineDefect ≤ 2 * δL + 2 * Real.sqrt (δQ + 2 * δL) := by
    let A := fun s => DistanceCalculus.leftPlacedMeasurement (ιB := S.ExpandedLocalSpace .bob)
      ((answerMeasurement lines .alice (qL s)).postprocess (lineGameRead P diag s))
    let B := fun s => DistanceCalculus.rightPlacedMeasurement (ιA := S.ExpandedLocalSpace .alice)
      ((answerMeasurement lines .bob (qP s)).postprocess pointGameRead)
    let C := fun s => DistanceCalculus.leftPlacedMeasurement (ιB := S.ExpandedLocalSpace .bob)
      ((answerMeasurement lines .alice (qP s)).postprocess pointGameRead)
    let D := fun s => DistanceCalculus.rightPlacedMeasurement (ιA := S.ExpandedLocalSpace .alice)
      ((answerMeasurement lines .bob (qL s)).postprocess (lineGameRead P diag s))
    have hAB : consistencyDefect μ (fun s a => (A s).effect a) (fun s a => (B s).effect a)
        (pairState S) ≤ 2 * δL := by
      have hcd := mixed_completed_defect_eq_read lines diag false
      have hmr := mixed_rejection_eq_completed lines diag false
      have hle := mixed_rejection_le_two_mul lines diag false
      simp only [Bool.false_eq_true, ↓reduceIte] at hcd hmr hle
      exact (hcd.symm.trans hmr.symm).trans_le hle
    have hCB : consistencyDefect μ (fun s a => (C s).effect a) (fun s a => (B s).effect a)
        (pairState S) ≤ δQ :=
      (point_read_defect_eq_rejection lines).trans_le (point_point_rejection_le lines)
    have hCD : consistencyDefect μ (fun s a => (C s).effect a) (fun s a => (D s).effect a)
        (pairState S) ≤ 2 * δL := by
      have hcd := mixed_completed_defect_eq_read lines diag true
      have hmr := mixed_rejection_eq_completed lines diag true
      have hle := mixed_rejection_le_two_mul lines diag true
      simp only [↓reduceIte] at hcd hmr hle
      exact (hcd.symm.trans hmr.symm).trans_le hle
    change consistencyDefect μ (fun s a => (A s).effect a) (fun s a => (D s).effect a) (pairState S) ≤ _
    exact consistencyDefect_trans_le μ A B C D (pairState S) (2 * δL) δQ (2 * δL)
      (uniformDistribution_isProbability _) (pairState_norm S) hAB hCB hCD
  -- Step 4: Bound noneA and noneB by mixed rejections ≤ 2 * δL
  have hpnone : ∀ a : DirectLdAnswer P.extendedDirectLd,
      pointGameRead a = none ↔ validDirectLdAnswer (D := P.extendedDirectLd) .point a = false := by
    intro a; cases a <;> simp [pointGameRead, validDirectLdAnswer]
  have hnoneA : noneA ≤ 2 * δL := by
    have hmr := mixed_rejection_le_two_mul lines diag false
    simp only [Bool.false_eq_true, ↓reduceIte] at hmr
    refine le_trans ?_ hmr
    rw [directLdBranchRejectionProbability_eq_avgOver]
    refine avgOver_mono _ _ _ fun s => ?_
    have hrm := mixed_rejectedMass_eq lines diag false s
    simp only [Bool.false_eq_true, ↓reduceIte] at hrm
    rw [← outcome_event_weight_left_eq (strategy lines) (qL s) (qP s), hrm]
    have heq : outcomeEventWeight (strategy lines) (qL s) (qP s) (fun a _ => lineGameRead P diag s a = none) =
        outcomeEventWeight (strategy lines) (qL s) (qP s)
          (fun a b => lineGameRead P diag s a = none ∧ pointGameRead b ≠ none) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : pointGameRead b = none
      · rw [outcomeWeight_eq_zero_of_invalid lines (qL s) (qP s) a b (Or.inr ((hpnone b).1 hb))]; simp
      · simp [hb]
    rw [heq]
    exact outcome_event_weight_mono _ _ _ _ _ fun a b h he => h.2 (he.symm.trans h.1)
  have hnoneB : noneB ≤ 2 * δL := by
    have hmr := mixed_rejection_le_two_mul lines diag true
    simp only [↓reduceIte] at hmr
    refine le_trans ?_ hmr
    rw [directLdBranchRejectionProbability_eq_avgOver]
    refine avgOver_mono _ _ _ fun s => ?_
    have hrm := mixed_rejectedMass_eq lines diag true s
    simp only [↓reduceIte] at hrm
    rw [← outcome_event_weight_right_eq (strategy lines) (qP s) (qL s), hrm]
    have heq : outcomeEventWeight (strategy lines) (qP s) (qL s) (fun _ b => lineGameRead P diag s b = none) =
        outcomeEventWeight (strategy lines) (qP s) (qL s)
          (fun a b => pointGameRead a ≠ none ∧ lineGameRead P diag s b = none) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : pointGameRead a = none
      · rw [outcomeWeight_eq_zero_of_invalid lines (qP s) (qL s) a b (Or.inl ((hpnone a).1 ha))]; simp
      · simp [ha]
    rw [heq]
    exact outcome_event_weight_mono _ _ _ _ _ fun a b h he => h.1 (he.trans h.2)
  linarith

private lemma strategy_value_eq (lines : ExtendedLinesWitness S points δL) :
    (strategy lines).value = 1 -
      (directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .point) +
        directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .aline) +
        directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .dline) +
        directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.aline, .point) +
        directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.aline, .aline) +
        directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.dline, .point) +
        directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.dline, .dline)) / 9 := by
  have hmixed : ∀ t : LdType × LdType, t = (.aline, .dline) ∨ t = (.dline, .aline) →
      directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) t = 0 := by
    intro t ht
    rw [directLdBranchRejectionProbability_eq_avgOver]
    refine (avgOver_congr _ _ _ fun s => ?_).trans (avgOver_zero _)
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases ha : validDirectLdAnswer t.1 a = false
    · rw [outcomeWeight_eq_zero_of_invalid lines _ _ _ _ (Or.inl ha)]; simp
    by_cases hb : validDirectLdAnswer t.2 b = false
    · rw [outcomeWeight_eq_zero_of_invalid lines _ _ _ _ (Or.inr hb)]; simp
    rcases ht with rfl | rfl <;> cases a <;> cases b <;>
      simp_all [validDirectLdAnswer, directLdWinPredicate]
  have hv := directLdRejectionProbability_eq_one_sub_value P.extendedDirectLd (strategy lines)
  rw [directLdRejectionProbability, avgOver_ldType_pair,
    hmixed _ (Or.inl rfl), hmixed _ (Or.inr rfl)] at hv
  linarith

/-- The supplied directly indexed strategy passes with error bounded by the
concrete polynomial envelope in `δQ + δL` and `m*d/q`. -/
theorem strategy_value_ge_directPassingErrorEnvelope
    (lines : ExtendedLinesWitness S points δL) :
    1 - directPassingErrorEnvelope (δQ + δL) ((P.m * P.d : ℝ) / (P.q : ℝ)) ≤
      (strategy lines).value := by
  let rej :=
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .point) +
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .aline) +
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .dline) +
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.aline, .point) +
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.aline, .aline) +
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.dline, .point) +
    directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.dline, .dline)
  have hmixed : directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.aline, .point) +
      directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.dline, .point) +
      directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .aline) +
      directLdBranchRejectionProbability P.extendedDirectLd (strategy lines) (.point, .dline) ≤ 4 * δL := by
    have h1 := completed_sums_le lines false
    have h2 := completed_sums_le lines true
    rw [← mixed_rejection_eq_completed lines false false, ← mixed_rejection_eq_completed lines true false] at h1
    rw [← mixed_rejection_eq_completed lines false true, ← mixed_rejection_eq_completed lines true true] at h2
    dsimp [lineType] at h1 h2; linarith
  have hpoint := point_point_rejection_le lines
  have haxis := sameLine_rejection_le lines false
  have hdiag := sameLine_rejection_le lines true
  dsimp [lineType, lineDeg] at haxis hdiag
  have hcoll : (P.d : ℝ) / (P.extendedDirectLd.q : ℝ) +
      ((P.extendedDirectLd.m * P.extendedDirectLd.d : ℕ) : ℝ) / (P.extendedDirectLd.q : ℝ) ≤
      5 * ((P.m * P.d : ℝ) / (P.q : ℝ)) := by
    calc _ = ((P.extendedDirectLd.d : ℝ) + (P.extendedDirectLd.m * P.extendedDirectLd.d : ℝ)) /
          (P.extendedDirectLd.q : ℝ) := by
          change (P.extendedDirectLd.d : ℝ) / _ + ((P.extendedDirectLd.m * P.extendedDirectLd.d : ℕ) : ℝ) / _ = _
          push_cast; ring
      _ ≤ _ := extendedDirectLd_coefficientCollisionLoss_le_five_mul P
  have hsum : rej ≤ δQ + 16 * δL + 4 * Real.sqrt (δQ + 2 * δL) +
      5 * ((P.m * P.d : ℝ) / (P.q : ℝ)) := by linarith
  have hcap : rej / 9 ≤ 1 := by
    have h := directLdRejectionProbability_le_one P.extendedDirectLd (strategy lines)
    rw [directLdRejectionProbability_eq_one_sub_value, strategy_value_eq lines] at h
    change rej / 9 ≤ 1; linarith
  have henv := seven_branch_capped_error_le_directPassingErrorEnvelope δQ δL
    ((P.m * P.d : ℝ) / (P.q : ℝ)) points.delta_nonneg lines.delta_nonneg (by positivity)
  have hrej : rej / 9 ≤ directPassingErrorEnvelope (δQ + δL) ((P.m * P.d : ℝ) / (P.q : ℝ)) :=
    (le_min hcap (by linarith)).trans henv
  rw [strategy_value_eq lines]
  change 1 - _ ≤ 1 - rej / 9; linarith

end Internals

end

end MIPStarRE.QPBT.ExtendedLineGame
