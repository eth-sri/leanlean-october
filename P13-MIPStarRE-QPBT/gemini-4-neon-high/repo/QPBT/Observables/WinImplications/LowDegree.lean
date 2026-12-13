module

public import QPBT.Observables.WinImplications.Averages

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

namespace WinImplications

local instance (priority := 10) {α β : Type*} (r : α → β → Prop) : DecidableRel r :=
  fun a b => Classical.propDecidable (r a b)

local instance linePointFintypeCanonical (P : AdmissibleParams) :
    Fintype (LineDesc P.toLdParams × (Fin P.toLdParams.m → ScalarQ P.toLdParams)) :=
  linePointFintype P

private def pauliLdSplit (P : AdmissibleParams) (W : PauliKind) :
    PauliSpace P ≃ LdSpace P.toLdParams × ((Fin P.m → PauliScalar P) × PauliScalar P × PauliScalar P) where
  toFun z := (pauliToLd P W z, (match W with | .X => pauliZBlock z | .Z => pauliXBlock z, pauliRXBlock z, pauliRZBlock z))
  invFun zr
    | .inl (.inl (.inl (.inl (.inl j)))) => match W with | .X => zr.1 (.inl (.inl j)) | .Z => zr.2.1 j
    | .inl (.inl (.inl (.inl (.inr j)))) => match W with | .X => zr.2.1 j | .Z => zr.1 (.inl (.inl j))
    | .inl (.inl (.inl (.inr _))) => zr.1 (.inl (.inr ()))
    | .inl (.inl (.inr j)) => zr.1 (.inr j)
    | .inl (.inr _) => zr.2.2.1
    | .inr _ => zr.2.2.2
  left_inv z := by funext i; rcases i with ((((j | j) | u) | j) | u) | u <;> cases W <;> rfl
  right_inv := fun ⟨z, other, rX, rZ⟩ => Prod.ext
    (by funext i; rcases i with (j | u) | j <;> cases W <;> rfl) (by cases W <;> rfl)

def pauliSharedSplit (P : AdmissibleParams) :
    PauliSpace P ≃ PauliTuple P × (PauliScalar P × (Fin P.m → PauliScalar P)) where
  toFun z := ((pauliXBlock z, pauliZBlock z, pauliRXBlock z, pauliRZBlock z), pauliScalarBlock z, pauliDirectionBlock z)
  invFun zr
    | .inl (.inl (.inl (.inl (.inl j)))) => zr.1.1 j
    | .inl (.inl (.inl (.inl (.inr j)))) => zr.1.2.1 j
    | .inl (.inl (.inl (.inr _))) => zr.2.1
    | .inl (.inl (.inr j)) => zr.2.2 j
    | .inl (.inr _) => zr.1.2.2.1
    | .inr _ => zr.1.2.2.2
  left_inv z := by funext i; rcases i with ((((j | j) | u) | j) | u) | u <;> rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, _, _⟩ => rfl

private def ldPointSplit (L : LdParams) :
    LdSpace L ≃ (Fin L.m → ScalarQ L) × (ScalarQ L × (Fin L.m → ScalarQ L)) where
  toFun z := (z.point, z.seed, z.direction)
  invFun zr
    | .inl (.inl j) => zr.1 j
    | .inl (.inr _) => zr.2.1
    | .inr j => zr.2.2 j
  left_inv z := by funext i; rcases i with (j | u) | j <;> rfl
  right_inv := fun ⟨_, _, _⟩ => rfl

theorem avgOver_pauliToLd_uniform (P : AdmissibleParams) (W : PauliKind)
    (f : LdSpace P.toLdParams → ℝ) :
    avgOver (uniformDistribution (PauliSpace P)) (fun z => f (pauliToLd P W z)) =
      avgOver (uniformDistribution (LdSpace P.toLdParams)) f :=
  avgOver_uniform_equiv_fst (pauliLdSplit P W) f

theorem avgOver_pauliTuple_uniform (P : AdmissibleParams) (f : PauliTuple P → ℝ) :
    avgOver (uniformDistribution (PauliSpace P)) (fun z => f (pauliSharedSplit P z).1) =
      avgOver (uniformDistribution (PauliTuple P)) f :=
  avgOver_uniform_equiv_fst (pauliSharedSplit P) f

theorem avgOver_ldPoint_uniform (L : LdParams) (f : (Fin L.m → ScalarQ L) → ℝ) :
    avgOver (uniformDistribution (LdSpace L)) (fun z => f z.point) =
      avgOver (uniformDistribution (Fin L.m → ScalarQ L)) f :=
  avgOver_uniform_equiv_fst (ldPointSplit L) f

theorem pauliCL_point_eq (P : AdmissibleParams) (W : PauliKind) (z : PauliSpace P) :
    pauliCL P (.point W) z = ProjectiveSetting.contentOfPoint P W (pauliToLd P W z).point := by
  funext i; rcases i with ((((j | j) | u) | j) | u) | u <;> cases W <;> rfl

theorem pauliCL_shared_eq (P : AdmissibleParams) (t : PauliType)
    (ht : pauliCL P t = pauliSharedProjection) (z : PauliSpace P) :
    pauliCL P t z = ProjectiveSetting.contentOfTuple P
      (pauliXBlock z) (pauliZBlock z) (pauliRXBlock z) (pauliRZBlock z) := by
  rw [ht]; funext i; rcases i with ((((j | j) | u) | j) | u) | u <;> rfl

private theorem prefixProjection_idem (L : LdParams) (i : Fin L.m) (v : Fin L.m → ScalarQ L) :
    prefixProjection i (prefixProjection i v) = prefixProjection i v := by
  funext j; by_cases h : j.val < i.val <;> simp [prefixProjection, h]

private theorem evalCoefficient_padTo {L : LdParams} {c c' : ℕ} (h : c ≤ c')
    (f : DegPoly L c) (t : ScalarQ L) :
    evalCoefficient (DegPoly.padTo h f) t = evalCoefficient f t := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact congrArg (evalCoefficient · t) (funext fun i => by simp [DegPoly.padTo, i.isLt])
  | succ k ih =>
    rw [evalCoefficient, Fin.sum_univ_castSucc,
      show DegPoly.padTo h f (Fin.last (c + (k + 1))) = 0 by simp [DegPoly.padTo],
      zero_mul, add_zero]
    exact (Finset.sum_congr rfl fun i _ => rfl).trans (ih (Nat.le_add_right c k))

theorem evalOpt_eq_some_of_evaluatesTo {L : LdParams} {c : ℕ}
    (line : LineDesc L) (f : DegPoly L c) (u : Fin L.m → ScalarQ L)
    (a : ScalarQ L) (h : EvaluatesTo line f u a) :
    evalOpt line u f = some a := by
  unfold evalOpt; rw [dif_pos ⟨a, h⟩]; congr 1
  obtain ⟨t, ht⟩ := h.1
  exact ((Classical.choose_spec ⟨a, h⟩).2 t ht).symm.trans (h.2 t ht)

def alinePointEdge (W : PauliKind) : PauliEdge := ⟨(.aline W, .point W), by simp [pauliEdges]⟩
def dlinePointEdge (W : PauliKind) : PauliEdge := ⟨(.dline W, .point W), by simp [pauliEdges]⟩
def pointPauliEdge (W : PauliKind) : PauliEdge := ⟨(.point W, .pauli W), by simp [pauliEdges]⟩
def pairWPairEdge (W : PauliKind) : PauliEdge := ⟨(.pairW W, .pair), by simp [pauliEdges]⟩
def pointPairWEdge (W : PauliKind) : PauliEdge := ⟨(.point W, .pairW W), by simp [pauliEdges]⟩

private theorem pauliCL_aline_eq (P : AdmissibleParams) (W : PauliKind) (z : PauliSpace P) :
    pauliCL P (.aline W) z = ProjectiveSetting.contentOfLine P W
      (aLineDescOf P.toLdParams (ldALineCL P.toLdParams (pauliToLd P W z))) := by
  apply congrArg (embedLd P W); funext i; rcases i with (j | u) | j
  · change (lineRepMap (coordinateDirection (chiIndex P.toLdParams (pauliToLd P W z).seed))
        (pauliToLd P W z).point) j =
      (lineRepMap (coordinateDirection (chiIndex P.toLdParams (pauliToLd P W z).seed))
        (lineRepMap (coordinateDirection (chiIndex P.toLdParams (pauliToLd P W z).seed))
          (pauliToLd P W z).point)) j
    rw [lineRepMap_apply_self]
  · rfl
  · rfl

private theorem pauliCL_dline_eq (P : AdmissibleParams) (W : PauliKind) (z : PauliSpace P) :
    pauliCL P (.dline W) z = ProjectiveSetting.contentOfLine P W
      (dLineDescOf P.toLdParams (ldDLineCL P.toLdParams (pauliToLd P W z))) := by
  apply congrArg (embedLd P W); funext i; rcases i with (j | u) | j
  · change (lineRepMap (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
        (pauliToLd P W z).direction) (pauliToLd P W z).point) j =
      (lineRepMap (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
          (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed) (pauliToLd P W z).direction))
        (lineRepMap (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
          (pauliToLd P W z).direction) (pauliToLd P W z).point)) j
    rw [prefixProjection_idem, lineRepMap_apply_self]
  · rfl
  · change prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed) (pauliToLd P W z).direction j =
      prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
        (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed) (pauliToLd P W z).direction) j
    rw [prefixProjection_idem]

theorem win_low_degree_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε),
      0 ≤ ε → ∀ W : PauliKind,
      consistencyDefect (linePointDist P.toLdParams)
        (fun sample a => heteroKron ((S.lineEvalMeas .alice W sample.1 sample.2).effect a) 1)
        (fun sample a => heteroKron 1 ((S.pointMeasOption .bob W sample.2).effect a))
        S.toStrategy.ψ ≤ 86 * ε := by
  intro P ε S _ W
  let X := LineDesc P.toLdParams × (Fin P.m → PauliScalar P)
  let qA : X → PauliQuestion P := fun s => ProjectiveSetting.lineQuestion P W s.1
  let qB : X → PauliQuestion P := fun s => ProjectiveSetting.pointQuestion P W s.2
  let fA : X → PauliAnswer P → Option (PauliScalar P) :=
    fun s A => evalOpt s.1 s.2 (ProjectiveSetting.lineAnswerOrZero P s.1 A)
  let fB : X → PauliAnswer P → Option (PauliScalar P) :=
    fun _ B => some (ProjectiveSetting.pointAnswerOrZero B)
  have hcm : consistencyDefect (linePointDist P.toLdParams)
        (fun s a => heteroKron ((S.lineEvalMeas .alice W s.1 s.2).effect a) 1)
        (fun s a => heteroKron 1 ((S.pointMeasOption .bob W s.2).effect a)) S.toStrategy.ψ =
      avgOver (linePointDist P.toLdParams) (fun s =>
        outcomeEventWeight S.toStrategy (qA s) (qB s) (fun A B => fA s A ≠ fB s B)) := by
    rw [← consistencyDefect_postprocess_eq_mismatch (X := X) (linePointDist P.toLdParams) S.toStrategy qA qB fA fB]
    refine consistencyDefect_congr _ _ _ _ _ _ (fun s c => ?_) (fun s c => ?_)
    · congr 1; unfold ProjectiveSetting.lineEvalMeas ProjectiveSetting.lineMeas qA fA
      rw [Measurement.postprocess_comp]; rfl
    · congr 1; unfold ProjectiveSetting.pointMeasOption ProjectiveSetting.pointMeas qB fB
      rw [Measurement.postprocess_comp]; rfl
  rw [hcm, linePointDist, avgOver_mix]
  have hpt : ∀ u, pauliPointBlock W (ProjectiveSetting.contentOfPoint P W u) = u := fun u => by
    funext j; cases W <;> rfl
  have hlb : ∀ l, pauliPointBlock W (ProjectiveSetting.contentOfLine P W l) = l.base := fun l => by
    funext j; cases W <;> rfl
  have hls : ∀ l, pauliScalarBlock (ProjectiveSetting.contentOfLine P W l) = l.seed := fun l => by
    cases W <;> rfl
  have ha : avgOver (aLinePointDist P.toLdParams) (fun s =>
      outcomeEventWeight S.toStrategy (qA s) (qB s) (fun A B => fA s A ≠ fB s B)) ≤ 86 * ε := by
    unfold aLinePointDist clDistribution
    rw [Distribution.avgOver_map, Distribution.avgOver_map, ← avgOver_pauliToLd_uniform P W]
    refine (avgOver_mono _ _ (pauliRejectionAt S.toStrategy (alinePointEdge W)) fun z => ?_).trans ?_
    · have hq : (qA (aLineDescOf P.toLdParams (ldALineCL P.toLdParams (pauliToLd P W z)),
          (ldPointCL P.toLdParams (pauliToLd P W z)).point),
        qB (aLineDescOf P.toLdParams (ldALineCL P.toLdParams (pauliToLd P W z)),
          (ldPointCL P.toLdParams (pauliToLd P W z)).point)) =
        ((.aline W, pauliCL P (.aline W) z), (.point W, pauliCL P (.point W) z)) :=
        Prod.ext (by simp [qA, ProjectiveSetting.lineQuestion, LineDesc.kind, aLineDescOf, pauliCL_aline_eq])
          (by simp [qB, ProjectiveSetting.pointQuestion, pauliCL_point_eq]; rfl)
      have hs : outcomeEventWeight S.toStrategy (.aline W, pauliCL P (.aline W) z) (.point W, pauliCL P (.point W) z)
          (fun A B => fA (aLineDescOf P.toLdParams (ldALineCL P.toLdParams (pauliToLd P W z)),
            (ldPointCL P.toLdParams (pauliToLd P W z)).point) A ≠ fB (aLineDescOf P.toLdParams
              (ldALineCL P.toLdParams (pauliToLd P W z)), (ldPointCL P.toLdParams (pauliToLd P W z)).point) B) ≤
          pauliRejectionAt S.toStrategy (alinePointEdge W) z := by
        refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => Bool.eq_false_iff.mpr fun hwin => hne ?_
        change pauliWinPredicate P (.aline W, pauliCL P (.aline W) z) (.point W, pauliCL P (.point W) z) A B = true at hwin
        rw [pauliCL_aline_eq, pauliCL_point_eq] at hwin
        cases A <;> cases B <;>
          simp only [pauliWinPredicate, validPauliAnswer, Bool.and_true, Bool.and_self, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_eq_true_eq] at hwin
        rename_i f a
        dsimp only [fA, fB]
        apply evalOpt_eq_some_of_evaluatesTo
        refine ⟨by change (pauliToLd P W z).point ∈ linePoints
                     (lineRepMap (coordinateDirection (chiIndex P.toLdParams (pauliToLd P W z).seed))
                       (lineRepMap (coordinateDirection (chiIndex P.toLdParams (pauliToLd P W z).seed))
                         (pauliToLd P W z).point))
                     (coordinateDirection (chiIndex P.toLdParams (pauliToLd P W z).seed))
                   rw [lineRepMap_apply_self]; exact mem_linePoints_lineRepMap _ _, fun t ht => ?_⟩
        let hpad : P.d ≤ P.m * P.d := Nat.le_mul_of_pos_left P.d (Nat.zero_lt_of_lt P.one_le_m)
        rw [show ProjectiveSetting.lineAnswerOrZero P _ (.alinePoly f) = DegPoly.padTo hpad f from rfl,
          evalCoefficient_padTo hpad]
        exact hwin t (by rw [hpt, hlb, hls]; exact ht)
      dsimp only
      rwa [← (Prod.mk.inj hq).1, ← (Prod.mk.inj hq).2] at hs
    · simpa [pauli_edge_card] using fixedEdgeRejection_le_error S (alinePointEdge W)
  have hd : avgOver (dLinePointDist P.toLdParams) (fun s =>
      outcomeEventWeight S.toStrategy (qA s) (qB s) (fun A B => fA s A ≠ fB s B)) ≤ 86 * ε := by
    unfold dLinePointDist clDistribution
    rw [Distribution.avgOver_map, Distribution.avgOver_map, ← avgOver_pauliToLd_uniform P W]
    refine (avgOver_mono _ _ (pauliRejectionAt S.toStrategy (dlinePointEdge W)) fun z => ?_).trans ?_
    · have hq : (qA (dLineDescOf P.toLdParams (ldDLineCL P.toLdParams (pauliToLd P W z)),
          (ldPointCL P.toLdParams (pauliToLd P W z)).point),
        qB (dLineDescOf P.toLdParams (ldDLineCL P.toLdParams (pauliToLd P W z)),
          (ldPointCL P.toLdParams (pauliToLd P W z)).point)) =
        ((.dline W, pauliCL P (.dline W) z), (.point W, pauliCL P (.point W) z)) :=
        Prod.ext (by simp [qA, ProjectiveSetting.lineQuestion, LineDesc.kind, dLineDescOf, pauliCL_dline_eq])
          (by simp [qB, ProjectiveSetting.pointQuestion, pauliCL_point_eq]; rfl)
      have hs : outcomeEventWeight S.toStrategy (.dline W, pauliCL P (.dline W) z) (.point W, pauliCL P (.point W) z)
          (fun A B => fA (dLineDescOf P.toLdParams (ldDLineCL P.toLdParams (pauliToLd P W z)),
            (ldPointCL P.toLdParams (pauliToLd P W z)).point) A ≠ fB (dLineDescOf P.toLdParams
              (ldDLineCL P.toLdParams (pauliToLd P W z)), (ldPointCL P.toLdParams (pauliToLd P W z)).point) B) ≤
          pauliRejectionAt S.toStrategy (dlinePointEdge W) z := by
        refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => Bool.eq_false_iff.mpr fun hwin => hne ?_
        change pauliWinPredicate P (.dline W, pauliCL P (.dline W) z) (.point W, pauliCL P (.point W) z) A B = true at hwin
        rw [pauliCL_dline_eq, pauliCL_point_eq] at hwin
        cases A <;> cases B <;>
          simp only [pauliWinPredicate, validPauliAnswer, Bool.and_true, Bool.and_self, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_eq_true_eq] at hwin
        rename_i f a
        dsimp only [fA, fB]
        apply evalOpt_eq_some_of_evaluatesTo
        refine ⟨by change (pauliToLd P W z).point ∈ linePoints
                     (lineRepMap (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
                         (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed) (pauliToLd P W z).direction))
                       (lineRepMap (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
                         (pauliToLd P W z).direction) (pauliToLd P W z).point))
                     (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed)
                       (prefixProjection (chiIndex P.toLdParams (pauliToLd P W z).seed) (pauliToLd P W z).direction))
                   rw [prefixProjection_idem, lineRepMap_apply_self]; exact mem_linePoints_lineRepMap _ _,
          fun t ht => ?_⟩
        have hld : pauliDirectionBlock (ProjectiveSetting.contentOfLine P W
            (dLineDescOf P.toLdParams (ldDLineCL P.toLdParams (pauliToLd P W z)))) =
            (dLineDescOf P.toLdParams (ldDLineCL P.toLdParams (pauliToLd P W z))).direction := by
          funext j; cases W <;> rfl
        exact hwin t (by rw [hpt, hlb, hld]; exact ht)
      dsimp only
      rwa [← (Prod.mk.inj hq).1, ← (Prod.mk.inj hq).2] at hs
    · simpa [pauli_edge_card] using fixedEdgeRejection_le_error S (dlinePointEdge W)
  linarith

theorem win_pauli_basis_cons_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε),
      0 ≤ ε → ∀ W : PauliKind,
      consistencyDefect (uniformDistribution (Fin P.m → PauliScalar P))
        (fun u a => heteroKron ((S.pointMeas .alice W u).effect a) 1)
        (fun u a => heteroKron 1 ((S.pauliEvalMeas .bob W u).effect a))
        S.toStrategy.ψ ≤ 86 * ε := by
  intro P ε S _ W
  let X := Fin P.m → PauliScalar P
  let qA : X → PauliQuestion P := ProjectiveSetting.pointQuestion P W
  let qB : X → PauliQuestion P := fun _ => pauliQuestion P W
  let fA : X → PauliAnswer P → PauliScalar P := fun _ => ProjectiveSetting.pointAnswerOrZero
  let fB : X → PauliAnswer P → PauliScalar P := fun u B => lowDegreeEnc (pauliAnswerOrZero B) u
  have hcm : consistencyDefect (uniformDistribution X)
        (fun u a => heteroKron ((S.pointMeas .alice W u).effect a) 1)
        (fun u a => heteroKron 1 ((S.pauliEvalMeas .bob W u).effect a)) S.toStrategy.ψ =
      avgOver (uniformDistribution X) (fun u =>
        outcomeEventWeight S.toStrategy (qA u) (qB u) (fun A B => fA u A ≠ fB u B)) := by
    rw [← consistencyDefect_postprocess_eq_mismatch (X := X) (uniformDistribution X) S.toStrategy qA qB fA fB]
    refine consistencyDefect_congr _ _ _ _ _ _ (fun _ _ => rfl) (fun u c => ?_)
    congr 1; unfold ProjectiveSetting.pauliEvalMeas ProjectiveSetting.pauliMeas fB qB
    rw [Measurement.postprocess_comp]; rfl
  let g : X → ℝ := fun u => outcomeEventWeight S.toStrategy (qA u) (qB u) (fun A B => fA u A ≠ fB u B)
  rw [hcm, ← (avgOver_pauliToLd_uniform P W (fun z => g z.point)).trans (avgOver_ldPoint_uniform P.toLdParams g)]
  refine (avgOver_mono _ _ (pauliRejectionAt S.toStrategy (pointPauliEdge W)) fun z => ?_).trans ?_
  · have hs : outcomeEventWeight S.toStrategy (.point W, pauliCL P (.point W) z) (.pauli W, pauliCL P (.pauli W) z)
        (fun A B => fA (pauliToLd P W z).point A ≠ fB (pauliToLd P W z).point B) ≤
        pauliRejectionAt S.toStrategy (pointPauliEdge W) z := by
      refine outcome_event_weight_mono _ _ _ _ _ fun A B hne => Bool.eq_false_iff.mpr fun hwin => hne ?_
      change pauliWinPredicate P (.point W, pauliCL P (.point W) z) (.pauli W, pauliCL P (.pauli W) z) A B = true at hwin
      cases A <;> cases B <;>
        simp only [pauliWinPredicate, validPauliAnswer, Bool.and_true, Bool.and_self, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_eq_true_eq] at hwin
      have hpt : pauliPointBlock W (ProjectiveSetting.contentOfPoint P W (pauliToLd P W z).point) =
          (pauliToLd P W z).point := by funext j; cases W <;> rfl
      simpa [fA, fB, ProjectiveSetting.pointAnswerOrZero, pauliAnswerOrZero, pauliCL_point_eq,
        pauliPointPauliCondition, hpt] using hwin.symm
    rw [pauliCL_point_eq] at hs
    simpa only [g, qA, qB, pauliCL, ProjectiveSetting.pointQuestion, pauliQuestion] using hs
  · simpa [pauli_edge_card] using fixedEdgeRejection_le_error S (pointPauliEdge W)

end WinImplications

end

end MIPStarRE.QPBT
