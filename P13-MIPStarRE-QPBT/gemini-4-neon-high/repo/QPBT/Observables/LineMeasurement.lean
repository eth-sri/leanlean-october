module

public import QPBT.Observables.PointConsistency
public import QPBT.Observables.LineMeasurement.Restriction

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

private theorem evalCoefficient_add {K : Type*} [Semiring K] {n : ℕ} (c d : Fin n → K) (t : K) :
    evalCoefficient (c + d) t = evalCoefficient c t + evalCoefficient d t := by
  simp only [evalCoefficient, ← Finset.sum_add_distrib, Pi.add_apply, add_mul]

theorem evalOpt_eq_some_iff {L : LdParams} {c : ℕ} (line : LineDesc L)
    (u : Fin L.m → ScalarQ L) (f : DegPoly L c) (a : ScalarQ L) :
    evalOpt line u f = some a ↔ EvaluatesTo line f u a := by
  constructor
  · intro h; unfold evalOpt at h
    split_ifs at h with hex
    rw [← Option.some_inj.mp h]; exact Classical.choose_spec hex
  · exact WinImplications.evalOpt_eq_some_of_evaluatesTo line f u a

private theorem evalOpt_add_of_some {L : LdParams} {c : ℕ} {line : LineDesc L}
    {u : Fin L.m → ScalarQ L} {f g : DegPoly L c} {a b : ScalarQ L}
    (hf : evalOpt line u f = some a) (hg : evalOpt line u g = some b) :
    evalOpt line u (f + g) = some (a + b) := by
  rw [evalOpt_eq_some_iff] at hf hg ⊢
  exact ⟨hf.1, fun t ht => by rw [evalCoefficient_add, hf.2 t ht, hg.2 t ht]⟩

private theorem evalOpt_left_of_add_some {L : LdParams} {c : ℕ} {line : LineDesc L}
    {u : Fin L.m → ScalarQ L} {f g : DegPoly L c} {s b : ScalarQ L}
    (hfg : evalOpt line u (f + g) = some s) (hg : evalOpt line u g = some b) :
    evalOpt line u f = some (s - b) := by
  rw [evalOpt_eq_some_iff] at hfg hg ⊢
  exact ⟨hfg.1, fun t ht => eq_sub_of_add_eq (by rw [← hg.2 t ht, ← evalCoefficient_add, hfg.2 t ht])⟩

private theorem evalOpt_eq_none_of_not_mem {L : LdParams} {c : ℕ} {line : LineDesc L}
    {u : Fin L.m → ScalarQ L} (hu : u ∉ line.pointSet) (f : DegPoly L c) :
    evalOpt line u f = none := by
  unfold evalOpt
  split_ifs with hex
  · exact absurd (Classical.choose_spec hex).1 hu
  · rfl

def tauLineProj (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (f : DegPoly P.toLdParams (P.m * P.d)) :
    Op (PauliRegister P) :=
  ∑ h ∈ Finset.univ.filter (fun h : PauliRegister P =>
      restrictToLine P.toLdParams line (lowDegreeEncoding h) = f),
    pauliProj W h

private theorem tauLineProj_nonneg (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (f : DegPoly P.toLdParams (P.m * P.d)) :
    0 ≤ tauLineProj P W line f := by
  classical exact Finset.sum_nonneg fun e _ => (posSemidef_pauliProj W e).nonneg

private theorem tauLineProj_transpose (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (f : DegPoly P.toLdParams (P.m * P.d)) :
    (tauLineProj P W line f)ᵀ = tauLineProj P W line f := by
  classical simp only [tauLineProj, Matrix.transpose_sum, pauliProj_transpose]

private theorem tauLineProj_mul_tauLineProj (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (f g : DegPoly P.toLdParams (P.m * P.d)) :
    tauLineProj P W line f * tauLineProj P W line g =
      if f = g then tauLineProj P W line f else 0 := by
  classical
  unfold tauLineProj
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, pauliProj_mul_pauliProj]
  split_ifs with hfg
  · subst hfg
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq]; simp [he]
  · refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun e' he' => ?_
    rw [if_neg]; rintro rfl
    exact hfg ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)

private theorem sum_tauLineProj_eq_one (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) : ∑ f, tauLineProj P W line f = 1 := by
  classical
  rw [show (∑ f, tauLineProj P W line f) = ∑ e : PauliRegister P, pauliProj W e from
    Finset.sum_fiberwise Finset.univ (fun e => restrictToLine P.toLdParams line (lowDegreeEncoding e))
      (fun e => pauliProj W e)]
  exact sum_pauliProj_eq_one W

private theorem tauLineProj_eq_zero_of_axis (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (haxis : line.kind = .axis)
    (f : DegPoly P.toLdParams (P.m * P.d)) (hf : ¬ f.FitsDegree P.d) :
    tauLineProj P W line f = 0 := by
  classical
  exact Finset.sum_eq_zero fun e he => absurd
    ((Finset.mem_filter.mp he).2 ▸ restrictToLine_lowDegreeEncoding_fitsDegree_of_axis _ line haxis e) hf

private theorem tauLineProj_eq_zero_of_evalOpt_none (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P) (hu : u ∈ line.pointSet)
    (f : DegPoly P.toLdParams (P.m * P.d)) (hf : evalOpt line u f = none) :
    tauLineProj P W line f = 0 := by
  classical
  refine Finset.sum_eq_zero fun e he => ?_
  have hev := evalOpt_restrictToLine_lowDegreeEncoding P.toLdParams line e u hu
  rw [(Finset.mem_filter.mp he).2, hf] at hev; simp at hev

private theorem tauLineProj_mul_tauPointProj (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P) (hu : u ∈ line.pointSet)
    (f : DegPoly P.toLdParams (P.m * P.d)) (b : PauliScalar P) :
    tauLineProj P W line f * ProjectiveSetting.tauPointProj W u b =
      if evalOpt line u f = some b then tauLineProj P W line f else 0 := by
  classical
  unfold tauLineProj ProjectiveSetting.tauPointProj
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, pauliProj_mul_pauliProj]
  calc
    _ = ∑ e ∈ Finset.univ.filter (fun e : PauliRegister P =>
          restrictToLine P.toLdParams line (lowDegreeEncoding e) = f),
          if evalOpt line u f = some b then pauliProj W e else 0 := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.sum_ite_eq]
        have hev := evalOpt_restrictToLine_lowDegreeEncoding P.toLdParams line e u hu
        rw [(Finset.mem_filter.mp he).2] at hev
        by_cases hb : evalOpt line u f = some b
        · simp only [hb, ↓reduceIte]
          rw [if_pos]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj (hev.symm.trans hb)⟩
        · simp only [hb, ↓reduceIte]
          rw [if_neg]
          exact fun hm => hb (hev.trans (congrArg some (Finset.mem_filter.mp hm).2))
    _ = _ := by split_ifs <;> simp

private theorem tauPointProj_mul_tauLineProj (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P)
    (f : DegPoly P.toLdParams (P.m * P.d)) (b : PauliScalar P) :
    ProjectiveSetting.tauPointProj W u b * tauLineProj P W line f =
      tauLineProj P W line f * ProjectiveSetting.tauPointProj W u b := by
  classical
  unfold tauLineProj ProjectiveSetting.tauPointProj
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [pauliProj_mul_pauliProj, pauliProj_mul_pauliProj]
  by_cases h : e = e' <;> simp [h, Ne.symm]

private theorem stateQForm_eprState_heteroKron_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A B : Op ι) (hB : Bᵀ = B) :
    DistanceCalculus.stateQForm (eprState ι) (heteroKron A B) =
      DistanceCalculus.stateQForm (eprState ι) (heteroKron (A * B) (1 : Op ι)) := by
  unfold DistanceCalculus.stateQForm
  congr 2; ext p
  have hfac : heteroKron A B = heteroKron A 1 * heteroKron 1 B := by
    rw [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]
  have hmv : (heteroKron A B).mulVec (eprState ι) = (heteroKron (A * B) 1).mulVec (eprState ι) := by
    rw [hfac, ← Matrix.mulVec_mulVec, ← epr_action_eq_of_transpose B hB,
      Matrix.mulVec_mulVec, heteroKron_mul, Matrix.mul_one]
  simpa [applyOperatorToState] using congrFun hmv p

private theorem stateQForm_eprState_tauLine_tauPoint (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P) (hu : u ∈ line.pointSet)
    (f : DegPoly P.toLdParams (P.m * P.d)) (b : PauliScalar P) :
    DistanceCalculus.stateQForm (eprState (PauliRegister P))
        (heteroKron (tauLineProj P W line f) (ProjectiveSetting.tauPointProj W u b)) =
      if evalOpt line u f = some b then
        DistanceCalculus.stateQForm (eprState (PauliRegister P))
          (heteroKron (tauLineProj P W line f) (1 : Op (PauliRegister P)))
      else 0 := by
  rw [stateQForm_eprState_heteroKron_symm _ _ (ProjectiveSetting.tauPointProj_transpose W u b),
    tauLineProj_mul_tauPointProj P W line u hu f b]
  split_ifs <;> simp [DistanceCalculus.stateQForm, applyOperatorToState, heteroKron]

private theorem stateQForm_eprState_tauPoint_tauLine (P : AdmissibleParams) (W : PauliKind)
    (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P) (hu : u ∈ line.pointSet)
    (f : DegPoly P.toLdParams (P.m * P.d)) (b : PauliScalar P) :
    DistanceCalculus.stateQForm (eprState (PauliRegister P))
        (heteroKron (ProjectiveSetting.tauPointProj W u b) (tauLineProj P W line f)) =
      if evalOpt line u f = some b then
        DistanceCalculus.stateQForm (eprState (PauliRegister P))
          (heteroKron (tauLineProj P W line f) (1 : Op (PauliRegister P)))
      else 0 := by
  rw [stateQForm_eprState_heteroKron_symm _ _ (tauLineProj_transpose P W line f),
    tauPointProj_mul_tauLineProj, tauLineProj_mul_tauPointProj P W line u hu f b]
  split_ifs <;> simp [DistanceCalculus.stateQForm, applyOperatorToState, heteroKron]

private theorem sum_stateQForm_eprState_tauLineProj_one (P : AdmissibleParams)
    (W : PauliKind) (line : LineDesc P.toLdParams) :
    ∑ f : DegPoly P.toLdParams (P.m * P.d),
      DistanceCalculus.stateQForm (eprState (PauliRegister P))
        (heteroKron (tauLineProj P W line f) (1 : Op (PauliRegister P))) = 1 := by
  rw [← DistanceCalculus.stateQForm_finset_sum, ← DistanceCalculus.heteroKron_finset_sum_left,
    sum_tauLineProj_eq_one, heteroKron_one_one, stateQForm_one_eq_norm_sq, eprState_norm]
  norm_num

namespace DistanceCalculus

theorem effect_mul_postprocess_effect_self {α β ι : Type*} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (M : MIPStarRE.Quantum.Measurement α ι)
    (hM : MIPStarRE.QPBT.Measurement.IsProjective M) (g : α → β) (a : α) :
    M.effect a * (M.postprocess g).effect (g a) = M.effect a := by
  simpa using SandwichProduct.effect_mul_postprocess_effect M hM g (g a) a

end DistanceCalculus

private theorem heteroKron_sum_sum {α β ι κ : Type*} [Fintype α] [Fintype β]
    (A : α → Op ι) (B : β → Op κ) :
    heteroKron (∑ x, A x) (∑ y, B y) = ∑ x, ∑ y, heteroKron (A x) (B y) := by
  rw [DistanceCalculus.heteroKron_finset_sum_left]
  simp only [DistanceCalculus.heteroKron_finset_sum_right]

namespace ProjectiveSetting

variable {P : AdmissibleParams} {ε : ℝ}

theorem eps_nonneg (S : ProjectiveSetting P ε) : 0 ≤ ε := by
  have hv := WinImplications.strategy_value_le_one S.toStrategy
  have hw := S.win
  linarith

theorem place_finset_sum (S : ProjectiveSetting P ε) (p : Placement)
    {γ : Type*} (s : Finset γ) (O : γ → Op (S.ExpandedLocalSpace p.side)) :
    S.place p (∑ g ∈ s, O g) = ∑ g ∈ s, S.place p (O g) := by
  ext i j; cases p <;> simp only [place, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]

theorem place_zero (S : ProjectiveSetting P ε) (p : Placement) :
    S.place p (0 : Op (S.ExpandedLocalSpace p.side)) = 0 := by
  ext i j; cases p <;> simp [place]

def expLineOp (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams)
    (f : DegPoly P.toLdParams (P.m * P.d)) : Op (S.ExpandedLocalSpace side) :=
  ∑ pair ∈ Finset.univ.filter (fun pair : DegPoly P.toLdParams (P.m * P.d) ×
      DegPoly P.toLdParams (P.m * P.d) => pair.1 + pair.2 = f),
    heteroKron ((S.lineMeas side W line).effect pair.1) (tauLineProj P W line pair.2)

theorem expLineOp_nonneg (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams) (f : DegPoly P.toLdParams (P.m * P.d)) :
    0 ≤ S.expLineOp side W line f :=
  Finset.sum_nonneg fun pair _ => Quantum.kronecker_nonneg
    ((S.lineMeas side W line).pos pair.1) (tauLineProj_nonneg P W line pair.2)

theorem expLineOp_sum_eq_one (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams) :
    ∑ f, S.expLineOp side W line f = 1 := by
  let A : DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d) →
      Op (S.ExpandedLocalSpace side) := fun pair =>
    heteroKron ((S.lineMeas side W line).effect pair.1) (tauLineProj P W line pair.2)
  let g : DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d) →
      DegPoly P.toLdParams (P.m * P.d) := fun pair => pair.1 + pair.2
  calc
    (∑ f, S.expLineOp side W line f) = ∑ f, ∑ pair ∈ Finset.univ.filter (fun p => g p = f), A pair := rfl
    _ = ∑ pair, A pair := Finset.sum_fiberwise Finset.univ g A
    _ = heteroKron (∑ x, (S.lineMeas side W line).effect x) (∑ y, tauLineProj P W line y) := by
      rw [Fintype.sum_prod_type]; exact (heteroKron_sum_sum _ _).symm
    _ = 1 := by rw [(S.lineMeas side W line).sum_eq_one, sum_tauLineProj_eq_one, heteroKron_one_one]

def lineMeasExp (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams) :
    Measurement (DegPoly P.toLdParams (P.m * P.d)) (S.ExpandedLocalSpace side) :=
  Measurement.ofSumEqOne (S.expLineOp side W line)
    (S.expLineOp_nonneg side W line) (S.expLineOp_sum_eq_one side W line)

@[simp] theorem lineMeasExp_effect (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (line : LineDesc P.toLdParams)
    (f : DegPoly P.toLdParams (P.m * P.d)) :
    (S.lineMeasExp side W line).effect f = S.expLineOp side W line f := rfl

theorem lineMeasExp_isProjective (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (line : LineDesc P.toLdParams) :
    MIPStarRE.QPBT.Measurement.IsProjective (S.lineMeasExp side W line) := by
  have hM : MIPStarRE.QPBT.Measurement.IsProjective (S.lineMeas side W line) :=
    SandwichProduct.postprocess_isProjective _ (by cases side; exact S.isProjective.1 _; exact S.isProjective.2 _) _
  intro f
  refine ⟨?_, ?_⟩
  · change S.expLineOp side W line f * S.expLineOp side W line f = S.expLineOp side W line f
    unfold expLineOp
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, heteroKron_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_eq_single p]
    · rw [(hM p.1).isIdempotentElem.eq, tauLineProj_mul_tauLineProj, if_pos rfl]
    · intro q _ hqp
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => hqp (Prod.ext h1.symm h2.symm)
        rw [tauLineProj_mul_tauLineProj, if_neg h2]; exact Matrix.kronecker_zero _
      · rw [DistanceCalculus.projective_effect_mul_effect_eq_zero _ hM h1]; exact Matrix.zero_kronecker _
    · exact fun h => (h hp).elim
  · change star (S.expLineOp side W line f) = S.expLineOp side W line f
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.nonneg_iff_posSemidef.mp (S.expLineOp_nonneg side W line f)).isHermitian.eq

theorem expLineOp_zero_of_not_deg_d (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (line : LineDesc P.toLdParams)
    (haxis : line.kind = .axis) (f : DegPoly P.toLdParams (P.m * P.d))
    (hf : ¬ f.FitsDegree P.d) :
    S.expLineOp side W line f = 0 := by
  refine Finset.sum_eq_zero fun pair hpair => ?_
  have hsum : pair.1 + pair.2 = f := (Finset.mem_filter.mp hpair).2
  by_cases h1 : pair.1.FitsDegree P.d
  · have h2 : ¬ pair.2.FitsDegree P.d := fun h2 => hf fun i hi => by
      rw [← hsum, Pi.add_apply, h1 i hi, h2 i hi, add_zero]
    rw [tauLineProj_eq_zero_of_axis P W line haxis pair.2 h2]; exact Matrix.kronecker_zero _
  · have hzero : (S.lineMeas side W line).effect pair.1 = 0 := by
      cases line with
      | diagonal _ _ _ _ _ => simp [LineDesc.kind] at haxis
      | axis _ _ _ =>
        unfold lineMeas; rw [Measurement.postprocess_effect]
        refine Finset.sum_eq_zero fun a ha => absurd (fun i hi => ?_) h1
        rw [← (Finset.mem_filter.mp ha).2]
        have hi' : ¬ i.val < P.d + 1 := by omega
        cases a <;> simp [lineAnswerOrZero, DegPoly.padTo, hi']
    rw [hzero]; exact Matrix.zero_kronecker _

def lineEvalMeasExp (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (line : LineDesc P.toLdParams) (u : Fin P.m → PauliScalar P) :
    Measurement (Option (PauliScalar P)) (S.ExpandedLocalSpace side) :=
  (S.lineMeasExp side W line).postprocess (evalOpt line u)

def pointMeasExpOption (S : ProjectiveSetting P ε) (side : PlayerSide)
    (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    Measurement (Option (PauliScalar P)) (S.ExpandedLocalSpace side) :=
  (S.pointMeasExp side W u).postprocess some

theorem pointMeasExpOption_effect_some (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (u : Fin P.m → PauliScalar P) (b : PauliScalar P) :
    (S.pointMeasExpOption side W u).effect (some b) = (S.pointMeasExp side W u).effect b := by
  unfold pointMeasExpOption; rw [Measurement.postprocess_effect]; simp [Finset.filter_eq']

theorem pointMeasExpOption_effect_none (S : ProjectiveSetting P ε)
    (side : PlayerSide) (W : PauliKind) (u : Fin P.m → PauliScalar P) :
    (S.pointMeasExpOption side W u).effect none = 0 := by
  unfold pointMeasExpOption; rw [Measurement.postprocess_effect]
  exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (by simp)

set_option synthInstance.maxSize 400 in
private theorem stateQForm_place_two (S : ProjectiveSetting P ε)
    (A : Op S.toStrategy.ιA) (B : Op S.toStrategy.ιB) (T T' : Op (PauliRegister P))
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hT : T.IsHermitian) (hT' : T'.IsHermitian) :
    (DistanceCalculus.stateQForm S.psiHat
        (S.place .AA' (heteroKron A T) * S.place .BA'' (heteroKron B T')) =
      DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B) *
        DistanceCalculus.stateQForm (eprState (PauliRegister P)) (heteroKron T T')) ∧
    (DistanceCalculus.stateQForm S.psiHat
        (S.place .AB'' (heteroKron A T) * S.place .BB' (heteroKron B T')) =
      DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B) *
        DistanceCalculus.stateQForm (eprState (PauliRegister P)) (heteroKron T' T)) := by
  have hAB := heteroKron_isHermitian A B hA hB
  constructor
  · have hTT := heteroKron_isHermitian T T' hT hT'
    rw [psiHat_eq_reindexState, WinImplications.stateQForm_reindexState,
      WinImplications.reindexOp_mul, reindexOp_sixRegShuffle_place_AA'_heteroKron,
      reindexOp_sixRegShuffle_place_BA''_heteroKron]
    simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul, heteroKron_one_one]
    rw [stateQForm_vecTensor_heteroKron _ _ _ _ (heteroKron_isHermitian _ _ hAB hTT) Matrix.isHermitian_one,
      stateQForm_vecTensor_heteroKron _ _ _ _ hAB hTT, stateQForm_one_eq_norm_sq, eprState_norm]; ring
  · have hTT := heteroKron_isHermitian T' T hT' hT
    rw [psiHat_eq_reindexState, WinImplications.stateQForm_reindexState,
      WinImplications.reindexOp_mul, reindexOp_sixRegShuffle_place_AB''_heteroKron,
      reindexOp_sixRegShuffle_place_BB'_heteroKron]
    simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul, heteroKron_one_one]
    rw [stateQForm_vecTensor_heteroKron _ _ _ _ (heteroKron_isHermitian _ _ hAB Matrix.isHermitian_one) hTT,
      stateQForm_vecTensor_heteroKron _ _ _ _ hAB Matrix.isHermitian_one,
      stateQForm_one_eq_norm_sq, eprState_norm]; ring

set_option synthInstance.maxSize 400 in
private theorem place_opposite_comm (S : ProjectiveSetting P ε)
    (e : SixReg P S.toStrategy.ιA S.toStrategy.ιB ≃
      (S.toStrategy.ιA × PauliRegister P) ×
        ((S.toStrategy.ιB × PauliRegister P) × (PauliRegister P × PauliRegister P)))
    (pA pB : Placement) (hA : pA.side = .alice) (hB : pB.side = .bob)
    (hL : ∀ X : Op (S.ExpandedLocalSpace .alice),
      reindexOp e (heteroKron X (1 : Op ((S.toStrategy.ιB × PauliRegister P) ×
        (PauliRegister P × PauliRegister P)))) = S.place pA (hA ▸ X))
    (hR : ∀ Y : Op (S.ExpandedLocalSpace .bob),
      reindexOp e (heteroKron (1 : Op (S.toStrategy.ιA × PauliRegister P))
        (heteroKron Y (1 : Op (PauliRegister P × PauliRegister P)))) = S.place pB (hB ▸ Y))
    (X : Op (S.ExpandedLocalSpace .alice)) (Y : Op (S.ExpandedLocalSpace .bob)) :
    S.place pA (hA ▸ X) * S.place pB (hB ▸ Y) = S.place pB (hB ▸ Y) * S.place pA (hA ▸ X) := by
  rw [← hL X, ← hR Y, ← WinImplications.reindexOp_mul, ← WinImplications.reindexOp_mul]
  congr 1; simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]

private theorem overlap_evalClass_general (P : AdmissibleParams) (W : PauliKind)
    {ιL ιP : Type*} [Fintype ιL] [DecidableEq ιL] [Fintype ιP] [DecidableEq ιP]
    (LM : Measurement (DegPoly P.toLdParams (P.m * P.d)) ιL)
    (PM : Measurement (ScalarQ P.toLdParams) ιP)
    (Φ : Op (ιL × PauliRegister P) → Op (ιP × PauliRegister P) → ℝ)
    (Ψ : Op ιL → Op ιP → ℝ)
    (line : LineDesc P.toLdParams) (u : Fin P.m → ScalarQ P.toLdParams)
    (hΦ0l : ∀ Y, Φ 0 Y = 0) (hΦ0r : ∀ X, Φ X 0 = 0)
    (hΦl : ∀ {γ : Type} (s : Finset γ) (X : γ → Op (ιL × PauliRegister P)) (Y : Op (ιP × PauliRegister P)),
      Φ (∑ i ∈ s, X i) Y = ∑ i ∈ s, Φ (X i) Y)
    (hΦr : ∀ {γ : Type} (X : Op (ιL × PauliRegister P)) (t : Finset γ) (Y : γ → Op (ιP × PauliRegister P)),
      Φ X (∑ j ∈ t, Y j) = ∑ j ∈ t, Φ X (Y j))
    (hΦfact : u ∈ line.pointSet →
      ∀ (f' f'' : DegPoly P.toLdParams (P.m * P.d)) (b' b'' : ScalarQ P.toLdParams),
        Φ (heteroKron (LM.effect f') (tauLineProj P W line f''))
            (heteroKron (PM.effect b') (tauPointProj W u b'')) =
          Ψ (LM.effect f') (PM.effect b') *
            (if evalOpt line u f'' = some b'' then
              DistanceCalculus.stateQForm (eprState (PauliRegister P))
                (heteroKron (tauLineProj P W line f'') (1 : Op (PauliRegister P)))
            else 0))
    (hΨl : ∀ {γ : Type} (s : Finset γ) (A : γ → Op ιL) (B : Op ιP),
      Ψ (∑ i ∈ s, A i) B = ∑ i ∈ s, Ψ (A i) B)
    (hΨ0l : ∀ B, Ψ 0 B = 0) (hΨ0r : ∀ A, Ψ A 0 = 0)
    (expLine : DegPoly P.toLdParams (P.m * P.d) → Op (ιL × PauliRegister P))
    (hexpLine : ∀ f, expLine f = ∑ p ∈ Finset.univ.filter (fun p : DegPoly P.toLdParams (P.m * P.d) ×
        DegPoly P.toLdParams (P.m * P.d) => p.1 + p.2 = f),
      heteroKron (LM.effect p.1) (tauLineProj P W line p.2))
    (expPt : Option (ScalarQ P.toLdParams) → Op (ιP × PauliRegister P))
    (hexpPt0 : expPt none = 0)
    (hexpPtS : ∀ a, expPt (some a) = ∑ q ∈ Finset.univ.filter (fun q : ScalarQ P.toLdParams ×
        ScalarQ P.toLdParams => q.1 + q.2 = a),
      heteroKron (PM.effect q.1) (tauPointProj W u q.2)) :
    (∑ o : Option (ScalarQ P.toLdParams),
      Φ (∑ f ∈ Finset.univ.filter (fun f => evalOpt line u f = o), expLine f) (expPt o)) =
      ∑ o : Option (ScalarQ P.toLdParams),
        Ψ ((LM.postprocess (evalOpt line u)).effect o) ((PM.postprocess some).effect o) := by
  have hPt_none : (PM.postprocess some).effect none = 0 := by
    rw [Measurement.postprocess_effect]; exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (by simp)
  have hPt_some (b : ScalarQ P.toLdParams) : (PM.postprocess some).effect (some b) = PM.effect b := by
    rw [Measurement.postprocess_effect]; simp [Finset.filter_eq']
  by_cases hu : u ∈ line.pointSet
  · let c : DegPoly P.toLdParams (P.m * P.d) → ℝ := fun f'' =>
      DistanceCalculus.stateQForm (eprState (PauliRegister P))
        (heteroKron (tauLineProj P W line f'') (1 : Op (PauliRegister P)))
    have hc : ∑ f'', c f'' = 1 := sum_stateQForm_eprState_tauLineProj_one P W line
    have hc0 : ∀ f'', evalOpt line u f'' = none → c f'' = 0 := fun f'' h => by
      simp [c, tauLineProj_eq_zero_of_evalOpt_none P W line u hu f'' h, heteroKron,
        DistanceCalculus.stateQForm, applyOperatorToState]
    have hterm : ∀ f (p : DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d)),
        p.1 + p.2 = f →
        Φ (heteroKron (LM.effect p.1) (tauLineProj P W line p.2)) (expPt (evalOpt line u f)) =
          Ψ (LM.effect p.1) ((PM.postprocess some).effect (evalOpt line u p.1)) * c p.2 := by
      intro f p hp
      rcases hf : evalOpt line u f with _ | a
      · rw [hexpPt0, hΦ0r]
        rcases h1 : evalOpt line u p.1 with _ | a'
        · rw [hPt_none, hΨ0r, zero_mul]
        · have h2 : evalOpt line u p.2 = none := by
            rcases h2 : evalOpt line u p.2 with _ | b
            · rfl
            · have hs := evalOpt_add_of_some h1 h2; rw [hp, hf] at hs; simp at hs
          rw [hc0 p.2 h2, mul_zero]
      · rw [hexpPtS, hΦr]
        simp_rw [hΦfact hu]
        rcases h2 : evalOpt line u p.2 with _ | c''
        · have h1 : evalOpt line u p.1 = none := by
            rcases h1 : evalOpt line u p.1 with _ | a'
            · rfl
            · have hs := evalOpt_left_of_add_some (by rw [add_comm, hp, hf] : evalOpt line u (p.2 + p.1) = some a) h1
              rw [h2] at hs; simp at hs
          rw [h1, hPt_none, hΨ0r, zero_mul]
          exact Finset.sum_eq_zero fun q _ => by simp
        · have h1 := evalOpt_left_of_add_some (by rw [hp, hf] : evalOpt line u (p.1 + p.2) = some a) h2
          rw [h1, hPt_some, Finset.sum_eq_single (a - c'', c'')]
          · simp [c]
          · intro q hq hne
            rw [if_neg, mul_zero]
            intro heq; apply hne
            have hq2 : q.2 = c'' := (Option.some_inj.mp heq).symm
            ext
            · change q.1 = a - c''; rw [← (Finset.mem_filter.mp hq).2, hq2, add_sub_cancel_right]
            · exact hq2
          · intro hnot; exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_add_cancel a c''⟩
    have hsum1 :
        (∑ o : Option (ScalarQ P.toLdParams),
          ∑ f ∈ Finset.univ.filter (fun f : DegPoly P.toLdParams (P.m * P.d) => evalOpt line u f = o),
            Φ (expLine f) (expPt (evalOpt line u f))) =
          ∑ f : DegPoly P.toLdParams (P.m * P.d), Φ (expLine f) (expPt (evalOpt line u f)) :=
      Finset.sum_fiberwise Finset.univ (fun f : DegPoly P.toLdParams (P.m * P.d) => evalOpt line u f)
        (fun f => Φ (expLine f) (expPt (evalOpt line u f)))
    have hsum2 :
        (∑ f : DegPoly P.toLdParams (P.m * P.d),
          ∑ p ∈ Finset.univ.filter (fun p : DegPoly P.toLdParams (P.m * P.d) ×
              DegPoly P.toLdParams (P.m * P.d) => p.1 + p.2 = f),
            Ψ (LM.effect p.1) ((PM.postprocess some).effect (evalOpt line u p.1)) * c p.2) =
          ∑ p : DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d),
            Ψ (LM.effect p.1) ((PM.postprocess some).effect (evalOpt line u p.1)) * c p.2 :=
      Finset.sum_fiberwise Finset.univ
        (fun p : DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d) => p.1 + p.2)
        (fun p => Ψ (LM.effect p.1) ((PM.postprocess some).effect (evalOpt line u p.1)) * c p.2)
    have hsum3 :
        (∑ o : Option (ScalarQ P.toLdParams),
          ∑ f' ∈ Finset.univ.filter (fun f' : DegPoly P.toLdParams (P.m * P.d) => evalOpt line u f' = o),
            Ψ (LM.effect f') ((PM.postprocess some).effect (evalOpt line u f'))) =
          ∑ f' : DegPoly P.toLdParams (P.m * P.d),
            Ψ (LM.effect f') ((PM.postprocess some).effect (evalOpt line u f')) :=
      Finset.sum_fiberwise Finset.univ (fun f' : DegPoly P.toLdParams (P.m * P.d) => evalOpt line u f')
        (fun f' => Ψ (LM.effect f') ((PM.postprocess some).effect (evalOpt line u f')))
    calc
      (∑ o, Φ (∑ f ∈ Finset.univ.filter (fun f => evalOpt line u f = o), expLine f) (expPt o))
          = ∑ o, ∑ f ∈ Finset.univ.filter (fun f => evalOpt line u f = o),
              Φ (expLine f) (expPt (evalOpt line u f)) :=
            Finset.sum_congr rfl fun o _ => by
              rw [hΦl]; exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
      _ = ∑ f, Φ (expLine f) (expPt (evalOpt line u f)) := hsum1
      _ = ∑ f, ∑ p ∈ Finset.univ.filter (fun p : DegPoly P.toLdParams (P.m * P.d) ×
              DegPoly P.toLdParams (P.m * P.d) => p.1 + p.2 = f),
            Ψ (LM.effect p.1) ((PM.postprocess some).effect (evalOpt line u p.1)) * c p.2 :=
            Finset.sum_congr rfl fun f _ => by
              rw [hexpLine, hΦl]; exact Finset.sum_congr rfl fun p hp => hterm f p (Finset.mem_filter.mp hp).2
      _ = ∑ p : DegPoly P.toLdParams (P.m * P.d) × DegPoly P.toLdParams (P.m * P.d),
            Ψ (LM.effect p.1) ((PM.postprocess some).effect (evalOpt line u p.1)) * c p.2 := hsum2
      _ = ∑ f', Ψ (LM.effect f') ((PM.postprocess some).effect (evalOpt line u f')) := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun f' _ => by dsimp only; rw [← Finset.mul_sum, hc, mul_one]
      _ = ∑ o, ∑ f' ∈ Finset.univ.filter (fun f' => evalOpt line u f' = o),
            Ψ (LM.effect f') ((PM.postprocess some).effect (evalOpt line u f')) := hsum3.symm
      _ = _ := Finset.sum_congr rfl fun o _ => by
            rw [Measurement.postprocess_effect, hΨl]
            exact Finset.sum_congr rfl fun f' hf' => by rw [(Finset.mem_filter.mp hf').2]
  · refine Finset.sum_congr rfl fun o _ => ?_
    cases o with
    | none => rw [hexpPt0, hΦ0r, hPt_none, hΨ0r]
    | some a =>
      have hempty : Finset.univ.filter (fun f : DegPoly P.toLdParams (P.m * P.d) => evalOpt line u f = some a) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun f _ => by rw [evalOpt_eq_none_of_not_mem hu f]; simp
      rw [hempty, Finset.sum_empty, hΦ0l, Measurement.postprocess_effect, hempty, Finset.sum_empty, hΨ0l]

set_option synthInstance.maxSize 400 in
private theorem evalClass_dist_bipartition (S : ProjectiveSetting P ε)
    (e : SixReg P S.toStrategy.ιA S.toStrategy.ιB ≃
      (S.toStrategy.ιA × PauliRegister P) ×
        ((S.toStrategy.ιB × PauliRegister P) × (PauliRegister P × PauliRegister P)))
    (pA pB : Placement) (hA : pA.side = .alice) (hB : pB.side = .bob)
    (hL : ∀ X : Op (S.ExpandedLocalSpace .alice),
      reindexOp e (heteroKron X (1 : Op ((S.toStrategy.ιB × PauliRegister P) ×
        (PauliRegister P × PauliRegister P)))) = S.place pA (hA ▸ X))
    (hR : ∀ Y : Op (S.ExpandedLocalSpace .bob),
      reindexOp e (heteroKron (1 : Op (S.toStrategy.ιA × PauliRegister P))
        (heteroKron Y (1 : Op (PauliRegister P × PauliRegister P)))) = S.place pB (hB ▸ Y))
    (A : LineDesc P.toLdParams × (Fin P.m → PauliScalar P) →
      Measurement (Option (PauliScalar P)) (S.ExpandedLocalSpace .alice))
    (B : LineDesc P.toLdParams × (Fin P.m → PauliScalar P) →
      Measurement (Option (PauliScalar P)) (S.ExpandedLocalSpace .bob))
    (As : LineDesc P.toLdParams × (Fin P.m → PauliScalar P) →
      Measurement (Option (PauliScalar P)) S.toStrategy.ιA)
    (Bs : LineDesc P.toLdParams × (Fin P.m → PauliScalar P) →
      Measurement (Option (PauliScalar P)) S.toStrategy.ιB)
    (hoverlap : ∀ s,
      (∑ o, DistanceCalculus.stateQForm S.psiHat
        (S.place pA (hA ▸ (A s).effect o) * S.place pB (hB ▸ (B s).effect o))) =
      ∑ o, DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron ((As s).effect o) ((Bs s).effect o))) :
    opFamilyDistSq (linePointDist P.toLdParams)
        (fun s a => S.place pA (hA ▸ (A s).effect a))
        (fun s a => S.place pB (hB ▸ (B s).effect a)) S.psiHat ≤
      2 * consistencyDefect (linePointDist P.toLdParams)
        (fun s a => heteroKron ((As s).effect a) 1)
        (fun s a => heteroKron 1 ((Bs s).effect a)) S.toStrategy.ψ ∧
    opFamilyDistSq (linePointDist P.toLdParams)
        (fun s a => S.place pA (hA ▸ (A s).effect a))
        (fun s a => S.place pB (hB ▸ (B s).effect a)) S.psiHat ≤ 4 := by
  let ψe := reindexState e S.psiHat
  have hψe : ‖ψe‖ = 1 := by rw [reindexState_norm_eq, psiHat_norm]
  let BR := fun s => DistanceCalculus.leftPlacedMeasurement (ιB := PauliRegister P × PauliRegister P) (B s)
  have hdist : opFamilyDistSq (linePointDist P.toLdParams)
        (fun s a => S.place pA (hA ▸ (A s).effect a))
        (fun s a => S.place pB (hB ▸ (B s).effect a)) S.psiHat =
      opFamilyDistSq (linePointDist P.toLdParams)
        (fun s a => heteroKron ((A s).effect a) 1)
        (fun s a => heteroKron 1 ((BR s).effect a)) ψe := by
    refine avgOver_congr _ _ _ fun s => Finset.sum_congr rfl fun a _ => ?_
    congr 1
    simp only [BR, DistanceCalculus.leftPlacedMeasurement, Measurement.ofSumEqOne]
    rw [WinImplications.norm_applyOperatorToState_reindexState, WinImplications.reindexOp_sub, hL, hR]
  rw [hdist]
  constructor
  · refine (WinImplications.opFamilyDistSq_placed_le_two_mul_consistencyDefect
      (linePointDist P.toLdParams) A BR ψe).trans (le_of_eq ?_)
    congr 1
    have hc1 := DistanceCalculus.consistencyDefect_eq_one_sub_overlap (linePointDist P.toLdParams)
      (fun s => DistanceCalculus.leftPlacedMeasurement (A s))
      (fun s => DistanceCalculus.rightPlacedMeasurement (BR s)) ψe
      (linePointDist_isProbability P.toLdParams) hψe
    have hc2 := DistanceCalculus.consistencyDefect_eq_one_sub_overlap (linePointDist P.toLdParams)
      (fun s => DistanceCalculus.leftPlacedMeasurement (As s))
      (fun s => DistanceCalculus.rightPlacedMeasurement (Bs s)) S.toStrategy.ψ
      (linePointDist_isProbability P.toLdParams) S.toStrategy.ψ_norm
    simp only [DistanceCalculus.leftPlacedMeasurement, DistanceCalculus.rightPlacedMeasurement,
      Measurement.ofSumEqOne] at hc1 hc2
    rw [hc1, hc2]
    congr 1
    refine avgOver_congr _ _ _ fun s => ?_
    calc
      (∑ o, DistanceCalculus.stateQForm ψe (heteroKron ((A s).effect o) 1 * heteroKron 1 ((BR s).effect o)))
          = ∑ o, DistanceCalculus.stateQForm S.psiHat (S.place pA (hA ▸ (A s).effect o) * S.place pB (hB ▸ (B s).effect o)) :=
            Finset.sum_congr rfl fun o _ => by
              simp only [BR, DistanceCalculus.leftPlacedMeasurement, Measurement.ofSumEqOne]
              rw [WinImplications.stateQForm_reindexState, WinImplications.reindexOp_mul, hL, hR]
      _ = ∑ o, DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron ((As s).effect o) ((Bs s).effect o)) := hoverlap s
      _ = _ := Finset.sum_congr rfl fun o _ => by
            simp only [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]
  · calc
      opFamilyDistSq (linePointDist P.toLdParams)
          (fun s a => heteroKron ((A s).effect a) 1) (fun s a => heteroKron 1 ((BR s).effect a)) ψe
          ≤ avgOver (linePointDist P.toLdParams) (fun _ => (4 : ℝ)) :=
        avgOver_mono _ _ _ fun s => DistanceCalculus.sum_norm_sub_apply_sq_le_four _ _ ψe hψe
          (measurement_sum_adjoint_mul_le_one (DistanceCalculus.leftPlacedMeasurement (A s)))
          (measurement_sum_adjoint_mul_le_one (DistanceCalculus.rightPlacedMeasurement (BR s)))
      _ = 4 := avgOver_const_of_isProbability _ (linePointDist_isProbability P.toLdParams) 4

end ProjectiveSetting

local instance pauliEdgeNonemptyLineMeasurement : Nonempty PauliEdge := pauliEdge_nonempty

def deltaLine (ε : ℝ) : ℝ := Real.sqrt ε

set_option synthInstance.maxSize 400 in
theorem exp_line_point_cons_explicit' :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε)
      (p₁ p₂ : Placement), p₁.IsOpposite p₂ → ∀ W : PauliKind,
      opFamilyDistSq (linePointDist P.toLdParams)
        (fun sample a => S.place p₁ ((S.lineEvalMeasExp p₁.side W sample.1 sample.2).effect a))
        (fun sample a => S.place p₂ ((S.pointMeasExpOption p₂.side W sample.2).effect a))
        S.psiHat ≤ 348 * deltaLine ε := by
  intro P ε S p₁ p₂ hopp W
  have hε : 0 ≤ ε := S.eps_nonneg
  have hsq : ∀ {x : ℝ}, 0 ≤ x → x ≤ 2 * (86 * ε) → x ≤ 4 → x ≤ 348 * deltaLine ε := by
    intro x hx0 hxa hx4
    have hsqrt : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    by_cases hε1 : ε ≤ 1
    · have hle : ε ≤ Real.sqrt ε := (Real.le_sqrt hε hε).mpr (by nlinarith)
      unfold deltaLine; nlinarith
    · have hone : 1 ≤ Real.sqrt ε := Real.one_le_sqrt.mpr (lt_of_not_ge hε1).le
      unfold deltaLine; nlinarith
  have hQ0 : ∀ (ψ : EuclideanSpace ℂ (SixReg P S.toStrategy.ιA S.toStrategy.ιB)),
      DistanceCalculus.stateQForm ψ 0 = 0 := fun ψ => by simp [DistanceCalculus.stateQForm, applyOperatorToState]
  have hQs0 : DistanceCalculus.stateQForm S.toStrategy.ψ 0 = 0 := by
    simp [DistanceCalculus.stateQForm, applyOperatorToState]
  have hLineH := fun side line f =>
    (Matrix.nonneg_iff_posSemidef.mp ((S.lineMeas side W line).pos f)).isHermitian
  have hPtH := fun side u b =>
    (Matrix.nonneg_iff_posSemidef.mp ((S.pointMeas side W u).pos b)).isHermitian
  have hTLH := fun line f => (Matrix.nonneg_iff_posSemidef.mp (tauLineProj_nonneg P W line f)).isHermitian
  have hTPH : ∀ (u : Fin P.m → PauliScalar P) (b : PauliScalar P),
      (ProjectiveSetting.tauPointProj W u b).IsHermitian := fun u b =>
    (Matrix.nonneg_iff_posSemidef.mp ((ProjectiveSetting.tauPointMeas (P := P) W u).pos b)).isHermitian
  have hcomm_aaBa : ∀ (X : Op (S.ExpandedLocalSpace .alice)) (Y : Op (S.ExpandedLocalSpace .bob)),
      S.place .AA' X * S.place .BA'' Y = S.place .BA'' Y * S.place .AA' X :=
    S.place_opposite_comm (ProjectiveSetting.aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      .AA' .BA'' rfl rfl (ProjectiveSetting.reindexOp_aaBaBipartition_left S)
      (ProjectiveSetting.reindexOp_aaBaBipartition_right S)
  have hcomm_abBb : ∀ (X : Op (S.ExpandedLocalSpace .alice)) (Y : Op (S.ExpandedLocalSpace .bob)),
      S.place .AB'' X * S.place .BB' Y = S.place .BB' Y * S.place .AB'' X :=
    S.place_opposite_comm (ProjectiveSetting.abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB)
      .AB'' .BB' rfl rfl (ProjectiveSetting.reindexOp_abBbBipartition_left S)
      (ProjectiveSetting.reindexOp_abBbBipartition_right S)
  cases p₁ <;> cases p₂ <;> simp only [Placement.IsOpposite] at hopp
  · obtain ⟨h1, h4⟩ := S.evalClass_dist_bipartition
      (ProjectiveSetting.aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB) .AA' .BA'' rfl rfl
      (ProjectiveSetting.reindexOp_aaBaBipartition_left S)
      (ProjectiveSetting.reindexOp_aaBaBipartition_right S)
      (fun s => S.lineEvalMeasExp .alice W s.1 s.2) (fun s => S.pointMeasExpOption .bob W s.2)
      (fun s => S.lineEvalMeas .alice W s.1 s.2) (fun s => S.pointMeasOption .bob W s.2)
      (fun s => ProjectiveSetting.overlap_evalClass_general P W
        (S.lineMeas .alice W s.1) (S.pointMeas .bob W s.2)
        (fun X Y => DistanceCalculus.stateQForm S.psiHat (S.place .AA' X * S.place .BA'' Y))
        (fun A B => DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B)) s.1 s.2
        (fun Y => by rw [S.place_zero, zero_mul, hQ0])
        (fun X => by rw [S.place_zero, mul_zero, hQ0])
        (fun t X Y => by rw [S.place_finset_sum, Finset.sum_mul, DistanceCalculus.stateQForm_finset_sum])
        (fun X t Y => by rw [S.place_finset_sum, Finset.mul_sum, DistanceCalculus.stateQForm_finset_sum])
        (fun hu f' f'' b' b'' => by
          rw [(S.stateQForm_place_two _ _ _ _ (hLineH .alice s.1 f') (hPtH .bob s.2 b')
            (hTLH s.1 f'') (hTPH s.2 b'')).1, stateQForm_eprState_tauLine_tauPoint P W s.1 s.2 hu f'' b''])
        (fun t A B => by rw [DistanceCalculus.heteroKron_finset_sum_left, DistanceCalculus.stateQForm_finset_sum])
        (fun B => by rw [show heteroKron (0 : Op S.toStrategy.ιA) B = 0 from Matrix.zero_kronecker _, hQs0])
        (fun A => by rw [show heteroKron A (0 : Op S.toStrategy.ιB) = 0 from Matrix.kronecker_zero _, hQs0])
        (S.expLineOp .alice W s.1) (fun _ => rfl)
        (fun o => (S.pointMeasExpOption .bob W s.2).effect o)
        (S.pointMeasExpOption_effect_none .bob W s.2)
        (fun a => by rw [S.pointMeasExpOption_effect_some]; exact S.expPointOp_eq_convolution .bob W s.2 a))
    exact hsq (DistanceCalculus.opFamilyDistSq_nonneg _ _ _ _)
      (h1.trans (mul_le_mul_of_nonneg_left (WinImplications.win_low_degree_explicit P ε S hε W) (by norm_num))) h4
  · rw [DistanceCalculus.opFamilyDistSq_symm]
    obtain ⟨h1, h4⟩ := S.evalClass_dist_bipartition
      (ProjectiveSetting.aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB) .AA' .BA'' rfl rfl
      (ProjectiveSetting.reindexOp_aaBaBipartition_left S)
      (ProjectiveSetting.reindexOp_aaBaBipartition_right S)
      (fun s => S.pointMeasExpOption .alice W s.2) (fun s => S.lineEvalMeasExp .bob W s.1 s.2)
      (fun s => S.pointMeasOption .alice W s.2) (fun s => S.lineEvalMeas .bob W s.1 s.2)
      (fun s => by
        simp_rw [hcomm_aaBa]
        exact ProjectiveSetting.overlap_evalClass_general P W
          (S.lineMeas .bob W s.1) (S.pointMeas .alice W s.2)
          (fun X Y => DistanceCalculus.stateQForm S.psiHat (S.place .BA'' X * S.place .AA' Y))
          (fun A B => DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron B A)) s.1 s.2
          (fun Y => by rw [S.place_zero, zero_mul, hQ0])
          (fun X => by rw [S.place_zero, mul_zero, hQ0])
          (fun t X Y => by rw [S.place_finset_sum, Finset.sum_mul, DistanceCalculus.stateQForm_finset_sum])
          (fun X t Y => by rw [S.place_finset_sum, Finset.mul_sum, DistanceCalculus.stateQForm_finset_sum])
          (fun hu f' f'' b' b'' => by
            rw [← hcomm_aaBa, (S.stateQForm_place_two _ _ _ _ (hPtH .alice s.2 b') (hLineH .bob s.1 f')
              (hTPH s.2 b'') (hTLH s.1 f'')).1, stateQForm_eprState_tauPoint_tauLine P W s.1 s.2 hu f'' b''])
          (fun t A B => by rw [DistanceCalculus.heteroKron_finset_sum_right, DistanceCalculus.stateQForm_finset_sum])
          (fun B => by rw [show heteroKron B (0 : Op S.toStrategy.ιB) = 0 from Matrix.kronecker_zero _, hQs0])
          (fun A => by rw [show heteroKron (0 : Op S.toStrategy.ιA) A = 0 from Matrix.zero_kronecker _, hQs0])
          (S.expLineOp .bob W s.1) (fun _ => rfl)
          (fun o => (S.pointMeasExpOption .alice W s.2).effect o)
          (S.pointMeasExpOption_effect_none .alice W s.2)
          (fun a => by rw [S.pointMeasExpOption_effect_some]; exact S.expPointOp_eq_convolution .alice W s.2 a))
    exact hsq (DistanceCalculus.opFamilyDistSq_nonneg _ _ _ _)
      (h1.trans (mul_le_mul_of_nonneg_left (WinImplications.win_low_degree_interchanged_explicit P ε S hε W) (by norm_num))) h4
  · rw [DistanceCalculus.opFamilyDistSq_symm]
    obtain ⟨h1, h4⟩ := S.evalClass_dist_bipartition
      (ProjectiveSetting.abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB) .AB'' .BB' rfl rfl
      (ProjectiveSetting.reindexOp_abBbBipartition_left S)
      (ProjectiveSetting.reindexOp_abBbBipartition_right S)
      (fun s => S.pointMeasExpOption .alice W s.2) (fun s => S.lineEvalMeasExp .bob W s.1 s.2)
      (fun s => S.pointMeasOption .alice W s.2) (fun s => S.lineEvalMeas .bob W s.1 s.2)
      (fun s => by
        simp_rw [hcomm_abBb]
        exact ProjectiveSetting.overlap_evalClass_general P W
          (S.lineMeas .bob W s.1) (S.pointMeas .alice W s.2)
          (fun X Y => DistanceCalculus.stateQForm S.psiHat (S.place .BB' X * S.place .AB'' Y))
          (fun A B => DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron B A)) s.1 s.2
          (fun Y => by rw [S.place_zero, zero_mul, hQ0])
          (fun X => by rw [S.place_zero, mul_zero, hQ0])
          (fun t X Y => by rw [S.place_finset_sum, Finset.sum_mul, DistanceCalculus.stateQForm_finset_sum])
          (fun X t Y => by rw [S.place_finset_sum, Finset.mul_sum, DistanceCalculus.stateQForm_finset_sum])
          (fun hu f' f'' b' b'' => by
            rw [← hcomm_abBb, (S.stateQForm_place_two _ _ _ _ (hPtH .alice s.2 b') (hLineH .bob s.1 f')
              (hTPH s.2 b'') (hTLH s.1 f'')).2, stateQForm_eprState_tauLine_tauPoint P W s.1 s.2 hu f'' b''])
          (fun t A B => by rw [DistanceCalculus.heteroKron_finset_sum_right, DistanceCalculus.stateQForm_finset_sum])
          (fun B => by rw [show heteroKron B (0 : Op S.toStrategy.ιB) = 0 from Matrix.kronecker_zero _, hQs0])
          (fun A => by rw [show heteroKron (0 : Op S.toStrategy.ιA) A = 0 from Matrix.zero_kronecker _, hQs0])
          (S.expLineOp .bob W s.1) (fun _ => rfl)
          (fun o => (S.pointMeasExpOption .alice W s.2).effect o)
          (S.pointMeasExpOption_effect_none .alice W s.2)
          (fun a => by rw [S.pointMeasExpOption_effect_some]; exact S.expPointOp_eq_convolution .alice W s.2 a))
    exact hsq (DistanceCalculus.opFamilyDistSq_nonneg _ _ _ _)
      (h1.trans (mul_le_mul_of_nonneg_left (WinImplications.win_low_degree_interchanged_explicit P ε S hε W) (by norm_num))) h4
  · obtain ⟨h1, h4⟩ := S.evalClass_dist_bipartition
      (ProjectiveSetting.abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB) .AB'' .BB' rfl rfl
      (ProjectiveSetting.reindexOp_abBbBipartition_left S)
      (ProjectiveSetting.reindexOp_abBbBipartition_right S)
      (fun s => S.lineEvalMeasExp .alice W s.1 s.2) (fun s => S.pointMeasExpOption .bob W s.2)
      (fun s => S.lineEvalMeas .alice W s.1 s.2) (fun s => S.pointMeasOption .bob W s.2)
      (fun s => ProjectiveSetting.overlap_evalClass_general P W
        (S.lineMeas .alice W s.1) (S.pointMeas .bob W s.2)
        (fun X Y => DistanceCalculus.stateQForm S.psiHat (S.place .AB'' X * S.place .BB' Y))
        (fun A B => DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B)) s.1 s.2
        (fun Y => by rw [S.place_zero, zero_mul, hQ0])
        (fun X => by rw [S.place_zero, mul_zero, hQ0])
        (fun t X Y => by rw [S.place_finset_sum, Finset.sum_mul, DistanceCalculus.stateQForm_finset_sum])
        (fun X t Y => by rw [S.place_finset_sum, Finset.mul_sum, DistanceCalculus.stateQForm_finset_sum])
        (fun hu f' f'' b' b'' => by
          rw [(S.stateQForm_place_two _ _ _ _ (hLineH .alice s.1 f') (hPtH .bob s.2 b')
            (hTLH s.1 f'') (hTPH s.2 b'')).2, stateQForm_eprState_tauPoint_tauLine P W s.1 s.2 hu f'' b''])
        (fun t A B => by rw [DistanceCalculus.heteroKron_finset_sum_left, DistanceCalculus.stateQForm_finset_sum])
        (fun B => by rw [show heteroKron (0 : Op S.toStrategy.ιA) B = 0 from Matrix.zero_kronecker _, hQs0])
        (fun A => by rw [show heteroKron A (0 : Op S.toStrategy.ιB) = 0 from Matrix.kronecker_zero _, hQs0])
        (S.expLineOp .alice W s.1) (fun _ => rfl)
        (fun o => (S.pointMeasExpOption .bob W s.2).effect o)
        (S.pointMeasExpOption_effect_none .bob W s.2)
        (fun a => by rw [S.pointMeasExpOption_effect_some]; exact S.expPointOp_eq_convolution .bob W s.2 a))
    exact hsq (DistanceCalculus.opFamilyDistSq_nonneg _ _ _ _)
      (h1.trans (mul_le_mul_of_nonneg_left (WinImplications.win_low_degree_explicit P ε S hε W) (by norm_num))) h4

end

end MIPStarRE.QPBT
