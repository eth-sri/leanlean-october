module

public import QPBT.Algebra.PauliTheorems
public import QPBT.Test.Soundness

@[expose] public section

open scoped BigOperators Matrix

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum MagicSquareRigidity

noncomputable section

abbrev QubitRegister (P : AdmissibleParams) :=
  Cube P.m × Fin P.model.basisDim → ZMod 2

noncomputable def idealQubitState (P : AdmissibleParams)
    {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (aux : EuclideanSpace ℂ (ιA' × ιB')) :
    EuclideanSpace ℂ ((ιA' × QubitRegister P) × (ιB' × QubitRegister P)) :=
  (EuclideanSpace.equiv ((ιA' × QubitRegister P) × (ιB' × QubitRegister P)) ℂ).symm
    (fun p => (EuclideanSpace.equiv (ιA' × ιB') ℂ aux (p.1.1, p.2.1)) *
      (EuclideanSpace.equiv (QubitRegister P × QubitRegister P) ℂ
        (eprState (QubitRegister P)) (p.1.2, p.2.2)))

structure QubitSoundnessWitness (P : AdmissibleParams) (S : Strategy (pauliBasisTest P)) where
  ιA' : Type
  ιB' : Type
  [ιAFintype : Fintype ιA']
  [ιBFintype : Fintype ιB']
  [ιADecidableEq : DecidableEq ιA']
  [ιBDecidableEq : DecidableEq ιB']
  φA : EuclideanSpace ℂ S.ιA →ₗᵢ[ℂ] EuclideanSpace ℂ (ιA' × QubitRegister P)
  φB : EuclideanSpace ℂ S.ιB →ₗᵢ[ℂ] EuclideanSpace ℂ (ιB' × QubitRegister P)
  aux : EuclideanSpace ℂ (ιA' × ιB')
  aux_norm : ‖aux‖ = 1

attribute [instance] QubitSoundnessWitness.ιAFintype QubitSoundnessWitness.ιBFintype
  QubitSoundnessWitness.ιADecidableEq QubitSoundnessWitness.ιBDecidableEq

noncomputable def qubitProjOnA'' (P : AdmissibleParams)
    {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (W : PauliKind) (u : PauliRegister P) :
    Op ((ιA' × QubitRegister P) × (ιB' × QubitRegister P)) :=
  fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then qubitPauliProj W (kappaVec P.model u) p.1.2 q.1.2 else 0

noncomputable def qubitProjOnB'' (P : AdmissibleParams)
    {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (W : PauliKind) (u : PauliRegister P) :
    Op ((ιA' × QubitRegister P) × (ιB' × QubitRegister P)) :=
  fun p q => if p.1 = q.1 ∧ p.2.1 = q.2.1 then qubitPauliProj W (kappaVec P.model u) p.2.2 q.2.2 else 0

noncomputable def liftedQubitAEffect {P : AdmissibleParams} {G : Game}
    (S : Strategy G) {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (φA : EuclideanSpace ℂ S.ιA →ₗᵢ[ℂ] EuclideanSpace ℂ (ιA' × QubitRegister P)) (M : Op S.ιA) :
    Op ((ιA' × QubitRegister P) × (ιB' × QubitRegister P)) :=
  heteroKron (conjIsometry φA M) 1

noncomputable def liftedQubitBEffect {P : AdmissibleParams} {G : Game}
    (S : Strategy G) {ιA' ιB' : Type*} [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB']
    (φB : EuclideanSpace ℂ S.ιB →ₗᵢ[ℂ] EuclideanSpace ℂ (ιB' × QubitRegister P)) (M : Op S.ιB) :
    Op ((ιA' × QubitRegister P) × (ιB' × QubitRegister P)) :=
  heteroKron 1 (conjIsometry φB M)

noncomputable def qubitOperatorDistanceA (P : AdmissibleParams) (S : Strategy (pauliBasisTest P))
    (w : QubitSoundnessWitness P S) (W : PauliKind) : ℝ :=
  ∑ u : PauliRegister P, ‖applyOperatorToState
    (liftedQubitAEffect S w.φA ((S.A (pauliQuestion P W)).effect (.pauliOutcome u)) -
      qubitProjOnA'' P W u) (idealQubitState P w.aux)‖ ^ 2

noncomputable def qubitOperatorDistanceB (P : AdmissibleParams) (S : Strategy (pauliBasisTest P))
    (w : QubitSoundnessWitness P S) (W : PauliKind) : ℝ :=
  ∑ u : PauliRegister P, ‖applyOperatorToState
    (liftedQubitBEffect S w.φB ((S.B (pauliQuestion P W)).effect (.pauliOutcome u)) -
      qubitProjOnB'' P W u) (idealQubitState P w.aux)‖ ^ 2

theorem pauli_soundness_qubit :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 < b ∧ b < 1 ∧
      ∀ (P : AdmissibleParams) (ε : ℝ), 0 ≤ ε →
        ∀ S : Strategy (pauliBasisTest P), 1 - ε ≤ S.value →
          ∃ w : QubitSoundnessWitness P S,
            ‖isometryTensor w.φA w.φB S.ψ - idealQubitState P w.aux‖ ≤ deltaQld a b ε P.m P.d P.q ∧
            (∀ W : PauliKind, qubitOperatorDistanceA P S w W ≤ deltaQld a b ε P.m P.d P.q) ∧
            ∀ W : PauliKind, qubitOperatorDistanceB P S w W ≤ deltaQld a b ε P.m P.d P.q := by
  classical
  obtain ⟨a, b, ha, hb, hb1, hsound⟩ := pauli_soundness
  refine ⟨a, b, ha, hb, hb1, fun P ε hε S hS => ?_⟩
  obtain ⟨w, hstate, hA, hB⟩ := hsound P ε hε S hS
  let eL (ι : Type) := Equiv.prodCongr (Equiv.refl ι) (quditQubitLabelEquiv (ι := Cube P.m) P.model)
  let eJ := Equiv.prodCongr (eL w.ιA') (eL w.ιB')
  let wq : QubitSoundnessWitness P S :=
    { ιA' := w.ιA', ιB' := w.ιB',
      φA := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eL w.ιA')).toLinearIsometry.comp w.φA,
      φB := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (eL w.ιB')).toLinearIsometry.comp w.φB,
      aux := w.aux, aux_norm := w.aux_norm }
  have hid : reindexState eJ (idealState P w.aux) = idealQubitState P w.aux := by
    have hepr : reindexState (Equiv.prodCongr (quditQubitLabelEquiv (ι := Cube P.m) P.model)
        (quditQubitLabelEquiv (ι := Cube P.m) P.model)) (eprState (PauliRegister P)) = eprState (QubitRegister P) := by
      ext p; change (if (quditQubitLabelEquiv P.model).symm p.1 = (quditQubitLabelEquiv P.model).symm p.2
        then (Real.sqrt (Fintype.card (PauliRegister P) : ℝ) : ℂ)⁻¹ else 0) = _
      rw [Fintype.card_congr (quditQubitLabelEquiv (ι := Cube P.m) P.model)]; simp only [Equiv.apply_eq_iff_eq]; rfl
    ext p; exact congrArg (fun st : EuclideanSpace ℂ (QubitRegister P × QubitRegister P) =>
      w.aux (p.1.1, p.2.1) * st (p.1.2, p.2.2)) hepr
  have hproj (W : PauliKind) (u : PauliRegister P) :
      Matrix.reindex (quditQubitLabelEquiv P.model) (quditQubitLabelEquiv P.model) (pauliProj W u) =
        qubitPauliProj W (kappaVec P.model u) := by
    ext r c; simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using
      congrFun (congrFun (pauliProj_reindex_quditQubitLabelEquiv P.model W u)
        ((quditQubitLabelEquiv P.model).symm r)) ((quditQubitLabelEquiv P.model).symm c)
  have herr (L R : Op ((w.ιA' × PauliRegister P) × (w.ιB' × PauliRegister P))) :
      ‖applyOperatorToState (Matrix.reindex eJ eJ L - Matrix.reindex eJ eJ R) (reindexState eJ (idealState P w.aux))‖ =
        ‖applyOperatorToState (L - R) (idealState P w.aux)‖ := by
    have hact (T : Op ((w.ιA' × PauliRegister P) × (w.ιB' × PauliRegister P))) :
        applyOperatorToState (Matrix.reindex eJ eJ T) (reindexState eJ (idealState P w.aux)) =
          reindexState eJ (applyOperatorToState T (idealState P w.aux)) := by
      ext p; change (T.submatrix eJ.symm eJ.symm *ᵥ (fun i => idealState P w.aux (eJ.symm i))) p = _
      rw [Matrix.submatrix_mulVec_equiv]; simp [Function.comp_def]; rfl
    change ‖applyOperatorToState (Matrix.reindex eJ eJ (L - R)) (reindexState eJ (idealState P w.aux))‖ = _
    rw [hact, reindexState_norm_eq]
  have hmat {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Fintype κ'] [DecidableEq κ'] (e : κ ≃ κ')
      (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (r : κ') (i : ι) :
      isometryMatrix ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.comp φ) r i =
        isometryMatrix φ (e.symm r) i := by
    simp [isometryMatrix_apply]
  have hconj {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      [Fintype κ'] [DecidableEq κ'] (e : κ ≃ κ')
      (φ : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ) (M : Op ι) (r c : κ') :
      conjIsometry ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.comp φ) M r c =
        conjIsometry φ M (e.symm r) (e.symm c) := by
    simp [conjIsometry_eq, Matrix.mul_apply, hmat]
  refine ⟨wq, ?_, fun W => ?_, fun W => ?_⟩
  · have hst_eq : isometryTensor wq.φA wq.φB S.ψ = reindexState eJ (isometryTensor w.φA w.φB S.ψ) := by
      ext p; simp [isometryTensor_apply_eq, reindexState, wq, hmat, eJ]
    have hst : ‖isometryTensor wq.φA wq.φB S.ψ - idealQubitState P wq.aux‖ =
        ‖isometryTensor w.φA w.φB S.ψ - idealState P w.aux‖ := by
      rw [hst_eq, show idealQubitState P wq.aux = reindexState eJ (idealState P w.aux) from hid.symm,
        show reindexState eJ (isometryTensor w.φA w.φB S.ψ) - reindexState eJ (idealState P w.aux) =
          reindexState eJ (isometryTensor w.φA w.φB S.ψ - idealState P w.aux) from rfl,
        reindexState_norm_eq]
    exact hst.trans_le hstate
  · refine (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)).trans (hA W)
    have hL : Matrix.reindex eJ eJ (liftedAEffect S w.φA ((S.A (pauliQuestion P W)).effect (.pauliOutcome u))) =
        liftedQubitAEffect S wq.φA ((S.A (pauliQuestion P W)).effect (.pauliOutcome u)) := by
      ext r c
      simp [liftedAEffect, liftedQubitAEffect, heteroKron, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kronecker, Matrix.one_apply, wq, hconj, eJ]
    have hR : Matrix.reindex eJ eJ (pauliProjOnA'' P W u) = qubitProjOnA'' P W u := by
      ext r c
      have hrc := congrFun (congrFun (hproj W u) r.1.2) c.1.2
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hrc
      simp [pauliProjOnA'', qubitProjOnA'', Matrix.reindex_apply, Matrix.submatrix_apply,
        eJ, eL, Prod.ext_iff, ← hrc]
    have hn := herr (liftedAEffect S w.φA ((S.A (pauliQuestion P W)).effect (.pauliOutcome u))) (pauliProjOnA'' P W u)
    rw [hL, hR, hid] at hn; exact congrArg (· ^ 2) hn
  · refine (le_of_eq (Finset.sum_congr rfl fun u _ => ?_)).trans (hB W)
    have hL : Matrix.reindex eJ eJ (liftedBEffect S w.φB ((S.B (pauliQuestion P W)).effect (.pauliOutcome u))) =
        liftedQubitBEffect S wq.φB ((S.B (pauliQuestion P W)).effect (.pauliOutcome u)) := by
      ext r c
      simp [liftedBEffect, liftedQubitBEffect, heteroKron, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kronecker, Matrix.one_apply, wq, hconj, eJ]
    have hR : Matrix.reindex eJ eJ (pauliProjOnB'' P W u) = qubitProjOnB'' P W u := by
      ext r c
      have hrc := congrFun (congrFun (hproj W u) r.2.2) c.2.2
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at hrc
      simp [pauliProjOnB'', qubitProjOnB'', Matrix.reindex_apply, Matrix.submatrix_apply,
        eJ, eL, Prod.ext_iff, ← hrc]
    have hn := herr (liftedBEffect S w.φB ((S.B (pauliQuestion P W)).effect (.pauliOutcome u))) (pauliProjOnB'' P W u)
    rw [hL, hR, hid] at hn; exact congrArg (· ^ 2) hn

end

end MIPStarRE.QPBT
