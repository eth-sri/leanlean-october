module

public import QPBT.Games.ErrorFunctions
public import QPBT.Observables.ExpandedCommutation

@[expose] public section

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum

noncomputable section

local instance pauliEdgeNonemptyPointConsistency : Nonempty PauliEdge := pauliEdge_nonempty

theorem point_self_consistency_le {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (W : PauliKind) :
    consistencyDefect (uniformDistribution (Fin P.m → PauliScalar P))
        (fun u a => heteroKron ((S.pointMeas .alice W u).effect a) 1)
        (fun u a => heteroKron 1 ((S.pointMeas .bob W u).effect a))
        S.toStrategy.ψ ≤ (Fintype.card PauliEdge : ℝ) * ε := by
  let X := Fin P.m → PauliScalar P
  have hm := WinImplications.consistencyDefect_postprocess_eq_mismatch
    (X := X) (uniformDistribution X) S.toStrategy
    (ProjectiveSetting.pointQuestion P W) (ProjectiveSetting.pointQuestion P W)
    (fun _ => ProjectiveSetting.pointAnswerOrZero) (fun _ => ProjectiveSetting.pointAnswerOrZero)
  change consistencyDefect (uniformDistribution X)
    (fun u c => heteroKron (((S.toStrategy.A (ProjectiveSetting.pointQuestion P W u)).postprocess
      ProjectiveSetting.pointAnswerOrZero).effect c) 1)
    (fun u c => heteroKron 1 (((S.toStrategy.B (ProjectiveSetting.pointQuestion P W u)).postprocess
      ProjectiveSetting.pointAnswerOrZero).effect c)) S.toStrategy.ψ ≤ _
  let g : X → ℝ := fun u => outcomeEventWeight S.toStrategy
    (ProjectiveSetting.pointQuestion P W u) (ProjectiveSetting.pointQuestion P W u)
    (fun A B => ProjectiveSetting.pointAnswerOrZero A ≠ ProjectiveSetting.pointAnswerOrZero B)
  rw [hm, ← (WinImplications.avgOver_pauliToLd_uniform P W (fun z => g z.point)).trans
    (WinImplications.avgOver_ldPoint_uniform P.toLdParams g)]
  refine (avgOver_mono _ _ _ fun z =>
    (outcome_event_weight_mono _ _ _ _ _ fun A B hne hAB =>
      hne (congrArg ProjectiveSetting.pointAnswerOrZero hAB)).trans
      (WinImplications.loopMismatch_le_rejection S (.point W) z)).trans
    (WinImplications.fixedEdgeRejection_le_error S _)

theorem leftPlacedMeasurement_postprocess_effect
    {α β ι κ : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Measurement α ι) (f : α → β) (b : β) :
    ((DistanceCalculus.leftPlacedMeasurement (ιB := κ) M).postprocess f).effect b =
      heteroKron ((M.postprocess f).effect b) (1 : Op κ) := by
  rw [Measurement.postprocess_effect, Measurement.postprocess_effect]
  exact leftTensor_finset_sum _ _

namespace ProjectiveSetting

set_option synthInstance.maxSize 400 in
private theorem expPointDist_bipartition_le {P : AdmissibleParams} {ε : ℝ}
    (S : ProjectiveSetting P ε) (W : PauliKind)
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
    (hfact : ∀ (A : Op S.toStrategy.ιA) (B : Op S.toStrategy.ιB) (T : Op (PauliRegister P)),
      A.IsHermitian → B.IsHermitian → T.IsHermitian →
      DistanceCalculus.stateQForm S.psiHat
        (S.place pA (hA ▸ heteroKron A T) * S.place pB (hB ▸ heteroKron B T)) =
      DistanceCalculus.stateQForm S.toStrategy.ψ (heteroKron A B) *
        DistanceCalculus.stateQForm (eprState (PauliRegister P)) (heteroKron T T)) :
    opFamilyDistSq (uniformDistribution (Fin P.m → PauliScalar P))
        (fun u a => S.place pA (hA ▸ (S.pointMeasExp .alice W u).effect a))
        (fun u a => S.place pB (hB ▸ (S.pointMeasExp .bob W u).effect a))
        S.psiHat ≤ 2 * ((Fintype.card PauliEdge : ℝ) * ε) := by
  let X := Fin P.m → PauliScalar P
  let R := PauliRegister P
  let μ := uniformDistribution X
  let add : PauliScalar P × PauliScalar P → PauliScalar P := fun p => p.1 + p.2
  let fineA : X → Measurement (PauliScalar P × PauliScalar P) (S.toStrategy.ιA × R) :=
    fun u => S.pointTauMeas .alice W u
  let fineB : X → Measurement (PauliScalar P × PauliScalar P) ((S.toStrategy.ιB × R) × (R × R)) :=
    fun u => DistanceCalculus.leftPlacedMeasurement (ιB := R × R) (S.pointTauMeas .bob W u)
  have hgroup : ‖reindexState e S.psiHat‖ = 1 := by rw [reindexState_norm_eq, psiHat_norm]
  have hfine_eq :
      consistencyDefect μ
          (fun u p => heteroKron ((fineA u).effect p) (1 : Op ((S.toStrategy.ιB × R) × (R × R))))
          (fun u p => heteroKron (1 : Op (S.toStrategy.ιA × R)) ((fineB u).effect p))
          (reindexState e S.psiHat) =
        consistencyDefect μ
          (fun u a => heteroKron ((S.pointMeas .alice W u).effect a) 1)
          (fun u a => heteroKron 1 ((S.pointMeas .bob W u).effect a)) S.toStrategy.ψ := by
    have hc1 := DistanceCalculus.consistencyDefect_eq_one_sub_overlap μ
      (fun u => DistanceCalculus.leftPlacedMeasurement (fineA u))
      (fun u => DistanceCalculus.rightPlacedMeasurement (fineB u)) (reindexState e S.psiHat)
      (uniformDistribution_isProbability X) hgroup
    have hc2 := DistanceCalculus.consistencyDefect_eq_one_sub_overlap μ
      (fun u => DistanceCalculus.leftPlacedMeasurement (S.pointMeas .alice W u))
      (fun u => DistanceCalculus.rightPlacedMeasurement (S.pointMeas .bob W u)) S.toStrategy.ψ
      (uniformDistribution_isProbability X) S.toStrategy.ψ_norm
    simp only [DistanceCalculus.leftPlacedMeasurement, DistanceCalculus.rightPlacedMeasurement,
      Measurement.ofSumEqOne] at hc1 hc2
    rw [hc1, hc2]; congr 1
    refine avgOver_congr _ _ _ fun u => ?_
    have hterm (p : PauliScalar P × PauliScalar P) :
        DistanceCalculus.stateQForm (reindexState e S.psiHat)
            (heteroKron ((fineA u).effect p) 1 * heteroKron 1 ((fineB u).effect p)) =
          DistanceCalculus.stateQForm S.toStrategy.ψ
              (heteroKron ((S.pointMeas .alice W u).effect p.1) ((S.pointMeas .bob W u).effect p.1)) *
            DistanceCalculus.stateQForm (eprState R) (heteroKron (tauPointProj W u p.2) (tauPointProj W u p.2)) := by
      simp only [fineA, fineB, DistanceCalculus.leftPlacedMeasurement, Measurement.ofSumEqOne]
      rw [WinImplications.stateQForm_reindexState, WinImplications.reindexOp_mul, hL, hR]
      exact hfact _ _ _
        (Matrix.nonneg_iff_posSemidef.mp ((S.pointMeas .alice W u).pos p.1)).isHermitian
        (Matrix.nonneg_iff_posSemidef.mp ((S.pointMeas .bob W u).pos p.1)).isHermitian
        (Matrix.nonneg_iff_posSemidef.mp ((tauPointMeas (P := P) W u).pos p.2)).isHermitian
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    calc
      (∑ x, ∑ y, DistanceCalculus.stateQForm S.toStrategy.ψ
          (heteroKron ((S.pointMeas .alice W u).effect x) ((S.pointMeas .bob W u).effect x)) *
        DistanceCalculus.stateQForm (eprState R) (heteroKron (tauPointProj W u y) (tauPointProj W u y)))
        = (∑ x, DistanceCalculus.stateQForm S.toStrategy.ψ
            (heteroKron ((S.pointMeas .alice W u).effect x) ((S.pointMeas .bob W u).effect x))) *
          ∑ y, DistanceCalculus.stateQForm (eprState R) (heteroKron (tauPointProj W u y) (tauPointProj W u y)) := by
            rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = _ := by
            rw [sum_tauPointProj_pair_stateQForm_eprState, mul_one]
            simp_rw [DistanceCalculus.placed_product_stateQForm_eq]
  have hdist := WinImplications.opFamilyDistSq_placed_le_of_consistencyDefect_le μ
    (fun u => (fineA u).postprocess add) (fun u => (fineB u).postprocess add) (reindexState e S.psiHat)
    ((consistencyDefect_postprocess_le μ fineA fineB (reindexState e S.psiHat) add).trans
      (hfine_eq.le.trans (point_self_consistency_le S W)))
  refine (le_of_eq (avgOver_congr _ _ _ fun u => Finset.sum_congr rfl fun a _ => ?_)).trans hdist
  congr 1
  have hAeff : ((fineA u).postprocess add).effect a = (S.pointMeasExp .alice W u).effect a :=
    (S.pointMeasExp_effect_eq_pointTauMeas_postprocess .alice W u a).symm
  have hBeff : ((fineB u).postprocess add).effect a =
      heteroKron ((S.pointMeasExp .bob W u).effect a) (1 : Op (R × R)) := by
    rw [show ((fineB u).postprocess add).effect a =
        heteroKron (((S.pointTauMeas .bob W u).postprocess add).effect a) (1 : Op (R × R)) from
      leftPlacedMeasurement_postprocess_effect (S.pointTauMeas .bob W u) add a,
      ← S.pointMeasExp_effect_eq_pointTauMeas_postprocess .bob W u a]
  dsimp only
  rw [hAeff, hBeff, WinImplications.norm_applyOperatorToState_reindexState,
    WinImplications.reindexOp_sub, hL, hR]

end ProjectiveSetting

def Placement.IsOpposite : Placement → Placement → Prop
  | .AA', .BA'' => True
  | .BA'', .AA' => True
  | .BB', .AB'' => True
  | .AB'', .BB' => True
  | _, _ => False

set_option synthInstance.maxSize 400 in
theorem exp_point_self_cons_explicit :
    ∀ (P : AdmissibleParams) (ε : ℝ) (S : ProjectiveSetting P ε)
      (p₁ p₂ : Placement), p₁.IsOpposite p₂ →
      ∀ W : PauliKind,
        opFamilyDistSq (uniformDistribution (Fin P.m → PauliScalar P))
          (fun u a => S.place p₁ ((S.pointMeasExp p₁.side W u).effect a))
          (fun u a => S.place p₂ ((S.pointMeasExp p₂.side W u).effect a))
          S.psiHat ≤ 172 * ε := by
  intro P ε S p₁ p₂ hopp W
  have h1 := ProjectiveSetting.expPointDist_bipartition_le S W
    (ProjectiveSetting.aaBaBipartition P S.toStrategy.ιA S.toStrategy.ιB) .AA' .BA'' rfl rfl
    (ProjectiveSetting.reindexOp_aaBaBipartition_left S)
    (ProjectiveSetting.reindexOp_aaBaBipartition_right S)
    (ProjectiveSetting.stateQForm_place_AA'_mul_BA'' S)
  have h2 := ProjectiveSetting.expPointDist_bipartition_le S W
    (ProjectiveSetting.abBbBipartition P S.toStrategy.ιA S.toStrategy.ιB) .AB'' .BB' rfl rfl
    (ProjectiveSetting.reindexOp_abBbBipartition_left S)
    (ProjectiveSetting.reindexOp_abBbBipartition_right S)
    (ProjectiveSetting.stateQForm_place_AB''_mul_BB' S)
  have hcard : 2 * ((Fintype.card PauliEdge : ℝ) * ε) = 172 * ε := by
    simp only [pauli_edge_card, Nat.cast_ofNat]; ring
  rw [hcard] at h1 h2
  cases p₁ <;> cases p₂ <;> simp only [Placement.IsOpposite] at hopp
  · exact h1
  · rw [DistanceCalculus.opFamilyDistSq_symm]; exact h1
  · rw [DistanceCalculus.opFamilyDistSq_symm]; exact h2
  · exact h2

end

end MIPStarRE.QPBT
