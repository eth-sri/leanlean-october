module

public import QPBT.Combining.Points
public import QPBT.Games.Sandwich.Support
public import QPBT.Observables.ExpandedPlacement

/-! # Expanded two-player state and correlation transport -/

@[expose] public section

set_option synthInstance.maxSize 400

open scoped BigOperators MatrixOrder ComplexOrder

namespace MIPStarRE.QPBT.ExtendedLineGame

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.Quantum ProjectiveSetting

noncomputable section

variable {P : AdmissibleParams} {epsilon deltaQ deltaL : ℝ}

/-- The supplied completed line-point defect on the six-register state. -/
def completedLinePointDefect {setting : ProjectiveSetting P epsilon}
    {points : CombinedPointsWitness setting deltaQ}
    (lines : ExtendedLinesWitness setting points deltaL)
    (linePlacement pointPlacement : Placement)
    (law : Distribution (DirectLineDesc P.extendedDirectLd ×
      (Fin P.extendedDirectLd.m → DirectScalarQ P.extendedDirectLd))) : ℝ :=
  consistencyDefect law
    (fun s a => setting.place linePlacement
      (((lines.Qline linePlacement.side s.1).postprocess
        (fun c => (directEvalOpt s.1 s.2 c).map (extendedDirectScalarEquiv P))).effect a))
    (fun s a => setting.place pointPlacement
      (((points.Q pointPlacement.side (projX (directPointToPauli P s.2))
        (projZ (directPointToPauli P s.2))).postprocess fun v =>
          some (directPointToPauli P s.2 (alphaVar P.m) * v.1 +
            directPointToPauli P s.2 (betaVar P.m) * v.2)).effect a))
    setting.psiHat

/-- The bipartite state on the two expanded local spaces with one shared EPR pair. -/
def pairState (setting : ProjectiveSetting P epsilon) :
    EuclideanSpace ℂ (setting.ExpandedLocalSpace .alice × setting.ExpandedLocalSpace .bob) :=
  reindexState prodShuffle (vecTensor setting.toStrategy.ψ (eprState (PauliRegister P)))

/-- The two-player state is normalized. -/
theorem pairState_norm (setting : ProjectiveSetting P epsilon) : ‖pairState setting‖ = 1 := by
  change ‖reindexState prodShuffle
    (vecTensor setting.toStrategy.ψ (eprState (PauliRegister P)))‖ = 1
  rw [reindexState_norm_eq, vecTensor_norm_eq, setting.toStrategy.ψ_norm, eprState_norm, mul_one]

private theorem stateQForm_pairState_eq_of_bipartition (setting : ProjectiveSetting P epsilon)
    (b : SixReg P setting.toStrategy.ιA setting.toStrategy.ιB ≃
      setting.ExpandedLocalSpace .alice ×
        (setting.ExpandedLocalSpace .bob × (PauliRegister P × PauliRegister P)))
    (A : Op (setting.ExpandedLocalSpace .alice)) (B : Op (setting.ExpandedLocalSpace .bob))
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (pA pB : Op (SixReg P setting.toStrategy.ιA setting.toStrategy.ιB))
    (hL : reindexOp b (heteroKron A 1) = pA)
    (hR : reindexOp b (heteroKron 1 (heteroKron B (1 : Op (PauliRegister P × PauliRegister P)))) = pB)
    (hψ : reindexState (b.trans (Equiv.prodAssoc _ _ _).symm) setting.psiHat =
      vecTensor (pairState setting) (eprState (PauliRegister P))) :
    DistanceCalculus.stateQForm (pairState setting) (heteroKron A B) =
      DistanceCalculus.stateQForm setting.psiHat (pA * pB) := by
  let I : Op (PauliRegister P × PauliRegister P) := 1
  have hop : reindexOp (b.trans (Equiv.prodAssoc _ _ _).symm) (heteroKron (heteroKron A B) I) =
      pA * pB := by
    change reindexOp b (reindexOp (Equiv.prodAssoc _ _ _).symm (heteroKron (heteroKron A B) I)) = _
    rw [show reindexOp (Equiv.prodAssoc _ _ _).symm (heteroKron (heteroKron A B) I) =
        heteroKron A (heteroKron B I) from Matrix.kronecker_assoc A B I,
      show heteroKron A (heteroKron B I) =
        heteroKron A 1 * heteroKron 1 (heteroKron B I) by
      rw [heteroKron_mul, Matrix.mul_one, Matrix.one_mul]]
    exact (WinImplications.reindexOp_mul _ _ _).trans (congrArg₂ (· * ·) hL hR)
  calc DistanceCalculus.stateQForm (pairState setting) (heteroKron A B)
      = DistanceCalculus.stateQForm (vecTensor (pairState setting) (eprState (PauliRegister P)))
          (heteroKron (heteroKron A B) I) := by
        rw [stateQForm_vecTensor_heteroKron _ _ _ _ (heteroKron_isHermitian A B hA hB)
          Matrix.isHermitian_one]
        simp [stateQForm_one_eq_norm_sq, eprState_norm]
    _ = DistanceCalculus.stateQForm setting.psiHat (pA * pB) := by
        rw [← hψ, WinImplications.stateQForm_reindexState, hop]

/-- Born correlation transport for the `AA'`--`BA''` placement. -/
theorem stateQForm_pairState_eq_AA'_BA'' (setting : ProjectiveSetting P epsilon)
    (A : Op (setting.ExpandedLocalSpace .alice)) (B : Op (setting.ExpandedLocalSpace .bob))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    DistanceCalculus.stateQForm (pairState setting) (heteroKron A B) =
      DistanceCalculus.stateQForm setting.psiHat
        (setting.place .AA' A * setting.place .BA'' B) :=
  stateQForm_pairState_eq_of_bipartition setting (aaBaBipartition P _ _) A B hA hB _ _
    (reindexOp_aaBaBipartition_left setting A) (reindexOp_aaBaBipartition_right setting B) rfl

/-- Born correlation transport for the `AB''`--`BB'` placement. -/
theorem stateQForm_pairState_eq_AB''_BB' (setting : ProjectiveSetting P epsilon)
    (A : Op (setting.ExpandedLocalSpace .alice)) (B : Op (setting.ExpandedLocalSpace .bob))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    DistanceCalculus.stateQForm (pairState setting) (heteroKron A B) =
      DistanceCalculus.stateQForm setting.psiHat
        (setting.place .AB'' A * setting.place .BB' B) := by
  refine stateQForm_pairState_eq_of_bipartition setting (abBbBipartition P _ _) A B hA hB _ _
    (reindexOp_abBbBipartition_left setting A) (reindexOp_abBbBipartition_right setting B) ?_
  ext p
  have hswap := congrArg (fun v : EuclideanSpace ℂ (PauliRegister P × PauliRegister P) =>
    v (p.1.1.2, p.1.2.2)) (reindexState_prodComm_eprState (PauliRegister P))
  change eprState (PauliRegister P) (p.1.2.2, p.1.1.2) =
    eprState (PauliRegister P) (p.1.1.2, p.1.2.2) at hswap
  change (setting.toStrategy.ψ (p.1.1.1, p.1.2.1) * eprState (PauliRegister P) p.2) *
      eprState (PauliRegister P) (p.1.2.2, p.1.1.2) =
    (setting.toStrategy.ψ (p.1.1.1, p.1.2.1) * eprState (PauliRegister P) (p.1.1.2, p.1.2.2)) *
      eprState (PauliRegister P) p.2
  rw [hswap]; ring

/-- Transport arbitrary POVM consistency to both heterogeneous expanded placements. -/
theorem placed_consistency_pairState (S : ProjectiveSetting P epsilon) {X α : Type*}
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
    (μ : Distribution X) (A : X → Measurement α (S.ExpandedLocalSpace .alice))
    (B : X → Measurement α (S.ExpandedLocalSpace .bob)) :
    (consistencyDefect μ (fun x a => S.place .AA' ((A x).effect a))
      (fun x a => S.place .BA'' ((B x).effect a)) S.psiHat =
      consistencyDefect μ (fun x a => heteroKron ((A x).effect a) 1)
        (fun x a => heteroKron 1 ((B x).effect a)) (pairState S)) ∧
    (consistencyDefect μ (fun x a => S.place .BB' ((B x).effect a))
      (fun x a => S.place .AB'' ((A x).effect a)) S.psiHat =
      consistencyDefect μ (fun x a => heteroKron ((A x).effect a) 1)
        (fun x a => heteroKron 1 ((B x).effect a)) (pairState S)) := by
  have hA (x : X) (a : α) := (Matrix.nonneg_iff_posSemidef.mp ((A x).pos a)).isHermitian
  have hB (x : X) (a : α) := (Matrix.nonneg_iff_posSemidef.mp ((B x).pos a)).isHermitian
  constructor
  · refine avgOver_congr _ _ _ fun x => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · simp only [DistanceCalculus.consistency_term_eq_stateQForm,
        DistanceCalculus.placed_product_stateQForm_eq]
      exact (stateQForm_pairState_eq_AA'_BA'' S _ _ (hA x a) (hB x b)).symm
  · refine avgOver_congr _ _ _ fun x => (Finset.sum_comm).trans <|
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, Ne.symm hab, if_false, DistanceCalculus.consistency_term_eq_stateQForm,
        DistanceCalculus.placed_product_stateQForm_eq]
      rw [S.place_comm .BB' .AB'' trivial]
      exact (stateQForm_pairState_eq_AB''_BB' S _ _ (hA x a) (hB x b)).symm

end

end MIPStarRE.QPBT.ExtendedLineGame
