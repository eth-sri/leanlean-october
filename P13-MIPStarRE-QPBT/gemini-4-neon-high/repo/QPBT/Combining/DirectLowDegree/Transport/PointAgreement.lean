module

public import QPBT.Combining.DirectLowDegree.Transport.BranchComparison
public import QPBT.Combining.DirectLowDegree.Transport.Consistency
public import QPBT.Combining.DirectLowDegree.Transport.SeedFiberValue

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

private lemma directLdPointPair_consistencyDefect_le
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (hS : S.IsProjective)
    (ε : ℝ) (hwin : 1 - ε ≤ S.value) :
    consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u a => heteroKron
          (((S.A (directLdPointQuestionOf D u)).postprocess
            (directLdPointValuesOrZero D)).effect a) 1)
        (fun u a => heteroKron 1
          (((S.B (directLdPointQuestionOf D u)).postprocess
            (directLdPointValuesOrZero D)).effect a)) S.ψ ≤ 9 * ε := by
  classical
  let PA : (Fin D.m → DirectScalarQ D) → ProjMeas (Fin D.k → DirectScalarQ D) S.ιA := fun u =>
    ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (S.A (directLdPointQuestionOf D u)) (hS.1 _))
      (directLdPointValuesOrZero D)
  let PB : (Fin D.m → DirectScalarQ D) → ProjMeas (Fin D.k → DirectScalarQ D) S.ιB := fun u =>
    ProjMeas.postprocess (matrixMeasurementToLDTProjMeas (S.B (directLdPointQuestionOf D u)) (hS.2 _))
      (directLdPointValuesOrZero D)
  have hconsrel : ConsRel (strategyQuantumState S)
      (uniformDistribution (Fin D.m → DirectScalarQ D))
      (fun u => (PA u).toSubMeas) (fun u => (PB u).toSubMeas) (9 * ε) := by
    refine ⟨?_⟩
    have hpt : avgOver (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u => directRejectedMass D S (directLdPointQuestionOf D u) (directLdPointQuestionOf D u)) =
        directLdBranchRejectionProbability D S (.point, .point) := by
      let f : (Fin D.m → DirectScalarQ D) → ℝ := fun p =>
        directRejectedMass D S (directLdPointQuestionOf D p) (directLdPointQuestionOf D p)
      exact (avgOver_uniform_fst f).symm.trans
        (avgOver_uniform_equiv_fst (directLdSpaceSplitEquiv D) (fun pi => f pi.1)).symm
    have hnine : directLdBranchRejectionProbability D S (.point, .point) ≤ 9 * ε := by
      have hsum : directLdRejectionProbability D S =
          (Fintype.card (LdType × LdType) : ℝ)⁻¹ *
            ∑ t : LdType × LdType, directLdBranchRejectionProbability D S t :=
        avgOver_uniform_eq_inv_card_mul_sum _
      rw [show Fintype.card (LdType × LdType) = 9 by decide] at hsum
      have hsingle := Finset.single_le_sum (f := directLdBranchRejectionProbability D S)
        (fun t _ => directLdBranchRejectionProbability_nonneg D S t) (Finset.mem_univ (.point, .point))
      have hrej : directLdRejectionProbability D S ≤ ε := by
        rw [directLdRejectionProbability_eq_one_sub_value]; linarith
      norm_num at hsum; linarith
    refine (avgOver_mono _ _ _ fun u =>
      qBipartiteConsDefect_le_directRejectedMass D S hS
        (directLdPointQuestionOf D u) (directLdPointQuestionOf D u)
        (directLdPointValuesOrZero D) (directLdPointValuesOrZero D) fun a b h => by
          cases a <;> cases b <;>
            simp [directLdWinPredicate, directLdPointQuestionOf, validDirectLdAnswer] at h
          subst h; rfl).trans (hpt.trans_le hnine)
  refine (consistencyDefect_congr _ _ _ _ _ S.ψ
    (fun _ _ => by simp only [PA, ProjMeas.postprocess, SubMeas.postprocess_outcome,
      matrixMeasurementToLDTProjMeas_outcome, Quantum.Measurement.postprocess_effect])
    (fun _ _ => by simp only [PB, ProjMeas.postprocess, SubMeas.postprocess_outcome,
      matrixMeasurementToLDTProjMeas_outcome, Quantum.Measurement.postprocess_effect])).trans_le
    (strategyConsRel_consistencyDefect_le S _ (uniformDistribution_isProbability _) PA PB (9 * ε) hconsrel)

theorem ldPointPair_consistencyDefect_le
    (L : LdParams) (S : Strategy (ldGame L)) (hS : S.IsProjective)
    (ε : ℝ) (hwin : 1 - ε ≤ S.value) :
    consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
        (fun u a => heteroKron
          (((S.A (ldPointQuestionOf L u)).postprocess
            (ldPointValuesOrZero L)).effect a) 1)
        (fun u a => heteroKron 1
          (((S.B (ldPointQuestionOf L u)).postprocess
            (ldPointValuesOrZero L)).effect a)) S.ψ ≤ 9 * ε := by
  classical
  let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  have havg : ∀ M : Op S.ιB,
      averageDiagonalBlock (Matrix.blockDiagonal fun _ : Fin (L.q / L.m) => M) = M := fun M => by
    have hsub : ∀ r : Fin (L.q / L.m),
        (Matrix.blockDiagonal fun _ : Fin (L.q / L.m) => M).submatrix (·, r) (·, r) = M := fun r => by
      ext i j; simp [Matrix.blockDiagonal_apply_eq]
    have hcard : (Fintype.card (Fin (L.q / L.m)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    unfold averageDiagonalBlock
    simp only [hsub, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hcomp : consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
      (fun u a => heteroKron ((((ldStrategyToDirect L S).A
        (directLdPointQuestionOf L.toDirectLdParams u)).postprocess
          (directLdPointValuesOrZero L.toDirectLdParams)).effect a) 1)
      (fun u a => heteroKron 1 ((((ldStrategyToDirect L S).B
        (directLdPointQuestionOf L.toDirectLdParams u)).postprocess
          (directLdPointValuesOrZero L.toDirectLdParams)).effect a))
      (ldStrategyToDirect L S).ψ =
    consistencyDefect (uniformDistribution (Fin L.m → ScalarQ L))
      (fun u a => heteroKron (((S.A (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L)).effect a) 1)
      (fun u a => heteroKron 1 (((S.B (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L)).effect a)) S.ψ :=
    (consistencyDefect_congr _ _
      (fun u a => heteroKron (Matrix.blockDiagonal fun _ =>
        ((S.A (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L)).effect a) 1) _
      (fun u a => heteroKron 1 (Matrix.blockDiagonal fun _ =>
        ((S.B (ldPointQuestionOf L u)).postprocess (ldPointValuesOrZero L)).effect a))
      (seedFiberLiftedState S L)
      (fun u a => by rw [ldStrategyToDirect_pointMeasurementA, blockDiagonalMeasurement_effect]; rfl)
      (fun u a => by rw [ldStrategyToDirect_pointMeasurementB, blockDiagonalMeasurement_effect]; rfl)).trans <|
    (consistencyDefect_seedFiber_compress_right S L _ _ _).trans <|
    consistencyDefect_congr _ _ _ _ _ S.ψ (fun _ _ => rfl) (fun _ _ => by rw [havg])
  rw [← hcomp]
  exact directLdPointPair_consistencyDefect_le L.toDirectLdParams
    (ldStrategyToDirect L S) (ldStrategyToDirect_isProjective L S hS) ε
    (by rwa [ldStrategyToDirect_value_eq])

end

end MIPStarRE.QPBT
