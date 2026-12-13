module

public import QPBT.Combining.DirectLowDegree.Transport.BranchComparison
public import QPBT.Combining.DirectLowDegree.Transport.Combining.WinPredicate
public import QPBT.Combining.DirectLowDegree.Transport.Combining.RecoveryDefect
public import QPBT.Combining.DirectLowDegree.Transport.Simultaneous
public import QPBT.Games.DistanceTheorems.Calculus

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT hiding Measurement
open MIPStarRE.LDT.Preliminaries MIPStarRE.Quantum DistanceCalculus

noncomputable section

theorem directLdBranchRejectionProbability_point_point_eq
    (D : DirectLdParams) (S : Strategy (directLdGame D)) :
    directLdBranchRejectionProbability D S (.point, .point) =
      avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) fun u =>
        directRejectedMass D S (directLdPointQuestionOf D u) (directLdPointQuestionOf D u) := by
  let f : (Fin D.m → DirectScalarQ D) → ℝ := fun u =>
    directRejectedMass D S (directLdPointQuestionOf D u) (directLdPointQuestionOf D u)
  rw [directLdBranchRejectionProbability_eq_avgOver,
    avgOver_uniform_equiv_prod (e := directLdSpaceIndexEquiv D)]
  have h1 : ∀ i : Fin D.m,
      avgOver (uniformDistribution ((Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D)))
        (fun pd => f pd.1) = avgOver (uniformDistribution (Fin D.m → DirectScalarQ D)) f := fun _ => by
    rw [avgOver_uniform_prod (f := fun u _ => f u)]
    exact avgOver_congr _ _ _ fun _ => avgOver_uniform_const _
  exact (avgOver_congr _ _ _ h1).trans (avgOver_uniform_const _)

private lemma directRejectedMass_directCombinedStrategy_le (D : DirectLdParams)
    (S : Strategy (directLdGame D)) (x y : DirectLdQuestion D.combined)
    (himp : ∀ a b, directLdWinPredicate D (directCombinedMeasuredQuestion D x)
        (directCombinedMeasuredQuestion D y) a b = true →
      directLdWinPredicate D.combined x y
        (directCombinedAnswerMap D x a) (directCombinedAnswerMap D y b) = true) :
    directRejectedMass D.combined (directCombinedStrategy D S) x y ≤
      directRejectedMass D S (directCombinedMeasuredQuestion D x) (directCombinedMeasuredQuestion D y) := by
  classical
  set mx := directCombinedMeasuredQuestion D x; set my := directCombinedMeasuredQuestion D y
  let F : DirectLdAnswer D → DirectLdAnswer D → ℝ := fun a b =>
    if directLdWinPredicate D.combined x y (directCombinedAnswerMap D x a) (directCombinedAnswerMap D y b)
    then 0 else outcomeWeight S mx my a b
  have how : ∀ a' b', outcomeWeight (directCombinedStrategy D S) x y a' b' =
      ∑ a ∈ Finset.univ.filter (fun a => directCombinedAnswerMap D x a = a'),
        ∑ b ∈ Finset.univ.filter (fun b => directCombinedAnswerMap D y b = b'),
          outcomeWeight S mx my a b := fun a' b' => by
    change stateQForm S.ψ (heteroKron (((S.A mx).postprocess _).effect a') (((S.B my).postprocess _).effect b')) = _
    rw [Measurement.postprocess_effect, Measurement.postprocess_effect,
      heteroKron_finset_sum_left, stateQForm_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [heteroKron_finset_sum_right, stateQForm_finset_sum]; rfl
  have hmass : directRejectedMass D.combined (directCombinedStrategy D S) x y = ∑ a, ∑ b, F a b := by
    rw [directRejectedMass]
    have step : ∀ a' b', (if directLdWinPredicate D.combined x y a' b' then 0
        else outcomeWeight (directCombinedStrategy D S) x y a' b') =
        ∑ a ∈ Finset.univ.filter (fun a => directCombinedAnswerMap D x a = a'),
          ∑ b ∈ Finset.univ.filter (fun b => directCombinedAnswerMap D y b = b'), F a b := fun a' b' => by
      by_cases hw : directLdWinPredicate D.combined x y a' b' = true
      · rw [if_pos hw]; symm
        exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
          simp [F, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hw]
      · rw [if_neg hw, how]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
          simp [F, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hw]
    simp_rw [step]
    rw [← Finset.sum_fiberwise Finset.univ (directCombinedAnswerMap D x) (fun a => ∑ b, F a b)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_fiberwise Finset.univ (directCombinedAnswerMap D y) (F a)
  rw [hmass, directRejectedMass]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  dsimp only [F]
  by_cases hw : directLdWinPredicate D mx my a b = true
  · simp [hw, himp a b hw]
  · rw [if_neg hw]; split_ifs; exacts [outcomeWeight_nonneg S mx my a b, le_rfl]

private lemma directCombinedStrategy_value_ge (D : DirectLdParams)
    (S : Strategy (directLdGame D)) (ε : ℝ) (hvalue : 1 - ε ≤ S.value) :
    1 - 10 * ε ≤ (directCombinedStrategy D S).value := by
  classical
  have hbranch : ∀ types : LdType × LdType,
      directLdBranchRejectionProbability D.combined (directCombinedStrategy D S) types ≤
        directLdBranchRejectionProbability D S types +
        directLdBranchRejectionProbability D S (.point, .point) := fun types => by
    let _ : Nonempty (Fin D.combined.m) := ⟨D.combined.firstIndex⟩
    let M (i : Fin D.combined.m) (pd : (Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D)) : ℝ :=
      match directCombinedIndexSplit D i with
      | .inl j => directRejectedMass D S (types.1, directLdMap D types.1 ⟨pd.1, j, pd.2⟩)
          (types.2, directLdMap D types.2 ⟨pd.1, j, pd.2⟩)
      | .inr _ => directRejectedMass D S (directLdPointQuestionOf D pd.1) (directLdPointQuestionOf D pd.1)
    have hstep : directLdBranchRejectionProbability D.combined (directCombinedStrategy D S) types ≤
        avgOver (uniformDistribution (Fin D.combined.m ×
          ((Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D)))) (fun x => M x.1 x.2) := by
      rw [directLdBranchRejectionProbability_eq_avgOver,
        ← directCombinedSample_indexPointParts_uniform D, Distribution.avgOver_map]
      refine avgOver_mono _ _ _ fun s =>
        (directRejectedMass_directCombinedStrategy_le D S _ _
          (directCombinedWinTransport_all D types.1 types.2 s)).trans (le_of_eq ?_)
      rcases hsp : directCombinedIndexSplit D s.index with j | r
      · have hi := eq_combinedPointVar_of_indexSplit D hsp
        rw [directCombined_measuredQuestion_of_pointVar D types.1 j s hi,
          directCombined_measuredQuestion_of_pointVar D types.2 j s hi]
        simp only [M, hsp, directCombinedSampleProjection]
      · have hi := eq_combinedCoefficientVar_of_indexSplit D hsp
        rw [directCombined_measuredQuestion_of_coefficientVar D types.1 r s hi,
          directCombined_measuredQuestion_of_coefficientVar D types.2 r s hi]
        simp only [M, hsp]
    refine hstep.trans ?_
    rw [avgOver_uniform_prod (f := M), avgOver_uniform_eq_inv_card_mul_sum, Fintype.card_fin]
    have hsum : ∑ i : Fin D.combined.m, avgOver (uniformDistribution _) (M i) =
        (D.m : ℝ) * directLdBranchRejectionProbability D S types +
        (D.k : ℝ) * directLdBranchRejectionProbability D S (.point, .point) := by
      change ∑ i : Fin (D.m + D.k), avgOver (uniformDistribution _) (M i) = _
      rw [Fin.sum_univ_add]
      congr 1
      · rw [directLdBranchRejectionProbability_eq_avgOver,
          avgOver_uniform_equiv_prod (e := directLdSpaceIndexEquiv D),
          avgOver_uniform_eq_inv_card_mul_sum, Fintype.card_fin,
          mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by have := D.hm; omega))]
        exact Finset.sum_congr rfl fun j _ => avgOver_congr _ _ _ fun pd => by
          change M (combinedPointVar D.m D.k j) pd = _
          simp only [M, directCombinedIndexSplit_combinedPointVar]; rfl
      · have hc : ∀ r : Fin D.k, avgOver (uniformDistribution _) (M (Fin.natAdd D.m r)) =
            directLdBranchRejectionProbability D S (.point, .point) := fun r => by
          rw [directLdBranchRejectionProbability_point_point_eq,
            avgOver_congr _ _ (fun pd : (Fin D.m → DirectScalarQ D) × (Fin D.m → DirectScalarQ D) =>
              directRejectedMass D S (directLdPointQuestionOf D pd.1) (directLdPointQuestionOf D pd.1))
              (fun pd => by
                change M (combinedCoefficientVar D.m D.k r) pd = _
                simp only [M, directCombinedIndexSplit_combinedCoefficientVar]),
            avgOver_uniform_prod (f := fun (u _ : Fin D.m → DirectScalarQ D) =>
              directRejectedMass D S (directLdPointQuestionOf D u) (directLdPointQuestionOf D u))]
          exact avgOver_congr _ _ _ fun _ => avgOver_uniform_const _
        simp [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, show (D.combined.m : ℝ) = (D.m : ℝ) + (D.k : ℝ) by simp [DirectLdParams.combined_m]]
    have hm : (0 : ℝ) < D.m := by exact_mod_cast (by have := D.hm; omega : 0 < D.m)
    have hk : (0 : ℝ) < D.k := by exact_mod_cast (by have := D.hk; omega : 0 < D.k)
    have hB := directLdBranchRejectionProbability_nonneg D S types
    have hP := directLdBranchRejectionProbability_nonneg D S (.point, .point)
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hm.le hP, mul_nonneg hk.le hB]
  have hrej : directLdRejectionProbability D.combined (directCombinedStrategy D S) ≤
      10 * directLdRejectionProbability D S := by
    haveI : Nonempty (LdType × LdType) := ⟨(.point, .point)⟩
    have hcard : Fintype.card (LdType × LdType) = 9 := by decide
    have hsum1 : directLdRejectionProbability D.combined (directCombinedStrategy D S) ≤
        directLdRejectionProbability D S + directLdBranchRejectionProbability D S (.point, .point) := by
      unfold directLdRejectionProbability
      rw [← avgOver_uniform_const (α := LdType × LdType) (directLdBranchRejectionProbability D S (.point, .point)), ← avgOver_add]
      exact avgOver_mono _ _ _ hbranch
    have hpt : directLdBranchRejectionProbability D S (.point, .point) ≤
        9 * directLdRejectionProbability D S := by
      have h9 : directLdRejectionProbability D S = (9 : ℝ)⁻¹ * ∑ t, directLdBranchRejectionProbability D S t := by
        unfold directLdRejectionProbability
        simpa [hcard] using avgOver_uniform_eq_inv_card_mul_sum (directLdBranchRejectionProbability D S)
      have hs := Finset.single_le_sum (f := directLdBranchRejectionProbability D S)
        (fun t _ => directLdBranchRejectionProbability_nonneg D S t) (Finset.mem_univ (.point, .point))
      linarith
    linarith
  rw [directLdRejectionProbability_eq_one_sub_value, directLdRejectionProbability_eq_one_sub_value] at hrej
  linarith

private def directCombinedPointEquiv (D : DirectLdParams) :
    ((Fin D.m → DirectScalarQ D) × (Fin D.k → DirectScalarQ D)) ≃
      (Fin D.combined.m → DirectScalarQ D) where
  toFun z := combinedPoint z.1 z.2
  invFun z := (directCombinedPointPart D z, directCombinedCoefficientPart D z)
  left_inv z := Prod.ext (directCombinedPointPart_combinedPoint D z.1 z.2)
    (directCombinedCoefficientPart_combinedPoint D z.1 z.2)
  right_inv z := funext fun i => by
    change Sum.elim (fun j => z (finSumFinEquiv (Sum.inl j))) (fun r => z (finSumFinEquiv (Sum.inr r)))
      (finSumFinEquiv.symm i) = z i
    rcases hi : finSumFinEquiv.symm i with j | r
    · simp only [Sum.elim_inl]; rw [← hi, Equiv.apply_symm_apply]
    · simp only [Sum.elim_inr]; rw [← hi, Equiv.apply_symm_apply]

private lemma directCombined_point_postprocess (D : DirectLdParams) {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : DirectLdQuestion D → MIPStarRE.Quantum.Measurement (DirectLdAnswer D) ι)
    (u : Fin D.m → DirectScalarQ D) (α : Fin D.k → DirectScalarQ D) :
    ((M (directCombinedMeasuredQuestion D (directLdPointQuestionOf D.combined (combinedPoint u α)))).postprocess
      (directCombinedAnswerMap D (directLdPointQuestionOf D.combined (combinedPoint u α)))).postprocess
      (directLdPointValuesOrZero D.combined) =
    ((M (directLdPointQuestionOf D u)).postprocess (directLdPointValuesOrZero D)).postprocess
      (fun b (_ : Fin D.combined.k) => ∑ r : Fin D.k, α r * b r) := by
  have hq : directCombinedMeasuredQuestion D (directLdPointQuestionOf D.combined (combinedPoint u α)) =
      directLdPointQuestionOf D u := by
    change directLdPointQuestionOf D (directCombinedPointPart D (combinedPoint u α)) = _
    rw [directCombinedPointPart_combinedPoint]
  rw [Measurement.postprocess_comp, Measurement.postprocess_comp, hq]
  congr 1; funext a; cases a with
  | pointVals b =>
    funext _; change ∑ r, directCombinedCoefficientPart D (combinedPoint u α) r * b r = _
    rw [directCombinedCoefficientPart_combinedPoint]; rfl
  | alinePolys _ | dlinePolys _ => funext _; change (0 : DirectScalarQ D) = ∑ r, α r * 0; simp

private lemma directCombinedRecoveryEvent_transport (D : DirectLdParams)
    (u : Fin D.m → DirectScalarQ D) (b : Fin D.k → DirectScalarQ D) (p : DirectPolyTuple D.combined) :
    avgOver (uniformDistribution (Fin D.k → DirectScalarQ D)) (fun α =>
        if evalDirectPolyTupleAt u (directTupleOfCombinedTuple D p) ≠ b ∧
            (fun _ : Fin D.combined.k => ∑ r : Fin D.k, α r * b r) =
              evalDirectPolyTupleAt (D := D.combined) (combinedPoint u α) p
        then (1 : ℝ) else 0) ≤
      directCombinedRecoveryLocalBound D (p default) u := by
  classical
  refine (le_of_eq (avgOver_congr _ _ _ fun α => ?_)).trans
    (directCombinedRecoveryEvent_avg_le D (p default) u b)
  refine if_congr (and_congr Iff.rfl
    ⟨fun h => (congrFun h default).symm, fun h => funext fun i => by rw [Unique.eq_default i]; exact h.symm⟩) rfl rfl

set_option maxHeartbeats 1600000 in
theorem exists_directSimultaneousPolynomialMeasurements_combinedError
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (hS : S.IsProjective)
    (ε : Error) (hwin : 1 - ε ≤ S.value) :
    ∃ GA : DirectPolyMeasTuple D S.ιA, ∃ GB : DirectPolyMeasTuple D S.ιB,
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u outcome => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
            (directLdPointValuesOrZero D)).effect outcome) 1)
          (fun u outcome => heteroKron 1 ((GB.postprocess (evalDirectPolyTupleAt u)).effect outcome)) S.ψ ≤
        Test.mainFormalError D.combined.toLDTParameters (directLdAuxParameter D.combined) (3 * (10 * ε)) +
          ((D.combined.m * D.d : ℕ) : ℝ) / D.q ∧
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
          (fun u outcome => heteroKron ((GA.postprocess (evalDirectPolyTupleAt u)).effect outcome) 1)
          (fun u outcome => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
            (directLdPointValuesOrZero D)).effect outcome)) S.ψ ≤
        Test.mainFormalError D.combined.toLDTParameters (directLdAuxParameter D.combined) (3 * (10 * ε)) +
          ((D.combined.m * D.d : ℕ) : ℝ) / D.q ∧
      consistencyDefect (uniformDistribution Unit)
          (fun _ g => heteroKron (GA.effect g) 1)
          (fun _ g => heteroKron 1 (GB.effect g)) S.ψ ≤
        Test.mainFormalError D.combined.toLDTParameters (directLdAuxParameter D.combined) (3 * (10 * ε)) := by
  classical
  obtain ⟨GA, GB, h1, h2, h3⟩ := exists_directSimultaneousPolynomialMeasurements_of_k_eq_one D.combined rfl
    (directCombinedStrategy D S) (directCombinedStrategy_isProjective D S hS)
    (10 * ε) (directCombinedStrategy_value_ge D S ε hwin)
  let GA' : DirectPolyMeasTuple D.combined S.ιA := GA
  let GB' : DirectPolyMeasTuple D.combined S.ιB := GB
  refine ⟨GA'.postprocess (directTupleOfCombinedTuple D), GB'.postprocess (directTupleOfCombinedTuple D),
    ?_, ?_, (consistencyDefect_postprocess_le _ (fun _ => GA') (fun _ => GB') S.ψ _).trans h3⟩
  · have hkey := consistencyDefect_le_of_recoveryBound
      (X := Fin D.m → DirectScalarQ D) (Y := Fin D.k → DirectScalarQ D)
      (fun u => (S.A (directLdPointQuestionOf D u)).postprocess (directLdPointValuesOrZero D))
      GB' S.ψ S.ψ_norm
      (fun u p => evalDirectPolyTupleAt u (directTupleOfCombinedTuple D p))
      (fun _ α b => (fun _ : Fin D.combined.k => ∑ r, α r * b r))
      (fun u α p => evalDirectPolyTupleAt (D := D.combined) (combinedPoint u α) p)
      (fun u p => directCombinedRecoveryLocalBound D (p default) u)
      (((D.combined.m * D.d : ℕ) : ℝ) / D.q)
      (directCombinedRecoveryEvent_transport D) (fun p => directCombinedRecoveryLocalBound_avg_le D (p default))
    have hstep1 : consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).effect o) 1)
        (fun u o => heteroKron 1 (((GB'.postprocess (directTupleOfCombinedTuple D)).postprocess
          (evalDirectPolyTupleAt u)).effect o)) S.ψ =
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron (((S.A (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).effect o) 1)
        (fun u o => heteroKron 1 ((GB'.postprocess (fun p =>
          evalDirectPolyTupleAt u (directTupleOfCombinedTuple D p))).effect o)) S.ψ :=
      consistencyDefect_congr _ _ _ _ _ S.ψ (fun _ _ => rfl) fun u a => by
        rw [Measurement.postprocess_comp]
    rw [hstep1]
    refine hkey.trans (add_le_add ((le_of_eq ?_).trans h1) le_rfl)
    refine (consistencyDefect_congr _ _
      (fun z o => heteroKron ((((directCombinedStrategy D S).A
        (directLdPointQuestionOf D.combined (directCombinedPointEquiv D z))).postprocess
          (directLdPointValuesOrZero D.combined)).effect o) 1) _
      (fun z o => heteroKron 1 ((GB'.postprocess (evalDirectPolyTupleAt (D := D.combined) (directCombinedPointEquiv D z))).effect o)) S.ψ
      (fun z r => congrArg (fun M => heteroKron (M.effect r) (1 : Op S.ιB))
        (directCombined_point_postprocess D S.A z.1 z.2).symm)
      (fun _ _ => rfl)).trans ?_
    exact consistencyDefect_uniform_question_equiv (directCombinedPointEquiv D)
      (fun z o => heteroKron ((((directCombinedStrategy D S).A
        (directLdPointQuestionOf D.combined z)).postprocess
          (directLdPointValuesOrZero D.combined)).effect o) 1)
      (fun z o => heteroKron 1 ((GB'.postprocess (evalDirectPolyTupleAt (D := D.combined) z)).effect o)) S.ψ
  · have hkey := consistencyDefect_le_of_recoveryBound_right
      (X := Fin D.m → DirectScalarQ D) (Y := Fin D.k → DirectScalarQ D)
      (fun u => (S.B (directLdPointQuestionOf D u)).postprocess (directLdPointValuesOrZero D))
      GA' S.ψ S.ψ_norm
      (fun u p => evalDirectPolyTupleAt u (directTupleOfCombinedTuple D p))
      (fun _ α b => (fun _ : Fin D.combined.k => ∑ r, α r * b r))
      (fun u α p => evalDirectPolyTupleAt (D := D.combined) (combinedPoint u α) p)
      (fun u p => directCombinedRecoveryLocalBound D (p default) u)
      (((D.combined.m * D.d : ℕ) : ℝ) / D.q)
      (directCombinedRecoveryEvent_transport D) (fun p => directCombinedRecoveryLocalBound_avg_le D (p default))
    have hstep2 : consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron (((GA'.postprocess (directTupleOfCombinedTuple D)).postprocess
          (evalDirectPolyTupleAt u)).effect o) 1)
        (fun u o => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).effect o)) S.ψ =
      consistencyDefect (uniformDistribution (Fin D.m → DirectScalarQ D))
        (fun u o => heteroKron ((GA'.postprocess (fun p =>
          evalDirectPolyTupleAt u (directTupleOfCombinedTuple D p))).effect o) 1)
        (fun u o => heteroKron 1 (((S.B (directLdPointQuestionOf D u)).postprocess
          (directLdPointValuesOrZero D)).effect o)) S.ψ :=
      consistencyDefect_congr _ _ _ _ _ S.ψ (fun u a => by rw [Measurement.postprocess_comp]) (fun _ _ => rfl)
    rw [hstep2]
    refine hkey.trans (add_le_add ((le_of_eq ?_).trans h2) le_rfl)
    refine (consistencyDefect_congr _ _
      (fun z o => heteroKron ((GA'.postprocess (evalDirectPolyTupleAt (D := D.combined) (directCombinedPointEquiv D z))).effect o) 1) _
      (fun z o => heteroKron 1 ((((directCombinedStrategy D S).B
        (directLdPointQuestionOf D.combined (directCombinedPointEquiv D z))).postprocess
          (directLdPointValuesOrZero D.combined)).effect o)) S.ψ
      (fun _ _ => rfl)
      (fun z r => congrArg (fun M => heteroKron (1 : Op S.ιA) (M.effect r))
        (directCombined_point_postprocess D S.B z.1 z.2).symm)).trans ?_
    exact consistencyDefect_uniform_question_equiv (directCombinedPointEquiv D)
      (fun z o => heteroKron ((GA'.postprocess (evalDirectPolyTupleAt (D := D.combined) z)).effect o) 1)
      (fun z o => heteroKron 1 ((((directCombinedStrategy D S).B
        (directLdPointQuestionOf D.combined z)).postprocess
          (directLdPointValuesOrZero D.combined)).effect o)) S.ψ

end

end MIPStarRE.QPBT
