module

public import QPBT.Combining.DirectLowDegree.Transport.Combining.QuestionLaw

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT
open MIPStarRE.LDT.Preliminaries

noncomputable section

private lemma directLdWinPredicate_symm (D : DirectLdParams)
    (q₁ q₂ : DirectLdQuestion D) (a b : DirectLdAnswer D) :
    directLdWinPredicate D q₁ q₂ a b = directLdWinPredicate D q₂ q₁ b a := by
  obtain ⟨t₁, x₁⟩ := q₁; obtain ⟨t₂, x₂⟩ := q₂
  cases t₁ <;> cases t₂ <;> cases a <;> cases b <;>
    simp [directLdWinPredicate, validDirectLdAnswer, eq_comm]

theorem eq_combinedPointVar_of_indexSplit (D : DirectLdParams)
    {i : Fin D.combined.m} {j : Fin D.m} (h : directCombinedIndexSplit D i = Sum.inl j) :
    i = combinedPointVar D.m D.k j := by
  have hi := congrArg finSumFinEquiv h; rwa [directCombinedIndexSplit, Equiv.apply_symm_apply] at hi

theorem eq_combinedCoefficientVar_of_indexSplit (D : DirectLdParams)
    {i : Fin D.combined.m} {r : Fin D.k} (h : directCombinedIndexSplit D i = Sum.inr r) :
    i = combinedCoefficientVar D.m D.k r := by
  have hi := congrArg finSumFinEquiv h; rwa [directCombinedIndexSplit, Equiv.apply_symm_apply] at hi

def DirectCombinedWinTransport (D : DirectLdParams) (t₁ t₂ : LdType)
    (sample : DirectLdSpace D.combined) : Prop :=
  ∀ a b : DirectLdAnswer D,
    directLdWinPredicate D
        (directCombinedMeasuredQuestion D (t₁, directLdMap D.combined t₁ sample))
        (directCombinedMeasuredQuestion D (t₂, directLdMap D.combined t₂ sample))
        a b = true →
      directLdWinPredicate D.combined
        (t₁, directLdMap D.combined t₁ sample) (t₂, directLdMap D.combined t₂ sample)
        (directCombinedAnswerMap D (t₁, directLdMap D.combined t₁ sample) a)
        (directCombinedAnswerMap D (t₂, directLdMap D.combined t₂ sample) b) = true

private lemma transport_symm {D : DirectLdParams} {t₁ t₂ : LdType} {s : DirectLdSpace D.combined}
    (h : DirectCombinedWinTransport D t₁ t₂ s) : DirectCombinedWinTransport D t₂ t₁ s :=
  fun a b hw => by
    rw [directLdWinPredicate_symm]; rw [directLdWinPredicate_symm] at hw; exact h b a hw

private lemma answer_eq_of_win_self {D : DirectLdParams} {q : DirectLdQuestion D}
    {a b : DirectLdAnswer D} (h : directLdWinPredicate D q q a b = true) : a = b := by
  obtain ⟨t, _⟩ := q; cases t <;> cases a <;> cases b <;> simp_all [directLdWinPredicate, validDirectLdAnswer]

private lemma valid_answerMap (D : DirectLdParams) (q : DirectLdQuestion D.combined) (a : DirectLdAnswer D) :
    validDirectLdAnswer q.1 (directCombinedAnswerMap D q a) = true := by
  obtain ⟨t, xq⟩ := q; cases t
  · rfl
  · rcases h : directCombinedIndexSplit D xq.index with j | r <;> simp only [directCombinedAnswerMap, h, validDirectLdAnswer]
  · rcases h : directCombinedIndexSplit D xq.index with j | r <;> simp only [directCombinedAnswerMap, h, validDirectLdAnswer]

private lemma fiber_eval (D : DirectLdParams) (n : ℕ) (hn : 1 ≤ n)
    (z base dirn : Fin D.combined.m → DirectScalarQ D) (b : Fin D.k → DirectScalarQ D) (t : DirectScalarQ D)
    (ht : z = base + t • dirn) :
    evalCoefficient (coefficientsOfPolynomial n (fiberLinePolynomial (directCombinedCoefficientPart D base)
      (directCombinedCoefficientPart D dirn) b)) t = ∑ r, directCombinedCoefficientPart D z r * b r := by
  have hz : directCombinedCoefficientPart D z =
      directCombinedCoefficientPart D base + t • directCombinedCoefficientPart D dirn := by rw [ht]; rfl
  rw [evalCoefficient_coefficientsOfPolynomial ((fiberLinePolynomial_natDegree_le _ _ _).trans hn),
    fiberLinePolynomial_eval, hz]
  exact Finset.sum_congr rfl fun r _ => by simp

private lemma line_point_eval_pt (D : DirectLdParams) (z dir : Fin D.combined.m → DirectScalarQ D) (s T : DirectScalarQ D)
    (hs : directCombinedPointPart D (lineRepMap dir z) =
      lineRepMap (directCombinedPointPart D dir) (directCombinedPointPart D (lineRepMap dir z)) +
        s • directCombinedPointPart D dir)
    (hT : z = lineRepMap dir z + T • dir) :
    directCombinedPointPart D z =
      lineRepMap (directCombinedPointPart D dir) (directCombinedPointPart D z) +
        (T + s) • directCombinedPointPart D dir := by
  have hbase := lineRepMap_directCombinedPointPart_lineRepMap D dir z
  have h1 : directCombinedPointPart D z =
      directCombinedPointPart D (lineRepMap dir z) + T • directCombinedPointPart D dir :=
    congrArg (directCombinedPointPart D) hT
  conv_lhs => rw [h1, hs, hbase]
  module

private lemma transport_aline_point (D : DirectLdParams) (s : DirectLdSpace D.combined) :
    DirectCombinedWinTransport D .aline .point s := by
  intro a b hw
  rcases hsplit : directCombinedIndexSplit D s.index with j | r₀
  · have hi := eq_combinedPointVar_of_indexSplit D hsplit
    rw [directCombined_measuredQuestion_of_pointVar D .aline j s hi,
      directCombined_measuredQuestion_of_pointVar D .point j s hi] at hw
    cases a <;> cases b <;> try (simp [directLdWinPredicate, validDirectLdAnswer] at hw; done)
    rename_i f c
    have hcond : directAlinePointCondition D (directLdMap D .aline (directCombinedSampleProjection D j s))
        (directLdMap D .point (directCombinedSampleProjection D j s)) f c := by
      simpa [directLdWinPredicate, validDirectLdAnswer] using hw
    have hcoef : directCombinedCoefficientPart D (coordinateDirection s.index) = 0 := by
      funext r; rw [hi]
      change (coordinateDirection (combinedPointVar D.m D.k j) : Fin (D.m + D.k) → DirectScalarQ D)
        (combinedCoefficientVar D.m D.k r) = 0
      rw [coordinateDirection, Pi.single_eq_of_ne (combinedCoefficientVar_ne_combinedPointVar D.m D.k r j)]
    have hdirpt : directCombinedPointPart D (coordinateDirection s.index) = coordinateDirection j := by
      rw [hi]; exact directCombinedPointPart_coordinateDirection_pointVar D j
    have hmdir : directCombinedMeasuredDirection D (.aline, directLdMap D.combined .aline s) =
        directCombinedPointPart D (coordinateDirection s.index) := by
      simp only [directCombinedMeasuredDirection, directLdMap, hi,
        directCombinedIndexSplit_combinedPointVar, directCombinedPointPart_coordinateDirection_pointVar]
    have hs : directCombinedPointPart D (lineRepMap (coordinateDirection s.index) s.point) =
        lineRepMap (directCombinedPointPart D (coordinateDirection s.index))
          (directCombinedPointPart D (lineRepMap (coordinateDirection s.index) s.point)) +
          directCombinedRebaseParameter D (.aline, directLdMap D.combined .aline s) •
            directCombinedPointPart D (coordinateDirection s.index) := by
      rw [← hmdir]; exact directLineRepParameter_spec _ _
    have hsplitL : directCombinedIndexSplit D (directLdMap D.combined .aline s).index = Sum.inl j := hsplit
    simp only [directCombinedAnswerMap, hsplitL, directLdWinPredicate, validDirectLdAnswer,
      Bool.and_self, ite_true, decide_eq_true_eq]
    intro T hT _
    have hpt := line_point_eval_pt D s.point (coordinateDirection s.index) _ T hs hT
    have hz : directCombinedCoefficientPart D s.point =
        directCombinedCoefficientPart D (lineRepMap (coordinateDirection s.index) s.point) := by
      have : directCombinedCoefficientPart D s.point =
          directCombinedCoefficientPart D (lineRepMap (coordinateDirection s.index) s.point) +
          T • directCombinedCoefficientPart D (coordinateDirection s.index) :=
        congrArg (directCombinedCoefficientPart D) hT
      rw [this, hcoef, smul_zero, add_zero]
    rw [evalCoefficient_coefficientsOfPolynomial ((combinedAxisPolynomial_natDegree_le _ _ _).trans
      (le_of_eq (DirectLdParams.combined_d D).symm)), combinedAxisPolynomial_eval]
    change ∑ r, directCombinedCoefficientPart D (lineRepMap (coordinateDirection s.index) s.point) r * _ =
      ∑ r, directCombinedCoefficientPart D s.point r * c r
    rw [hz]; exact Finset.sum_congr rfl fun r _ => by
      rw [hcond (T + _) (by dsimp only [directLdMap, directCombinedSampleProjection]; rw [← hdirpt]; exact hpt) r]
  · have hi := eq_combinedCoefficientVar_of_indexSplit D hsplit
    rw [directCombined_measuredQuestion_of_coefficientVar D .aline r₀ s hi,
      directCombined_measuredQuestion_of_coefficientVar D .point r₀ s hi] at hw
    obtain rfl := answer_eq_of_win_self hw
    cases a <;> try (simp [directLdWinPredicate, directLdPointQuestionOf, validDirectLdAnswer] at hw; done)
    rename_i bv
    have hsplitL : directCombinedIndexSplit D (directLdMap D.combined .aline s).index = Sum.inr r₀ := hsplit
    simp only [directCombinedAnswerMap, hsplitL, directLdWinPredicate, validDirectLdAnswer,
      Bool.and_self, ite_true, decide_eq_true_eq]
    intro T hT _
    exact fiber_eval D D.combined.d D.hd _ _ _ bv T hT

private lemma transport_dline_point (D : DirectLdParams) (s : DirectLdSpace D.combined) :
    DirectCombinedWinTransport D .dline .point s := by
  intro a b hw
  rcases hsplit : directCombinedIndexSplit D s.index with j | r₀
  · have hi := eq_combinedPointVar_of_indexSplit D hsplit
    rw [directCombined_measuredQuestion_of_pointVar D .dline j s hi,
      directCombined_measuredQuestion_of_pointVar D .point j s hi] at hw
    cases a <;> cases b <;> try (simp [directLdWinPredicate, validDirectLdAnswer] at hw; done)
    rename_i f c
    have hcond : directDlinePointCondition D (directLdMap D .dline (directCombinedSampleProjection D j s))
        (directLdMap D .point (directCombinedSampleProjection D j s)) f c := by
      simpa [directLdWinPredicate, validDirectLdAnswer] using hw
    have hdirpt : directCombinedPointPart D (directPrefixProjection s.index s.direction) =
        directPrefixProjection j (directCombinedPointPart D s.direction) := by
      rw [hi]; exact directCombinedPointPart_directPrefixProjection_pointVar D j s.direction
    have hmdir : directCombinedMeasuredDirection D (.dline, directLdMap D.combined .dline s) =
        directCombinedPointPart D (directPrefixProjection s.index s.direction) := by
      simp only [directCombinedMeasuredDirection, directLdMap, hi,
        directCombinedIndexSplit_combinedPointVar, directCombinedPointPart_directPrefixProjection_pointVar,
        directPrefixProjection_idem]
    have hs : directCombinedPointPart D (lineRepMap (directPrefixProjection s.index s.direction) s.point) =
        lineRepMap (directCombinedPointPart D (directPrefixProjection s.index s.direction))
          (directCombinedPointPart D (lineRepMap (directPrefixProjection s.index s.direction) s.point)) +
          directCombinedRebaseParameter D (.dline, directLdMap D.combined .dline s) •
            directCombinedPointPart D (directPrefixProjection s.index s.direction) := by
      rw [← hmdir]; exact directLineRepParameter_spec _ _
    have hsplitL : directCombinedIndexSplit D (directLdMap D.combined .dline s).index = Sum.inl j := hsplit
    have hdeg : D.m * D.d + 1 ≤ D.combined.m * D.combined.d := by
      have : 1 ≤ D.k * D.d := by simpa using Nat.mul_le_mul D.hk D.hd
      calc D.m * D.d + 1 ≤ D.m * D.d + D.k * D.d := Nat.add_le_add_left this _
        _ = (D.m + D.k) * D.d := (Nat.add_mul _ _ _).symm
    simp only [directCombinedAnswerMap, hsplitL, directLdWinPredicate, validDirectLdAnswer,
      Bool.and_self, ite_true, decide_eq_true_eq]
    intro T hT _
    have hpt := line_point_eval_pt D s.point (directPrefixProjection s.index s.direction) _ T hs hT
    rw [evalCoefficient_coefficientsOfPolynomial ((combinedDiagonalPolynomial_natDegree_le _ _ _ _).trans hdeg),
      combinedDiagonalPolynomial_eval]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcond (T + _) (by dsimp only [directLdMap, directCombinedSampleProjection]; rw [← hdirpt]; exact hpt) r]
    have hz : directCombinedCoefficientPart D s.point =
        directCombinedCoefficientPart D (lineRepMap (directPrefixProjection s.index s.direction) s.point) +
        T • directCombinedCoefficientPart D (directPrefixProjection s.index s.direction) :=
      congrArg (directCombinedCoefficientPart D) hT
    simp only [directCombinedQuestionDirection, directLdMap]; rw [hz]; simp
  · have hi := eq_combinedCoefficientVar_of_indexSplit D hsplit
    rw [directCombined_measuredQuestion_of_coefficientVar D .dline r₀ s hi,
      directCombined_measuredQuestion_of_coefficientVar D .point r₀ s hi] at hw
    obtain rfl := answer_eq_of_win_self hw
    cases a <;> try (simp [directLdWinPredicate, directLdPointQuestionOf, validDirectLdAnswer] at hw; done)
    rename_i bv
    have hsplitL : directCombinedIndexSplit D (directLdMap D.combined .dline s).index = Sum.inr r₀ := hsplit
    simp only [directCombinedAnswerMap, hsplitL, directLdWinPredicate, validDirectLdAnswer,
      Bool.and_self, ite_true, decide_eq_true_eq]
    intro T hT _
    exact fiber_eval D (D.combined.m * D.combined.d) (by simpa using Nat.mul_le_mul D.combined.hm D.combined.hd)
      _ _ _ bv T hT

theorem directCombinedWinTransport_all (D : DirectLdParams) (t₁ t₂ : LdType)
    (sample : DirectLdSpace D.combined) : DirectCombinedWinTransport D t₁ t₂ sample := by
  cases t₁ <;> cases t₂
  · intro a b hw; obtain rfl := answer_eq_of_win_self hw
    have hv := valid_answerMap D (.point, directLdMap D.combined .point sample) a
    cases h : directCombinedAnswerMap D (.point, directLdMap D.combined .point sample) a <;>
      simp_all [directLdWinPredicate, validDirectLdAnswer]
  · exact transport_symm (transport_aline_point D sample)
  · exact transport_symm (transport_dline_point D sample)
  · exact transport_aline_point D sample
  · intro a b hw; obtain rfl := answer_eq_of_win_self hw
    have hv := valid_answerMap D (.aline, directLdMap D.combined .aline sample) a
    cases h : directCombinedAnswerMap D (.aline, directLdMap D.combined .aline sample) a <;>
      simp_all [directLdWinPredicate, validDirectLdAnswer]
  · intro a b _
    have h1 := valid_answerMap D (.aline, directLdMap D.combined .aline sample) a
    have h2 := valid_answerMap D (.dline, directLdMap D.combined .dline sample) b
    cases ha : directCombinedAnswerMap D (.aline, directLdMap D.combined .aline sample) a <;>
      cases hb : directCombinedAnswerMap D (.dline, directLdMap D.combined .dline sample) b <;>
      simp_all [directLdWinPredicate, validDirectLdAnswer]
  · exact transport_dline_point D sample
  · intro a b _
    have h1 := valid_answerMap D (.dline, directLdMap D.combined .dline sample) a
    have h2 := valid_answerMap D (.aline, directLdMap D.combined .aline sample) b
    cases ha : directCombinedAnswerMap D (.dline, directLdMap D.combined .dline sample) a <;>
      cases hb : directCombinedAnswerMap D (.aline, directLdMap D.combined .aline sample) b <;>
      simp_all [directLdWinPredicate, validDirectLdAnswer]
  · intro a b hw; obtain rfl := answer_eq_of_win_self hw
    have hv := valid_answerMap D (.dline, directLdMap D.combined .dline sample) a
    cases h : directCombinedAnswerMap D (.dline, directLdMap D.combined .dline sample) a <;>
      simp_all [directLdWinPredicate, validDirectLdAnswer]

end

end MIPStarRE.QPBT
