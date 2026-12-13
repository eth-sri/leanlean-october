module

public import QPBT.Combining.DirectLowDegree.Transport.Strategy
public import QPBT.Combining.DirectLowDegree.GameValue

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

theorem ldStrategyToDirect_value_eq (L : LdParams) (S : Strategy (ldGame L)) :
    (ldStrategyToDirect L S).value = S.value := by
  classical
  let _ : Nonempty (Fin (L.q / L.m)) := Fin.pos_iff_nonempty.mp L.seedFiberCard_pos
  have hcl : ∀ (t : LdType) (s : DirectLdSpace L.toDirectLdParams) (r : Fin (L.q / L.m)),
      seededLdQuestion L (t, directLdMap L.toDirectLdParams t s) r =
        (t, ldCL L t (ldSpaceOfDirectResidue L s r)) := fun t s r => congrArg (t, ·) <| by
    cases t with
    | point => funext idx; rcases idx with (j | ⟨⟩) | j <;> rfl
    | aline =>
      funext idx; rcases idx with (j | ⟨⟩) | j
      · simp only [ldCL, ldALineCL, ldSpaceOfDirectResidue, LdSpace.point, LdSpace.seed, directLdMap,
          chiIndex_seedOfIndexResidue]
        exact congrFun (lineRepMap_apply_self (coordinateDirection s.index) s.point) j
      · rfl
      · rfl
    | dline =>
      funext idx; rcases idx with (j | ⟨⟩) | j
      · simp only [ldCL, ldDLineCL, ldSpaceOfDirectResidue, LdSpace.point, LdSpace.seed,
          LdSpace.direction, directLdMap, chiIndex_seedOfIndexResidue]
        change lineRepMap (directPrefixProjection s.index (directPrefixProjection s.index s.direction))
          (lineRepMap (directPrefixProjection s.index s.direction) s.point) j = _
        rw [directPrefixProjection_idem]; exact congrFun (lineRepMap_apply_self _ _) j
      · rfl
      · simp only [ldCL, ldDLineCL, ldSpaceOfDirectResidue, LdSpace.seed, LdSpace.direction,
          directLdMap, chiIndex_seedOfIndexResidue]
        change directPrefixProjection s.index (directPrefixProjection s.index s.direction) j =
          directPrefixProjection s.index s.direction j
        rw [directPrefixProjection_idem]
  have hmass : ∀ (tA tB : LdType) (s : DirectLdSpace L.toDirectLdParams),
      (∑ a, ∑ b, if directLdWinPredicate L.toDirectLdParams (tA, directLdMap L.toDirectLdParams tA s)
          (tB, directLdMap L.toDirectLdParams tB s) a b
        then outcomeWeight (ldStrategyToDirect L S) (tA, directLdMap L.toDirectLdParams tA s)
          (tB, directLdMap L.toDirectLdParams tB s) a b else 0) =
      (Fintype.card (Fin (L.q / L.m)) : ℝ)⁻¹ * ∑ r : Fin (L.q / L.m),
        ∑ a, ∑ b, if ldWinPredicate L (tA, ldCL L tA (ldSpaceOfDirectResidue L s r))
            (tB, ldCL L tB (ldSpaceOfDirectResidue L s r)) a b
          then outcomeWeight S (tA, ldCL L tA (ldSpaceOfDirectResidue L s r))
            (tB, ldCL L tB (ldSpaceOfDirectResidue L s r)) a b else 0 := fun tA tB s => by
    have hwin : ∀ r a b,
        directLdWinPredicate L.toDirectLdParams (tA, directLdMap L.toDirectLdParams tA s)
          (tB, directLdMap L.toDirectLdParams tB s) a b =
        ldWinPredicate L (tA, ldCL L tA (ldSpaceOfDirectResidue L s r))
          (tB, ldCL L tB (ldSpaceOfDirectResidue L s r))
          ((ldDirectAnswerEquiv L).symm a) ((ldDirectAnswerEquiv L).symm b) := fun r a b => by
      rw [← ldWinPredicate_parse, parseLdQuestion_ldCL_ofDirectResidue,
        parseLdQuestion_ldCL_ofDirectResidue, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hrhs : ∀ r, (∑ a, ∑ b, if ldWinPredicate L (tA, ldCL L tA (ldSpaceOfDirectResidue L s r))
          (tB, ldCL L tB (ldSpaceOfDirectResidue L s r)) a b
        then outcomeWeight S (tA, ldCL L tA (ldSpaceOfDirectResidue L s r))
          (tB, ldCL L tB (ldSpaceOfDirectResidue L s r)) a b else 0) =
        ∑ a', ∑ b', if directLdWinPredicate L.toDirectLdParams (tA, directLdMap L.toDirectLdParams tA s)
          (tB, directLdMap L.toDirectLdParams tB s) a' b'
        then outcomeWeight S (tA, ldCL L tA (ldSpaceOfDirectResidue L s r))
          (tB, ldCL L tB (ldSpaceOfDirectResidue L s r))
          ((ldDirectAnswerEquiv L).symm a') ((ldDirectAnswerEquiv L).symm b') else 0 := fun r => by
      rw [← Equiv.sum_comp (ldDirectAnswerEquiv L).symm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Equiv.sum_comp (ldDirectAnswerEquiv L).symm]
      exact Finset.sum_congr rfl fun b' _ => by rw [hwin r a' b']
    simp_rw [hrhs, Finset.mul_sum]; symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hc : directLdWinPredicate L.toDirectLdParams (tA, directLdMap L.toDirectLdParams tA s)
        (tB, directLdMap L.toDirectLdParams tB s) a' b' = true
    · simp only [hc, ↓reduceIte, ← Finset.mul_sum, ldStrategyToDirect_bornWeight, hcl]
    · simp [hc]
  change avgOver (directLdQuestionDistribution L.toDirectLdParams)
      (fun xy : DirectLdQuestion L.toDirectLdParams × DirectLdQuestion L.toDirectLdParams =>
        ∑ a, ∑ b, if directLdWinPredicate L.toDirectLdParams xy.1 xy.2 a b
          then outcomeWeight (ldStrategyToDirect L S) xy.1 xy.2 a b else 0) =
    avgOver (ldQuestionDistribution L)
      (fun xy : LdQuestion L × LdQuestion L =>
        ∑ a, ∑ b, if ldWinPredicate L xy.1 xy.2 a b then outcomeWeight S xy.1 xy.2 a b else 0)
  unfold directLdQuestionDistribution ldQuestionDistribution
  rw [Distribution.avgOver_map, Distribution.avgOver_map, avgOver_uniform_equiv (ldQuestionSeedFiberEquiv L)]
  change _ = avgOver (uniformDistribution (((LdType × LdType) × DirectLdSpace L.toDirectLdParams) × Fin (L.q / L.m)))
    (fun b => ∑ a, ∑ b', if ldWinPredicate L (b.1.1.1, ldCL L b.1.1.1 (ldSpaceOfDirectResidue L b.1.2 b.2))
        (b.1.1.2, ldCL L b.1.1.2 (ldSpaceOfDirectResidue L b.1.2 b.2)) a b'
      then outcomeWeight S (b.1.1.1, ldCL L b.1.1.1 (ldSpaceOfDirectResidue L b.1.2 b.2))
        (b.1.1.2, ldCL L b.1.1.2 (ldSpaceOfDirectResidue L b.1.2 b.2)) a b' else 0)
  rw [avgOver_uniform_prod (f := fun (src : (LdType × LdType) × DirectLdSpace L.toDirectLdParams) (r : Fin (L.q / L.m)) =>
    ∑ a, ∑ b', if ldWinPredicate L (src.1.1, ldCL L src.1.1 (ldSpaceOfDirectResidue L src.2 r))
        (src.1.2, ldCL L src.1.2 (ldSpaceOfDirectResidue L src.2 r)) a b'
      then outcomeWeight S (src.1.1, ldCL L src.1.1 (ldSpaceOfDirectResidue L src.2 r))
        (src.1.2, ldCL L src.1.2 (ldSpaceOfDirectResidue L src.2 r)) a b' else 0)]
  exact avgOver_congr _ _ _ fun src => by
    rw [hmass src.1.1 src.1.2 src.2, avgOver_uniform_eq_inv_card_mul_sum]

end

end MIPStarRE.QPBT
