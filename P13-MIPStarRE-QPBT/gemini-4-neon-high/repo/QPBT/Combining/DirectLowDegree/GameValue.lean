module

public import QPBT.Combining.DirectLowDegree.Game
public import MIPStarRE.LDT.Basic.DistributionAvg

@[expose] public section

open scoped BigOperators MatrixOrder Matrix ComplexOrder

namespace MIPStarRE.QPBT

open MIPStarRE.LDT MIPStarRE.Quantum

noncomputable section

def directLdBranchRejectionProbability
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (types : LdType × LdType) : ℝ :=
  avgOver (uniformDistribution (DirectLdSpace D)) fun sample =>
    ∑ a : (directLdGame D).AnswerA, ∑ b : (directLdGame D).AnswerB,
      if directLdWinPredicate D (types.1, directLdMap D types.1 sample)
          (types.2, directLdMap D types.2 sample) a b then 0
      else outcomeWeight S (types.1, directLdMap D types.1 sample) (types.2, directLdMap D types.2 sample) a b

def directLdRejectionProbability (D : DirectLdParams) (S : Strategy (directLdGame D)) : ℝ :=
  avgOver (uniformDistribution (LdType × LdType)) (directLdBranchRejectionProbability D S)

theorem sum_ldType (f : LdType → ℝ) : ∑ t : LdType, f t = f .point + f .aline + f .dline := by
  change (Finset.univ : Finset LdType).sum f = _
  rw [show (Finset.univ : Finset LdType) = {.point, .aline, .dline} by decide]; simp [add_assoc]

theorem avgOver_ldType_pair (f : LdType × LdType → ℝ) :
    avgOver (uniformDistribution (LdType × LdType)) f =
      (f (.point, .point) + f (.point, .aline) + f (.point, .dline) +
        (f (.aline, .point) + f (.aline, .aline) + f (.aline, .dline)) +
        (f (.dline, .point) + f (.dline, .aline) + f (.dline, .dline))) / 9 := by
  unfold avgOver uniformDistribution Distribution.uniformOnFinset
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_prod]
  rw [show Fintype.card LdType = 3 by decide, Fintype.sum_prod_type]
  simp_rw [sum_ldType]; ring

theorem directLdBranchRejectionProbability_nonneg
    (D : DirectLdParams) (S : Strategy (directLdGame D)) (types : LdType × LdType) :
    0 ≤ directLdBranchRejectionProbability D S types :=
  avgOver_nonneg _ _ fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs; exacts [le_rfl, outcomeWeight_nonneg S _ _ _ _]

theorem directLdRejectionProbability_eq_one_sub_value
    (D : DirectLdParams) (S : Strategy (directLdGame D)) :
    directLdRejectionProbability D S = 1 - S.value := by
  let acc : (LdType × LdType) → DirectLdSpace D → ℝ := fun types s =>
    ∑ a : (directLdGame D).AnswerA, ∑ b : (directLdGame D).AnswerB,
      if directLdWinPredicate D (types.1, directLdMap D types.1 s) (types.2, directLdMap D types.2 s) a b
      then outcomeWeight S (types.1, directLdMap D types.1 s) (types.2, directLdMap D types.2 s) a b else 0
  have hbr : ∀ types, directLdBranchRejectionProbability D S types =
      1 - avgOver (uniformDistribution (DirectLdSpace D)) (acc types) := fun types => by
    rw [show directLdBranchRejectionProbability D S types =
        avgOver (uniformDistribution (DirectLdSpace D)) (fun s => 1 - acc types s) from
      avgOver_congr _ _ _ fun s => by
        have hsum : acc types s + (∑ a, ∑ b,
            if directLdWinPredicate D (types.1, directLdMap D types.1 s) (types.2, directLdMap D types.2 s) a b
            then 0 else outcomeWeight S (types.1, directLdMap D types.1 s) (types.2, directLdMap D types.2 s) a b) = 1 := by
          dsimp only [acc]
          rw [← Finset.sum_add_distrib,
            ← outcomeWeight_sum_eq_one S (types.1, directLdMap D types.1 s) (types.2, directLdMap D types.2 s)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ => by
            by_cases h : directLdWinPredicate D (types.1, directLdMap D types.1 s)
              (types.2, directLdMap D types.2 s) a b <;> simp [h]
        linarith,
      avgOver_sub, avgOver_uniform_const]
  rw [show directLdRejectionProbability D S =
      avgOver (uniformDistribution (LdType × LdType)) (fun t => 1 - avgOver (uniformDistribution _) (acc t)) from
    avgOver_congr _ _ _ hbr, avgOver_sub, avgOver_uniform_const]
  congr 1; unfold Strategy.value
  change _ = avgOver (directLdQuestionDistribution D) _
  rw [directLdQuestionDistribution, Distribution.avgOver_map, avgOver_uniform_prod (f := acc)]

end

end MIPStarRE.QPBT
