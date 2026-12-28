module

public import Erdos821.S2.BirthExpansion
public import Erdos821.S2.RankEncoding

/-! The total absolute Möbius coefficient at equality rank r. -/

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2

/-- Absolute rank-r coefficients count rank-r permutations. -/
theorem rank_coefficient_eq_card (a r) :
    ∑ π ∈ Finset.univ.powerset.powerset.filter
      (fun π : Finset (Finset (Fin a)) => BirthCollection π ∧ birthRank π = r),
        (birthMobius π).natAbs = (rankPermutations a r).card := by
  let C : Finset (Finset (Finset (Fin a))) := Finset.univ.powerset.powerset.filter
    (fun π => BirthCollection π ∧ birthRank π = r)
  have hfiber (π : Finset (Finset (Fin a))) (hπ : π ∈ C) :
      (rankPermutations a r).filter (fun σ => cycleBirthBlocks σ = π) = permutationsWithBlocks π := by
    have hr : birthRank π = r := by grind
    ext σ
    simp only [rankPermutations, permutationsWithBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro π hπ
      rw [birthMobius_eq_sign_mul_factorials, ← Nat.cast_prod]
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast]
      exact (permutationsWithBlocks_card π ((Finset.mem_filter.mp hπ).2.1)).symm
    _ = _ :=
      Finset.sum_congr rfl (fun π hπ => congrArg Finset.card (hfiber π hπ).symm)
    _ = _ := (Finset.card_eq_sum_card_fiberwise (by
        intro σ hσ
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, cycleBirthBlocks_collection σ, (Finset.mem_filter.mp hσ).2⟩
        simp)).symm
