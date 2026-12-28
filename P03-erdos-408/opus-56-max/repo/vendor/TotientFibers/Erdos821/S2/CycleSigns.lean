module

public import Erdos821.S2.CycleBlocks
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Equality rank and the signs of cycle decompositions. -/

public section

namespace Erdos821.S2

variable {a : ℕ}

/-- Rank plus the number of nonsingleton blocks is the number of addresses used. -/
theorem birthRank_add_card (π : Finset (Finset (Fin a)))
    (hπ : BirthCollection π) :
    birthRank π + π.card = (π.biUnion id).card := by
  classical
  exact (show ∑ B ∈ π, B.card = birthRank π + π.card by
      calc
        ∑ B ∈ π, B.card = ∑ B ∈ π, (B.card - 1 + 1) := by
          apply Finset.sum_congr rfl
          intro B hB
          have := hπ.1 B hB
          omega
        _ = birthRank π + π.card := by
          simp [birthRank, Finset.sum_add_distrib]).symm.trans (Finset.card_biUnion hπ.2).symm

variable (σ : Equiv.Perm (Fin a))

theorem cycleFactors_support_injective :
    Set.InjOn (fun c : Equiv.Perm (Fin a) => c.support)
      σ.cycleFactorsFinset := by
  classical
  intro c hc d hd hsd
  by_contra hcd
  have hdis := (σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd).disjoint_support
  have hempty : c.support = ∅ := by
    grind
  have hcard := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  grind

theorem cycleBirthBlocks_card :
    (cycleBirthBlocks σ).card = σ.cycleFactorsFinset.card := by
  classical
  exact Finset.card_image_of_injOn (cycleFactors_support_injective σ)

/-- The sign of a permutation is (-1) to its equality rank. -/
theorem cycleBirthBlocks_sign :
    Equiv.Perm.sign σ = (-1 : ℤ) ^ birthRank (cycleBirthBlocks σ) := by
  classical
  rw [show Equiv.Perm.sign σ = (-1) ^ (σ.support.card + σ.cycleFactorsFinset.card) by
      have hp := congrArg (fun u => u) (Equiv.Perm.sign_of_cycleType σ)
      rw [Equiv.Perm.sum_cycleType] at hp
      simpa [Equiv.Perm.cycleType] using hp, show σ.support.card + σ.cycleFactorsFinset.card = birthRank (cycleBirthBlocks σ) + 2 * σ.cycleFactorsFinset.card by
      have := by
          simpa only [cycleBirthBlocks_card, cycleBirthBlocks_union] using
            birthRank_add_card _ (cycleBirthBlocks_collection σ)
      omega, pow_add, pow_mul]
  simp
