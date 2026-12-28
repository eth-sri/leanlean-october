module

public import Erdos821.S2.Definitions
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! Cycle supports as disjoint blocks of birth addresses. -/

@[expose] public noncomputable section

namespace Erdos821.S2

variable {a : ℕ} (σ : Equiv.Perm (Fin a))

def cycleBirthBlocks  :=
  σ.cycleFactorsFinset.image Equiv.Perm.support

theorem cycleBirthBlocks_collection :
    BirthCollection (cycleBirthBlocks σ) := by
  classical
  constructor
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  · intro B hB C hC hBC
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hC
    exact (σ.cycleFactorsFinset_pairwise_disjoint hc hd (by grind)).disjoint_support

theorem cycleBirthBlocks_union :
    (cycleBirthBlocks σ).biUnion id = σ.support := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hB
    exact (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mpr ⟨c, hc, hi⟩
  · intro hi
    obtain ⟨c, hc, hi⟩ := (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).mp hi
    exact Finset.mem_biUnion.mpr ⟨c.support, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hi⟩
