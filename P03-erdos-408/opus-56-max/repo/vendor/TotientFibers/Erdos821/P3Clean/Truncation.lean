module

public import Erdos821.P3Clean.Structure

/-! The cutoff leaves a finite memory state space, without choosing ordered representatives. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

instance finite_bounded_multiset {α : Type*} [Finite α] (B : ℕ) :
    Finite {z : Multiset α // z.card ≤ B} := by
  let encode (z : {z : Multiset α // z.card ≤ B}) :
      (j : Fin (B + 1)) × Sym α j.val :=
    ⟨⟨z.val.card, Nat.lt_succ_of_le z.property⟩, ⟨z.val, rfl⟩⟩
  apply Finite.of_injective encode
  intro z w h
  grind
