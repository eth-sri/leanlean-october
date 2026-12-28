module

public import Erdos821.S34.RationalCharacterTasks
public import Erdos821.S34.CharacterReproduction
public import Erdos821.S34.MajorPointwise

public section

namespace Erdos821.S34Core

theorem sum_triple_reorder {α β γ M } [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid M] (F : α → β → γ → M) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
