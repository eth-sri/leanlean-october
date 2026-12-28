module

public import Erdos821.P3Adj.Factor
public import Erdos821.P3Adj.Single
public import Erdos821.S2.MemoryGhost
public import Erdos821.S2.GhostTasks

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups} {g : P.BigGroup}

/-- Fiber vanishes outside the deletion image. -/
lemma fiberA_card_eq_zero_of_not_mem (s u)
    (h : u ∉ Finset.image (fun A => deleteMemoryIndices s A)
      (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s))) :
    (fiberA (P := P) (g := g) s u).card = 0 := by
  by_contra hne
  have hpos : 0 < (fiberA (P := P) (g := g) s u).card :=
    Nat.pos_of_ne_zero hne
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
  have hmem : A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u := by
    simpa only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and] using hA
  grind
