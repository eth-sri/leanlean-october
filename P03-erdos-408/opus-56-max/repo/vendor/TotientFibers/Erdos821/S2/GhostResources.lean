module

public import Erdos821.S2.HistoryResourceTasks
public import Erdos821.S2.HistoryBirths

/-! Termination removes precisely the selected old indices; births add fresh primes. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

variable {g : P.Group}

section
variable (z : P.Memory g) (B : Finset (Fin z.card))

theorem memory_indices_partition :
    deleteMemoryIndices z B + B.val.map (memoryEntry z) = z := by
  rw [deleteMemoryIndices_eq_map, ← Multiset.map_add, show (Finset.univ \ B).val + B.val = Finset.univ.val from Multiset.sub_add_cancel (by simp), memoryEntry_enumeration]

def selectedPendingPrimes  := B.val.map (fun i => (memoryEntry z i).1)

end

theorem pendingPrimes_add_ghost (z w : P.Memory g) :
    pendingPrimes (z + w) = pendingPrimes z + pendingPrimes w :=
  Multiset.map_add _ _ _

theorem pendingPrimes_birthBatch {b } (p) :
    pendingPrimes (zeroBirthBatch p) = ∑ i : Fin b, ({p i} : Multiset (P.Prime g)) := by
  calc
    _ = (List.ofFn p : Multiset (P.Prime g)) := by
      simp only [pendingPrimes, zeroBirthBatch, Multiset.map_coe, List.map_ofFn, Function.comp_def]
    _ = _ := by
      simp
    _ = _ := (sum_singletons_eq_map Finset.univ p).symm
