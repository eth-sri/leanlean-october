module

public import Erdos821.S2.MemoryGhost
public import Erdos821.Blueprint.Graph

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Adj

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups} {g : P.Group}

/-- Index enumeration counts each particle value correctly. -/
lemma count_eq_card_filter (z : P.Memory g) (u : P.Particle g) :
    z.count u = (Finset.univ.filter (fun i : Fin z.card => memoryEntry z i = u)).card := by
  have hlen : z.toList.length = z.card := Multiset.length_toList z
  rw [show z.count u = z.toList.count u by
      conv_lhs => rw [← Multiset.coe_toList z]
      rw [Multiset.coe_count]]
  let v : List.Vector (P.Particle g) z.card := ⟨z.toList, by omega⟩
  rw [← show v.toList.count u = z.toList.count u from rfl, ← Fin.card_filter_univ_eq_vector_get_eq_count u v]
  have heq : ∀ i : Fin z.card, v.get i = memoryEntry z i := by
    intro i
    unfold memoryEntry
    rfl
  have hfilter : Finset.univ.filter (fun i => v.get i = u) =
      Finset.univ.filter (fun i => memoryEntry z i = u) := by
    grind
  grind

/-- Ordered birth batch has the declared length. -/
lemma birth_card {b : ℕ} (p : Fin b → P.Prime g) :
    (zeroBirthBatch (P := P) (g := g) p).card = b := by
  unfold zeroBirthBatch
  simp
