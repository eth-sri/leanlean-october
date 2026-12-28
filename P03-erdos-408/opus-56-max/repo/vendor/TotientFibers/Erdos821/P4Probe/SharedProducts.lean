module

public import Erdos821.P4Probe.GraphSharedPairing

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P4Probe

open Blueprint.Graph

noncomputable section

variable {P : PrimeGroups} {J ell m : ℕ}

variable (ν : Pattern P J ell m) (g : P.Group) (i : Fin J)

lemma shared_slot_iff :
    ν.shared g (ν.slot i) ↔ i ∉ ν.changed g := by
  constructor
  · rintro ⟨j, hj, hn⟩
    have he : j = i := Fin.ext (show (ν.slot j).val = (ν.slot i).val from congrArg Fin.val hj)
    grind
  · intro hn
    exact ⟨i, rfl, hn⟩

lemma shared_castAdd_iff :
    ν.shared g (Fin.castAdd ell i) ↔ i ∉ ν.changed g := by
  rw [← show ν.slot i = Fin.castAdd ell i by
      apply Fin.ext
      rfl, shared_slot_iff]
