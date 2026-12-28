module

public import Erdos821.S2.SpanEdgeMemoryTask

/-! All inverse-edge gates follow once the pending-memory equality is known. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

def SmallCompatible (y)  :=
  ∀ i, P.smallPhysical (translateSmallResidues (Q.offset i) y) (Q.labels i)

theorem reconstructedTransferChoice_valid (hMem : SpanEdgeMemoryTask)
    (S) (hq : Q.Valid) (hS : Q.lifespanValid S)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (y) (hy : Q.SmallCompatible y) (i) :
    rawEdgeValid A (A.pattern (Q.pattern i)) (edgeForward i) (Q.free i)
      (permuteActive (Q.sourcePerm i) (Q.stateAfter S y i.castSucc))
      (permuteActive (Q.targetPerm i) (Q.stateBefore S y i.succ))
      (Q.reconstructedTransferChoice S y i) := by
  dsimp only [rawEdgeValid, permuteActive, stateAfter, stateBefore, reconstructedTransferChoice]
  refine ⟨(smallPhysical_act_iff _ _ _).mpr (hy i.castSucc), (smallPhysical_act_iff _ _ _).mpr (hy i.succ), (hq.2 i).1, (hq.2 i).2, ?_, ?_⟩
  · change translateSmallResidues (Q.offset i.succ) y =
      translateSmallResidues (Q.step i) (translateSmallResidues (Q.offset i.castSucc) y)
    rw [residuePath_offset_succ, translateSmallResidues_add]
  · intro g
    refine ⟨Q.store_slot_allowed S hq i g, ?_, Q.promotionIndex_injective S hq i g, ?_, hMem F P J m n A Q S hq hS hk i g⟩
    · intro j hj
      exact (Q.promotion_slot_allowed S hq i g ⟨j, hj⟩).1
    · intro j
      refine ⟨Q.promotionIndex_spec S i g j, Q.promotion_translated_zero S hS i g j, ?_⟩
      rw [Q.promotionIndex_spec S i g j]
      exact (Q.promotion_slot_allowed S hq i g j).2
