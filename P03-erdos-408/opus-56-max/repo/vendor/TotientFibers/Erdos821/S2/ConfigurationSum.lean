module

public import Erdos821.S2.SpanConfigurations
public import Erdos821.S2.HistoryReconstructionTask
public import Erdos821.S2.HistoryFinite

/-! The finite lifespan/history equivalence and its ordered factorial fibers. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

/-- The structural tasks are explicit proof inputs, never blueprint stubs. -/
structure HistoryStructureProofs : Prop where
  edgeMemory : SpanEdgeMemoryTask
  births : SpanBirthTask
  classification : LifespanClassificationTask
  anchors : HistoryAnchorTask
  reconstruction : HistoryReconstructionTask

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace SpanConfiguration

variable {A : Model F P J m} {n : ℕ}

variable (h : HistoryStructureProofs)

def toValidHistory
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k)
    (c : SpanConfiguration A n) : ValidDistinctHistory A n :=
  ⟨c.history, c.history_valid h.edgeMemory hk, c.history_distinct h.births hk⟩

def historyEquiv (hn : 0 < n)
    (hk : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) :
    SpanConfiguration A n ≃ ValidDistinctHistory A n :=
  Equiv.ofBijective (toValidHistory h hk)
    ⟨by
        intro c d he
        exact history_injective (A := A) (n := n)
          (congrArg (fun H => H.val) he), by
        intro H
        obtain ⟨S, hS, hy, sigma, he⟩ := h.reconstruction h.classification h.anchors
          F P J m n A H.val hn H.property.1 H.property.2 hk
        let c : SpanConfiguration A n :=
          ⟨⟨H.val.toResiduePath, H.val.toResiduePath_valid_of_distinct hn H.property.1 H.property.2⟩, ⟨S, hS⟩, ⟨(H.val.before 0).1, hy⟩, sigma⟩
        refine ⟨c, Subtype.ext ?_⟩
        exact he.symm⟩
