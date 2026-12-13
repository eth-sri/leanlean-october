module

public import Erdos821.S2.SpanEdge

/-! The remaining inverse-edge equality, separated from gates and hit tests. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph

/-- Source stores, surviving old memory and promotions give exactly the
pending set before the next ghost. Numerical coincidences are retained by indices. -/
def SpanEdgeMemoryTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n), Q.Valid → Q.lifespanValid S →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ i : Fin n, ∀ g : P.BigGroup,
      Q.memoryBefore S i.succ g = translateMemory (Q.step i)
        (deleteMemoryIndices (Q.memoryAfter S i.castSucc g)
          (retrievedIndices (Q.reconstructedTransferChoice S (fun _ _ => 0) i) g) +
          storedMemory (Q.source i g.val) (Q.storeSlots S i g))

end

/-! Original active-mark costs and one reciprocal charge per prime lifespan. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

def SpanMarkWeightTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    Q.Valid → Q.lifespanValid S →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ g : P.BigGroup, P.V g.val ≠ 0 →
      (∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) *
        (∏ i : Fin n,
          (∏ j : Fin (J + F.ell),
            if (A.pattern <| Q.pattern i).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
            else tiltedMu F P n g.val <| Q.target i g.val j) *
          P.V g.val ^ (-(Q.promotionSlots S i g |>.card : ℤ))) *
        (∏ i : Fin (n + 1), ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p) =
      P.V g.val ^ (-(J + F.ell : ℕ) : ℤ) *
        (∏ i : Fin n, P.V g.val ^ (-(A.pattern (Q.pattern i) |>.t g.val : ℤ))) *
        (∏ p : P.Prime g.val, Q.spanWeight g p (S g p))

end Erdos821.S2Core
