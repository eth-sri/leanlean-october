module

public import Erdos821.S2.SpanGhost
public import Erdos821.S2.PhysicalCompatibility

/-! Transfer masks and old-index injections reconstructed from prime lifespans. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)

def storeSlots  :=
  Finset.univ.filter (fun j => ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
    Q.pendingBefore g (Q.source i g.val j) (S g (Q.source i g.val j)) i.succ)

def promotionSlots  :=
  Finset.univ.filter (fun j => ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
    Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g)

section
variable (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g})

theorem promotion_prime_mem :
    Q.target i g.val j.val ∈ pendingPrimes (Q.memoryAfter S i.castSucc g) := by
  rw [pendingPrimes_memoryAfter]
  exact (Finset.mem_filter.mp j.property).2.2

def promotionIndex  :=
  primeIndex (Q.memoryAfter S i.castSucc g) (Q.target i g.val j.val) (Q.promotion_prime_mem S i g j)

theorem promotionIndex_spec :
    (memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)).1 = Q.target i g.val j.val :=
  primeIndex_spec _ _ _

end

end

section
variable (hq : Q.Valid) (i : Fin n) (g : P.Group)
include hq

theorem target_injective : Function.Injective (Q.target i g) :=
  (hq.1 i.succ g).comp (Q.targetPerm i g).injective

theorem source_injective : Function.Injective (Q.source i g) :=
  (hq.1 i.castSucc g).comp (Q.sourcePerm i g).injective

end

section
variable (S : LifespanAssignment P n)

theorem promotionIndex_injective (hq : Q.Valid) (i) (g) :
    Function.Injective (Q.promotionIndex S i g) := by
  intro j k he
  apply Subtype.ext
  apply Q.target_injective hq i g.val
  calc
    _ = _ :=
      (Q.promotionIndex_spec S i g j).symm
    _ = _ :=
      congrArg (fun h => (memoryEntry (Q.memoryAfter S i.castSucc g) h).1) he
    _ = _ := Q.promotionIndex_spec S i g k

def reconstructedTransferChoice (y) (i : Fin n) :
    TransferChoice (Q.stateAfter S y i.castSucc) :=
  ⟨Q.storeSlots S i, ⟨Q.promotionSlots S i, Q.promotionIndex S i⟩⟩

section
variable (hq : Q.Valid) (i : Fin n) (g : P.BigGroup)
include hq

theorem store_slot_allowed (j) (hj : j ∈ Q.storeSlots S i g) :
    ¬ (A.pattern (Q.pattern i)).shared g.val j ∧
      ¬ (Q.source i g.val j).val ∣ (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i) := by
  have hs := (Finset.mem_filter.mp hj).2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs ((source_label_dvd_D_iff (A.pattern (Q.pattern i)) (Q.source i) (Q.target i) (Q.free i)
    (Q.source_injective hq i) (hq.2 i).2 g.val j).mp hd)

theorem promotion_slot_allowed (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    ¬ (A.pattern (Q.pattern i)).shared g.val j.val ∧
      ¬ (Q.target i g.val j.val).val ∣ (A.pattern (Q.pattern i)).D (Q.source i) (Q.free i) := by
  have hs := (Finset.mem_filter.mp j.property).2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs ((target_label_dvd_D_iff (A.pattern (Q.pattern i)) (Q.source i) (Q.target i) (Q.free i)
    (Q.target_injective hq i) (hq.2 i).1 (hq.2 i).2 g.val j.val).mp hd)

end

theorem memoryAfter_member_form (i) (g)
    (z) (hz : z ∈ Q.memoryAfter S i g) :
    ∃ p ∈ Q.pendingAfterPrimes S i g,
      z = ⟨p, (Q.offset i - Q.spanAnchor (S g p) : ℤ)⟩ := by
  have he := Q.memoryAfter_eq_map S i g
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp (Eq.mp (congrArg (fun m => z ∈ m) he) hz)
  grind

end

section
variable (i : Fin n) (g : P.BigGroup) (j : Fin (J + F.ell))

theorem source_activeVisit :
    i.castSucc ∈ Q.activeVisits g (Q.source i g.val j) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨Q.sourcePerm i g.val j, rfl⟩⟩

theorem target_activeVisit :
    i.succ ∈ Q.activeVisits g (Q.target i g.val j) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, ⟨Q.targetPerm i g.val j, rfl⟩⟩

end

variable (S : LifespanAssignment P n) (hS : Q.lifespanValid S)
include hS

theorem span_active_hit
    (i) (g) (p) (hi : i ∈ Q.activeVisits g p) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at hs
    rw [hs] at hi
    grind
  · rw [he] at hs
    exact hs.2.2.2.2 i hi

theorem promotion_translated_zero
    (i) (g) (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    let z := memoryEntry (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j)
    z.2 + Q.step i = 0 := by
  obtain ⟨p, _, he⟩ := Q.memoryAfter_member_form S i.castSucc g _
        (memoryEntry_mem (Q.memoryAfter S i.castSucc g) (Q.promotionIndex S i g j))
  have hp : p = Q.target i g.val j.val := by
    have hspec := Q.promotionIndex_spec S i g j
    grind
  subst p
  dsimp only
  rw [he]
  have hh := Q.span_active_hit S hS i.succ g (Q.target i g.val j.val) (Q.target_activeVisit i g j.val)
  rw [residuePath_offset_succ] at hh
  grind
