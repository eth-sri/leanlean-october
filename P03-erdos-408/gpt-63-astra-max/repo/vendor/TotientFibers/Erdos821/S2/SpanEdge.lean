module

public import Erdos821.S2.PrimeIndices

/-! The visit choices reconstructed from finite prime lifespans. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core.ResiduePath

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

variable (S : LifespanAssignment P n)

section
variable (i : Fin <| n + 1) (g : P.BigGroup)

theorem memoryBefore_member_form
    (z : P.Particle g.val) (hz : z ∈ Q.memoryBefore S i g) :
    ∃ p ∈ Q.pendingBeforePrimes S i g,
      z = (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) := by
  have he := Q.memoryBefore_eq_map S i g
  have hm := Eq.mp (congrArg (z ∈ ·) he) hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hm
  exact ⟨p, hp, he.symm⟩

def ghostBatchLabels
    (h : Fin (Q.ghostBirthPrimes S i g).card) : P.Prime g.val :=
  Q.ghostBirthPrimes S i g |>.toList.get ⟨h.val, by simp⟩

theorem ghostBatchLabels_enumeration :
    List.ofFn (Q.ghostBatchLabels S i g) = (Q.ghostBirthPrimes S i g).toList := by
  let v : List.Vector (P.Prime g.val) (Q.ghostBirthPrimes S i g).card :=
    ⟨Q.ghostBirthPrimes S i g |>.toList, Finset.length_toList _⟩
  rw [show Q.ghostBatchLabels S i g = v.get by funext h; rfl, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rfl

theorem ghostBatch_eq_map :
    zeroBirthBatch (Q.ghostBatchLabels S i g) = (Q.ghostBirthPrimes S i g).val.map
      (fun p => (⟨p, 0⟩ : P.Particle g.val)) := by
  unfold zeroBirthBatch
  rw [List.ofFn_comp' (Q.ghostBatchLabels S i g) fun p => (⟨p, 0⟩ : P.Particle g.val),
    Q.ghostBatchLabels_enumeration, ← Multiset.map_coe, Finset.coe_toList]

def ghostTerminationIndices :
    Finset <| Fin (Q.memoryBefore S i g).card :=
  Finset.univ.filter fun h => (memoryEntry (Q.memoryBefore S i g) h).1 ∈ Q.ghostStopPrimes S i g

end

section
variable (hS : Q.lifespanValid S)
include hS

def reconstructedGhostChoice
    (y : P.SmallResidues) (i : Fin <| n + 1) : GhostChoice (Q.stateBefore S y i) <| Q.stateAfter S y i :=
  ⟨Q.ghostTerminationIndices S i,
    ⟨(fun g : P.BigGroup => (⟨Q.ghostBirthPrimes S i g |>.card,
      Nat.lt_succ_of_le <| Q.ghostBirthPrimes_card_le S hS i g⟩ : Fin ((Q.memoryAfter S i g).card + 1))),
      Q.ghostBatchLabels S i⟩⟩

variable (i : Fin <| n + 1) (g : P.BigGroup)

theorem ghostStop_residue_zero (p : P.Prime g.val) (hp : p ∈ Q.ghostStopPrimes S i g) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hb := Finset.mem_filter.mp hp |>.2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hb hs
    obtain ⟨rfl, _⟩ := hb
    exact hs.2.2.2.1

theorem ghostTerminationIndices_zero :
    Q.ghostTerminationIndices S i g ⊆ zeroMemoryIndices (Q.memoryBefore S i g) := by
  intro h hh
  have hs := Finset.mem_filter.mp hh |>.2
  obtain ⟨p, _, he⟩ := (Q.memoryBefore_member_form S i g (memoryEntry (Q.memoryBefore S i g) h)
    <| memoryEntry_mem (Q.memoryBefore S i g) h)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [he]
  exact Q.ghostStop_residue_zero S hS i g p <| by simpa only [he] using hs

theorem ghost_pending_sets :
    (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g) ∪ Q.ghostBirthPrimes S i g =
      Q.pendingAfterPrimes S i g := by
  ext p
  simp only [Finset.mem_union, Finset.mem_sdiff, pendingBeforePrimes, pendingAfterPrimes,
    ghostStopPrimes, ghostBirthPrimes, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Q.ghost_occupancy_update g p (S g p) (hS g p) i

end

section
variable (i : Fin <| n + 1) (g : P.BigGroup)

theorem ghost_pending_disjoint :
    Disjoint (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g) <| Q.ghostBirthPrimes S i g := by
  apply Finset.disjoint_left.mpr
  intro p hp hb
  have hpre := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1 |>.2
  have hborn := Finset.mem_filter.mp hb |>.2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, pendingBefore] at hpre
  · rw [he] at hpre hborn
    obtain ⟨rfl, _⟩ := hborn
    exact lt_irrefl _ hpre.1

theorem ghostBorn_particle_zero
    (p : P.Prime g.val) (hp : p ∈ Q.ghostBirthPrimes S i g) :
    (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) = ⟨p, 0⟩ := by
  have hb := Finset.mem_filter.mp hp |>.2
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostBirthAt] at hb
  · rw [he] at hb
    obtain ⟨rfl, _⟩ := hb
    simp only [spanAnchor, sub_self, Int.cast_zero]

theorem ghostDeleted_eq_map :
    deleteMemoryIndices (Q.memoryBefore S i g) (Q.ghostTerminationIndices S i g) =
      (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).val.map
        (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  let R : P.Particle g.val → Prop := fun z => z.1 ∈ Q.ghostStopPrimes S i g
  have hi : Q.ghostTerminationIndices S i g = Finset.univ.filter
      (fun h => R <| memoryEntry (Q.memoryBefore S i g) h) := by
    ext h
    simp only [ghostTerminationIndices, Finset.mem_filter, Finset.mem_univ, true_and, R]
  have hd := deleteMemoryIndices_filter (P := P) (g := g.val) (Q.memoryBefore S i g) R
  rw [hi]
  calc
    _ = (Q.memoryBefore S i g).filter (¬ R ·) := by
      grind
    _ = _ := by
      rw [memoryBefore_eq_map, Multiset.filter_map]
      change (Q.pendingBeforePrimes S i g |>.filter (· ∉ Q.ghostStopPrimes S i g)).val.map _ = _
      congr 2
      ext p
      simp

end

variable (hS : Q.lifespanValid S) (y : P.SmallResidues) (i : Fin <| n + 1)
include hS

theorem reconstructed_ghost_memory (g : P.BigGroup) :
    deleteMemoryIndices (Q.memoryBefore S i g) (Q.ghostTerminationIndices S i g) +
      zeroBirthBatch (Q.ghostBatchLabels S i g) = Q.memoryAfter S i g := by
  rw [ghostDeleted_eq_map, ghostBatch_eq_map, memoryAfter_eq_map]
  have hb : (Q.ghostBirthPrimes S i g).val.map (fun p => (⟨p, 0⟩ : P.Particle g.val)) =
      (Q.ghostBirthPrimes S i g).val.map
        (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
    apply Multiset.map_congr rfl
    intro p hp
    exact Q.ghostBorn_particle_zero S i g p hp |>.symm
  rw [hb, ← Multiset.map_add, show (Q.pendingBeforePrimes S i g \ Q.ghostStopPrimes S i g).val +
      (Q.ghostBirthPrimes S i g).val = (Q.pendingAfterPrimes S i g).val by
    rw [← Q.ghost_pending_sets S hS i g, Finset.union_val]
    apply Multiset.add_eq_union_iff_disjoint.mpr
    apply Multiset.disjoint_left.mpr
    intro p hp ht
    exact Finset.disjoint_left.mp (Q.ghost_pending_disjoint S i g) hp ht]

theorem reconstructedGhostChoice_valid : ghostChoiceValid <| Q.reconstructedGhostChoice S hS y i := fun g => ⟨Q.ghostTerminationIndices_zero S hS i g, Q.reconstructed_ghost_memory S hS i g⟩

end

/-! Transfer masks and old-index injections reconstructed from prime lifespans. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (S : LifespanAssignment P n) (i : Fin n) (g : P.BigGroup)

def storeSlots : Finset <| Fin <| J + F.ell :=
  Finset.univ.filter fun j => ¬ (A.pattern <| Q.pattern i).shared g.val j ∧
    Q.pendingBefore g (Q.source i g.val j) (S g <| Q.source i g.val j) i.succ

def promotionSlots : Finset <| Fin <| J + F.ell :=
  Finset.univ.filter fun j => ¬ (A.pattern <| Q.pattern i).shared g.val j ∧
    Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g

variable (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g})

theorem promotion_prime_mem :
    Q.target i g.val j.val ∈ pendingPrimes (Q.memoryAfter S i.castSucc g) := by
  rw [pendingPrimes_memoryAfter]
  exact Finset.mem_filter.mp j.property |>.2.2

def promotionIndex : Fin (Q.memoryAfter S i.castSucc g).card :=
  primeIndex (Q.memoryAfter S i.castSucc g) (Q.target i g.val j.val) <| Q.promotion_prime_mem S i g j

theorem promotionIndex_spec :
    (memoryEntry (Q.memoryAfter S i.castSucc g) <| Q.promotionIndex S i g j).1 = Q.target i g.val j.val :=
  primeIndex_spec _ _ _

end

section
variable (hq : Q.Valid) (i : Fin n) (g : P.Group)
include hq

theorem target_injective : Function.Injective <| Q.target i g :=
  hq.1 i.succ g |>.comp (Q.targetPerm i g).injective

theorem source_injective : Function.Injective <| Q.source i g :=
  hq.1 i.castSucc g |>.comp (Q.sourcePerm i g).injective

end

section
variable (S : LifespanAssignment P n)

theorem promotionIndex_injective (hq : Q.Valid) (i : Fin n) (g : P.BigGroup) :
    Function.Injective <| Q.promotionIndex S i g := by
  intro j k he
  apply Subtype.ext
  apply Q.target_injective hq i g.val
  exact Eq.trans
    (Q.promotionIndex_spec S i g j).symm
    <| Eq.trans
      (congrArg (fun h => memoryEntry (Q.memoryAfter S i.castSucc g) h |>.1) he)
      <| Q.promotionIndex_spec S i g k

def reconstructedTransferChoice (y : P.SmallResidues) (i : Fin n) :
    TransferChoice <| Q.stateAfter S y i.castSucc :=
  ⟨Q.storeSlots S i, ⟨Q.promotionSlots S i, Q.promotionIndex S i⟩⟩

section
variable (hq : Q.Valid) (i : Fin n) (g : P.BigGroup)
include hq

theorem store_slot_allowed (j : Fin <| J + F.ell) (hj : j ∈ Q.storeSlots S i g) :
    ¬ (A.pattern <| Q.pattern i).shared g.val j ∧
      ¬ (Q.source i g.val j).val ∣ (A.pattern <| Q.pattern i).D (Q.source i) (Q.free i) := by
  have hs := Finset.mem_filter.mp hj |>.2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs <| source_label_dvd_D_iff (A.pattern <| Q.pattern i) (Q.source i) (Q.target i) (Q.free i)
    (Q.source_injective hq i) (hq.2 i).2 g.val j |>.mp hd

theorem promotion_slot_allowed (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    ¬ (A.pattern <| Q.pattern i).shared g.val j.val ∧
      ¬ (Q.target i g.val j.val).val ∣ (A.pattern <| Q.pattern i).D (Q.source i) (Q.free i) := by
  have hs := Finset.mem_filter.mp j.property |>.2.1
  refine ⟨hs, ?_⟩
  intro hd
  exact hs <| target_label_dvd_D_iff (A.pattern <| Q.pattern i) (Q.source i) (Q.target i) (Q.free i)
    (Q.target_injective hq i) (hq.2 i).1 (hq.2 i).2 g.val j.val |>.mp hd

end

theorem memoryAfter_member_form (i : Fin <| n + 1) (g : P.BigGroup)
    (z : P.Particle g.val) (hz : z ∈ Q.memoryAfter S i g) :
    ∃ p ∈ Q.pendingAfterPrimes S i g,
      z = (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val) := by
  have he := Q.memoryAfter_eq_map S i g
  have hm := Eq.mp (congrArg (z ∈ ·) he) hz
  obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hm
  exact ⟨p, hp, he.symm⟩

end

section
variable (i : Fin n) (g : P.BigGroup) (j : Fin <| J + F.ell)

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
    (i : Fin <| n + 1) (g : P.BigGroup) (p : P.Prime g.val) (hi : i ∈ Q.activeVisits g p) :
    ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 := by
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · rw [he] at hs
    rw [hs] at hi
    exact False.elim <| Finset.notMem_empty i hi
  · rw [he] at hs
    exact hs.2.2.2.2 i hi

theorem promotion_translated_zero
    (i : Fin n) (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ Q.promotionSlots S i g}) :
    let z := memoryEntry (Q.memoryAfter S i.castSucc g) <| Q.promotionIndex S i g j
    z.2 + (Q.step i : ZMod z.1.val) = 0 := by
  obtain ⟨p, _, he⟩ := (Q.memoryAfter_member_form S i.castSucc g _
    <| memoryEntry_mem (Q.memoryAfter S i.castSucc g) <| Q.promotionIndex S i g j)
  have hp : p = Q.target i g.val j.val := by
    have hspec := Q.promotionIndex_spec S i g j
    rw [he] at hspec
    exact hspec
  subst p
  dsimp only
  rw [he]
  have hh := Q.span_active_hit S hS i.succ g (Q.target i g.val j.val) <| Q.target_activeVisit i g j.val
  rw [residuePath_offset_succ] at hh
  simp only [Int.cast_sub, Int.cast_add] at hh ⊢
  linear_combination hh

end Erdos821.S2Core.ResiduePath

namespace Erdos821.S2Core

/-! Factorial-normalized ghost coefficients factor over distinct prime lifespans. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

namespace ResiduePath
variable {F : FixedData} {P : PrimeGroups} {J m n : ℕ}
  {A : Model F P J m} (Q : ResiduePath A n)

def spanGhostFactor (S : LifespanAssignment P n) (i : Fin <| n + 1)
    (g : P.BigGroup) (p : P.Prime g.val) : ℝ :=
  (if Q.ghostBirthAt g p (S g p) i then
    -eta F n i * (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
  (if Q.ghostStopAt g p (S g p) i then -eta F n i else 1) *
  (if Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
      ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 then
    visitQ F.q n i else 1)

end ResiduePath

def SpanGhostWeightTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    (∀ g, P.V g ≠ 0) → ∀ hS : Q.lifespanValid S,
    ∀ (y : P.SmallResidues) (i : Fin <| n + 1),
      ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i) *
          (∏ g : P.BigGroup, (Q.ghostBirthPrimes S i g |>.card.factorial : ℝ)) =
        ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p

end Erdos821.S2Core
