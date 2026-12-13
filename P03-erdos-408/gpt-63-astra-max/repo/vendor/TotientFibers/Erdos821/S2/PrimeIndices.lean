module

public import Erdos821.S2.HistoryAnchors

/-! Finite prime lifespans and their before/after ghost occupancy. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev PrimeSpan (n : ℕ) := Option (Fin (n + 1) × Fin (n + 1))

namespace ResiduePath
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (g : P.BigGroup) (p : P.Prime g.val)

def activeVisits : Finset <| Fin <| n + 1 :=
  Finset.univ.filter fun i => ∃ j : Fin (J + F.ell), Q.labels i g.val j = p

def spanValid : PrimeSpan n → Prop
  | none => Q.activeVisits g p = ∅
  | some (birth, stop) =>
      birth ≤ stop ∧ (Q.activeVisits g p = ∅ → birth < stop) ∧
      (∀ i ∈ Q.activeVisits g p, birth ≤ i ∧ i ≤ stop) ∧
      ((Q.offset stop - Q.offset birth : ℤ) : ZMod p.val) = 0 ∧
      (∀ i ∈ Q.activeVisits g p, ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0)

variable (span : PrimeSpan n) (i : Fin <| n + 1)

def pendingBefore : Prop :=
  match span with
  | none => False
  | some (birth, stop) => birth < i ∧ i ≤ stop ∧ i ∉ Q.activeVisits g p

def pendingAfter : Prop :=
  match span with
  | none => False
  | some (birth, stop) => birth ≤ i ∧ i < stop ∧ i ∉ Q.activeVisits g p

def ghostBirthAt : Prop :=
  match span with
  | none => False
  | some (birth, _) => birth = i ∧ i ∉ Q.activeVisits g p

def ghostStopAt : Prop :=
  match span with
  | none => False
  | some (_, stop) => stop = i ∧ i ∉ Q.activeVisits g p

end

def spanAnchor : PrimeSpan n → ℤ
  | none => 0
  | some (birth, _) => Q.offset birth

def spanWeight (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n) : ℝ :=
  match span with
  | none => if Q.activeVisits g p = ∅ then 1 else 0
  | some (birth, stop) =>
      if Q.spanValid g p span then
        (p.val * baselinePrime F n p.val : ℝ)⁻¹ *
        (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth) *
        (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
        ∏ i ∈ Finset.univ.filter fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p,
          (1 - eta F n i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)
      else 0

end ResiduePath

abbrev LifespanAssignment (P : PrimeGroups) (n : ℕ) := (g : P.BigGroup) → P.Prime g.val → PrimeSpan n

namespace ResiduePath
variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (S : LifespanAssignment P n)

def lifespanValid : Prop := ∀ g p, Q.spanValid g p <| S g p

section
variable (i : Fin <| n + 1) (g : P.BigGroup)

def memoryBefore : P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingBefore g p (S g p) i then
    {(⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)} else 0

def memoryAfter : P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingAfter g p (S g p) i then
    {(⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)} else 0

end

section
variable (y : P.SmallResidues) (i : Fin <| n + 1)

def stateBefore :
    P.MemoryState <| J + F.ell :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryBefore S i)

def stateAfter :
    P.MemoryState <| J + F.ell :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryAfter S i)

end

variable (i : Fin <| n + 1) (g : P.BigGroup)

def pendingBeforePrimes : Finset <| P.Prime g.val :=
  Finset.univ.filter fun p => Q.pendingBefore g p (S g p) i

def pendingAfterPrimes : Finset <| P.Prime g.val :=
  Finset.univ.filter fun p => Q.pendingAfter g p (S g p) i

def ghostBirthPrimes : Finset <| P.Prime g.val :=
  Finset.univ.filter fun p => Q.ghostBirthAt g p (S g p) i

def ghostStopPrimes : Finset <| P.Prime g.val :=
  Finset.univ.filter fun p => Q.ghostStopAt g p (S g p) i

theorem memoryBefore_eq_map :
    Q.memoryBefore S i g = (Q.pendingBeforePrimes S i g).val.map
      (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  rw [memoryBefore, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl

theorem memoryAfter_eq_map :
    Q.memoryAfter S i g = (Q.pendingAfterPrimes S i g).val.map
      (fun p => (⟨p, ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val)⟩ : P.Particle g.val)) := by
  rw [memoryAfter, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl

theorem pendingPrimes_memoryBefore :
    pendingPrimes (Q.memoryBefore S i g) = (Q.pendingBeforePrimes S i g).val := by
  rw [memoryBefore_eq_map]
  simp only [pendingPrimes, Multiset.map_map]
  exact Multiset.map_id _

theorem pendingPrimes_memoryAfter :
    pendingPrimes (Q.memoryAfter S i g) = (Q.pendingAfterPrimes S i g).val := by
  rw [memoryAfter_eq_map]
  simp only [pendingPrimes, Multiset.map_map]
  exact Multiset.map_id _

theorem memoryBefore_card :
    (Q.memoryBefore S i g).card = (Q.pendingBeforePrimes S i g).card := by
  rw [memoryBefore_eq_map, Multiset.card_map]
  rfl

theorem memoryAfter_card :
    (Q.memoryAfter S i g).card = (Q.pendingAfterPrimes S i g).card := by
  rw [memoryAfter_eq_map, Multiset.card_map]
  rfl

end

section
variable (g : P.BigGroup) (p : P.Prime g.val) (span : PrimeSpan n)

theorem pendingBefore_zero :
    ¬ Q.pendingBefore g p span 0 := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore]
  · simp [pendingBefore]

theorem pendingAfter_last :
    ¬ Q.pendingAfter g p span (Fin.last n) := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingAfter]
  · intro hs
    have hlt := hs.2.1
    change n < stop.val at hlt
    omega

end

section
variable (S : LifespanAssignment P n) (g : P.BigGroup)

theorem memoryBefore_zero : Q.memoryBefore S 0 g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right <| Q.pendingBefore_zero g p <| S g p

theorem memoryAfter_last :
    Q.memoryAfter S (Fin.last n) g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right <| Q.pendingAfter_last g p <| S g p

end

section
variable (g : P.BigGroup) (p : P.Prime g.val)

theorem coincident_span_active (birth stop : Fin <| n + 1)
    (hs : Q.spanValid g p <| some (birth, stop)) (he : birth = stop) : birth ∈ Q.activeVisits g p := by
  have hn : Q.activeVisits g p ≠ ∅ := by
    intro hn
    have hlt := hs.2.1 hn
    rw [he] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hc := hs.2.2.1 i hi
  grind

/-- Termination uses old pending particles; a new ghost starts only afterwards. -/
theorem ghost_occupancy_update (span : PrimeSpan n)
    (hs : Q.spanValid g p span) (i : Fin <| n + 1) :
    Q.pendingBefore g p span i ∧ ¬ Q.ghostStopAt g p span i ∨ Q.ghostBirthAt g p span i ↔
      Q.pendingAfter g p span i := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt]
  · by_cases hi : i ∈ Q.activeVisits g p
    · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi]
    · have hord := hs.1
      have hbad : ¬ (birth = stop ∧ birth = i) := by
        rintro ⟨he, rfl⟩
        exact hi <| Q.coincident_span_active g p birth stop hs he
      simp only [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi, not_false_eq_true, and_true]
      omega

end

variable (S : LifespanAssignment P n) (hS : Q.lifespanValid S) (i : Fin <| n + 1) (g : P.BigGroup)
include hS

theorem ghostBirthPrimes_subset : Q.ghostBirthPrimes S i g ⊆ Q.pendingAfterPrimes S i g := by
  intro p hp
  have hb := Finset.mem_filter.mp hp |>.2
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, Q.ghost_occupancy_update g p (S g p) (hS g p) i |>.mp <| Or.inr hb⟩

theorem ghostStopPrimes_subset : Q.ghostStopPrimes S i g ⊆ Q.pendingBeforePrimes S i g := by
  intro p hp
  have hb := Finset.mem_filter.mp hp |>.2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hs hb
    change stop = i ∧ i ∉ Q.activeVisits g p at hb
    obtain ⟨rfl, hnot⟩ := hb
    have hne : birth ≠ stop := fun heq => hnot <| heq ▸ Q.coincident_span_active g p birth stop hs heq
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he]
    exact ⟨lt_of_le_of_ne hs.1 hne, le_refl _, hnot⟩

theorem ghostBirthPrimes_card_le : (Q.ghostBirthPrimes S i g).card ≤ (Q.memoryAfter S i g).card := by
  rw [memoryAfter_card]
  exact Finset.card_le_card <| Q.ghostBirthPrimes_subset S hS i g

end ResiduePath

end

/-! Prime lookup in a memory with no repeated prime values. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

variable {g : P.Group} (z : P.Memory g)

theorem pendingPrimes_enumeration :
    pendingPrimes z = (Finset.univ : Finset (Fin z.card)).val.map (fun i => memoryEntry z i |>.1) := by
  simpa only [pendingPrimes, Multiset.map_map, Function.comp_def] using congrArg pendingPrimes (memoryEntry_enumeration z) |>.symm

theorem memoryEntry_mem (i : Fin z.card) : memoryEntry z i ∈ z := by
  have he : memoryEntry z i ∈ (Finset.univ : Finset (Fin z.card)).val.map (memoryEntry z) :=
    Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rwa [memoryEntry_enumeration] at he

theorem pendingPrime_mem_iff (p : P.Prime g) :
    p ∈ pendingPrimes z ↔ ∃ i : Fin z.card, (memoryEntry z i).1 = p := by
  rw [pendingPrimes_enumeration]
  simp

theorem memoryEntry_prime_injective (hz : pendingPrimes z |>.Nodup) :
    Function.Injective fun i : Fin z.card => memoryEntry z i |>.1 := by
  rw [pendingPrimes_enumeration] at hz
  intro i j he
  exact Multiset.inj_on_of_nodup_map hz i (Finset.mem_univ i) j (Finset.mem_univ j) he

section
variable (p : P.Prime g) (hp : p ∈ pendingPrimes z)

def primeIndex : Fin z.card :=
  Classical.choose <| pendingPrime_mem_iff z p |>.mp hp

theorem primeIndex_spec :
    (memoryEntry z <| primeIndex z p hp).1 = p :=
  Classical.choose_spec <| pendingPrime_mem_iff z p |>.mp hp

end

theorem primeIndex_unique (hz : pendingPrimes z |>.Nodup)
    (p : P.Prime g) (hp : p ∈ pendingPrimes z) (i : Fin z.card) (hi : (memoryEntry z i).1 = p) :
    primeIndex z p hp = i :=
  memoryEntry_prime_injective z hz <| primeIndex_spec z p hp |>.trans hi.symm

theorem deleteMemoryIndices_filter (R : P.Particle g → Prop) :
    deleteMemoryIndices z (Finset.univ.filter fun i => R <| memoryEntry z i) =
      z.filter (¬ R ·) := by
  rw [deleteMemoryIndices_eq_map, show (Finset.univ : Finset (Fin z.card)) \ Finset.univ.filter (fun i => R <| memoryEntry z i) =
      Finset.univ.filter (fun i => ¬ R (memoryEntry z i)) by
    ext i
    simp]
  calc
    _ = ((Finset.univ : Finset (Fin z.card)).val.map <| memoryEntry z).filter (¬ R ·) := by
      rw [Multiset.filter_map]
      rfl
    _ = _ := by rw [memoryEntry_enumeration]

end Erdos821.S2Core
