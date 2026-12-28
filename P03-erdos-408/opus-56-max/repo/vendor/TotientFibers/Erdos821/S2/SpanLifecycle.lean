module

public import Erdos821.S2.HistoryAnchors

/-! Finite prime lifespans and their before/after ghost occupancy. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

abbrev PrimeSpan (n) := Option (Fin (n + 1) × Fin (n + 1))

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (g : P.BigGroup) (p : P.Prime g.val)

def activeVisits  :=
  Finset.univ.filter (fun i => ∃ j, Q.labels i g.val j = p)

def spanValid : PrimeSpan n → Prop
  | none => Q.activeVisits g p = ∅
  | some (birth, stop) =>
      birth ≤ stop ∧ (Q.activeVisits g p = ∅ → birth < stop) ∧
      (∀ i ∈ Q.activeVisits g p, birth ≤ i ∧ i ≤ stop) ∧
      ((Q.offset stop - Q.offset birth : ℤ) : ZMod p.val) = 0 ∧
      ∀ i ∈ Q.activeVisits g p, ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0

section
variable (span : PrimeSpan n) (i : Fin (n + 1))

def pendingBefore  :=
  match span with
  | none => False
  | some (birth, stop) => birth < i ∧ i ≤ stop ∧ i ∉ Q.activeVisits g p

def pendingAfter  :=
  match span with
  | none => False
  | some (birth, stop) => birth ≤ i ∧ i < stop ∧ i ∉ Q.activeVisits g p

def ghostBirthAt  :=
  match span with
  | none => False
  | some (birth, _) => birth = i ∧ i ∉ Q.activeVisits g p

def ghostStopAt  :=
  match span with
  | none => False
  | some (_, stop) => stop = i ∧ i ∉ Q.activeVisits g p

end

end

def spanAnchor : PrimeSpan n → ℤ
  | none => 0
  | some (birth, _) => Q.offset birth

def spanWeight (g) (p) (span : PrimeSpan n)  :=
  match span with
  | none => if Q.activeVisits g p = ∅ then 1 else 0
  | some (birth, stop) =>
      if Q.spanValid g p span then
        (p.val * baselinePrime F n p.val)⁻¹ *
        (if birth ∈ Q.activeVisits g p then 1 else -eta F n birth) *
        (if stop ∈ Q.activeVisits g p then 1 else -eta F n stop) *
        ∏ i ∈ Finset.univ.filter (fun i => birth < i ∧ i < stop ∧ i ∉ Q.activeVisits g p),
          (1 - eta F n i * if ((Q.offset i - Q.offset birth : ℤ) : ZMod p.val) = 0 then 1 else 0)
      else 0

end ResiduePath

abbrev LifespanAssignment (P : PrimeGroups) (n) := (g : P.BigGroup) → P.Prime g.val → PrimeSpan n

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (S : LifespanAssignment P n)

def lifespanValid  := ∀ g p, Q.spanValid g p (S g p)

section
variable (i : Fin (n + 1)) (g : P.BigGroup)

def memoryBefore : P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingBefore g p (S g p) i then
    {(⟨p, (Q.offset i - Q.spanAnchor (S g p) : ℤ)⟩ : P.Particle g.val)} else 0

def memoryAfter : P.Memory g.val :=
  ∑ p : P.Prime g.val, if Q.pendingAfter g p (S g p) i then
    {(⟨p, (Q.offset i - Q.spanAnchor (S g p) : ℤ)⟩ : P.Particle g.val)} else 0

end

section
variable (y : P.SmallResidues) (i : Fin (n + 1))

def stateBefore :
    P.MemoryState (J + F.ell) :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryBefore S i)

def stateAfter :
    P.MemoryState (J + F.ell) :=
  (translateSmallResidues (Q.offset i) y, Q.labels i, Q.memoryAfter S i)

end

section
variable (i : Fin (n + 1)) (g : P.BigGroup)

def pendingBeforePrimes  :=
  Finset.univ.filter (fun p => Q.pendingBefore g p (S g p) i)

def pendingAfterPrimes  :=
  Finset.univ.filter (fun p => Q.pendingAfter g p (S g p) i)

def ghostBirthPrimes  :=
  Finset.univ.filter (fun p => Q.ghostBirthAt g p (S g p) i)

def ghostStopPrimes  :=
  Finset.univ.filter (fun p => Q.ghostStopAt g p (S g p) i)

theorem memoryBefore_eq_map :
    Q.memoryBefore S i g = (Q.pendingBeforePrimes S i g).val.map
      (fun p => (⟨p, (Q.offset i - Q.spanAnchor (S g p) : ℤ)⟩ : P.Particle g.val)) := by
  rw [memoryBefore, ← Finset.sum_filter, sum_singletons_eq_map]
  rfl

theorem memoryAfter_eq_map :
    Q.memoryAfter S i g = (Q.pendingAfterPrimes S i g).val.map
      (fun p => (⟨p, (Q.offset i - Q.spanAnchor (S g p) : ℤ)⟩ : P.Particle g.val)) := by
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
    grind

end

section
variable (S : LifespanAssignment P n) (g : P.BigGroup)

theorem memoryBefore_zero : Q.memoryBefore S 0 g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (Q.pendingBefore_zero g p (S g p))

theorem memoryAfter_last :
    Q.memoryAfter S (Fin.last n) g = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact ite_eq_right (Q.pendingAfter_last g p (S g p))

end

section
variable (g : P.BigGroup) (p : P.Prime g.val)

theorem coincident_span_active (birth stop)
    (hs : Q.spanValid g p (some (birth, stop))) (he : birth = stop) : birth ∈ Q.activeVisits g p := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (by
      intro hn
      have hlt := hs.2.1 hn
      grind)
  have hc := hs.2.2.1 i hi
  grind

/-- Termination uses old pending particles; a new ghost starts only afterwards. -/
theorem ghost_occupancy_update (span)
    (hs : Q.spanValid g p span) (i) :
    Q.pendingBefore g p span i ∧ ¬ Q.ghostStopAt g p span i ∨ Q.ghostBirthAt g p span i ↔
      Q.pendingAfter g p span i := by
  rcases span with _ | ⟨birth, stop⟩
  · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt]
  · by_cases hi : i ∈ Q.activeVisits g p
    · simp [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi]
    · have hord := hs.1
      have hbad : ¬ (birth = stop ∧ birth = i) := by
        rintro ⟨he, rfl⟩
        exact hi (Q.coincident_span_active g p birth stop hs he)
      simp only [pendingBefore, pendingAfter, ghostStopAt, ghostBirthAt, hi, not_false_eq_true, and_true]
      omega

end

variable (S : LifespanAssignment P n) (hS : Q.lifespanValid S) (i : Fin (n + 1)) (g : P.BigGroup)
include hS

theorem ghostBirthPrimes_subset : Q.ghostBirthPrimes S i g ⊆ Q.pendingAfterPrimes S i g := by
  intro p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Q.ghost_occupancy_update g p (S g p) (hS g p) i).mp (Or.inr ((Finset.mem_filter.mp hp).2))⟩

theorem ghostStopPrimes_subset : Q.ghostStopPrimes S i g ⊆ Q.pendingBeforePrimes S i g := by
  intro p hp
  have hb := (Finset.mem_filter.mp hp).2
  have hs := hS g p
  rcases he : S g p with _ | ⟨birth, stop⟩
  · simp only [he, ghostStopAt] at hb
  · rw [he] at hs hb
    obtain ⟨rfl, hnot⟩ := hb
    have hne : birth ≠ stop := by
      intro heq
      exact hnot (heq ▸ Q.coincident_span_active g p birth stop hs heq)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [he]
    exact ⟨lt_of_le_of_ne hs.1 hne, le_refl _, hnot⟩

theorem ghostBirthPrimes_card_le : (Q.ghostBirthPrimes S i g).card ≤ (Q.memoryAfter S i g).card := by
  rw [memoryAfter_card]
  exact Finset.card_le_card (Q.ghostBirthPrimes_subset S hS i g)
