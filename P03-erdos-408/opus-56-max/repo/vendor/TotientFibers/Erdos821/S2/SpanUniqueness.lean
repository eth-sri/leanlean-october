module

public import Erdos821.S2.SpanLifecycle

/-! Prime lifespans are determined by their active and pending occupancies. -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

namespace ResiduePath

variable {A : Model F P J m} {n : ℕ} (Q : ResiduePath A n)

section
variable (g : P.BigGroup) (p : P.Prime g.val)

def spanLiveAt (span)
    (i)  :=
  i ∈ Q.activeVisits g p ∨ Q.pendingBefore g p span i ∨ Q.pendingAfter g p span i

theorem spanLiveAt_none
    (hs : Q.spanValid g p none) (i) :
    ¬ Q.spanLiveAt g p none i := by
  simp only [spanLiveAt, pendingBefore, pendingAfter, or_false]
  change Q.activeVisits g p = ∅ at hs
  grind

theorem spanLiveAt_some (b e)
    (hs : Q.spanValid g p (some (b, e))) (i) :
    Q.spanLiveAt g p (some (b, e)) i ↔ b ≤ i ∧ i ≤ e := by
  constructor
  · rintro (ha | hp | hp)
    · exact hs.2.2.1 i ha
    · exact ⟨le_of_lt hp.1, hp.2.1⟩
    · exact ⟨hp.1, le_of_lt hp.2.1⟩
  · intro hi
    by_cases ha : i ∈ Q.activeVisits g p
    · exact Or.inl ha
    · by_cases hb : b < i
      · exact Or.inr (Or.inl ⟨hb, hi.2, ha⟩)
      · have hbe : b ≠ e := by
          intro he
          apply ha
          simpa only [show i = b by omega] using Q.coincident_span_active g p b e hs he
        exact Or.inr (Or.inr ⟨hi.1, by omega, ha⟩)

theorem span_eq_of_live_iff
    (s t) (hs : Q.spanValid g p s) (ht : Q.spanValid g p t)
    (he : ∀ i, Q.spanLiveAt g p s i ↔ Q.spanLiveAt g p t i) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some be =>
      rcases be with ⟨b, e⟩
      exact False.elim (Q.spanLiveAt_none g p hs b ((he b).mpr ((Q.spanLiveAt_some g p b e ht b).mpr ⟨le_rfl, ht.1⟩)))
  | some be =>
    rcases be with ⟨b, e⟩
    cases t with
    | none =>
      exact False.elim (Q.spanLiveAt_none g p ht b ((he b).mp ((Q.spanLiveAt_some g p b e hs b).mpr ⟨le_rfl, hs.1⟩)))
    | some bf =>
      rcases bf with ⟨c, d⟩
      have hb := (Q.spanLiveAt_some g p c d ht b).mp
        ((he b).mp ((Q.spanLiveAt_some g p b e hs b).mpr ⟨le_rfl, hs.1⟩))
      have hc := (Q.spanLiveAt_some g p b e hs c).mp
        ((he c).mpr ((Q.spanLiveAt_some g p c d ht c).mpr ⟨le_rfl, ht.1⟩))
      have he' := (Q.spanLiveAt_some g p c d ht e).mp
        ((he e).mp ((Q.spanLiveAt_some g p b e hs e).mpr ⟨hs.1, le_rfl⟩))
      have hd := (Q.spanLiveAt_some g p b e hs d).mp
        ((he d).mpr ((Q.spanLiveAt_some g p c d ht d).mpr ⟨ht.1, le_rfl⟩))
      grind

end

theorem lifespan_eq_of_memories (S T)
    (hS : Q.lifespanValid S) (hT : Q.lifespanValid T)
    (hb : ∀ i g, Q.memoryBefore S i g = Q.memoryBefore T i g)
    (ha : ∀ i g, Q.memoryAfter S i g = Q.memoryAfter T i g) : S = T := by
  funext g p
  apply Q.span_eq_of_live_iff g p (S g p) (T g p) (hS g p) (hT g p)
  intro i
  exact or_congr Iff.rfl (or_congr (by
      have he := congrArg (pendingPrimes (P := P)) (hb i g)
      rw [Q.pendingPrimes_memoryBefore, Q.pendingPrimes_memoryBefore] at he
      have hm := congrArg (fun s : Multiset (P.Prime g.val) => p ∈ s) he
      simpa only [pendingBeforePrimes, Finset.mem_val, Finset.mem_filter,
        Finset.mem_univ, true_and] using Iff.of_eq hm) (by
      have he := congrArg (pendingPrimes (P := P)) (ha i g)
      rw [Q.pendingPrimes_memoryAfter, Q.pendingPrimes_memoryAfter] at he
      have hm := congrArg (fun s : Multiset (P.Prime g.val) => p ∈ s) he
      simpa only [pendingAfterPrimes, Finset.mem_val, Finset.mem_filter,
        Finset.mem_univ, true_and] using Iff.of_eq hm))
