/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.TypeTower.FiniteMaster
public import VaughtConjecture.TypeTower.ChainUnion
public import Mathlib.Order.Ideal
public import Mathlib.Data.Countable.Basic

/-! # Finite-master scheduling by countable dense sets

There are two finite obligations: absorb a carrier point, and serve an applicable
rooted task. Before deciding a task, absorb its entire root. Its option is then fixed
forever, so rejection is permanent and service needs no arbitrarily-late repetition.
Mathlib's `Order.sequenceOfCofinals` supplies the only recursion.

The countable alphabet consists of **task codes**, not all answer families. `RootedTask`
allows any upward-persistent service predicate; in the applications it is a finite
coface evaluation in an exact family, or an exact-scheme capped donor observation.
State invariants are carried by the arbitrary state type `S`; neither the state space
nor the tower's types need be countable. The theorem also covers empty alphabets and
empty carriers: `Encodable.decode` provides the idle steps automatically.
-/

@[expose] public section

namespace VaughtConjecture.TypeTower

universe u v w z z'
variable {Λ : Type v} [Preorder Λ] {T : TypeTower.{u} Λ} {α : Λ} {M : Type w}

/-- A rooted obligation, with service persistent under positive realization extension. -/
structure RootedTask (T : TypeTower.{u} Λ) (α) (M : Type w) where
  n : ℕ
  root : Fin n ↪ M
  base : T.Ty α n
  Served : T.Realization α M → Prop
  mono : ∀ {A B}, A.Extends B → Served A → Served B

namespace FiniteMasterScheduler

variable {S : Type z} (master : S → FiniteMaster T α M)

/-- Supported and either permanently rejected or already served. -/
def Resolved (r : T.RootedTask α M) (s : S) : Prop :=
  (master s).Supported r.root ∧
    ((master s).chart.eval r.root ≠ some r.base ∨ r.Served (master s).chart)

variable
  (absorb : ∀ (s : S) (x : M), ∃ t, master s ≤ master t ∧ x ∈ Set.range (master t).tuple)

include absorb

/-- Finitely many absorptions decide all coordinates of a root, not its visibility. -/
theorem absorb_finset (s) (F : Finset M) :
    ∃ t, master s ≤ master t ∧ ∀ x ∈ F, x ∈ Set.range (master t).tuple := by
  classical
  induction F using Finset.induction_on with
  | empty => grind
  | insert x F hx ih =>
    obtain ⟨t, hst, ht⟩ := ih
    obtain ⟨r, htr, hr⟩ := absorb t x
    refine ⟨r, hst.trans htr, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · assumption
    exact htr.range_mono (by grind)

theorem resolve (s r)
    (serve : ∀ s, (master s).chart.eval r.root = some r.base →
      ∃ t, master s ≤ master t ∧ r.Served (master t).chart) :
    ∃ t, master s ≤ master t ∧ Resolved master r t := by
  classical
  obtain ⟨t, hst, ht⟩ := absorb_finset master absorb s (Finset.univ.image r.root)
  have hsupp :=
    ((master t).supported_iff r.root).mpr (by grind)
  by_cases hp : (master t).chart.eval r.root = some r.base
  · obtain ⟨q, htq, hq⟩ := serve t hp
    exact ⟨q, hst.trans htq, htq.supported hsupp, Or.inr hq⟩
  exact ⟨t, hst, hsupp, Or.inl hp⟩

/-- Countable dense-set scheduling. Each request is resolved once; all points are absorbed. -/
theorem exists_chain {I : Type z'} [Countable I] [Countable M]
    (task : I → T.RootedTask α M)
    (serve : ∀ (s i), (master s).chart.eval (task i).root = some (task i).base →
      ∃ t, master s ≤ master t ∧ (task i).Served (master t).chart)
    (seed) :
    ∃ A : ℕ → S, A 0 = seed ∧ Monotone (master ∘ A) ∧
      (∀ x, ∃ k, x ∈ Set.range (master (A k)).tuple) ∧
      ∀ i, ∃ k, Resolved master (task i) (A k) := by
  classical
  let := Preorder.lift master
  let : Encodable (I ⊕ M) := Encodable.ofCountable _
  let D : I ⊕ M → Order.Cofinal S
    | .inl i => ⟨{s | Resolved master _ s}, fun s => by
        obtain ⟨t, hst, ht⟩ := resolve master absorb s (task i) (by grind)
        exact ⟨t, ht, hst⟩⟩
    | .inr x => ⟨{s | x ∈ Set.range _}, fun s => by
        obtain ⟨t, hst, ht⟩ := absorb s x
        exact ⟨t, ht, hst⟩⟩
  exact ⟨Order.sequenceOfCofinals seed D, rfl,
    Order.sequenceOfCofinals.monotone seed D, fun x => ⟨_, Order.sequenceOfCofinals.encode_mem seed D (.inr x)⟩, fun i => ⟨_, Order.sequenceOfCofinals.encode_mem seed D (.inl i)⟩⟩

omit absorb in
/-- The countable union of a master chain retains whole options on every old support. -/
theorem union_eval_supported {A} (hA : Monotone (master ∘ A)) (k)
    {n} (t : Fin n ↪ M) (ht : (master (A k)).Supported t) :
    (Realization.chainUnion fun k => (master (A k)).chart).eval t =
      (master (A k)).chart.eval t := by
  have hchain k : (master _).chart.Extends (master (A (k + 1))).chart := ((master (A k)).extends_iff _).mp (by aesop)
  obtain ⟨f, rfl⟩ := ht
  rw [(master _).chart_factor]
  exact Realization.chainUnion_consistent hchain (fun k => (master _).consistent) _ _ f (Realization.extends_chainUnion hchain k _ _ (by simp))

/-- A realization from only finite absorption and finite service. Every defined label
comes from one finite state, permitting any hereditary invariant to pass to the union. -/
theorem exists_realization {I : Type z'} [Countable I] [Countable M]
    (task : I → T.RootedTask α M)
    (serve : ∀ (s i), (master s).chart.eval (task i).root = some (task i).base →
      ∃ t, master s ≤ master t ∧ (task i).Served (master t).chart)
    (seed) :
    ∃ R : T.Realization α M, R.IsExactParentConsistent ∧ R.IsCovering ∧
      (master seed).chart.Extends R ∧
      (∀ i, R.eval (task i).root = some (task i).base → (task i).Served R) ∧
      ∀ {n} (t) (p : T.Ty α n), R.eval t = some p →
        ∃ s, (master s).chart.eval t = some p := by
  classical
  obtain ⟨A, hzero, hA, hpoints, htasks⟩ := exists_chain master absorb task serve seed
  have hchain :=
    fun k => ((master _).extends_iff _).mp (hA (Nat.le_succ k))
  exact ⟨Realization.chainUnion _,
    Realization.chainUnion_consistent hchain fun k => (master _).consistent, by
    intro n t
    choose ks hks using fun i : Fin n => hpoints _
    let k := Finset.univ.sup ks
    obtain ⟨f, hf⟩ := ((master _).supported_iff t).mpr fun i =>
      (hA (Finset.le_sup (Finset.mem_univ i))).range_mono (hks i)
    exact ⟨_, (master _).tuple, f, hf, by
      rw [Realization.extends_chainUnion hchain k _ _ (master _).chart_self]; rfl⟩,
    hzero ▸ Realization.extends_chainUnion hchain 0, by
    intro i hi
    obtain ⟨k, hs, hn | hserved⟩ := htasks i
    · exact False.elim (hn ((union_eval_supported master hA k _ hs).symm.trans hi))
    exact (task i).mono (Realization.extends_chainUnion hchain k) hserved, by grind [Realization.chainUnion_eval_some_exists]⟩

end FiniteMasterScheduler
end VaughtConjecture.TypeTower
