/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import InfinitaryLogic.Lomega1omega.Semantics
public import InfinitaryLogic.Util

/-!
# Atomic Diagrams for Relational Languages

This file defines atomic types and atomic diagrams for relational first-order languages.
These are the building blocks for Scott formulas.

## Main Definitions

- `AtomicIdx`: An index type for atomic formulas over a relational language.
- `atomicFormula`: Builds an atomic formula from an index.
- `atomicDiagram`: The conjunction of all true/false atomic facts about a tuple.
- `SameAtomicType`: Two tuples have the same atomic type iff they satisfy the same atomics.

## Implementation Notes

We restrict to relational languages (`L.IsRelational`) so that the atomic diagram of a finite
tuple is determined by equality and relation holding information.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder

namespace Language

variable {L : Language.{u, v}} [L.IsRelational]
variable {M : Type w} [L.Structure M]
variable {n : ℕ}

open FirstOrder Structure Fin

/-- Index type for atomic formulas in a relational language with `n` free variables.
Either an equality between two variables, or a relation applied to variables. -/
inductive AtomicIdx (L : Language.{u, v}) (n : ℕ) : Type max u v where
  /-- Equality between variable i and variable j. -/
  | eq (i j : Fin n) : AtomicIdx L n
  /-- Relation R applied to variables given by f. -/
  | rel {l : ℕ} (R : L.Relations l) (f : Fin l → Fin n) : AtomicIdx L n

namespace AtomicIdx

omit [L.IsRelational] in
/-- Evaluates whether an atomic formula indexed by `idx` holds for a tuple `a`. -/
def holds (idx : L.AtomicIdx n) (a : Fin n → M) : Prop :=
  match idx with
  | eq i j => a i = a j
  | rel R f => RelMap R (a ∘ f)

omit [L.IsRelational] in
/-- Pushforward an atomic index through a function σ : Fin m → Fin n.
This transforms an atomic index over m variables to one over n variables by composing indices. -/
def pushforward {m : ℕ} (idx : L.AtomicIdx m) (σ : Fin m → Fin n) : L.AtomicIdx n :=
  match idx with
  | eq i j => eq (σ i) (σ j)
  | rel R f => rel R (σ ∘ f)

omit [L.IsRelational] in
/-- The key lemma: holds on composed tuple equals holds of pushforward on original tuple. -/
theorem holds_comp_eq_holds_pushforward {m : ℕ} (idx : L.AtomicIdx m)
    (a : Fin n → M) (σ : Fin m → Fin n) :
    idx.holds (a ∘ σ) = (idx.pushforward σ).holds a := by
  cases idx with
  | eq i j => simp only [holds, pushforward, Function.comp_apply]
  | rel R f => simp only [holds, pushforward, Function.comp_assoc]

end AtomicIdx

omit [L.IsRelational] in
/-- Two tuples have the same atomic type if they satisfy exactly the same atomic formulas.

**Note on `IsRelational`**: While this definition is well-formed without `[L.IsRelational]`,
the notion of "same atomic type" only captures the full atomic equivalence for relational
languages. With function symbols, `AtomicIdx` doesn't cover terms built from functions,
so this would be a weaker notion than the standard "same atomic type" in model theory.
For Scott analysis, we restrict to relational languages where this captures the full notion. -/
def SameAtomicType {N : Type w'} [L.Structure N] (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ idx : L.AtomicIdx n, idx.holds a ↔ idx.holds b

omit [L.IsRelational] in
/-- Same atomic type is preserved under relabeling.
If `SameAtomicType a b` and `σ : Fin m → Fin n`, then `SameAtomicType (a ∘ σ) (b ∘ σ)`. -/
theorem SameAtomicType.relabel {N : Type w'} [L.Structure N] {n m : ℕ}
    {a : Fin n → M} {b : Fin n → N} (h : SameAtomicType (L := L) a b) (σ : Fin m → Fin n) :
    SameAtomicType (L := L) (a ∘ σ) (b ∘ σ) := by
  intro idx
  -- Use holds_comp_eq_holds_pushforward to relate to the original tuples
  rw [AtomicIdx.holds_comp_eq_holds_pushforward, AtomicIdx.holds_comp_eq_holds_pushforward]
  exact h (idx.pushforward σ)

end Language

end FirstOrder
