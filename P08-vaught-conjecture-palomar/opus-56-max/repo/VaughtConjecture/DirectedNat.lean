/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Lattice.Nat

/-! # Stabilization of directed natural-valued observations

These elementary order/filter facts have no model-theoretic hypotheses. A monotone
natural-valued observation on a nonempty directed preorder either attains a maximum and
is eventually constant, or tends to infinity. Finite synchronization is filter intersection.
-/

@[expose] public section

namespace VaughtConjecture.DirectedNat

open Filter

variable {D : Type*} [Preorder D] [Nonempty D] [IsDirectedOrder D]
  {f : D → ℕ}

/-- A bounded monotone observation attains its eventual constant value. -/
theorem eventually_eq_of_bddAbove (hf : Monotone f) (hb : BddAbove (Set.range f)) :
    ∃ i : D, ∀ᶠ j in atTop, f j = f i := by
  obtain ⟨i, hi⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  exact ⟨i, eventually_atTop.mpr ⟨i, fun j hij => le_antisymm ((le_csSup hb (by simp)).trans_eq hi.symm) (hf hij)⟩⟩

/-- The bounded/unbounded dichotomy for monotone natural-valued observations. -/
theorem eventually_constant_or_tendsto (hf : Monotone f) :
    (∃ k : ℕ, ∀ᶠ i in atTop, f i = k) ∨ Tendsto f atTop atTop := by
  by_cases hb : BddAbove (Set.range f)
  · obtain ⟨i, hi⟩ := eventually_eq_of_bddAbove hf hb
    exact Or.inl ⟨f i, hi⟩
  right
  apply hf.tendsto_atTop_atTop_iff.mpr
  intro k
  by_contra
  exact hb ⟨k, by rintro _ ⟨i, rfl⟩; grind⟩

end VaughtConjecture.DirectedNat
