/-
Copyright (c) 2026 Ben Keene. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ben Keene
-/
import Mathlib

/-!
# Split pairs for a grading of `ℕ⁴`

For an additive map `ν : ℕ⁴ → ℕ` the vectors of `ν`-degree `d` are the *factorizations* of `d`. Two
variables are linked at `d` when a common factorization uses both. This file studies vectors whose
variables form a full class of at most two linked variables (`SemigroupBetti.IsSplit`) and bounds
how many of them there are (`SemigroupBetti.exists_card_le`).
-/

open Finset

/-! Rules used by `grind` throughout. -/

attribute [grind] Finsupp.add_apply Finsupp.tsub_apply Finsupp.weight_single Nat.gcd_dvd dvd_trans
  Finset.disjoint_left Finsupp.weight_eq_zero_iff_eq_zero Finsupp.support_nonempty_iff MinimalFor
  Finsupp.weight_sub_single_add Fin.sum_univ_four Finsupp.le_def

/-- The indices with property `P` are exactly `i` and `x` (possibly equal), some index has property
`Q` but not `P`, and if `i ≠ x` then every index has property `P` or `Q`. -/
abbrev SemigroupBetti.SplitPattern i x (P Q : Fin 4 → Prop) :=
  (∃ j, Q j ∧ ¬P j) ∧ ∀ l, (P l ↔ l = i ∨ l = x) ∧ (P l ∨ Q l ∨ i = x)

/-- `z` and `y` are factorizations of the same degree for the grading `ν`; the variables of `z` are
`i` and `i'`, and if `i ≠ i'` the remaining two variables all occur in `y`. Moreover the variables
of `z` form a full class. This is recorded as a **replacement principle**: if `ν U = ν V` and
`U ≤ z + V`, then `z + V - U` is a factorization of the same degree; if it uses a variable `m`
foreign to `z`, it uses no variable `l` of `z`, so `z l ≤ U l`. (`Fact` keeps `grind` from
instantiating this clause.) -/
@[grind] def SemigroupBetti.IsSplit (ν : (Fin 4 →₀ ℕ) →+ ℕ) i i' z y :=
  ν z = ν y ∧ SplitPattern i i' (z · ≠ 0) (y · ≠ 0) ∧
    Fact (∀ U V, ν U = ν V → ∀ l m, U ≤ z + V → z m = 0 → V m ≠ U m → z l ≤ U l)

/-- **Counting.** In a split pair with class `{i, i'}` the vector `z` is determined by its `k`-th
coordinate, where `k` is one of the two variables, or any other variable if `i = i'`. Hence at most
`p` such vectors have `k`-th coordinate at most `p`. -/
lemma SemigroupBetti.exists_card_le ν i i' k p : ∃ s, #s ≤ p ∧
    ∀ z y, IsSplit ν i i' z y → z k - 1 < p → z k ≠ 0 ∨ i = i' → z ∈ s := by
  choose! g y' hg using fun u => @id (∃ z y, IsSplit ν i i' z y ∧ z k - 1 = u)
  use (range p).image g
  constructor
  grind
  intro z y hz hk h
  have h1 := hg _ ⟨z, y, hz, rfl⟩
  apply mem_image.2
  use z k - 1
  constructor
  grind
  ext l
  grind [hz.2.2.1 _ _ h1.1.1 l, h1.1.2.2.1 _ _ hz.1 l]

/-- The root of a degree minimizes this defect of its support `Z`: as many variables as possible,
ties being broken by the set `Icc 1 (a ||| 1)`, which is `{1}` if `a = 1` (a root should avoid the
variable `1`) and `{1, 2, 3}` if `a = 2` (a root should use the variable `0`). -/
def SemigroupBetti.rootDefect a (Z : Finset (Fin 4)) := #Zᶜ * #(Zᶜ ∪ Icc 1 (a ||| 1))
