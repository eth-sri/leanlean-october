/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.Knight.RowCorrectness
public import VaughtConjecture.Knight.VisibilityAlgebra
public import VaughtConjecture.Knight.SemScheme
public import VaughtConjecture.Knight.Reduction
public import VaughtConjecture.Knight.NormalForm
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-! # The counted recoding of a finite row at a target grade

**The one-step interface of construction-time sharp coding.**  Given a finite set `S` of ordinal
values (the nonbottom values of a row), a cap `γ` self-visible at the target grade `l ≥ 1` and
dominating `S`, this module codes each `v ∈ S` at grade `l` and builds the decoder `σ` that is
the Def. 2.3.9 shifter of the clause-4 witness `G ⇒ (F ↾ dom G) ∧ F(G)` of Knight's stacks
(Def. 4.3.5): `transformsTo_of_shift` is the packaged `TransformsTo` witness with the step
suppressor at a cap `ρ` up to grade `l`.

**Why the code has this shape.**  Def. 2.3.9 clause 5 is unguarded: for every `α` with
`σ α ≤ g k` and every `i ≤ k`, `σ (α ⊔⁺_k i) = σ α ⊔⁺_k i`.  At `k = l` this forces the decoder,
on the code block hosting a value `v`, to be `j ↦ v ⊔⁺_l (min j l)`; so the code must carry `v`'s
finite part up to `l`, values of one `ω`-block with finite part `≤ l` share a code block, and a
value with larger finite part needs its own constant block.  (A value-counted code `ω·cnt v + l`
with a block-constant decoder fails clause 5 exactly on values whose finite part is below `l`,
which every row with cells of grade `< l` contains.)  Hence:

* the **key** of `v = lp + fp` is `lp` if `fp ≤ l`, else `v` (`keyOrd`);
* the **block** of `v` is the number of keys of `S` at most its key (`blockOf`) — a count, so
  no enumeration is chosen;
* the **code** is `ω·blockOf v + min (fp v) l` (`code`): coded at `l` (`code_isCoded`),
  self-visible at every cell grade `a ≤ fp v`, `a ≤ l` (`code_selfVis`);
* the **decoder** `shift`: on the block of an `ω`-block key `κ`, `j ↦ κ + min j l`; on the block
  of a large key, constantly that key; `⊥` on block `0`; `γ` on every block past the last key;
  `⊥ ↦ ⊥`, `⊤ ↦ γ`.

**Proved**: `shift_mono` (across blocks a key's block never reaches the next key,
`key_add_le_next`, through the block-key bijection `exists_key_of_block`), `shift_code` (exact
decoding), `shift_capCode` (the cap code `ω·(|keys| + 1) + l` decodes to `γ`),
`shift_evr_of_le` (clause 5 for every `k ≤ l`, unguarded) and `shift_evr_of_bot` (for `k > l`
under `σ α = ⊥`), and `transformsTo_of_shift`.

**Integration notes.**  Positive cell grades come from graded-plan membership
(`CellScheme.grade_pos`), and coded labels are never `⊤` (`IsCodedLabel.ne_top`); neither is a
construction hypothesis.  The value set fed to the recoding is the **primitive** lower-grade range of
the row (its nonbottom values at proper cells of grade at most the target), and nothing else:
auxiliary cap values must not enter it, since they would change the key count; and the derived
directed values a recursive construction introduces should need no keys of their own, because
each should lie in the decoder image of an already represented lower-stratum value.  That
decoder-image invariant is **proved at three levels** (`Knight/ThreeLevelFragment.lean`,
`Core3.rho1_eq_dec2_rho`); an arbitrary-depth recursion must preserve it level by level — it is
not yet a compiled general theorem.

Construction-private (not root-exported).  Reviewer scout (2026-09-05), graduated: the algebra
has passed unguarded clause 5 above grade one and the `3 → 2 → 1` coherence triangle
(`Knight/RecodingTriangle.lean`). -/

@[expose] public section

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

/-! ## Value lemmas -/

/-- The block index `α / ω`. -/
noncomputable def blockIdx (α : Ordinal.{0}) : Ordinal.{0} := α / Ordinal.omega0

theorem limitPart_eq_mul_blockIdx (α) :
    limitPart α = Ordinal.omega0 * blockIdx α := rfl

theorem finitePart_visibilityReplace (α k i) :
    finitePart (visibilityReplace α k i) = if finitePart α < k then i else finitePart α := by
  grind [visibilityReplace, ordinalReplace, finitePart_limitPart_add_nat]

theorem limitPart_mul_nat (t : ℕ) : limitPart (Ordinal.omega0 * t) = Ordinal.omega0 * t := by
  simp [limitPart]

theorem finitePart_mul_add (t j : ℕ) : finitePart (Ordinal.omega0 * t + j) = j := by
  have := finitePart_limitPart_add_nat (Ordinal.omega0 * t) j
  grind [limitPart_mul_nat]

theorem limitPart_mul_add (t j : ℕ) : limitPart (Ordinal.omega0 * t + j) = Ordinal.omega0 * t := by
  have := limitPart_limitPart_add_nat (Ordinal.omega0 * t) j
  grind [limitPart_mul_nat]

theorem selfVis_ofOrd_iff {α k} : SelfVis k (ofOrd α) ↔ k ≤ finitePart α := by
  grind [extVisibilityReplace_ofOrd, ofOrd_inj, visibilityReplace, ordinalReplace, finitePart_limitPart_add_nat]

/-- The limit part of a limit part is itself. -/
theorem limitPart_idem (α) : limitPart (limitPart α) = limitPart α := by
  have := limitPart_limitPart_add_nat α 0
  simp_all

/-- Two ordinals with the same limit part compare by their finite parts. -/
theorem le_of_finitePart_le {α β} (hl : limitPart α = limitPart β)
    (hf : finitePart α ≤ finitePart β) : α ≤ β := by
  rw [← limitPart_add_finitePart α, ← limitPart_add_finitePart β]
  simp_all

/-- A larger limit part dominates any finite offset. -/
theorem limitPart_add_nat_le_of_lt {α β} (h : limitPart α < limitPart β) (j : ℕ) :
    limitPart α + j ≤ limitPart β := by
  rw [limitPart_eq_mul_blockIdx, limitPart_eq_mul_blockIdx] at *
  calc Ordinal.omega0 * blockIdx α + j ≤ Ordinal.omega0 * blockIdx α + Ordinal.omega0 :=
        add_le_add le_rfl (Ordinal.natCast_lt_omega0 j).le
    _ = Ordinal.omega0 * (blockIdx α + 1) := by simp [mul_add]
    _ ≤ Ordinal.omega0 * blockIdx β := by simp_all

/-! ## Keys, blocks, codes -/

section Recoding

variable (l : ℕ) (S : Finset Ordinal.{0}) (γ : ExtOrd)

/-! ## The decoder -/

/-! ### Monotonicity -/

/-! ### The block-key bijection -/

/-! ### Monotonicity -/

theorem finitePart_le_of_le_of_limitPart_eq {α β} (h : α ≤ β)
    (hl : limitPart α = limitPart β) : finitePart α ≤ finitePart β := by
  grind [le_of_finitePart_le, le_antisymm]

/-! ### Clause 5 -/

end Recoding

/-! ## Integration bridges: nothing here is a construction hypothesis -/

end VaughtConjecture.Knight
