/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Order.WithBot

/-! # Knight's ordinal labels: finite/limit parts, visibility replacement, truncation

Ported from Knight-VC `KnightVC/Basic.lean` (`ExtOrd`) and `KnightVC/OrdinalOps.lean`
@ f7c7847d (plus `IsNonSuccessor` from `PaperProtoFiber.lean`); `lemma_2_2_4` is renamed
`extVisibilityReplace_self_iff`.  The canonical block levels `blockLevel` are new.

The **label** of a cell (Knight, Def. 2.2.1) is a point of the extended ordinal line
`{-∞} ∪ Ordinal ∪ {∞}`: the bottom label `-∞`, an ordinal, or the top label `∞`.  Here this is
`ExtOrd := WithBot (WithTop Ordinal.{0})` with `⊥ = -∞`, `⊤ = ∞`, and `ExtOrd.ofOrd α` the
ordinal `α`.  The ordinal universe is fixed at `Ordinal.{0}`, as in Knight-VC: the labels of
the finite stage types are countable-ordinal data (every stage `α < ω₁` is an `Ordinal.{0}`),
and a universe-polymorphic variant can be added later if a consumer needs it.

The paper's idiosyncratic ordinal operations (Defs. 2.2.1–2.2.4) all rest on the unique
decomposition `α = μ + n` of an ordinal into a **limit part** `μ` (zero or a limit) and a
**finite part** `n < ω`:

* `limitPart α := ω * (α / ω)`, `finitePart α` = the natural number `α % ω`, with
  `decomposition : limitPart α + finitePart α = α`;
* `ordinalReplace α m := limitPart α + m` (Def. 2.2.2) replaces the finite part by `m`;
* `visibilityReplace α K m` (Def. 2.2.3) replaces it only when `finitePart α < K` (the
  visibility threshold `K`), and `extVisibilityReplace` lifts this to labels, fixing `⊥`
  and `⊤`; `extVisibilityReplace_self_iff` is Lemma 2.2.4 (self-visibility);
* `truncExt α` is the (strict) vertical truncation of a label at stage `α` (Def. 3.1.2):
  ordinals `≥ α` become the top label, ordinals `< α` are kept.  Its calculus
  (`truncExt_compose`, `truncExt_truncExt`, `truncExt_mono`, `truncExt_id_of_bound`,
  …) is what the vertical `reduce` of the Knight `TypeTower` instance (`Knight.Reduction`)
  is built from; `truncExt_evr_comm` records that truncation commutes with visibility
  replacement at every limit stage.  Knight-VC's non-strict truncation (which keeps the
  boundary label `ofOrd α`, and does not commute with visibility replacement there) is not
  used (decision #84; its comparison copy `legacyTruncExt` was retired with #88 (2/2));
* `IsNonSuccessor` (zero or a limit) and the canonical block levels
  `blockLevel ξ := ω + ω * ξ` (the ω-blocks of `docs/TERMINOLOGY.md`). -/

@[expose] public section

namespace VaughtConjecture.Knight

/-- The extended ordinal line `{-∞} ∪ Ordinal ∪ {∞}` of labels (Knight, Def. 2.2.1):
`⊥` is the bottom label `-∞`, `⊤` is the top label `∞`, and `ExtOrd.ofOrd α` is the ordinal
`α`.  Fixed at `Ordinal.{0}` (see the module docstring). -/
abbrev ExtOrd : Type 1 := WithBot (WithTop Ordinal.{0})

namespace ExtOrd

/-- Embed an ordinal into the extended ordinal line as an ordinal label. -/
def ofOrd (α : Ordinal.{0}) : ExtOrd := α

@[simp] theorem ofOrd_ne_bot (α) : ofOrd α ≠ ⊥ :=
  WithBot.coe_ne_bot

@[simp] theorem ofOrd_ne_top (α) : ofOrd α ≠ ⊤ :=
  fun h => WithTop.coe_ne_top (WithBot.coe_injective h)

@[simp] theorem ofOrd_inj {α β} : ofOrd α = ofOrd β ↔ α = β := by
  simp [ofOrd]

@[simp] theorem ofOrd_le_ofOrd {α β} : ofOrd α ≤ ofOrd β ↔ α ≤ β := by
  simp [ofOrd]

@[simp] theorem ofOrd_lt_ofOrd {α β} : ofOrd α < ofOrd β ↔ α < β := by
  simp [ofOrd]

@[simp] theorem bot_lt_ofOrd (α) : ⊥ < ofOrd α :=
  WithBot.bot_lt_coe _

@[simp] theorem ofOrd_lt_top (α) : ofOrd α < ⊤ :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top α)

@[simp] theorem not_ofOrd_le_bot (α) : ¬ ofOrd α ≤ ⊥ :=
  by simp

/-- Every label is the bottom label, the top label, or an ordinal label. -/
theorem cases (x) : x = ⊥ ∨ x = ⊤ ∨ ∃ α : Ordinal.{0}, x = ofOrd α := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe y =>
    induction y using WithTop.recTopCoe with
    | top
    | coe => aesop

end ExtOrd

namespace Value

open Ordinal ExtOrd

/-! ### Limit and finite parts -/

/-- The limit part `μ` in the decomposition `α = μ + n` (`n < ω`), defined as `ω * (α / ω)`
by the ordinal division algorithm. -/
noncomputable def limitPart (α : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 * (α / Ordinal.omega0)

/-- The finite part `n` in the decomposition `α = μ + n`, the natural number `α % ω`. -/
noncomputable def finitePart (α : Ordinal.{0}) : ℕ :=
  (Ordinal.lt_omega0.mp (α.mod_lt Ordinal.omega0_ne_zero)).choose

/-- The residue `α % ω` is the finite part, as an ordinal. -/
theorem finitePart_spec (α) :
    α % Ordinal.omega0 = ↑(finitePart α) :=
  (Ordinal.lt_omega0.mp (α.mod_lt Ordinal.omega0_ne_zero)).choose_spec

/-- The fundamental decomposition `α = limitPart α + finitePart α`. -/
theorem decomposition (α) : limitPart α + ↑(finitePart α) = α := by
  grind [limitPart, finitePart_spec, Ordinal.div_add_mod]

/-- `limitPart` is monotone. -/
theorem limitPart_mono {γ δ} (h : γ ≤ δ) : limitPart γ ≤ limitPart δ :=
  mul_le_mul_right (Ordinal.div_le_left h _) _

/-- `limitPart δ ≤ δ`. -/
theorem limitPart_le (δ) : limitPart δ ≤ δ :=
  δ.mul_div_le Ordinal.omega0

/-- A limit ordinal `α ≤ δ` lies below the limit part of `δ`: `α = ω * k` for some `k`, and
`ω * k ≤ δ` forces `k ≤ δ / ω`. -/
theorem succLimit_le_limitPart {α δ}
    (hα : Order.IsSuccLimit α) (h : α ≤ δ) :
    α ≤ limitPart δ := by
  unfold limitPart
  obtain ⟨k, rfl⟩ :=
    Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hα.isSuccPrelimit
  grind [mul_le_mul_right, Ordinal.mul_le_iff_le_div, Ordinal.omega0_ne_zero]

/-- The finite part of `limitPart ξ + i` is `i`: `(ω * q + i) % ω = i % ω = i`. -/
theorem finitePart_limitPart_add_nat (ξ) (i : ℕ) :
    finitePart (limitPart ξ + i) = i := by
  have h := finitePart_spec (limitPart ξ + i)
  rw [limitPart, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (Ordinal.natCast_lt_omega0 i)] at h
  exact_mod_cast h.symm

/-- The limit part of `limitPart ξ + i` is `limitPart ξ`: `(ω * q + i) / ω = q + i / ω = q`. -/
theorem limitPart_limitPart_add_nat (ξ) (i : ℕ) :
    limitPart (limitPart ξ + i) = limitPart ξ := by
  grind [decomposition, finitePart_limitPart_add_nat, Ordinal.add_right_cancel]

/-! ### Replacement of the finite part and visibility replacement -/

/-- Replace the finite part of `α` by `m` (Knight, Def. 2.2.2). -/
noncomputable def ordinalReplace (α : Ordinal.{0}) (m : ℕ) : Ordinal.{0} :=
  limitPart α + m

/-- Visibility replacement (Knight, Def. 2.2.3): if the finite part of `α` is below the
visibility threshold `K`, replace it by `m`; otherwise leave `α` unchanged. -/
noncomputable def visibilityReplace (α : Ordinal.{0}) (K m : ℕ) : Ordinal.{0} :=
  if finitePart α < K then ordinalReplace α m else α

/-- Visibility replacement on labels (Knight, Def. 2.2.1 together with Def. 2.2.3): the
bottom and top labels are fixed, and an ordinal label is replaced by `visibilityReplace`. -/
noncomputable def extVisibilityReplace (γ : ExtOrd) (K m : ℕ) : ExtOrd :=
  match γ with
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some α) => ExtOrd.ofOrd (visibilityReplace α K m)

@[simp] theorem extVisibilityReplace_bot (K m) :
    extVisibilityReplace ⊥ K m = ⊥ := rfl

@[simp] theorem extVisibilityReplace_top (K m) :
    extVisibilityReplace ⊤ K m = ⊤ := rfl

@[simp] theorem extVisibilityReplace_ofOrd (α K m) :
    extVisibilityReplace (ofOrd α) K m = ofOrd (visibilityReplace α K m) := rfl

/-- `visibilityReplace α K K = α` iff `K ≤ finitePart α`, i.e. iff the visibility threshold
does not trigger.  (If it triggers, the finite part becomes `K ≠ finitePart α`, and ordinal
addition cancels on the left.) -/
theorem visibilityReplace_self_iff (α K) :
    visibilityReplace α K K = α ↔ K ≤ finitePart α := by
  unfold visibilityReplace
  split_ifs with hlt
  · refine ⟨fun h => ?_, by omega⟩
    have key : limitPart α + ↑K = limitPart α + ↑(finitePart α) :=
      h.trans (decomposition α).symm
    simp_all
  grind

/-- Self-visibility (Knight, Lemma 2.2.4): a label `γ` satisfies `γ = γ ⊔⁺_K K` iff it is the
bottom label, the top label, or an ordinal whose finite part is at least `K`.

Knight-VC's original skeleton stated the ordinal case as `finitePart α = K`
(`IsKTimesSucc`); the correct characterisation is `K ≤ finitePart α`: for `K ≤ finitePart α`
the replacement is a no-op, and for `finitePart α < K` it changes the finite part to `K`,
which never gives back `α` (left cancellation of ordinal addition).  Knight-VC's name was
`lemma_2_2_4`. -/
theorem extVisibilityReplace_self_iff (γ K) :
    extVisibilityReplace γ K K = γ ↔
      γ = ⊥ ∨ γ = ⊤ ∨
        ∃ α : Ordinal.{0}, γ = ofOrd α ∧ K ≤ finitePart α := by
  rcases γ.cases with rfl | rfl | ⟨α, rfl⟩
  all_goals simp [visibilityReplace_self_iff]

/-- Self-visibility at threshold `k` implies self-visibility at every `k' ≤ k`. -/
theorem extVisReplace_self_of_le {v k k'}
    (h : extVisibilityReplace v k k = v) (hle : k' ≤ k) :
    extVisibilityReplace v k' k' = v := by
  grind [extVisibilityReplace_self_iff]

/-- For a limit ordinal `α`, visibility replacement of an ordinal `≥ α` stays `≥ α`:
`limitPart δ ≥ α`, so `ordinalReplace δ i = limitPart δ + i ≥ α`. -/
theorem visReplace_ge_of_ge_limit {α}
    (hα : Order.IsSuccLimit α)
    {δ} (hδ : α ≤ δ) (k i) :
    α ≤ visibilityReplace δ k i := by
  unfold visibilityReplace
  split_ifs with hfp
  · exact le_trans (succLimit_le_limitPart hα hδ) le_self_add
  assumption

/-- For a limit ordinal `α`, visibility replacement of an ordinal `< α` stays `< α`
(`β < α → β + 1 < α`, iterated finitely often). -/
theorem visReplace_lt_of_lt_limit {α}
    (hα : Order.IsSuccLimit α)
    {δ} (hδ : δ < α) (k i) :
    visibilityReplace δ k i < α := by
  unfold visibilityReplace
  split_ifs with hfp
  · unfold ordinalReplace
    have hlp_lt := lt_of_le_of_lt (limitPart_le δ) hδ
    induction i with
    | zero => simp_all
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact hα.succ_lt ih
  assumption

/-- For a limit ordinal `α`, visibility replacement on labels preserves `ofOrd α ≤ ·`
(`visReplace_ge_of_ge_limit` on ordinal labels; `⊤` is fixed). -/
theorem extVisReplace_ge_of_ge_limit {α} (hα : Order.IsSuccLimit α)
    {x} (hx : ofOrd α ≤ x) (k i) :
    ofOrd α ≤ extVisibilityReplace x k i := by
  rcases x.cases with rfl | rfl | ⟨δ, rfl⟩
  all_goals simp_all [visReplace_ge_of_ge_limit]

/-- For a limit ordinal `α`, visibility replacement on labels preserves `· < ofOrd α`
(`visReplace_lt_of_lt_limit` on ordinal labels; `⊥` is fixed). -/
theorem extVisReplace_lt_of_lt_limit {α} (hα : Order.IsSuccLimit α)
    {x} (hx : x < ofOrd α) (k i) :
    extVisibilityReplace x k i < ofOrd α := by
  rcases x.cases with rfl | rfl | ⟨δ, rfl⟩
  all_goals simp_all [visReplace_lt_of_lt_limit]

/-- Visibility replacement stays `≤ δ` when `γ ≤ δ`, `δ` is self-visible at `k`, and the
replacement value is `≤ k`. -/
theorem visReplace_le_of_le_selfVis {γ δ k i}
    (hγδ : γ ≤ δ) (hδ_sv : k ≤ finitePart δ) (hi : i ≤ k) :
    visibilityReplace γ k i ≤ δ := by
  unfold visibilityReplace
  split_ifs with h
  · calc limitPart γ + i
        ≤ limitPart δ + k := by simp_all [add_le_add, limitPart_mono]
      _ ≤ limitPart δ + finitePart δ := by simp_all
      _ = δ := decomposition δ
  assumption

/-! ### Vertical truncation of labels -/

/-- Vertical truncation of a label at stage `α` (the pointwise content of Knight's reduction
map, Def. 3.1.2, on a single cell): ordinal labels `≥ α` become the top label `⊤`; ordinal
labels `< α`, and `⊥`, `⊤`, are kept.  This is the **strict** truncation (decision #84): the
boundary label `ofOrd α` is sent to `⊤`, so the labels of a stage-`α` type are `< ofOrd α` or
`⊤` (`truncExt_bound`), and truncation commutes with visibility replacement at every limit
stage without a boundary side condition (`truncExt_evr_comm`); Knight-VC's non-strict variant
(`β ≤ α` kept) fails there. -/
noncomputable def truncExt (α : Ordinal.{0}) (γ : ExtOrd) : ExtOrd :=
  match γ with
  | ⊥ => ⊥
  | some ⊤ => ⊤
  | some (some β) => if β < α then ExtOrd.ofOrd β else ⊤

@[simp] theorem truncExt_bot (α) : truncExt α ⊥ = ⊥ := rfl

@[simp] theorem truncExt_top (α) : truncExt α ⊤ = ⊤ := rfl

theorem truncExt_ofOrd (α β) :
    truncExt α (ofOrd β) = if β < α then ofOrd β else ⊤ := rfl

@[simp] theorem truncExt_ofOrd_of_lt {α β} (h : β < α) :
    truncExt α (ofOrd β) = ofOrd β := by
  rw [truncExt_ofOrd, ite_eq_left h]

@[simp] theorem truncExt_ofOrd_of_le {α β} (h : α ≤ β) :
    truncExt α (ofOrd β) = ⊤ := by
  rw [truncExt_ofOrd, ite_eq_right (not_lt_of_ge h)]

/-- A truncated label is `< ofOrd α` or the top label (the label bound of a stage-`α` type;
note `⊥ < ofOrd α`). -/
theorem truncExt_bound (α γ) :
    truncExt α γ < ofOrd α ∨ truncExt α γ = ⊤ := by
  rcases γ.cases with rfl | rfl | ⟨β, rfl⟩
  · simp
  · simp
  rcases lt_or_ge β α with h | h
  all_goals simp_all

/-- `truncExt α` is the identity on labels `< ofOrd α`. -/
theorem truncExt_id_of_lt {α x} (hx : x < ofOrd α) :
    truncExt α x = x := by
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  all_goals simp_all

/-- `truncExt α` is the identity on labels already bounded at stage `α`
(`x < ofOrd α ∨ x = ⊤`, the label bound of a stage-`α` type); together with
`truncExt_bound` this is the reflexivity law of vertical reduction. -/
theorem truncExt_id_of_bound {α x}
    (h : x < ofOrd α ∨ x = ⊤) : truncExt α x = x := by
  rcases h with hlt | rfl
  · exact truncExt_id_of_lt hlt
  rfl

/-- Labels `≥ ofOrd α` (the boundary label included) truncate to the top label. -/
theorem truncExt_eq_top_of_ge {α x} (hx : ofOrd α ≤ x) :
    truncExt α x = ⊤ := by
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  all_goals simp_all

/-- A label truncates to the top label iff it is `≥ ofOrd α`. -/
theorem truncExt_eq_top_iff {α x} :
    truncExt α x = ⊤ ↔ ofOrd α ≤ x := by
  refine ⟨fun h => ?_, truncExt_eq_top_of_ge⟩
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · simp_all
  · simp
  rcases lt_or_ge β α with hβα | hβα
  all_goals simp_all

/-- `truncExt α` is inflationary: `x ≤ truncExt α x`. -/
theorem truncExt_le_self (α x) : x ≤ truncExt α x := by
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · rfl
  · rfl
  grind [lt_or_ge, truncExt_ofOrd_of_lt, truncExt_ofOrd_of_le, le_top]

/-- `truncExt α` is monotone. -/
theorem truncExt_mono (α) : Monotone (truncExt α) := by
  intro x y hxy
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · simp
  · grind
  rcases lt_or_ge β α with hβ | hβ
  · grind [truncExt_ofOrd_of_lt, truncExt_le_self]
  rw [truncExt_ofOrd_of_le hβ,
    truncExt_eq_top_of_ge ((ofOrd_le_ofOrd.mpr hβ).trans hxy)]

/-- Self-visibility is preserved by truncation: an ordinal label `< α` is unchanged, and one
`≥ α` becomes `⊤`, which is self-visible. -/
theorem truncExt_preserves_selfVis (α γ K)
    (h : extVisibilityReplace γ K K = γ) :
    extVisibilityReplace (truncExt α γ) K K = truncExt α γ := by
  rcases γ.cases with rfl | rfl | ⟨β, rfl⟩
  · rfl
  · rfl
  grind [lt_or_ge, truncExt_ofOrd_of_lt, truncExt_ofOrd_of_le, extVisibilityReplace_top]

/-- `truncExt α` distributes over `min`. -/
theorem truncExt_min (α x y) :
    truncExt α (min x y) = min (truncExt α x) (truncExt α y) := by
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, min_eq_left (truncExt_mono α hle)]
  rw [min_eq_right hle, min_eq_right (truncExt_mono α hle)]

/-- Truncations compose: for `γ ≤ α`, truncating at `γ` after truncating at `α` is truncating
at `γ` (the transitivity law of vertical reduction). -/
theorem truncExt_compose {γ α} (hle : γ ≤ α) (x) :
    truncExt γ (truncExt α x) = truncExt γ x := by
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · rfl
  all_goals grind [lt_or_ge, truncExt_ofOrd_of_lt, truncExt_ofOrd_of_le, truncExt_top]

/-- Truncation preserves and reflects the bottom label. -/
theorem truncExt_eq_bot_iff {α x} :
    truncExt α x = ⊥ ↔ x = ⊥ := by
  refine ⟨fun h => ?_, by simp_all⟩
  rcases x.cases with rfl | rfl | ⟨β, rfl⟩
  · rfl
  · assumption
  grind [truncExt_ofOrd_of_lt, truncExt_ofOrd_of_le]

/-- Truncation commutes with visibility replacement at every limit stage `α`, for every label
and every threshold and replacement value (Knight, Def. 2.3.9(5) for the reduction map):
`truncExt α (evr x k i) = evr (truncExt α x) k i`.  For an ordinal label `δ < α` the
replacement stays `< α` (`visReplace_lt_of_lt_limit`) and both sides are the replacement; for
`δ ≥ α` it stays `≥ α` (`visReplace_ge_of_ge_limit`) and both sides are `⊤`.  (With
Knight-VC's non-strict truncation `T`, keeping `ofOrd α`, this fails at the boundary label,
e.g. `α = ω`, `k = i = 1`: `T ω (evr (ofOrd ω) 1 1) = ⊤` but
`evr (T ω (ofOrd ω)) 1 1 = ofOrd (ω + 1)`; that was the reason for decision #84.) -/
theorem truncExt_evr_comm {α} (hα : Order.IsSuccLimit α)
    (x k i) :
    truncExt α (extVisibilityReplace x k i) =
    extVisibilityReplace (truncExt α x) k i := by
  rcases x.cases with rfl | rfl | ⟨δ, rfl⟩
  · rfl
  · rfl
  grind [lt_or_ge, truncExt_ofOrd_of_lt, extVisibilityReplace_ofOrd, visReplace_lt_of_lt_limit, truncExt_ofOrd_of_le, visReplace_ge_of_ge_limit, extVisibilityReplace_top]

/-! ### Non-successor stages and canonical block levels -/

/-- A non-successor ordinal: zero or a limit.  Knight's Def. 3.2.1(4)(b) quantifies over
"non-successor `γ` with `0 ≤ γ < α`", which includes `γ = 0`, excluded by Mathlib's
`Order.IsSuccLimit` (`Ordinal.not_isSuccLimit_zero`). -/
def IsNonSuccessor (γ : Ordinal.{0}) : Prop := γ = 0 ∨ Order.IsSuccLimit γ

/-- The canonical block levels `ω + ω * ξ` (the ω-blocks of `docs/TERMINOLOGY.md`): block `ξ`
is the step from `blockLevel ξ` to `blockLevel (ξ + 1) = blockLevel ξ + ω`. -/
noncomputable def blockLevel (ξ : Ordinal.{0}) : Ordinal.{0} :=
  Ordinal.omega0 + Ordinal.omega0 * ξ

theorem blockLevel_succ (ξ) :
    blockLevel (Order.succ ξ) = blockLevel ξ + Ordinal.omega0 := by
  grind [blockLevel, Ordinal.mul_succ]

theorem blockLevel_strictMono : StrictMono blockLevel := by
  intro ξ η h
  simp_all [blockLevel]

@[simp] theorem blockLevel_zero : blockLevel 0 = Ordinal.omega0 := by
  simp [blockLevel]

/-- Every canonical block level is a limit ordinal. -/
theorem isSuccLimit_blockLevel (ξ) : Order.IsSuccLimit (blockLevel ξ) := by
  simp [blockLevel, Ordinal.isSuccLimit_iff, Ordinal.isSuccPrelimit_iff_omega0_dvd, Ordinal.dvd_add_iff]

end Value

end VaughtConjecture.Knight
