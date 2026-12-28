/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.Order.Interval.Finset.Fin
public import VaughtConjecture.Knight.SemScheme

/-! # Finite coded respecting normal forms: the unconditional kernel (#121 (2/3))

The Lean kernel of the paper theorem `docs/notes/normal-form.md` (#121 PR 1, merged #127):
everything of §§2–4 and §6 that is unconditional — the Cap Lemma, the canonical coded normal
form with faithful two-sided witnesses, the finite coded inventory at the combinatorial level,
the statement of Normalization Closure (NC, #128), and the two compiled refutations (Knight's
2.3.3-style pointwise map; the pushforward composite witness for (NC)).  No lemma below assumes
`NormalizationClosure`; the definition is *stated only* (#128 is blocked-math).

## Contents

* **Step shifters** (`Transform.stepSuppressor`, `Transform.IsStepShifter`): the legality
  pattern of the note's §3, compiled once.  A `K`-step shifter is a monotone, `⊥`-fixing label
  map that preserves self-visibility at thresholds `≤ K`, is affine-or-constant on the sub-`K`
  part of every ω-block, and has a `⊥`-fiber closed under whole blocks.  The clause-5 case
  split of Def. 2.3.9 for the step suppressor `g_K` (`⊤` up to `K`, `⊥` above) is proved once
  (`IsStepShifter.clause5`): thresholds `k ≤ K` by unguarded commutation (affine pieces
  commute, constants are `⊔⁺_k`-fixed), thresholds `k > K` by the `⊥`-fiber block-closure
  (the guard pins `σ α = ⊥`, and `⊔⁺_k` preserves blocks).  Every step shifter is a legal
  transform witness on families of grade `≤ K` (`IsStepShifter.transformsTo`).
* **Cap Lemma** (`Transform.TransformsTo.cap`, note §2 Lemma 2.A; the faithful content of
  Lemmas 2.3.12/2.4.1 for targets): if `p ⇒ q` and `γ` is self-visible at a bound `K` of all
  grades, then `p ⇒ q ∧ γ`, with the direct witness `(min (g, γ)` below `K`, `⊥` above`, σ)`
  — no transitivity.  (The note prints the witness `min (g, γ)`; above `K` its
  self-visibility can fail, so the compiled witness truncates it to `⊥` there — only values
  at grades `≤ K` enter the row equation, and the smaller suppressor only weakens the
  clause-5 guard.)  **Corollary 2.B** (`RespectsSemanticsBelow.cap`, faithful Lemma 2.5.8):
  respect of a restricted semantics is closed under capping at a label self-visible at the
  pair's grade.
* **Canonical coded normal form** (note §3, Lemma 3.A; faithful Lemmas 2.3.3/2.3.15): the
  canonical normalizer `Transform.canonicalNormalizer S K` (`ν_{S,K}`) and decoder
  `Transform.canonicalDecoder S K` (`τ`), both `K`-step shifters, with
  `τ (ν s) = s` on `⊥`, `⊤`, and `S` (`canonicalDecoder_canonicalNormalizer`); hence the
  **NF Lemma** both ways, `TransformsTo.toCanonical : r ⇒ ⌜r⌝_K` and
  `TransformsTo.ofCanonical : ⌜r⌝_K ⇒ r` (`S ⊇ ran r ∩ Ord`), and the two-sided
  `Equivalent.canonical`.  The values of `ν` are coded at the `grade+1` bound
  (`canonicalNormalizer_isCodedLabel`: `⊥` or `ω·u + m` with `m ≤ K+1`), with block indices
  bounded by the number of items, itself at most `S.card` (+1 block for `⊤`)
  (`canonicalNormalizer_blockIdx_le`, `items_card_le`).
* **Finite inventory, combinatorial level** (note §4's counting bound; the faithful content
  of Lemmas 4.3.4/4.3.9/4.3.11 by pure counting): the coded alphabet
  `ExtOrd.codedAlphabet t K` is a `Finset`, canonical forms take values in it
  (`canonicalNormalizer_mem_codedAlphabet`), and the coded labellings of a finite family form
  a finite set (`codedLabellings_finite`), as do the (labelling, cutoff) pairs
  (`codedInventory_finite`).  No scheme extension is built here (`extendMany`, the inventory
  membership conditions, and the completion are #121 PR 3 material, gated on #128).
* **Normalization Closure** (`NormalizationClosure`, note §6 / #128): canonical images of
  respecting labellings respect.  Stated, not proved, not assumed anywhere.
  The existential finite version — respect closed under `ν_{insert 0 S, K}`, hence a finite
  coded respecting representative with exact decoding on any finite lower domain — is proved
  without (NC) in `Knight/PositiveNormalization.lean`
  (`RespectsSemanticsBelow.canonical_insert_zero`, `exists_coded_representative`).
* **Refutations.**  `pointwiseNormalizer_fails_clause5`: Knight's 2.3.3-style pointwise
  normalizer (tracking the singleton `ω+2` at `K = 1` pointwise, `⊥` below, one plateau
  above) is monotone and fixes `⊥` but violates faithful clause 5 under **every** suppressor
  — its `⊥`-fiber splits the block `[ω, ω+ω)` — which is why the canonical normalizer is
  blockwise (`canonicalNormalizer_block_not_bot` shows the repaired value).
  `normalizationClosure_pushforward_fails` (note §6, new): a fully legal Def. 2.3.9 witness
  pair `(g, σ)` whose pushforward composite `(ν ∘ g, ν ∘ σ)` violates clause 5 — the inner
  shifter jumps, inside a `⊔⁺_2`-orbit on which its own guard fails, out of the `ν`-fiber of
  `⊥`.  What is refuted is that *witness*, not (NC) itself: any proof of (NC) needs a
  re-derived witness.

## Fidelity status

All statements are against the faithful `TransformsTo` (Def. 2.3.9 verbatim, no
inflationarity, unguarded clause 5) and `RespectsSemanticsBelow` (Def. 2.5.4 on a lower set).
No transitivity of `⇒` is used or stated (Lemma 2.3.14 is a proof-gap; the printed composite
witness is refuted, KVC-d5): the Cap Lemma and both NF witnesses are direct, in the pattern of
`TransformsTo.truncExt_target` (#89).  See `docs/CONCORDANCE.md` rows 2.3.3, 2.3.12, 2.3.15,
2.5.13 and `docs/notes/normal-form.md` §10. -/

@[expose] public section

namespace VaughtConjecture.Knight

open Value ExtOrd

/-! ### Label arithmetic: ω-blocks and codes -/

namespace Value

/-- Self-visibility at `k` fixes every replacement value, not just `k`:
if `γ = γ ⊔⁺_k k` then `γ = γ ⊔⁺_k i` for every `i`. -/
theorem extVisReplace_eq_self_of_selfVis {v k}
    (h : extVisibilityReplace v k k = v) (i) : extVisibilityReplace v k i = v := by
  rcases (extVisibilityReplace_self_iff v k).mp h with rfl | rfl | ⟨α, hfp⟩
  all_goals simp_all [visibilityReplace]

/-- The limit part of a natural number is zero. -/
theorem limitPart_natCast (n : ℕ) : limitPart n = 0 := by
  simp [limitPart, Ordinal.div_eq_zero_of_lt]

/-- `ω * u` is its own limit part. -/
theorem limitPart_omega0_mul (u) :
    limitPart (Ordinal.omega0 * u) = Ordinal.omega0 * u := by
  simp [limitPart]

/-- The limit part of the code `ω * u + m` is `ω * u`. -/
theorem limitPart_code (u) (m : ℕ) :
    limitPart (Ordinal.omega0 * u + m) = Ordinal.omega0 * u := by
  conv_lhs => rw [← limitPart_omega0_mul]
  rw [limitPart_limitPart_add_nat, limitPart_omega0_mul]

/-- The finite part of the code `ω * u + m` is `m`. -/
theorem finitePart_code (u) (m : ℕ) :
    finitePart (Ordinal.omega0 * u + m) = m := by
  conv_lhs => rw [← limitPart_omega0_mul]
  rw [finitePart_limitPart_add_nat]

/-- An ordinal with finite part `0` is its own limit part. -/
theorem eq_limitPart_of_finitePart_eq_zero {β : Ordinal.{0}} (h : finitePart β = 0) :
    limitPart β = β := by
  have := decomposition β
  rwa [h, Nat.cast_zero, add_zero] at this

/-- A block member `x` lies below the next block level: `x < limitPart x + ω`. -/
theorem lt_limitPart_add_omega0 (x) : x < limitPart x + Ordinal.omega0 := by
  grind [decomposition, add_lt_add_right, Ordinal.natCast_lt_omega0]

/-- Distinct limit parts are at least a block apart:
if `limitPart x < limitPart y` then `limitPart x + ω ≤ limitPart y`. -/
theorem limitPart_add_omega0_le {x y} (h : limitPart x < limitPart y) :
    limitPart x + Ordinal.omega0 ≤ limitPart y := by
  unfold limitPart at *
  calc Ordinal.omega0 * (x / Ordinal.omega0) + Ordinal.omega0
      = Ordinal.omega0 * Order.succ _ := (Ordinal.mul_succ ..).symm
    _ ≤ Ordinal.omega0 * (y / Ordinal.omega0) :=
        by simp_all

/-- Strict block comparison: a member of an earlier block is below every member of a later
block. -/
theorem lt_of_limitPart_lt {x y} (h : limitPart x < limitPart y) : x < y :=
  lt_of_lt_of_le ((lt_limitPart_add_omega0 x).trans_le (limitPart_add_omega0_le h))
    (by simp [limitPart_le])

/-- Code comparison, strict, across blocks: `ω·u + m < ω·v + n` when `u < v`. -/
theorem code_lt_code_of_lt {u v : Ordinal.{0}} (h : u < v) (m n : ℕ) :
    Ordinal.omega0 * u + m < Ordinal.omega0 * v + n := by
  simp_all [lt_of_limitPart_lt, limitPart_code]

/-- `min` preserves self-visibility (a `min` of two self-visible labels is one of them). -/
theorem extVisReplace_min_self {x y k}
    (hx : extVisibilityReplace x k k = x) (hy : extVisibilityReplace y k k = y) :
    extVisibilityReplace (min x y) k k = min x y := by
  grind

end Value

namespace Transform

/-! ### The step suppressor and step shifters -/

/-- The **step suppressor** `g_K` (note §3): `⊤` at thresholds `≤ K`, `⊥` above. -/
def stepSuppressor (K : ℕ) : ℕ → ExtOrd := fun k => if k ≤ K then ⊤ else ⊥

@[simp] theorem stepSuppressor_of_le {K k} (h : k ≤ K) : stepSuppressor K k = ⊤ :=
  ite_eq_left h

@[simp] theorem stepSuppressor_of_gt {K k} (h : K < k) : stepSuppressor K k = ⊥ :=
  ite_eq_right (not_le.mpr h)

theorem stepSuppressor_antitone (K) :
    ∀ n m : ℕ, n < m → stepSuppressor K m ≤ stepSuppressor K n := by
  grind [stepSuppressor, bot_le]

theorem stepSuppressor_selfVis (K) :
    ∀ n : ℕ, stepSuppressor K n = extVisibilityReplace (stepSuppressor K n) n n := by
  unfold stepSuppressor
  aesop

/-- A **`K`-step shifter** (the legality pattern of the note's §3, shared by the canonical
normalizer and decoder): a label map `σ` that fixes `⊥`, is monotone, preserves
self-visibility at every threshold `≤ K`, is **affine or constant on the sub-`K` part of
every ω-block** (affine onto a block start `β`, or constant at a label self-visible at `K`),
and whose **`⊥`-fiber is closed under whole blocks**.  These five conditions make `(g_K, σ)`
a legal Def. 2.3.9 witness pair (`IsStepShifter.clause5`, `IsStepShifter.transformsTo`). -/
structure IsStepShifter (K) (σ : ExtOrd → ExtOrd) : Prop where
  /-- `σ` fixes the bottom label (clause 3). -/
  map_bot : σ ⊥ = ⊥
  /-- `σ` is monotone (clause 4). -/
  mono : Monotone σ
  /-- `σ` preserves self-visibility at every threshold `≤ K`. -/
  selfVis : ∀ (x k), k ≤ K → extVisibilityReplace x k k = x →
    extVisibilityReplace (σ x) k k = σ x
  /-- On the sub-`K` part `{limitPart ξ + i : i ≤ K}` of every block, `σ` is affine onto a
  block start (`finitePart β = 0`) or constant at a label self-visible at `K`. -/
  blockwise : ∀ ξ : Ordinal.{0},
    (∃ β : Ordinal.{0}, finitePart β = 0 ∧
      ∀ i : ℕ, i ≤ K → σ (ofOrd (limitPart ξ + i)) = ofOrd (β + i)) ∨
    ∃ c : ExtOrd, extVisibilityReplace c K K = c ∧
      ∀ i : ℕ, i ≤ K → σ (ofOrd (limitPart ξ + i)) = c
  /-- The `⊥`-fiber of `σ` on ordinals is a union of whole blocks. -/
  bot_blocks : ∀ ξ ζ : Ordinal.{0}, limitPart ξ = limitPart ζ →
    σ (ofOrd ξ) = ⊥ → σ (ofOrd ζ) = ⊥

/-- **The clause-5 case split, compiled once** (note §3): a `K`-step shifter satisfies
clause 5 of Def. 2.3.9 for the step suppressor `g_K`.  For `k ≤ K` the commutation is
**unguarded**: on self-visible labels both sides are fixed (self-visibility is preserved);
on the sub-`K` part of a block, affine pieces commute with `⊔⁺_k i` and constants are
`⊔⁺_k`-fixed.  For `k > K` the guard `σ α ≤ g_K k = ⊥` pins `σ α = ⊥`, and the
`⊔⁺_k`-orbit of `α` stays in `α`'s block, hence in the `⊥`-fiber (block closure). -/
theorem IsStepShifter.clause5 {K σ} (h : IsStepShifter K σ) :
    ∀ (α k), σ α ≤ stepSuppressor K k → ∀ i : ℕ, i ≤ k →
      σ (extVisibilityReplace α k i) = extVisibilityReplace (σ α) k i := by
  intro α k hguard i hi
  by_cases hk : k ≤ K
  · -- thresholds `k ≤ K`: unguarded commutation
    rcases α.cases with rfl | rfl | ⟨ξ, rfl⟩
    · rw [extVisibilityReplace_bot, h.map_bot, extVisibilityReplace_bot]
    · rw [extVisibilityReplace_top,
        extVisReplace_eq_self_of_selfVis (h.selfVis ⊤ k hk rfl) i]
    · by_cases hfp : k ≤ finitePart ξ
      · -- self-visible at `k`: both sides fixed
        have hself : extVisibilityReplace (ofOrd ξ) k k = ofOrd ξ :=
          by grind [extVisibilityReplace_self_iff]
        rw [extVisReplace_eq_self_of_selfVis hself i,
          extVisReplace_eq_self_of_selfVis (h.selfVis _ k hk hself) i]
      · -- inside the sub-`K` part of the block: affine or constant
        rw [not_le] at hfp
        have hrepl : extVisibilityReplace (ofOrd ξ) k i = ofOrd (limitPart ξ + i) := by
          rw [extVisibilityReplace_ofOrd, visibilityReplace, ite_eq_left hfp]; rfl
        have hξ : ofOrd ξ = ofOrd (limitPart ξ + finitePart ξ) := by
          rw [decomposition]
        rcases h.blockwise ξ with ⟨β, hβ0, haff⟩
        · have hβ := eq_limitPart_of_finitePart_eq_zero hβ0
          grind [finitePart, extVisibilityReplace_ofOrd, visibilityReplace, finitePart_limitPart_add_nat, ordinalReplace, limitPart_limitPart_add_nat]
        grind [extVisReplace_eq_self_of_selfVis, extVisReplace_self_of_le]
  · -- thresholds `k > K`: the guard pins `σ α = ⊥`; block closure of the `⊥`-fiber
    rw [stepSuppressor_of_gt (not_le.mp hk)] at hguard
    have hbot := le_bot_iff.mp hguard
    rw [hbot]
    rcases α.cases with rfl | rfl | ⟨ξ, rfl⟩
    · assumption
    · assumption
    · rw [extVisibilityReplace_ofOrd]
      unfold visibilityReplace
      split_ifs
      · exact h.bot_blocks ξ _ (limitPart_limitPart_add_nat ξ i).symm hbot
      assumption

/-- Every `K`-step shifter is a legal transform witness with the step suppressor, on any
family of grades `≤ K`: `p ⇒ σ ∘ p` for **every** labelling `p` (note §3; no hypotheses on
`p`). -/
theorem IsStepShifter.transformsTo {D grade K σ}
    (h : IsStepShifter K σ) (hK : ∀ d, grade d ≤ K) (p : D → ExtOrd) :
    TransformsTo grade p fun d => σ (p d) :=
  ⟨stepSuppressor K, σ, stepSuppressor_antitone K, stepSuppressor_selfVis K, h.map_bot,
    h.mono, h.clause5,
    by simp_all⟩

/-! ### The Cap Lemma -/

/-- **Cap Lemma** (note §2, Lemma 2.A; the faithful Lemmas 2.3.12/2.4.1 for targets): if
`p ⇒ q` with witness `(g, σ)` and `γ` is self-visible at a bound `K` of every grade of the
family, then `p ⇒ q ∧ γ`, with the direct witness `(g', σ)` where `g' k = min (g k) γ` for
`k ≤ K` and `g' k = ⊥` above.  No transitivity: `g'` is antitone; self-visible at `k` because
`min (g k) γ` is `g k` or `γ`, each self-visible at `k ≤ K` (heredity,
`extVisReplace_self_of_le`); clause 5 for the new guard reduces to the old clause 5 since
`g' k ≤ g k` everywhere.  (The note prints the untruncated witness `min (g, γ)`, whose
self-visibility can fail at thresholds `> K`; the truncation to `⊥` there is the faithful
repair and changes no row value, since every grade is `≤ K`.) -/
theorem TransformsTo.cap {D grade} {p q : D → ExtOrd} {K γ}
    (h : TransformsTo grade p q) (hK : ∀ d, grade d ≤ K)
    (hγ : extVisibilityReplace γ K K = γ) :
    TransformsTo grade p fun d => min (q d) γ := by
  obtain ⟨g, σ, hg_dec, hg_vis, hσ_bot, hσ_mono, hσ_eq⟩ := h
  refine ⟨fun k => if k ≤ K then min (g k) γ else ⊥, σ, ?_, ?_, hσ_bot, hσ_mono, ?_, ?_⟩
  · -- antitone
    grind [bot_le]
  · -- self-visible
    intro
    dsimp
    split_ifs
    · grind [extVisReplace_self_of_le]
    rfl
  all_goals grind [bot_le]

end Transform

open Transform

/-- **Corollary 2.B** (note §2; the faithful Lemma 2.5.8): if `r` respects the restricted
semantics `E⟨B,j⟩` and `γ` is self-visible at `j`, then the capped labelling `r ∧ γ`
respects it too.  Locality is the Cap Lemma applied to `r`'s locality (all grades below the
pair are `≤ j` by `GradedLe`); availability is monotonicity of `min (·, γ)`; orderliness is
preservation of self-visibility under `min` with heredity of `γ`'s self-visibility. -/
theorem RespectsSemanticsBelow.cap {ι} [DecidableEq ι] {A : Finset ι}
    {D : CellScheme A} {sem : Semantics D} {BJ r}
    (h : RespectsSemanticsBelow sem BJ r) {γ}
    (hγ : extVisibilityReplace γ BJ.2 BJ.2 = γ) :
    RespectsSemanticsBelow sem BJ fun d => min (r d) γ where
  orderly d :=
    (extVisReplace_min_self (h.orderly d).symm
      (extVisReplace_self_of_le hγ d.2.2)).symm
  locality Sig := by
    have key :=
      (h.locality Sig).cap (fun d => (d.2.trans Sig.2).2) hγ
    grind
  availability Sig Xi₀ hscope hgrade := by
    obtain := h.availability Sig Xi₀ hscope hgrade
    grind

/-! ### More label arithmetic for the canonical alphabet -/

namespace Value

/-- The limit part has finite part `0`. -/
theorem finitePart_limitPart (x) : finitePart (limitPart x) = 0 := by
  have h := finitePart_limitPart_add_nat x 0
  simp_all

/-- The limit part is idempotent. -/
theorem limitPart_idem (x) : limitPart (limitPart x) = limitPart x :=
  eq_limitPart_of_finitePart_eq_zero (finitePart_limitPart x)

/-- A code with a smaller block index is below the larger block level: `ω·u + m < ω·v` for
`u < v`. -/
theorem code_add_lt_mul {u v : Ordinal.{0}} (h : u < v) (m : ℕ) :
    Ordinal.omega0 * u + m < Ordinal.omega0 * v :=
  calc Ordinal.omega0 * u + m
      < Ordinal.omega0 * u + Ordinal.omega0 :=
        by simp
    _ = Ordinal.omega0 * Order.succ u := (Ordinal.mul_succ ..).symm
    _ ≤ Ordinal.omega0 * v :=
        by simp_all

/-- Within a block, order is finite-part order. -/
theorem finitePart_le_of_le {x y} (hlim : limitPart x = limitPart y)
    (hxy : x ≤ y) : finitePart x ≤ finitePart y := by
  have h1 : limitPart y + finitePart x = x := by grind [decomposition]
  have h2 := decomposition y
  exact_mod_cast (add_le_add_iff_left _).mp (show limitPart y + finitePart x ≤ limitPart y + finitePart y by
    grind)

end Value

/-! ### The finite coded inventory, combinatorial level (note §4) -/

namespace ExtOrd

/-- The **coded alphabet** at block bound `t` and grade bound `K` (note §§3–4): `⊥` together
with the codes `ω·u + m`, `u ≤ t`, `m ≤ K+1` — a `Finset`. -/
noncomputable def codedAlphabet (t K : ℕ) : Finset ExtOrd :=
  insert ⊥ ((Finset.range (t + 1) ×ˢ Finset.range (K + 2)).image
    fun um => ofOrd (Ordinal.omega0 * um.1 + um.2))

theorem mem_codedAlphabet_iff {t K x} :
    x ∈ codedAlphabet t K ↔
      x = ⊥ ∨ ∃ u m : ℕ, u ≤ t ∧ m ≤ K + 1 ∧ x = ofOrd (Ordinal.omega0 * u + m) := by
  simp only [codedAlphabet, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · grind
  rintro (h | ⟨u, m, hu, hm, rfl⟩)
  · grind
  exact Or.inr ⟨⟨u, m⟩, by omega, rfl⟩

/-- **The finite inventory at the combinatorial level** (note §4; the counting content of
Lemmas 4.3.4/4.3.9/4.3.11): over a finite family, the labellings with values in the coded
alphabet form a finite set. -/
theorem codedLabellings_finite (D : Type*) [Finite D] (t K) :
    {F : D → ExtOrd | ∀ d, F d ∈ codedAlphabet t K}.Finite := by
  rw [show {F | ∀ d, F d ∈ codedAlphabet t K} =
      Set.pi Set.univ fun _ : D => codedAlphabet t K by
    grind]
  simp [Set.Finite.pi]

end ExtOrd

end VaughtConjecture.Knight
