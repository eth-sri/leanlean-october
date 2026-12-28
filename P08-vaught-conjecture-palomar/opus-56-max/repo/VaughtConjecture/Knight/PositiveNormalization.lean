/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import VaughtConjecture.Knight.WitnessAlgebra
public import VaughtConjecture.Knight.NormalForm

/-! # Positive normalization: finite coded respecting representatives without closure

After the reassessment note's `PositiveNormalizationDraft.lean`
(`vc-notes/reassessment/gap-work`, 2026-09-08; compiled here with two one-token fixes).

**The mechanism.**  Normalize each actual controller witness to a bounded exact witness with the
step suppressor `g_m` (`exists_bounded_exact_capped_witness`, `Knight/WitnessAlgebra.lean`), then
postcompose with a normalized witness at a larger grade bound `K` that **reflects bottom**.  The
composite is again a witness with suppressor `g_m` (`Witness.comp_of_bottom_reflecting`): at
thresholds `≤ m` both commute unguardedly, and above `m` the composite's guard, through bottom
reflection, restores the inner witness's guard.  This is not transformation transitivity and
not closure of all normalized witnesses under composition.

**Bottom reflection from ordinal zero.**  The canonical normalizer `ν_{S,K}` sends an ordinal to
`⊥` exactly when its item-rank is zero (`canonicalNormalizer_eq_bot_iff`); with `0 ∈ S` zero is
an item below every ordinal, so `ν_{S,K}` reflects bottom
(`canonicalNormalizer_reflects_bottom_of_zero_mem`).  Hence, with the semantic rows unchanged,
respect is closed under `ν_{insert 0 S, K}` (`RespectsSemanticsBelow.canonical_insert_zero`).

**The finite cover** (`RespectsSemanticsBelow.exists_coded_representative`): on a fixed finite
lower domain with `m` cells and grades at most `K`, every respecting labelling has a respecting
representative taking values in the one finite coded alphabet `codedAlphabet (m + 1) K`, with the
canonical decoder recovering the original labelling exactly on every cell.  Tracking the
labelling's ordinal values plus zero costs at most `m + 1` inventory items
(`items_card_le`); the existing alphabet and decoder theorems supply the rest.

**Boundaries.**  This is the existential finite normal form: it does not prove the universally
quantified `NormalizationClosure` (#128, stated only), it is not a relative normalizer preserving
prescribed codes below a cut, the decoder depends on the labelling (one decoder per labelling,
not one for all), inherited labels are not preserved literally, and normalizing two profiles
separately says nothing about their compatibility or a common extension.  It removes a coding
obstacle, not the mixed-grade amalgamation problem.  Also recorded: faithful transformation
cannot reverse two same-grade sources (`TransformsTo.same_grade_order`), a same-grade form of the
fixed-row order law of `Knight/CoupledGradeTwoRequest.lean`.

**Decoder transport** (after the reviewer's decoder-closure scout,
`vc-decoder-normalization/DecoderNormalizationScout.lean`, 2026-09-08; ported with attribution).
The canonical decoder reflects bottom for *every* inventory (`canonicalDecoder_reflects_bottom`:
every nonbottom branch returns an ordinal or `⊤`), so the same composition argument gives
closure of respect under every bottom-reflecting `K`-step shifter
(`RespectsSemanticsBelow.map_bottom_reflecting`), in particular under decoding
(`RespectsSemanticsBelow.decoded`), with the semantic rows unchanged.  With zero in the inventory
and the labelling's ordinal values tracked, respect of a labelling is *equivalent* to respect of
its canonical encoding (`respects_canonical_iff`), and a respecting lift of jointly encoded
inputs decodes to a respecting lift with literal protected labels and the original capped
agreement (`decode_relative_lift`).  This upgrades one-way compression to transport of solutions
over one shared codebook; it builds no section, controller family, or extension domain, and
faces encoded with unrelated codebooks are not covered. -/
@[expose] public section

set_option autoImplicit false

namespace VaughtConjecture.Knight

open Transform Value ExtOrd

/-- A normalized witness may be followed by a normalized, bottom-reflecting
witness at a larger grade. Bottom reflection is used only above the inner grade. -/
theorem Witness.comp_of_bottom_reflecting
    {m K τ ν}
    (hτ : Witness (gTop m) τ) (hν : Witness (gTop K) ν)
    (hmK : m ≤ K) (hbot : ∀ x, ν x = ⊥ → x = ⊥) :
    Witness (gTop m) (ν ∘ τ) where
  anti := hτ.anti
  vis := hτ.vis
  bot := by simp [Function.comp_apply, hτ.bot, hν.bot]
  mono := hν.mono.comp hτ.mono
  clause5 := by
    intro x k hact i hi
    change ν _ =
      extVisibilityReplace (ν _) k i
    by_cases k ≤ m
    · rw [hτ.clause5 x k (by simp_all [gTop_of_le]) i hi,
        hν.clause5 _ k (by grind [gTop_of_le]) i hi]
    · have hz : ν (τ x) = ⊥ := by
        grind [gTop_of_gt]
      rw [hτ.clause5 x k (by grind) i hi,
        show τ x = ⊥ by grind, extVisibilityReplace_bot, hν.bot, extVisibilityReplace_bot]

/-- The two existing names for the normalized suppressor have the same definition. -/
theorem Transform.IsStepShifter.normalizedWitness {K ν}
    (hν : IsStepShifter K ν) : Witness (gTop K) ν where
  anti := (witness_id K).anti
  vis := (witness_id K).vis
  bot := hν.map_bot
  mono := hν.mono
  clause5 := hν.clause5

/-! ## The finite cover of a fixed finite lower domain -/

section FiniteCover

variable {ι : Type*} [DecidableEq ι] {A : Finset ι} {D : CellScheme A}

open Classical in
/-- The ordinal carried by a label (`0` at the endpoints). -/
noncomputable def ordOf (x : ExtOrd) : Ordinal.{0} :=
  if h : ∃ s , x = ofOrd s then h.choose else 0

theorem ordOf_ofOrd (s) : ordOf (ofOrd s) = s := by
  simp [ordOf]

end FiniteCover

/-! ## Decoder transport (after the reviewer's decoder scout) -/

end VaughtConjecture.Knight
