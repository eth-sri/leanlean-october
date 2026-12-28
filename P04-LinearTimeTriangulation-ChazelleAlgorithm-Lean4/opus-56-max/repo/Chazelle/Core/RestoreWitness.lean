module

public import Chazelle.Core.RestoreNodeMath

/-!
# WP-E, the search: the witness offset of a node

The tests at the ends of a node chord in the open stretch `(0, L)` leave the offsets satisfying
`GEnd` (one side of the arrival `α`, which is the other end when it is in the open stretch).  If
the good vertex at the integer offset `x` passes (`WOK`), so does one of the integer offsets
`1`, `⌊da⌋ + 1`, `⌊db⌋ + 1` (the first offset after the last end before `x`), and every offset
that passes is on the side of the node chord of `x` (`witness_side_ok`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)

variable {a b u x d d' α ℓ : ℝ}

/-- The condition the test at an end leaves, in offsets. -/
def GEnd (L d α : ℝ) (s : Prop) (v : ℝ) : Prop := (0 < d ∧ d < L) → (sideInArc d α v ↔ s)

/-- An offset passing both end tests. -/
def WOK (L da db αa αb : ℝ) (sa sb : Prop) (v : ℝ) : Prop :=
  0 < v ∧ v < L ∧ v ≠ da ∧ v ≠ db ∧ GEnd L da αa sa v ∧ GEnd L db αb sb v

/-- Without an end of the interval in `[u, x]`, the side is the same at `u` and `x`. -/
theorem side_same (hux : u ≤ x) (ha : a < u ∨ x < a) (hb : b < u ∨ x < b) :
    sideInArc a b u ↔ sideInArc a b x := by
  grind [sideInArc]

variable {L da db αa αb : ℝ} {sa sb : Prop}

theorem gend_transfer {s : Prop} (hα0 : 0 ≤ α) (hα : 0 < α → α < L → α = d')
 (hℓ : 0 ≤ ℓ) (hℓu : ℓ < u) (hux : u ≤ x) (hxL : x < L)
    (hd : ¬ (ℓ < d ∧ d ≤ x)) (hd' : ¬ (ℓ < d' ∧ d' ≤ x)) (hx : GEnd L d α s x) :
    GEnd L d α s u := by
  grind [GEnd, side_same]

section
variable (hαa0 : 0 ≤ αa) (hαa : 0 < αa → αa < L → αa = db) (hαb0 : 0 ≤ αb)
  (hαb : 0 < αb → αb < L → αb = da)
include hαa0 hαa hαb0 hαb

/-- **Transfer of the test conditions** from `x` to an offset `u ≤ x` with no end in
`(ℓ, x]`. -/
theorem wok_transfer
    (hℓ : 0 ≤ ℓ) (hℓu : ℓ < u) (hux : u ≤ x)
    (hda : ¬ (ℓ < da ∧ da ≤ x)) (hdb : ¬ (ℓ < db ∧ db ≤ x))
    (hx : WOK L da db αa αb sa sb x) : WOK L da db αa αb sa sb u := by
  grind [WOK, gend_transfer]

/-- **A witness offset exists among `1`, `⌊da⌋ + 1`, `⌊db⌋ + 1`.** -/
theorem witness_exists
    (hda0 : 0 ≤ da) (hdb0 : 0 ≤ db) {x : ℕ}
    (hx : WOK L da db αa αb sa sb x) :
    WOK L da db αa αb sa sb 1 ∨ (0 < da ∧ da < L ∧ WOK L da db αa αb sa sb (⌊da⌋₊ + 1 : ℕ)) ∨
      (0 < db ∧ db < L ∧ WOK L da db αa αb sa sb (⌊db⌋₊ + 1 : ℕ)) := by
  obtain ⟨hx0, hxL, hxa, hxb, ga, gb⟩ := hx
  have fl : ∀ d : ℝ, 0 ≤ d → d < x → (d < ((⌊d⌋₊ + 1 : ℕ)) ∧ ((⌊d⌋₊ + 1 : ℕ) : ℝ) ≤ x) :=
    fun d hd hdx => by
      refine ⟨by push_cast; exact Nat.lt_floor_add_one d, ?_⟩
      exact_mod_cast ((Nat.floor_lt hd).2 hdx)
  by_cases hA : 0 < da ∧ da < x
  · by_cases hB : 0 < db ∧ db < x ∧ da < db
    all_goals grind [WOK, wok_transfer]
  · by_cases hB : 0 < db ∧ db < x
    · grind [WOK, wok_transfer]
    · refine Or.inl (wok_transfer hαa0 hαa hαb0 hαb le_rfl zero_lt_one (by exact_mod_cast (by exact_mod_cast hx0)) (fun h => ?_)
        (fun h => ?_) ⟨hx0, hxL, hxa, hxb, ga, gb⟩)
      all_goals grind

/-- **Every passing offset is on the side of the good vertex.** -/
theorem witness_side_ok
    (hda0 : 0 ≤ da) (hdb0 : 0 ≤ db) (hne : da ≠ db)
 (hu : WOK L da db αa αb sa sb u) (hx : WOK L da db αa αb sa sb x) :
    sideInArc da db u ↔ sideInArc da db x := by
  grind [sideInArc, WOK, GEnd]
