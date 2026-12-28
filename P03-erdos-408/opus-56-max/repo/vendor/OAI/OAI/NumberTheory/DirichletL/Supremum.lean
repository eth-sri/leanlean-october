module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace OAI.SevenEighths.Supremum

def continuationMargin (β ω σ : ℝ)  := min (β - 7 / 8 - ω) σ

section
variable {β ω σ : ℝ}

theorem continuationMargin_pos
    (hω : ω < β - 7 / 8) (hσ : 0 < σ) :
    0 < continuationMargin β ω σ := lt_min (sub_pos.mpr hω) hσ

theorem continuation_boundary_gt (hω : 0 < ω) :
    7 / 8 < β - continuationMargin β ω σ := by
  linarith [show continuationMargin β ω σ ≤ β - 7 / 8 - ω from min_le_left _ _]

end

theorem max_signal_exponents (β ω σ c) :
    max (7 / 8 + c + ω) (β + c - σ) =
      β + c - continuationMargin β ω σ := by
  unfold continuationMargin
  grind

theorem exists_gt_supremum_sub_of_insert {S : Set ℝ} {a ε : ℝ}
    (hbounded : BddAbove (insert a S)) (hε : 0 < ε)
    (ha : a ≤ sSup (insert a S) - ε) :
    ∃ x ∈ S, sSup (insert a S) - ε < x := by
  obtain ⟨x, hx, hlt⟩ :=
    show ∃ x ∈ Insert.insert a S, sSup (Insert.insert a S) - ε < x by
        apply (lt_csSup_iff hbounded (Set.insert_nonempty a S)).mp
        linarith
  grind
