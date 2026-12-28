module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SpecMerge

/-!
# WP-J, part 4: the descriptor of a merged chain

For a junction `J` (chains `C₁ = J.left`, `C₂ = J.right`, union `C = J.whole`):

* `whole_topIdx`: the top of `C` is the top of `C₁` if `C₂`'s top is not higher, else the top of
  `C₂` shifted by `m₁` (one height comparison);
* `whole_sideBeta`: the orientation bit of `C` is the bit of the part holding the top (no sign
  test: when the top comes from `C₂` it is not the shared vertex).
-/

namespace Chazelle.Core.L41

open Chazelle Chazelle.Merge

@[expose] public section

variable (J : Junction)

theorem left_vertex (k : ℕ) : J.left.vertex k = J.whole.vertex k := rfl

theorem right_vertex (k : ℕ) : J.right.vertex k = J.whole.vertex (J.m₁ + k) := by
  simp only [Chain.vertex, Chain.edgeIdx, Junction.right, Junction.whole,
    Nat.add_assoc]

/-- **The top index of the union.** -/
theorem whole_topIdx : J.whole.topIdx =
    if (J.right.top).2 ≤ (J.left.top).2 then J.left.topIdx else J.m₁ + J.right.topIdx := by
  have_hm1_2
  have_hm2_2
  have_hm
  have hLt := J.left.topIdx_le; have hRt := J.right.topIdx_le
  have hsplit : ∀ i, i ≤ J.whole.m → (i ≤ J.m₁ ∧ J.whole.vertex i = J.left.vertex i) ∨
      (∃ t, t ≤ J.m₂ ∧ i = J.m₁ + t ∧ J.whole.vertex i = J.right.vertex t) := by
    intro i hi
    rcases le_or_gt i J.m₁ with h | h
    · exact Or.inl ⟨h, rfl⟩
    · refine Or.inr ⟨i - J.m₁, by omega, by omega, ?_⟩
      grind [right_vertex]
  split_ifs with hc
  · apply le_antisymm
    · apply J.whole.topIdx_min (by omega)
      intro i hi
      show (J.whole.vertex i).2 ≤ (J.left.vertex J.left.topIdx).2
      grind [Chain.top, Chain.topIdx]
    · by_contra hlt
      push Not at hlt
      have := auto J.left.topIdx_min (j := J.whole.topIdx) _ fun i hi => by
        grind [left_vertex, Chain.topIdx]
      omega
  · apply le_antisymm
    · apply J.whole.topIdx_min (by omega)
      grind [Chain.top, right_vertex, Chain.topIdx]
    · have hge : (J.right.top).2 ≤ (J.whole.top).2 := by
        grind [Chain.top, right_vertex, Chain.topIdx]
      rcases hsplit _ J.whole.topIdx_le with ⟨h1⟩ | ⟨t, ht, e1, e⟩
      · grind [Chain.top, Chain.topIdx]
      · rw [e1]
        have := J.right.topIdx_min ht fun i hi => by
          grind [right_vertex, Chain.topIdx]
        omega

/-- **The orientation bit of the union** is the bit of the part holding the top. -/
theorem whole_sideBeta : J.whole.sideBeta =
    if (J.right.top).2 ≤ (J.left.top).2 then J.left.sideBeta else J.right.sideBeta := by
  have hT := whole_topIdx J
  split_ifs at hT ⊢ with hc
  · unfold Chain.sideBeta Chain.slitTop Chain.top Chain.radius
    rw [hT]; rfl
  · have h0 : 0 < J.right.topIdx := by
      by_contra h
      have : (J.right.top).2 ≤ (J.left.top).2 := by
        show (J.right.vertex J.right.topIdx).2 ≤ _
        rw [show J.right.topIdx = 0 by omega, right_vertex, Nat.add_zero, ← left_vertex]
        exact J.left.vertex_snd_le_top (le_refl _)
      linarith
    unfold Chain.sideBeta Chain.slitTop Chain.top Chain.radius
    rw [hT, right_vertex, right_vertex, right_vertex, show J.m₁ + J.right.topIdx + 1 = J.m₁ + (J.right.topIdx + 1) by omega, show J.m₁ + J.right.topIdx - 1 = J.m₁ + (J.right.topIdx - 1) by omega]; rfl
