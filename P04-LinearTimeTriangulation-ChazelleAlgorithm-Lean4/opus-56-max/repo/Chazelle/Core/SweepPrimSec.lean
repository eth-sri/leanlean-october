module

public import Chazelle.Auto
public import Chazelle.Core.SweepPrimKer

/-!
# Sweep RAM primitives (WP-D2), part 3: the left sector at a walk vertex

The left sector of the walk `W` at a vertex `v` with neighbours `a` (before) and `b` (after) is
`sideLeftOf a v b`, i.e. `sideCcw (b - v) (x - v) (a - v)` (`Chazelle.Chain.sideCcw`).  For a
horizontal direction `x - v = (s, 0)` (`s = ±1`) its truth value is a Boolean function of sign
bits (`sideCcw_horiz_iff`):

* the orientation of `a, v, b` (`0 < det`, `det = 0`: kernel tests `2`, `3`),
* the height and abscissa comparisons of `b` and of `a` with `v` (kernel tests `1`, `0`),
* the direction bit `s = 1`.

The dot products of the definition of `sideCcw` only matter for collinear `a, v, b`; then the two
products `B.1 A.1` and `B.2 A.2` have the same weak sign (`dot_neg_iff_of_cross_zero`), so their
signs, hence the dot product's, are read off the comparison bits.

The machine part (`cmp4`, `cmp4_exec`) computes the four comparison bits of a point with `v`.
-/

namespace Chazelle.Core.SweepPrim

open Chazelle.Chain (sideCcw sideCross sideDot sideLeft sideLeftOf)

@[expose] public section

/-! ## The sector test as a Boolean function of sign bits -/

variable {B A : Point} {s : ℝ} {sp oP oZ b2p b2n b1p b1n a2p a2n a1p a1n : ℕ}

/-- **The sector formula**: `sideCcw B (s, 0) A` in terms of the direction bit `sp` (`s = 1`), the
orientation bits `oP` (`0 < cross B A`), `oZ` (`cross B A = 0`) and the sign bits of the
coordinates of `B` and `A`. -/
def SecProp (sp oP oZ b2p b2n b1p b1n a2p a2n a1p a1n : Prop) : Prop :=
  (oP ∧ ((sp ∧ b2n) ∨ (¬ sp ∧ b2p)) ∧ ((sp ∧ a2p) ∨ (¬ sp ∧ a2n))) ∨
  (¬ oP ∧ ¬ oZ ∧ (((sp ∧ b2n) ∨ (¬ sp ∧ b2p)) ∨ ((sp ∧ a2p) ∨ (¬ sp ∧ a2n)))) ∨
  (oZ ∧ ((b2p ∧ a2n) ∨ (b2n ∧ a2p) ∨ (b1p ∧ a1n) ∨ (b1n ∧ a1p)) ∧ ((sp ∧ b2n) ∨ (¬ sp ∧ b2p))) ∨
  (oZ ∧ ((b2p ∧ a2p) ∨ (b2n ∧ a2n) ∨ (b1p ∧ a1p) ∨ (b1n ∧ a1n)) ∧
    ((b2p ∨ b2n) ∨ ((sp ∧ b1n) ∨ (¬ sp ∧ b1p))))

section
variable (h : sideCross B A = 0)
include h

/-- For parallel vectors the two coordinate products have the same weak sign. -/
theorem prod_nonneg_of_cross_zero :
    0 ≤ (B.1 * A.1) * (B.2 * A.2) := by
  unfold sideCross at h
  rw [show (B.1 * A.1) * (B.2 * A.2) = (B.1 * A.2) * (B.1 * A.2) by
      grind]; exact mul_self_nonneg _

/-- The sign of the dot product of parallel vectors, negative case. -/
theorem dot_neg_iff_of_cross_zero :
    sideDot B A < 0 ↔ ((0 < B.2 ∧ A.2 < 0) ∨ (B.2 < 0 ∧ 0 < A.2) ∨ (0 < B.1 ∧ A.1 < 0) ∨
      (B.1 < 0 ∧ 0 < A.1)) := by
  have hp := prod_nonneg_of_cross_zero h
  unfold sideDot
  rw [show ((0 < B.2 ∧ A.2 < 0) ∨ (B.2 < 0 ∧ 0 < A.2) ∨ (0 < B.1 ∧ A.1 < 0) ∨
      (B.1 < 0 ∧ 0 < A.1)) ↔ (B.2 * A.2 < 0 ∨ B.1 * A.1 < 0) by
    rw [mul_neg_iff, mul_neg_iff]; tauto]
  constructor
  · grind
  · rintro (h2 | h2)
    · have : B.1 * A.1 ≤ 0 := by
        by_contra hc; nlinarith
      linarith
    · have : B.2 * A.2 ≤ 0 := by
        by_contra hc; nlinarith
      linarith

/-- The sign of the dot product of parallel vectors, positive case. -/
theorem dot_pos_iff_of_cross_zero :
    0 < sideDot B A ↔ ((0 < B.2 ∧ 0 < A.2) ∨ (B.2 < 0 ∧ A.2 < 0) ∨ (0 < B.1 ∧ 0 < A.1) ∨
      (B.1 < 0 ∧ A.1 < 0)) := by
  have hp := prod_nonneg_of_cross_zero h
  unfold sideDot
  rw [show ((0 < B.2 ∧ 0 < A.2) ∨ (B.2 < 0 ∧ A.2 < 0) ∨ (0 < B.1 ∧ 0 < A.1) ∨
      (B.1 < 0 ∧ A.1 < 0)) ↔ (0 < B.2 * A.2 ∨ 0 < B.1 * A.1) by
    rw [mul_pos_iff, mul_pos_iff]; tauto]
  constructor
  · grind
  · rintro (h1 | h1)
    · have : 0 ≤ B.1 * A.1 := by
        by_contra hc; nlinarith
      linarith
    · have : 0 ≤ B.2 * A.2 := by
        by_contra hc; nlinarith
      linarith

end

/-- **The left sector test for a horizontal direction** as a Boolean function of sign bits. -/
theorem sideCcw_horiz_iff (B A : Point) (hs : s = 1 ∨ s = -1) :
    sideCcw B ((s, 0)) A ↔
      SecProp (s = 1) (0 < sideCross B A) (sideCross B A = 0) (0 < B.2) (B.2 < 0) (0 < B.1)
        (B.1 < 0) (0 < A.2) (A.2 < 0) (0 < A.1) (A.1 < 0) := by
  unfold sideCcw SecProp
  rw [show sideCross B A < 0 ↔ ¬ 0 < sideCross B A ∧ ¬ sideCross B A = 0 by
      grind, show sideCross B ((s, 0) : Point) ≠ 0 ↔ (0 < B.2 ∨ B.2 < 0) by
      grind [sideCross]]
  rcases hs with rfl | rfl
  all_goals grind [dot_neg_iff_of_cross_zero, sideCross, dot_pos_iff_of_cross_zero]


/-- **The left sector of a corner for a horizontal direction** in terms of the comparisons of
the neighbours `a`, `b` with the corner `v` and the orientation of `a, v, b`. -/
theorem sideLeftOf_horiz_iff (a v b : Point) (hs : s = 1 ∨ s = -1) :
    sideLeftOf a v b (Visibility.rayPt v s 1) ↔
      SecProp (s = 1) (0 < det a v b) (det a v b = 0) (v.2 < b.2) (b.2 < v.2) (v.1 < b.1)
        (b.1 < v.1) (v.2 < a.2) (a.2 < v.2) (v.1 < a.1) (a.1 < v.1) := by
  unfold sideLeftOf
  rw [show Visibility.rayPt v s 1 - v = ((s, 0) : Point) by
      refine Prod.ext ?_ ?_ <;> simp [Visibility.rayPt], auto sideCcw_horiz_iff, Chazelle.Chain.sideCross_corner]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_pos, sub_neg]

/-- The sector formula as a Boolean formula over bit registers `r₀ … r₁₀` (in the order of the
arguments of `SecProp`). -/
def secBF (sp oP oZ b2p b2n b1p b1n a2p a2n a1p a1n : ℕ) : BF :=
  let v := BF.var
  let bx := BF.or (.and (v sp) (v b2n)) (.and (.not (v sp)) (v b2p))
  let xa := BF.or (.and (v sp) (v a2p)) (.and (.not (v sp)) (v a2n))
  let dn := BF.or (.or (.and (v b2p) (v a2n)) (.and (v b2n) (v a2p)))
    (.or (.and (v b1p) (v a1n)) (.and (v b1n) (v a1p)))
  let dp := BF.or (.or (.and (v b2p) (v a2p)) (.and (v b2n) (v a2n)))
    (.or (.and (v b1p) (v a1p)) (.and (v b1n) (v a1n)))
  let nz := BF.or (v b2p) (v b2n)
  let dbxn := BF.or (.and (v sp) (v b1n)) (.and (.not (v sp)) (v b1p))
  .or (.or (.and (v oP) (.and bx xa)) (.and (.not (v oP)) (.and (.not (v oZ)) (.or bx xa))))
    (.or (.and (v oZ) (.and dn bx)) (.and (v oZ) (.and dp (.or nz dbxn))))

/-- The Boolean formula evaluates to the sector formula. -/
theorem secBF_eval (v : ℕ → Bool) (sp oP oZ b2p b2n b1p b1n a2p a2n a1p a1n : ℕ) :
    (secBF sp oP oZ b2p b2n b1p b1n a2p a2n a1p a1n).eval v = true ↔
      SecProp (v sp) (v oP) (v oZ) (v b2p) (v b2n) (v b1p) (v b1n) (v a2p) (v a2n) (v a1p)
        (v a1n) := by
  simp only [secBF, BF.eval, SecProp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_true]
  grind

/-- The variables of the sector formula. -/
theorem secBF_vars {p : ℕ → Prop}
    (h : ∀ r ∈ [sp, oP, oZ, b2p, b2n, b1p, b1n, a2p, a2n, a1p, a1n], p r) :
    (secBF sp oP oZ b2p b2n b1p b1n a2p a2n a1p a1n).VarsOK p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [secBF, BF.VarsOK, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, and_self]
