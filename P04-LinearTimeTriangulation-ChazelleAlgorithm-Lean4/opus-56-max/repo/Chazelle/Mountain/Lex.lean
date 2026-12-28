module

public import Chazelle.Auto
public import Chazelle.Spec
public import Mathlib.Tactic.Linarith

/-!
# The `(y, x)`-lexicographic order on points

Shared by the monotone-mountain algorithm (`Chazelle.Mountain.Stack`) and the trapezoid
diagonal construction (`Chazelle.Mountain.TrapDiagonal`).  Ties in height are broken by the
abscissa; this is the symbolic-perturbation-free order used throughout Phase 5.
-/

@[expose] public section

namespace Chazelle.Mountain

open Chazelle

variable {p q r : Point}

/-- Strict `(y, x)`-lexicographic order: smaller height, or equal height and smaller abscissa. -/
def ylexLT (p q : Point) : Prop := p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1)

/-- Non-strict `(y, x)`-lexicographic order. -/
def ylexLE (p q : Point) : Prop := p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)

theorem ylexLE_refl (p : Point) : ylexLE p p := auto Or.inr

theorem ylexLE_of_ylexLT (h : ylexLT p q) : ylexLE p q := by
  grind [ylexLT, ylexLE]

theorem ylexLT_trans (h₁ : ylexLT p q) (h₂ : ylexLT q r) : ylexLT p r := by
  grind [ylexLT]

/-- `ylexLT` is asymmetric with respect to `ylexLE`. -/
theorem not_ylexLE_of_ylexLT (h : ylexLT p q) : ¬ ylexLE q p := by
  grind [ylexLT, ylexLE]

theorem ylexLT_irrefl (p : Point) : ¬ ylexLT p p := by
  grind [ylexLT]

theorem ylexLT_asymm (h : ylexLT p q) : ¬ ylexLT q p := by
  grind [ylexLT]

/-- `ylexLT` is a strict total order. -/
theorem ylexLT_trichotomy (p q : Point) : ylexLT p q ∨ p = q ∨ ylexLT q p := by
  grind [ylexLT]

theorem ylexLT_of_snd_lt (h : p.2 < q.2) : ylexLT p q := Or.inl h
