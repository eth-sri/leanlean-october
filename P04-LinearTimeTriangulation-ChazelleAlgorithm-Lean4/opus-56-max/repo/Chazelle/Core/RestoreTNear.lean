module

public import Chazelle.Auto
public import Chazelle.Core.RestoreTHoleMath
public import Chazelle.Core.ShotListMath

/-!
# WP-E, the candidate test: the holes are near the candidate

The shot of the candidate test cuts the arcs of the region by the holes of the candidate (the walk
edges through the candidate point, as closed key intervals of walk vertices).  For the exit point
of the ray to survive the cut, every walk point with a key in a hole must lie on a walk edge
through the candidate (`Near`): then `RestoreHoles.no_common_edge` rules it out.

* `edge_keys`: a position whose key lies in the closed key interval `[e, e + 1]` of the walk edge
  `e` is a point of that edge.
* `vtx_keys_split`: the key interval of a vertex hole is the union of those of its two edges.
* `near_eHole`, `near_vHole`: edge holes and vertex holes are near the points of their edges.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc sidePt_zero)
open ShotList

variable {p e n q : ℕ} {τ k : ℝ} {z : Point}

/-- **The holes are near `z`**: every walk point with a key in a closed hole lies on a walk edge
through `z`. -/
def Near (M : Model) (Q : Polygon) (hs : List (WPos × WPos)) (z : Point) : Prop :=
  ∀ g ∈ hs, ∀ p, ∀ τ, p < M.W.n → 0 ≤ τ → τ ≤ 1 →
    CIn (M.key Q g.1) (M.key Q g.2) (p + τ) →
    ∃ p', p' < M.W.n ∧ (∃ t₁, 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ M.W.sidePt p' t₁ = z) ∧
      ∃ t₂, 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ M.W.sidePt p' t₂ = M.W.sidePt p τ

theorem sidePt_one' (W : Polygon) (p : ℕ) : W.sidePt p 1 = W.vtx ((p + 1) % W.n) := by
  grind [Polygon.sidePt]

section
variable (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
include h0 h1

/-- A key equal to a natural `e` at a position `(p, τ)`: the position is `(e, 0)` or `(e - 1, 1)`. -/
theorem key_eq_nat (h : p + τ = e) :
    (p = e ∧ τ = 0) ∨ (p + 1 = e ∧ τ = 1) := by
  rcases h1.lt_or_eq with h1 | h1
  · left
    have b1 : p ≤ e := by exact_mod_cast (show (p : ℝ) ≤ e by linarith)
    have b2 : e < p + 1 := by exact_mod_cast (show (e : ℝ) < p + 1 by linarith)
    grind
  · right
    subst h1
    have : ((p + 1 : ℕ) : ℝ) = e := by grind
    exact ⟨by exact_mod_cast this, rfl⟩

/-- A key strictly between `e` and `e + 1` at a position `(p, τ)`: the position is on edge `e`. -/
theorem key_between (ha : e < p + τ)
    (hb : p + τ < e + 1) : p = e := by
  have b1 : p < e + 1 := by exact_mod_cast (show (p : ℝ) < e + 1 by linarith)
  have b2 : e < p + 1 := by exact_mod_cast (show (e : ℝ) < p + 1 by linarith)
  omega

end

/-- **Positions with keys in the closed key interval of a walk edge** are points of the edge. -/
theorem edge_keys (W : Polygon) (he : e < W.n) (hp : p < W.n)
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hk : CIn e (((e + 1) % W.n : ℕ)) (p + τ)) :
    ∃ t₂, 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ W.sidePt e t₂ = W.sidePt p τ := by
  -- the start vertex of the edge
  have at_e : p + τ = e → ∃ t₂ : ℝ, 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ W.sidePt e t₂ = W.sidePt p τ := by
    intro h
    rcases auto key_eq_nat with ⟨rfl, rfl⟩ | ⟨hpe, rfl⟩
    · grind
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rwd [sidePt_zero, sidePt_one', ← hpe, Nat.mod_eq_of_lt]
  -- the end vertex of the edge
  have at_f : p + τ = (((e + 1) % W.n : ℕ)) →
      ∃ t₂ : ℝ, 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ W.sidePt e t₂ = W.sidePt p τ := by
    intro h
    refine ⟨1, zero_le_one, le_rfl, ?_⟩
    rw [sidePt_one']
    rcases auto key_eq_nat with ⟨hpe, rfl⟩ | ⟨hpe, rfl⟩
    · grind [Polygon.sidePt]
    · -- `p + 1 = (e + 1) % n`: then `p = e` (the edge itself, at its end)
      rw [sidePt_one', hpe, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  rcases hk with hin | h | h
  · unfold sideInArc at hin
    rcases Nat.lt_or_ge (e + 1) W.n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hin
      grind [key_between]
    · rw [show e + 1 = W.n by omega, Nat.mod_self] at hin
      push_cast at hin
      rw [auto ite_eq_right] at hin
      rcases hin with hin | hin
      · have hpe : p = e := by
          have b1 : e < p + 1 := by exact_mod_cast (show (e : ℝ) < p + 1 by linarith)
          omega
        grind
      grind
  all_goals grind

theorem prevV_succ (hn : 2 ≤ n) (hq : q < n) : (prevV n q + 1) % n = q := by
  unfold prevV
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · rw [show (0 + n - 1) % n = n - 1 by
        rw [show 0 + n - 1 = n - 1 by omega]; exact auto Nat.mod_eq_of_lt, show n - 1 + 1 = n by omega, Nat.mod_self]
  · rw [show (q + n - 1) % n = q - 1 by
        rwd [show q + n - 1 = (q - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt], show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt hq]

/-- **The key interval of a vertex hole** is the union of those of its two walk edges. -/
theorem vtx_keys_split (hn : 3 ≤ n) (hq : q < n)
    (h : CIn ((prevV n q)) (((q + 1) % n : ℕ)) k) :
    CIn ((prevV n q)) (((prevV n q + 1) % n : ℕ)) k ∨
      CIn q (((q + 1) % n : ℕ)) k := by
  have hpq := prevV_succ (by omega) hq
  grind [sideInArc, CIn]

section
variable (M : Model) (Q : Polygon)

/-- **An edge hole is near the points of its edge.** -/
theorem near_eHole (he : e < M.W.n)
    (hz : ∃ t₁, 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ M.W.sidePt e t₁ = z) (hp : p < M.W.n)
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hk : CIn (M.key Q (eHole M.W.n e).1) (M.key Q (eHole M.W.n e).2) (p + τ)) :
    ∃ p', p' < M.W.n ∧ (∃ t₁, 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ M.W.sidePt p' t₁ = z) ∧
      ∃ t₂, 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ M.W.sidePt p' t₂ = M.W.sidePt p τ := by
  simp only [eHole, key_hole] at hk
  grind [edge_keys]

/-- **A vertex hole is near its vertex.** -/
theorem near_vHole (hn : 3 ≤ M.W.n) (hq : q < M.W.n)
 (hz : M.W.vtx q = z) (hp : p < M.W.n) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hk : CIn (M.key Q (vHole M.W.n q).1) (M.key Q (vHole M.W.n q).2) (p + τ)) :
    ∃ p', p' < M.W.n ∧ (∃ t₁, 0 ≤ t₁ ∧ t₁ ≤ 1 ∧ M.W.sidePt p' t₁ = z) ∧
      ∃ t₂, 0 ≤ t₂ ∧ t₂ ≤ 1 ∧ M.W.sidePt p' t₂ = M.W.sidePt p τ := by
  simp only [vHole, key_hole] at hk
  have hpv : prevV M.W.n q < M.W.n := by exact auto Nat.mod_lt
  have hpq := prevV_succ (by omega) hq
  rcases auto vtx_keys_split hn hq hk with h | h
  · refine ⟨prevV M.W.n q, hpv, ⟨1, zero_le_one, le_rfl, ?_⟩, auto edge_keys M.W⟩
    grind [sidePt_one']
  · exact ⟨q, hq, ⟨0, le_rfl, zero_le_one, by grind [Polygon.sidePt]⟩, auto edge_keys M.W⟩
