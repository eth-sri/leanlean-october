module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutPiece

/-!
# WP-G, part 4: tiling a subarc by pieces

The ray-shooter decomposes its subarc into the pieces of the arc-cutter and combines their first
hits; this needs the point set of the subarc to be the union of the point sets of the pieces.
Keys live on the cycle `[0, n)` (`n` walk edges); an **unwrapped** key interval `[A, B]` (reals,
`B - A ≤ n`) describes the walk points with a key congruent to a point of `[A, B]` modulo `n`
(`wset`).

* `arcSet_eq_wset`: the point set of the closed cyclic key interval from `a` to `b` is
  `wset a b` (if `a < b`) or `wset a (b + n)` (if `b ≤ a`, including the whole walk for `a = b`);
* `wset_union`: consecutive unwrapped intervals add up;
* `wset_shift`: shifting by a multiple of `n` changes nothing;
* `arcSet_step`: a piece from key `k` (unwrapped to `K ≡ k`) to key `k'` covers `wset K K'` for
  the unwrapped end `K' = K + len k k'`;
* `unwrap_final`: an unwrapped end congruent to `b`, after `a` and not beyond `B`, is `B`.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open Chazelle.Geometry (lerp)

namespace ShootCut

variable {A B C n y X a b k k' : ℝ}

variable (M : Model)

/-- The walk points with a key congruent modulo `n` to a point of `[A, B]`. -/
def wset (A B : ℝ) : Set Point :=
  {x | ∃ p, ∃ t, p < M.W.n ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (∃ X, A ≤ X ∧ X ≤ B ∧ ∃ j : ℤ, p + t = X + j * M.W.n) ∧
      x = lerp (M.wa p) (M.wb p) t}

theorem wset_union (hAB : A ≤ B) (hBC : B ≤ C) :
    wset M A B ∪ wset M B C = wset M A C := by
  ext x
  grind [wset]

theorem wset_shift (A B : ℝ) (i : ℤ) :
    wset M (A + i * M.W.n) (B + i * M.W.n) = wset M A B := by
  ext x
  constructor
  · rintro_p
    refine ⟨p, t, hp, h0, h1, ⟨X - i * M.W.n, by linarith, by linarith, j + i, ?_⟩, rfl⟩
    grind
  · rintro_p
    refine ⟨p, t, hp, h0, h1, ⟨X + i * M.W.n, by linarith, by linarith, j - i, ?_⟩, rfl⟩
    grind

/-- The last walk edge ends where the first begins. -/
theorem wb_last (hn : 0 < M.W.n) : M.wb (M.W.n - 1) = M.wa 0 := by
  unfold Model.wb Model.wa
  rw [Nat.sub_add_cancel hn, Nat.mod_self]

/-- The integer `j` of a key `y ∈ [0, n]` congruent to `X ∈ [0, 2n)`. -/
theorem int_range {j : ℤ} (hn : 0 < n) (hy0 : 0 ≤ y) (hy1 : y ≤ n)
    (hX0 : 0 ≤ X) (hX1 : X < 2 * n) (hj : y = X + j * n) :
    j = -1 ∨ j = 0 ∨ j = 1 := by
  have h3 : j > -2 := by exact_mod_cast (show (j : ℝ) > -2 by
                             by_contra h; nlinarith)
  have h4 : j ≤ 1 := by exact_mod_cast (show (j : ℝ) ≤ 1 by
                            by_contra h; nlinarith)
  omega

set_option hygiene false

local macro "refine_p" : tactic => `(tactic| (
    refine ⟨p, t, hp, h0, h1, ?_, rfl⟩))

/-- **The point set of a closed cyclic key interval** as an unwrapped interval. -/
theorem arcSet_eq_wset (ha : 0 ≤ a) (han : a < M.W.n) (hb : 0 ≤ b) (hbn : b < M.W.n) :
    M.arcSet a b = wset M a (if a < b then b else b + M.W.n) := by
  have hn : (0 : ℝ) < M.W.n := by linarith
  ext x
  constructor
  · rintro ⟨p, t, hp, h0, h1, hc, rfl⟩
    have_hpn
    refine_p
    split_ifs with hab
    · refine ⟨p + t, ?_, ?_, 0, by simp⟩
      all_goals grind [sideInArc]
    · have hy : a ≤ p + t ∨ p + t ≤ b := by
        grind [sideInArc]
      rcases hy with hy | hy
      · exact ⟨p + t, hy, by linarith, 0, by simp⟩
      · exact ⟨p + t + M.W.n, by grind, by linarith, -1,
          by grind⟩
  · rintro_p
    have_hpn
    rcases auto int_range hn (by positivity) (by linarith) (by linarith) _ hj with rfl | rfl | rfl
    · -- `j = -1`: `y = X - n`
      split_ifs at hX2 with hab
      · grind
      · refine_p
        grind [sideInArc]
    · -- `j = 0`: `y = X`
      refine_p
      grind [sideInArc]
    · -- `j = 1`: `y = X + n`, so `X = 0 = a` and `y = n`: the alias
      have hX0 : X = 0 := by grind
      rw [(show p + t = M.W.n → lerp (M.wa p) (M.wb p) t = lerp (M.wa 0) (M.wb 0) 0 by
          intro he
          have ht1 : t = 1 := by
            grind
          have hp1 : p = M.W.n - 1 := by
            have : (p : ℝ) = M.W.n - 1 := by linarith
            have : ((p + 1 : ℕ) : ℝ) = M.W.n := by grind
            have := (Nat.cast_inj).1 this
            omega
          grind [wb_last]) (by grind)]
      refine ⟨0, 0, by exact_mod_cast hn, le_rfl, zero_le_one, by grind, rfl⟩

/-- The unwrapped length of the piece from key `k` to key `k'`. -/
noncomputable def len (n k k' : ℝ) : ℝ := if k < k' then k' - k else k' - k + n

/-- **One piece** (keys `k`, `k'` on the cycle, `k` unwrapped to `K = k + i n`). -/
theorem arcSet_step (hk : 0 ≤ k) (hkn : k < M.W.n) (hk' : 0 ≤ k') (hk'n : k' < M.W.n)
    (i : ℤ) :
    M.arcSet k k' = wset M (k + i * M.W.n) (k + i * M.W.n + len M.W.n k k') := by
  rw [auto arcSet_eq_wset M, show k + i * M.W.n + len M.W.n k k' =
    (if k < k' then k' else k' + M.W.n) + i * M.W.n by grind [len],
    wset_shift]

theorem len_pos (n k k' : ℝ) (hk : k < n) (hk' : 0 ≤ k') : 0 < len n k k' := by
  grind [len]

theorem len_le (n k k' : ℝ) (hk : 0 ≤ k) (hk' : k' < n) : len n k k' ≤ n := by
  grind [len]

/-! ## Lists of pieces -/
