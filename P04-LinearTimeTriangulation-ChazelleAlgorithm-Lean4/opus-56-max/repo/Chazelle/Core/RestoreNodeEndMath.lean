module

public import Chazelle.Auto
public import Chazelle.Core.RestoreNodeArr

/-!
# WP-E, the search: the position of a node chord end in the host walk

For the end `(p, h)` of a node chord in the piece chain's walk (parameter `t`), at offset
`d = p - g'` of the stretch: it is strictly inside the stretch iff its rotated key
`off nα g' (p + t)` is in `(0, L)` (`inE_iff`); its host position `((g + d) mod n, h)` has the same
point and parameter (`endM_param`, `endM_pos`), hence host offset `d + t`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)
open WalkEmbed (off off_nonneg off_key off_key' dOf dOf_lt add_dOf)

variable {p d : ℕ} {t : ℝ} {Q : Polygon}

variable {M : Model} {Cα : Chain} {g g' L : ℕ}

/-- **An end is strictly inside the stretch** iff its rotated key is in `(0, L)`. -/
theorem inE_iff (hS : Stretch M Cα g g' L) (hp : p < Cα.model.W.n)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (g' ≤ p ∧ p < g' + L ∧ (g' < p ∨ 0 < t)) ↔
      (0 < off Cα.model.W.n g' (p + t) ∧ off Cα.model.W.n g' (p + t) < L) := by
  have hnα := Stretch.nα Cα
  rw [auto off_key' (by rw [hnα]; have := hS.hgL; omega)]
  unfold dOf
  have hgL := hS.hgL
  by_cases hge : g' ≤ p
  · rw [show (p + Cα.model.W.n - g') % Cα.model.W.n = p - g' by
        rwd [show p + Cα.model.W.n - g' = (p - g') + Cα.model.W.n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt]]
    have hc : ((p - g' : ℕ)) = (p : ℝ) - g' := by push_cast [Nat.cast_sub hge]; ring
    constructor
    · rintro ⟨-, h2, h3⟩
      refine ⟨?_, ?_⟩
      · rcases h3 with h3 | h3
        · have : 1 ≤ ((p - g' : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith
        grind
      · have : ((p - g' : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (by omega)
        linarith
    · rintro ⟨h1, h2⟩
      refine ⟨hge, ?_, ?_⟩
      · by_contra hc'
        have : L ≤ ((p - g' : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith
      grind
  · push Not at hge
    rwd [Nat.mod_eq_of_lt]
    constructor
    · omega
    · rintro ⟨-, h2⟩
      exfalso
      have : L ≤ ((p + Cα.model.W.n - g' : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      linarith

/-- The parameter of a vertex position is `0`. -/
theorem key_vtx (M : Model) (Q : Polygon) (p : ℕ) : M.key Q ⟨p, 0⟩ = p := by
  grind [Model.key, Model.param]

/-- The comparison of `(p, 0)` and `(p, h)` tells whether the parameter is positive. -/
theorem key_pz (M : Model) (Q : Polygon) (p h : ℕ) :
    M.key Q ⟨p, 0⟩ < M.key Q ⟨p, h⟩ ↔ 0 < M.param Q ⟨p, h⟩ := by
  grind [Model.key, Model.param]

section
variable (hS : Stretch M Cα g g' L) (hd : d < L)
include hS hd

/-- **The host position of an end** has the parameter of the end. -/
theorem endM_param (h : ℕ) :
    M.param Q ⟨(g + d) % M.W.n, h⟩ = Cα.model.param Q ⟨g' + d, h⟩ := by
  rw [param_agree hS.hA hd h, hS.mod' hd.le]

theorem endM_pos (h : ℕ) :
    M.pos Q ⟨(g + d) % M.W.n, h⟩ = Cα.model.pos Q ⟨g' + d, h⟩ := by
  rw [pos_agree hS.hA hd h, hS.mod' hd.le]

/-- **The host offset of an end** is its rotated key. -/
theorem endM_off (ht0 : 0 ≤ t)
    (ht1 : t < 1) : off M.W.n g (((g + d) % M.W.n : ℕ) + t) = d + t :=
  off_key hS.hg (by have := hS.hLn; omega) ht0 ht1

theorem endα_off (ht0 : 0 ≤ t)
    (ht1 : t < 1) : off Cα.model.W.n g' (((g' + d : ℕ)) + t) = d + t := by
  grind [off]
