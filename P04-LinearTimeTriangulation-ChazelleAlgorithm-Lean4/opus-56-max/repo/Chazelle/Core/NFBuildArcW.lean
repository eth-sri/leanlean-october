module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildGlue
public import Chazelle.Core.NFBuildWtRam
public import Chazelle.Core.NFBuildEvCmp

/-!
# WP-C (BuildNF), RAM part 7: the weight of an arc record by the machine formula

`arcW_eq`: for a gap start `m` of the sorted codes (`K > 0`), the weight of its arc record is
`wtF lo hi ea eb pz lt`, with the edges `ea`, `eb` of its two ends, the parameter bit `pz` of its
end and `lt = 1` iff the gap does not wrap (`m + 1 < 2K`).
-/

namespace Chazelle.Core.BuildNF

@[expose] public section

open List
open BuildRam (wtF)

variable {N m lo hi pz : ℕ}

variable {M : Model} {P : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-- The codes of a permutation of `range N` are below `N`. -/
theorem getD_lt_of_perm (hp : E.Perm (range N)) (hm : m < E.length) :
    E.getD m 0 < N := by
  exact auto mem_range.1

section
variable (h : Input M P.sheared L E) (hm : m < E.length)
include h hm

/-- The key of the first sorted code is at most the key of any later one. -/
theorem Input.key_first_le :
    M.key P.sheared (wposOf L (E.getD 0 0)) ≤ M.key P.sheared (wposOf L (E.getD m 0)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · grind
  rwd [h.key_s, h.key_s hm, BuildSort.kap_eq (by grind [evs]),
    BuildSort.kap_eq (by grind [evs])]
  exact BuildSort.key_le_of_evLe (auto List.pairwise_iff_getElem.1 h.sorted 0 m)

/-- **The weight of an arc record** by the machine formula. -/
theorem Input.arcW_eq
    (hgap : m ∈ M.gapStarts P.sheared L E)
    (hc : ∀ p, p < M.W.n → (M.counted p ↔ lo ≤ p ∧ p < hi)) (hhi : hi ≤ M.W.n)
    (hpz : pz = 1 ↔ M.counted (wposOf L (E.getD ((m + 1) % E.length) 0)).edge ∧
      M.param P.sheared (wposOf L (E.getD ((m + 1) % E.length) 0)) ≠ 0) (hpz1 : pz ≤ 1) :
    arcW M P.sheared (arcRec M P.sheared L E m) =
      wtF lo hi (wposOf L (E.getD m 0)).edge (wposOf L (E.getD ((m + 1) % E.length) 0)).edge pz
        (if m + 1 < E.length then 1 else 0) := by
  have hlen := h.length_E
  have ps := BuildRam.properPos_ev h.valid (getD_lt_of_perm h.perm hm)
  have pe := BuildRam.properPos_ev h.valid (c := E.getD ((m + 1) % E.length) 0) (getD_lt_of_perm h.perm (auto Nat.mod_lt))
  unfold arcW arcRec
  rw [M.arcWt_key hc hhi P.sheared ⟨ps.1, ps.2.1⟩ ⟨pe.1, pe.2.1⟩]
  refine BuildRam.arcWtNat_eq_wtF (hc _ (BuildRam.edge_lt h.valid (getD_lt_of_perm h.perm (auto Nat.mod_lt)))) hpz hpz1 ?_
  change _ ↔ M.key P.sheared _ < M.key P.sheared _
  by_cases hw : m + 1 < E.length
  · rw [ite_eq_left hw, Nat.mod_eq_of_lt hw]
    have := (h.gap_iff hm).1 hgap
    grind
  · rw [ite_eq_right hw, show (m + 1) % E.length = 0 by
      rw [show m + 1 = E.length by omega, Nat.mod_self]]
    grind [key_first_le]
