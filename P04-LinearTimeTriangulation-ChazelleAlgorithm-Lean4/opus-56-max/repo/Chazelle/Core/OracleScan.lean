module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleEdge

/-!
# Lemma 3.6 (WP-H), part 11: the scan of a node as the program computes it

* `wrap_iff`: only the last arc of the spine wraps around the end of the walk
  (`sk p < ek p ↔ p + 1 < A`); hence the number of scanned walk edges of an arc is computed from
  its two edge indices and its spine position (`scanLen_eq`).
* `mem_nodeScan_iff`: the scanned points of a node are those of the arcs listed by its region
  record, each at its spine position (read from the inverse of the arc-sequence table).
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)

namespace OracleQ

section Wrap

variable {M : Model} {Q : Polygon} {N : NF}

/-- **Only the last arc of the spine wraps.** -/
theorem wrap_iff (hN : M.IsNF Q N) (hGM : M.GoodModel) {p : ℕ} (hp : p < N.arcs.length) :
    sk M Q N p < ek M Q N p ↔ p + 1 < N.arcs.length := by
  set A := N.arcs.length
  by_cases hne : (N.F M Q).Nonempty
  · obtain ⟨-, -, hne'⟩ := auto arc_facts
    constructor
    · intro hlt
      by_contra hr
      -- the end of the last arc is a cut, which starts an arc: its start is not after `sk p`
      obtain ⟨-, hc, -⟩ := auto arc_facts
      obtain_U_2
      obtain ⟨r, hr'⟩ := NFLoc.seq_surj hN hj
      have_hsr
      have := sk_mono hN (show r ≤ p by omega) hp
      linarith
    · intro hr
      set_r
      grind [sideInArc]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 := auto arcs_le_one_of_empty
    obtain ⟨reg, -, -, harc⟩ := isArc_sj hN hp
    have heq : sk M Q N p = ek M Q N p := by
      rcases harc.2.2.2.2.1 with ⟨⟨c, hc, -⟩, -⟩ | ⟨-, h1'⟩
      all_goals grind
    grind

end Wrap

section Len

variable (C : Chain) (Q : Polygon) (N : NF)

/-- **The number of scanned walk edges of an arc, minus one**, as the program computes it. -/
def scanLenR (n A p : ℕ) : ℕ :=
  (if p + 1 < A then (N.arc (sj N p)).e.edge - (N.arc (sj N p)).s.edge
    else (N.arc (sj N p)).e.edge + n - (N.arc (sj N p)).s.edge) + 2

theorem scanLen_eq (hN : C.model.IsNF Q N) (hP : C.P.Simple) {p : ℕ}
    (hp : p < N.arcs.length) :
    scanLen C Q N p = scanLenR N C.model.W.n N.arcs.length p := by
  unfold scanLen scanLenR
  have hw := wrap_iff hN (auto Or.inl) hp
  grind
