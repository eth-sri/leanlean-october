module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutPiece
public import Chazelle.Core.NFLocateChain

/-!
# WP-G, part 2: run stretches of the walk of a host chain

Let `C` be a chain of a host polygon `C.P = H.poly Q` (`N` host points).  The walk vertex
`i + 6` of `chainModel C` (`i ≤ 2m`) is the chain vertex `sideIdx i = sideE m J`,
`J = (S + i) mod 2m` (`S = sideS sideBeta`), which is the host point of index
`(C.s + sideE m J) mod N`.  When this host point lies in a `run a ℓ` item at offset `t`, the walk
continues through the consecutive vertices of `Q`:

* `run_up`: for `J < m` (the tour climbs the chain), `d` more steps (`J + d ≤ m`, `t + d ≤ ℓ`,
  no wrap of `Q`-indices) visit `Q.vtx (q + d)`, `q = (a + t) mod n`;
* `run_down`: for `J ≥ m` (the tour descends), `d` steps with `J + d ≤ 2m`, `d ≤ t`, `d ≤ q`
  visit `Q.vtx (q - d)`.

For an aligned block `[x, x + w)` of such a stretch, the walk agrees with the tour of the chain of
`Q` with start `x` and `w` edges, read upward or downward (`block_up`, `block_down`); `grade_vertex`
identifies the vertices of such a chain.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)

namespace ShootCut

section Run

variable {i d r a ℓ t : ℕ}

variable (C : Chain) {Q : Polygon} {H : Host}

/-- The tour coordinate of tour position `i`. -/
noncomputable def tJ (i : ℕ) : ℕ := (C.sideS C.sideBeta + i) % (2 * C.m)

theorem tJ_lt (i : ℕ) : tJ C i < 2 * C.m := Nat.mod_lt _ C.two_m_pos

theorem tJ_add (h : tJ C i + d < 2 * C.m) : tJ C (i + d) = tJ C i + d := by
  unfold tJ at h ⊢
  rw [← Nat.add_assoc, ← Nat.mod_add_mod, Nat.mod_eq_of_lt h]

/-- The walk vertex of tour position `i` is the chain vertex `sideE m (tJ i)`. -/
theorem walk_vtx (i : ℕ) (hi : i ≤ 2 * C.m) :
    C.model.W.vtx (i + 6) = C.vertex (sideE C.m (tJ C i)) := by
  show_sideWalk
  rw [C.sideWalk_vtx_tour _ hi]
  rfl

/-- The chain index at tour position `i + d` when the tour climbs. -/
theorem sideE_up (hJ : tJ C i + d ≤ C.m) :
    sideE C.m (tJ C (i + d)) = sideE C.m (tJ C i) + d := by
  grind [tJ_add]

/-- The chain index at tour position `i + d` when the tour descends. -/
theorem sideE_down (hm : C.m ≤ tJ C i) (hJ : tJ C i + d ≤ 2 * C.m) :
    sideE C.m (tJ C (i + d)) = sideE C.m (tJ C i) - d := by
  rcases (show tJ C i + d < 2 * C.m ∨ tJ C i + d = 2 * C.m by omega) with h | h
  · grind [tJ_add]
  · have e : tJ C (i + d) = 0 := by
      rw [show tJ C (i + d) = (tJ C i + d) % (2 * C.m) by
          unfold tJ; grind, h, Nat.mod_self]
    grind

section
variable (hP : C.P = H.poly Q)
include hP

/-- **A run stretch, climbing.** -/
theorem run_up (hJ : tJ C i + d ≤ C.m) (hi : i + d ≤ 2 * C.m)
 (hr : r < H.length) (hrun : H[r] = .run a ℓ)
    (hu : (C.s + sideE C.m (tJ C i)) % C.P.n = NFLoc.preLen Q.n H r + t) (ht : t + d ≤ ℓ)
    (hq : (a + t) % Q.n + d < Q.n) :
    C.model.W.vtx (i + d + 6) = Q.vtx ((a + t) % Q.n + d) := by
  have hsucc := NFLoc.preLen_succ Q.n H hr
  have_hlen
  -- host index
  rw [show i + d + 6 = (i + d) + 6 by ring, walk_vtx C _ hi,
    NFLoc.chain_vertex_host C hP _ (by
      rw [show (C.s + sideE C.m (tJ C (i + d))) % C.P.n = NFLoc.preLen Q.n H r + (t + d) by
          rw_sideE_up
          omega, auto NFLoc.pts_getElem? Q.n H hr _ (by grind [NFLoc.itemCnt]),
        hrun, show NFLoc.preLen Q.n H r + (t + d) - NFLoc.preLen Q.n H r = t + d by omega,
        auto NFLoc.run_pts_getElem?])]
  show Q.vtx _ = _
  congr 1
  rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (show d < Q.n by omega),
    Nat.mod_eq_of_lt hq]

/-- **A run stretch, descending.** -/
theorem run_down (hm : C.m ≤ tJ C i) (hJ : tJ C i + d ≤ 2 * C.m)
    (hi : i + d ≤ 2 * C.m)
 (hr : r < H.length) (hrun : H[r] = .run a ℓ)
    (hu : (C.s + sideE C.m (tJ C i)) % C.P.n = NFLoc.preLen Q.n H r + t) (ht : t ≤ ℓ) (hdt : d ≤ t)
    (hq : d ≤ (a + t) % Q.n) (hn : 0 < Q.n) :
    C.model.W.vtx (i + d + 6) = Q.vtx ((a + t) % Q.n - d) := by
  have hN : C.P.n = (H.pts Q.n).length := by grind [Polygon.n, Host.poly]
  have hsucc := NFLoc.preLen_succ Q.n H hr
  have_hlen
  have hkd : d ≤ sideE C.m (tJ C i) := by
    grind
  rw [show i + d + 6 = (i + d) + 6 by ring, walk_vtx C _ hi,
    NFLoc.chain_vertex_host C hP _ (by
      rw [show (C.s + sideE C.m (tJ C (i + d))) % C.P.n = NFLoc.preLen Q.n H r + (t - d) by
          rw [sideE_down C hm hJ]
          have e := Nat.div_add_mod (C.s + sideE C.m (tJ C i)) C.P.n
          rw [show C.s + (sideE C.m (tJ C i) - d) =
        C.P.n * ((C.s + sideE C.m (tJ C i)) / C.P.n) + (NFLoc.preLen Q.n H r + (t - d)) by
              omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by grind [Polygon.n, Host.poly])], auto NFLoc.pts_getElem? Q.n H hr _
          (by grind [NFLoc.itemCnt]),
        hrun, show NFLoc.preLen Q.n H r + (t - d) - NFLoc.preLen Q.n H r = t - d by omega,
        auto NFLoc.run_pts_getElem?])]
  show Q.vtx _ = _
  congr 1
  have e := Nat.div_add_mod (a + t) Q.n
  rw [show a + (t - d) = Q.n * ((a + t) / Q.n) + ((a + t) % Q.n - d) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (a + t) hn; omega)]

end

end Run

/-! ## Chains of `Q` -/

/-- **The vertices of a chain of `Q`** without wrap: `Q.vtx (x + d)`. -/
theorem grade_vertex {Q : Polygon} {Cα : Chain} (hP : Cα.P = Q) (hx : Cα.s + Cα.m < Q.n) {d : ℕ}
    (hd : d ≤ Cα.m) : Cα.vertex d = Q.vtx (Cα.s + d) := by
  unfold Chain.vertex Chain.edgeIdx
  subst hP
  rwd [Nat.mod_eq_of_lt]
