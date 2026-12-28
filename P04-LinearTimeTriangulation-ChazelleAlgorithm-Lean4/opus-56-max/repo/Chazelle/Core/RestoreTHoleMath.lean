module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTArcs
public import Chazelle.Core.SweepPrimArr

/-!
# WP-E, the candidate test on the RAM: the positions of the origin (the holes)

The shot wrapper must not shoot at a piece containing the origin `z`, so the test removes the
walk edges through every position of `z` ("holes": open key intervals between walk vertices).
This file lists the positions:

* a point inside an open edge of the chain of a chain model is at the tour edge `i` and at its
  twin `tourTwin C i` (`chain_open_positions`);
* a chain vertex `k` is at the tour vertices `candIdx k`, `candIdx (2m - k)` and, for the top,
  `2m` (`SweepPrim.vertex_positions`, `SweepPrim.cand_complete`);
* a point of the interior model is at a single position (`FactsInterior.pos_unique`);

and the hole vocabulary: the edge hole `eHole` of a walk edge and the vertex hole `vHole` of a
walk vertex, which contain the keys of the positions.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)
open Chazelle.Geometry (lerp)
open SweepPrim

/-! ## Tour indices -/

variable {m S a b i p' k n p q e : ℕ} {t t' τ : ℝ} {M : Model} {hs : List (WPos × WPos)}

section
variable (hS : S ≤ 2 * m) (ha : a < 2 * m)
include hS ha

theorem tour_mod :
    (S + a) % (2 * m) = if S + a < 2 * m then S + a else S + a - 2 * m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

/-- The tour position determines the tour step. -/
theorem tour_inj (hb : b < 2 * m)
    (h : (S + a) % (2 * m) = (S + b) % (2 * m)) : a = b := by
  rw [tour_mod hS ha, tour_mod hS hb] at h
  grind

end

/-! ## Positions in a chain model -/

variable {C : Chain}

/-- **The positions of a point inside an open chain edge** are the tour edge and its twin. -/
theorem chain_open_positions (hP : C.P.Simple) (hi : i < 2 * C.m) (ht : 0 < t)
    (ht1 : t < 1) (hp' : p' < C.model.W.n) (ht' : 0 ≤ t')
    (ht1' : t' < 1)
    (heq : C.model.W.sidePt p' t' = C.model.W.sidePt (i + 6) t) :
    0 < t' ∧ (p' = i + 6 ∨ p' = tourTwin C i + 6) := by
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl] at heq hp'
  have hm := C.one_le
  have hS := C.sideS_lt C.sideBeta
  obtain ⟨k, hk, s, hs, hz, hcov⟩ := C.sideTour_open C.sideBeta hi ⟨ht, ht1⟩
  rcases C.sideWalk_pos_cases C.sideBeta hp' ht' with hbox | ⟨i', hi', rfl, hit'⟩
  · exact absurd (heq ▸ (auto C.sideWalk_tour_pt_mem C.sideBeta hi.le _ ht.le)) (auto C.sideWalk_box_pt C.sideBeta).1
  -- a tour position
  rcases ht'.lt_or_eq with ht'0 | ht'0
  swap
  · exfalso
    subst ht'0
    rw [Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_tour _ hi', hz] at heq
    exact C.sideOpen_ne_vertex hP hs heq.symm
  have hi'2 : i' < 2 * C.m := by
    grind
  obtain ⟨k', hk', s', hs', hz', hcov'⟩ := C.sideTour_open C.sideBeta hi'2 ⟨ht'0, ht1'⟩
  -- the same chain edge
  have hkk : k' = k := by
    by_contra hne
    have e1 : ∀ q : ℕ, C.vertex (q + 1) = C.P.vtx ((C.edgeIdx q + 1) % C.P.n) := fun q => by
      unfold Chain.vertex; rw [C.edgeIdx_succ]
    have hmem : lerp (C.vertex k) (C.vertex (k + 1)) s ∈ C.P.edge (C.edgeIdx k) := by
      rw [e1]; exact Geometry.lerp_mem_segment _ _ hs.1.le hs.2.le
    have := Jordan.simple_openEdge_not_mem_other hP (C.edgeIdx_lt k') hs' (C.edgeIdx_lt k)
      (Ne.symm fun h =>
        hne (auto C.sideEdgeIdx_inj))
    grind [Chain.vertex]
  subst hkk
  -- the tour positions of the chain edge
  rw [C.sideIdx_eq, C.sideIdx_succ] at hcov hcov'
  have hj := Nat.mod_lt (C.sideS C.sideBeta + i) (show 0 < 2 * C.m by omega)
  refine ⟨ht'0, ?_⟩
  by_cases hsame : (C.sideS C.sideBeta + i') % (2 * C.m) = (C.sideS C.sideBeta + i) % (2 * C.m)
  · grind [tour_inj]
  · right
    obtain ⟨h1, h2⟩ := auto candIdx_mod (j := 2 * C.m - 1 - (C.sideS C.sideBeta + i) %
      (2 * C.m)) hS
    rw [← show tourTwin C i = candIdx C.m (C.sideS C.sideBeta)
        (2 * C.m - 1 - (C.sideS C.sideBeta + i) % (2 * C.m)) from rfl] at h1 h2
    rw [auto tour_inj hS hi'2 h2]

/-- **The positions of a chain vertex** are the candidates of its index (and the last tour vertex
for the top). -/
theorem chain_vertex_positions (hP : C.P.Simple) (hk : k ≤ C.m)
    (hp' : p' < C.model.W.n) (ht' : 0 ≤ t') (ht1' : t' < 1)
    (heq : C.model.W.sidePt p' t' = C.vertex k) :
    t' = 0 ∧ (p' = candIdx C.m (C.sideS C.sideBeta) k + 6 ∨
      p' = candIdx C.m (C.sideS C.sideBeta) (2 * C.m - k) + 6 ∨
      (p' = 2 * C.m + 6 ∧ k = C.topIdx)) := by
  obtain ⟨h0, i, hi, rfl, hik⟩ := auto vertex_positions C
  refine ⟨h0, ?_⟩
  rcases cand_complete C C.sideBeta hi hik with h | h | h
  · omega
  · omega
  · right; right; refine ⟨by omega, ?_⟩
    rw [← hik, h, C.sideIdx_two_m]

/-! ## Holes -/

/-- The walk vertex before `q`. -/
def prevV (n q : ℕ) : ℕ := (q + n - 1) % n

attribute [grind =] prevV

/-- The hole of the walk edge `p`: the open key interval `(p, p + 1)`. -/
def eHole (n p : ℕ) : WPos × WPos := (⟨p, 0⟩, ⟨(p + 1) % n, 0⟩)

/-- The hole of the walk vertex `q`: the open key interval `(q - 1, q + 1)`. -/
def vHole (n q : ℕ) : WPos × WPos := (⟨prevV n q, 0⟩, ⟨(q + 1) % n, 0⟩)

/-- The key of a hole vertex. -/
theorem key_hole (M : Model) (Q : Polygon) (v : ℕ) : M.key Q ⟨v, 0⟩ = v := key_vtx' M Q v

/-- **An edge hole contains the keys of the open edge.** -/
theorem eHole_mem (hp : p < n) (ht : 0 < t) (ht1 : t < 1) :
    sideInArc p (((p + 1) % n : ℕ)) (p + t) := by
  unfold sideInArc
  rcases Nat.lt_or_ge (p + 1) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    grind
  · rw_p
    grind

/-- **A vertex hole contains the key of the vertex.** -/
theorem vHole_mem (hn : 3 ≤ n) (hq : q < n) :
    sideInArc ((prevV n q)) (((q + 1) % n : ℕ)) (q + 0) := by
  rw [add_zero]
  unfold sideInArc prevV
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0
    rwd [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt]
    push_cast
    rw [ite_eq_right (by norm_num; omega)]
    grind
  · rwd [show q + n - 1 = (q - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]
    rcases Nat.lt_or_ge (q + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h, ite_eq_left (by exact_mod_cast (by omega))]
      constructor <;> exact_mod_cast (by omega)
    · rw [show q + 1 = n by omega, Nat.mod_self, auto ite_eq_right]
      left; exact_mod_cast (by omega)

/-- A key `0` inside an interval with ends below `n` means the key `n` is inside it too. -/
theorem sideInArc_zero_n {a b : ℝ} (ha0 : 0 ≤ a) (ha : a < n) (h : sideInArc a b ((0 : ℕ) + 0)) :
    sideInArc a b n := by
  grind [sideInArc]

/-! ## Covering the positions of the origin -/

/-- **The holes cover the origin**: every position of `z` has its key in an open hole. -/
def Cover (M : Model) (Q : Polygon) (hs : List (WPos × WPos)) (z : Point) : Prop :=
  ∀ p, ∀ t, p < M.W.n → 0 ≤ t → t < 1 → M.W.sidePt p t = z →
    ∃ g ∈ hs, sideInArc (M.key Q g.1) (M.key Q g.2) (p + t)

/-- **Covering the origin avoids it** (`ShotList.Avoid`), for holes between walk vertices. -/
theorem avoid_of_cover {Q : Polygon} {z : Point}
    (hc : Cover M Q hs z) (hv : ∀ g ∈ hs, g.1.hgt = 0 ∧ g.1.edge < M.W.n)
    (m : ℕ → ℕ) (A K : ℕ) : ShotList.Avoid M Q m A K hs z := by
  intro p t hp ht0 ht1 hz j hj _
  rcases ht1.lt_or_eq with ht1 | ht1
  · exact auto hc p t
  · subst ht1
    obtain ⟨g, hg, hin⟩ := hc _ 0 (auto Nat.mod_lt) le_rfl one_pos (show M.W.sidePt ((p + 1) % M.W.n) 0 = z by
        grind [Polygon.sidePt, Model.wb])
    refine ⟨g, hg, ?_⟩
    rcases Nat.lt_or_ge (p + 1) M.W.n with h | h
    · rw [Nat.mod_eq_of_lt h] at hin; grind
    · rw [show p + 1 = M.W.n by omega, Nat.mod_self] at hin
      obtain ⟨g1, g1e⟩ := hv g hg
      have hk : M.key Q g.1 = g.1.edge := by
        obtain ⟨⟨e, h⟩, _⟩ := g; simp only at g1 ⊢; subst g1; exact key_vtx' M Q e
      rw [show (p + 1) = ((M.W.n : ℕ) : ℝ) by exact_mod_cast (by omega)]
      exact auto sideInArc_zero_n _
        (by rw [hk]; exact_mod_cast g1e)

/-- **The chain vertex holes.** -/
theorem cover_chain_vertex (hP : C.P.Simple) (hk : k ≤ C.m)
    (h1 : vHole C.model.W.n (candIdx C.m (C.sideS C.sideBeta) k + 6) ∈ hs)
    (h2 : vHole C.model.W.n (candIdx C.m (C.sideS C.sideBeta) (2 * C.m - k) + 6) ∈ hs)
    (h3 : k = C.topIdx → vHole C.model.W.n (2 * C.m + 6) ∈ hs) (Q : Polygon) :
    Cover C.model Q hs (C.vertex k) := by
  intro p t hp ht0 ht1 hz
  obtain ⟨rfl, hpc⟩ := auto chain_vertex_positions
  have mem : ∀ q, q < C.model.W.n → vHole C.model.W.n q ∈ hs → p = q →
      ∃ g ∈ hs, sideInArc (C.model.key Q g.1) (C.model.key Q g.2)
        (p + 0) := by grind [vHole, key_hole, vHole_mem]
  grind

/-- **The chain edge holes.** -/
theorem cover_chain_edge (hP : C.P.Simple) (hi : i < 2 * C.m) (hτ : 0 < τ)
    (hτ1 : τ < 1)
    (h1 : eHole C.model.W.n (i + 6) ∈ hs)
    (h2 : eHole C.model.W.n (tourTwin C i + 6) ∈ hs) (Q : Polygon) :
    Cover C.model Q hs (C.model.W.sidePt (i + 6) τ) := by
  intro p t hp ht0 ht1 hz
  obtain ⟨htp⟩ := auto chain_open_positions
  have mem : ∀ q, vHole C.model.W.n q = vHole C.model.W.n q →
      eHole C.model.W.n q ∈ hs → p = q →
      ∃ g ∈ hs, sideInArc (C.model.key Q g.1) (C.model.key Q g.2)
        (p + t) := by grind [eHole, key_hole, eHole_mem]
  grind

/-- **The interior holes**: the origin has a single position. -/
theorem cover_unique (hW : M.W.Simple) (he : e < M.W.n) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < 1) (h3 : 3 ≤ M.W.n)
    (hv : τ = 0 → vHole M.W.n e ∈ hs) (he' : 0 < τ → eHole M.W.n e ∈ hs) (Q : Polygon) :
    Cover M Q hs (M.W.sidePt e τ) := by
  intro p t hp ht0 ht1 hz
  obtain ⟨rfl, rfl⟩ := FactsInterior.pos_unique hW hp he ht0 ht1 hτ0 hτ1 hz
  grind [vHole, key_hole, eHole, vHole_mem, eHole_mem]
