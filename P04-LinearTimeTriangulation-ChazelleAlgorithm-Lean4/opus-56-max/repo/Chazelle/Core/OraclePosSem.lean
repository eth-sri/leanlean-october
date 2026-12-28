module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleMono

/-!
# Lemma 3.6 (WP-H), part 18: the walk positions of a stopping point

The main phase of the query stops the ray at a point `X` of a chain edge `c` (at the height of
the ray) and locates the walk positions of `X`: `wAOf c` on the tour edge running along `c`
forwards, `wBOf c` on the tour edge running backwards, and at the top vertex also the two ends
`6`, `2 m + 6` of the tour (`posOf`).  This file shows that these are proper walk positions with
point `X` (`fwd_pos`, `bwd_pos`), and that every walk key whose point is `X` is one of their
keys (`keys_of_stop`).
-/

namespace Chazelle.Core.OracleR

open OracleQ
open Chazelle.Visibility (rayPt hseg)
open Chazelle.Chain (sideE)

@[expose] public section

variable {a X : Point} {i m j w hz c p k h : ℕ} {t : ℝ}

variable {P : Polygon} {C : Chain} {V : QV}

theorem mod_shift {a b M : ℕ} (hb : b ≤ M) : (b + (a + M - b) % M) % M = a % M := by
  rw [Nat.add_mod_mod, show b + (a + M - b) = a + M by omega, Nat.add_mod_right]

/-- The walk edge `i + 6` runs from the chain vertex `sideE (tj i)` to `sideE (tj i + 1)`. -/
theorem tour_ends (hi : i < 2 * C.m) :
    C.model.W.vtx (i + 6) = C.vertex (sideE C.m (tj C i)) ∧
      C.model.W.vtx ((i + 6 + 1) % C.model.W.n) =
        C.vertex (sideE C.m (tj C i + 1)) := by
  refine ⟨?_, ?_⟩
  · show_sideWalk
    rw [C.sideWalk_vtx_tour _ hi.le]; rfl
  · show (C.sideWalk C.sideBeta).vtx ((i + 6 + 1) % (C.sideWalk C.sideBeta).n) = _
    rwd [C.sideWalk_next_tour _ hi, C.sideWalk_vtx_tour]
    unfold Chain.sideTour; rw [C.sideIdx_succ]; rfl

theorem sideE_lo (hj : j ≤ m) : sideE m j = j := by grind
theorem sideE_hi (hj : m ≤ j) : sideE m j = 2 * m - j := by
  grind

/-- The chain vertex `k` is the vertex `(s + k) mod n` of `Q`. -/
theorem vertex_eq (hv : QVOK P C V) (k : ℕ) : C.vertex k = P.sheared.vtx ((V.s + k) % P.n) := by
  unfold Chain.vertex Chain.edgeIdx
  rw [hv.CQ, hv.s, show P.sheared.n = P.n from shear_n _ _]

/-- The walk position facts. -/
def PosFacts (P : Polygon) (C : Chain) (hz w : ℕ) (X : Point) (κ : ℝ) : Prop :=
  w < 2 * C.m + 7 ∧ C.model.ProperPos P.sheared P.n ⟨w, hz + 1⟩ ∧
    C.model.pos P.sheared ⟨w, hz + 1⟩ = X ∧ C.model.key P.sheared ⟨w, hz + 1⟩ = κ

section
variable (ha : C.model.W.vtx w = a)
include ha

/-- A walk position inside a non-horizontal walk edge. -/
theorem edge_pos {b : Point}
    (hb : C.model.W.vtx ((w + 1) % C.model.W.n) = b) (hne : a.2 ≠ b.2)
    (ht0 : 0 ≤ ((P.sheared.vtx hz).2 - a.2) / (b.2 - a.2))
    (ht1 : ((P.sheared.vtx hz).2 - a.2) / (b.2 - a.2) < 1) (hh : hz < P.n) :
    C.model.ProperPos P.sheared P.n ⟨w, hz + 1⟩ ∧
      C.model.pos P.sheared ⟨w, hz + 1⟩ =
        Geometry.lerp a b (((P.sheared.vtx hz).2 - a.2) / (b.2 - a.2)) ∧
      C.model.key P.sheared ⟨w, hz + 1⟩ = w + ((P.sheared.vtx hz).2 - a.2) / (b.2 - a.2) := by
  grind [Model.wa, Core.Model.ProperPos, Model.wb, Model.key, Model.pos, Model.param]

/-- A walk position at the start vertex of its walk edge. -/
theorem vertex_pos
    (hy : a.2 = (P.sheared.vtx hz).2) (hh : hz < P.n) :
    C.model.ProperPos P.sheared P.n ⟨w, hz + 1⟩ ∧
      C.model.pos P.sheared ⟨w, hz + 1⟩ = a ∧
      C.model.key P.sheared ⟨w, hz + 1⟩ = w := by
  grind [Model.wa, Core.Model.ProperPos, Model.key, Model.pos, Model.param]

end

section
variable (hT : TopOK P C V)
include hT

theorem heights_ne (hi : i < P.n) (hj : j < P.n) :
    (P.sheared.vtx i).2 = (P.sheared.vtx j).2 ↔ i = j := by
  have_hQn
  constructor
  · intro h; by_contra hne; exact auto hT.hD i j
  grind

/-- **The walk positions of a point of a chain edge.** -/
theorem fwd_bwd_pos (hc : c < C.m)
    (hX : X ∈ C.chainEdge c) (hy : X.2 = (P.sheared.vtx V.hz).2) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 1 ∧
      PosFacts P C V.hz (wAOf V P.n c) X
        (6 + ((c + 2 * C.m - C.sideS C.sideBeta) % (2 * C.m) : ℕ) + τ) ∧
      PosFacts P C V.hz (wBOf V P.n c) X
        (6 + ((2 * C.m - 1 - c + 2 * C.m - C.sideS C.sideBeta) % (2 * C.m) : ℕ) + (1 - τ)) := by
  have hv := hT.hv
  have_hQn
  have hm1 := C.one_le
  have hmn : C.m < P.n := by have := C.m_lt; rw [hv.CQ, hQn] at this; omega
  have hn2 : 2 ≤ P.n := by omega
  have hS := C.sideS_lt C.sideBeta
  have hzn := hv.hz_lt
  have hnW := walk_n C
  set S := C.sideS C.sideBeta with hSdef
  set e := (V.s + c) % P.n with he
  set e1 := (V.s + c + 1) % P.n with he1
  have hen : e < P.n := auto Nat.mod_lt
  have he1n : e1 < P.n := auto Nat.mod_lt
  have hvc : C.vertex c = P.sheared.vtx e := vertex_eq hv c
  have hvc1 : C.vertex (c + 1) = P.sheared.vtx e1 := by rw [vertex_eq hv]; rfl
  have hee1 : e ≠ e1 := by
    intro h
    have hx := Nat.add_mod (V.s + c) 1 P.n
    rw [Nat.mod_eq_of_lt (show 1 < P.n by omega)] at hx
    have hlt : (V.s + c) % P.n < P.n := by omega
    rw [he, he1, hx] at h
    rcases Nat.lt_or_ge ((V.s + c) % P.n + 1) P.n with h' | h'
    · rw_mod_eq_of_lt_2
    · rw [show (V.s + c) % P.n + 1 = P.n by omega, Nat.mod_self] at h; omega
  have hne : (P.sheared.vtx e).2 ≠ (P.sheared.vtx e1).2 := fun h =>
    hee1 ((heights_ne hT hen he1n).1 h)
  -- the parameter on the chain edge
  rw [C.chainEdge_eq] at hX
  obtain ⟨τ, hτ0, hτ1, hXe⟩ := hX
  set y := (P.sheared.vtx V.hz).2 with hydef
  have hτ : τ = (y - (P.sheared.vtx e).2) / ((P.sheared.vtx e1).2 - (P.sheared.vtx e).2) := by
    grind
  have hτ' : 1 - τ = (y - (P.sheared.vtx e1).2) / ((P.sheared.vtx e).2 - (P.sheared.vtx e1).2) := by
    grind
  have hy1 : V.hz = e1 ↔ τ = 1 := by
    grind [heights_ne]
  have hy0 : V.hz = e ↔ τ = 0 := by
    grind [heights_ne]
  refine ⟨τ, hτ0, hτ1, ?_, ?_⟩
  · -- forwards
    set i := (c + 2 * C.m - S) % (2 * C.m) with hi
    have hi2 : i < 2 * C.m := auto Nat.mod_lt
    obtain ⟨ea, eb⟩ := tour_ends hi2
    simp only [show tj C i = c by
        unfold tj; rwd [hi, mod_shift hS, Nat.mod_eq_of_lt], sideE_lo hc.le, sideE_lo (by omega : c + 1 ≤ C.m), hvc, hvc1, hnW,
      Nat.mod_eq_of_lt (by omega : i + 6 + 1 < 2 * C.m + 7)] at ea eb
    have hw : wAOf V P.n c = i + 6 + (if V.hz = e1 then 1 else 0) := by
      unfold wAOf; rw [hv.m, hv.sS]
    by_cases h1 : V.hz = e1
    · rw [hw, ite_eq_left h1]
      grind [vertex_pos, PosFacts]
    · rw [hw, ite_eq_right h1, Nat.add_zero]
      obtain ⟨p1⟩ := auto edge_pos ea
        (by rw [hnW, auto Nat.mod_eq_of_lt]; omega) hne _
        _ hzn
      grind [PosFacts]
  · -- backwards
    set i := (2 * C.m - 1 - c + 2 * C.m - S) % (2 * C.m) with hi
    have hi2 : i < 2 * C.m := auto Nat.mod_lt
    obtain ⟨ea, eb⟩ := tour_ends hi2
    simp only [show tj C i = 2 * C.m - 1 - c by
        unfold tj; rwd [hi, mod_shift hS, Nat.mod_eq_of_lt], sideE_hi (by omega : C.m ≤ 2 * C.m - 1 - c),
      sideE_hi (by omega : C.m ≤ 2 * C.m - 1 - c + 1),
      show 2 * C.m - (2 * C.m - 1 - c) = c + 1 by omega,
      show 2 * C.m - (2 * C.m - 1 - c + 1) = c by omega, hvc, hvc1, hnW,
      Nat.mod_eq_of_lt (by omega : i + 6 + 1 < 2 * C.m + 7)] at ea eb
    have hw : wBOf V P.n c = i + 6 + (if V.hz = e then 1 else 0) := by
      unfold wBOf; rw [hv.m, hv.sS]
    by_cases h0 : V.hz = e
    · rw [hw, ite_eq_left h0]
      grind [vertex_pos, PosFacts]
    · rw [hw, ite_eq_right h0, Nat.add_zero]
      obtain ⟨p1⟩ := auto edge_pos ea
        (by rw [hnW, auto Nat.mod_eq_of_lt]; omega) (Ne.symm hne)
        _ _ hzn
      grind [PosFacts]

end

theorem nat_add_frac_eq (ht0 : 0 ≤ t) (ht1 : t < 1) (h : p + t = k) :
    p = k ∧ t = 0 := by
  have h1' : p ≤ k := by exact_mod_cast (show (p : ℝ) ≤ k by linarith)
  have h2' : k < p + 1 := by exact_mod_cast (show (k : ℝ) < p + 1 by linarith)
  grind

/-- The key of a walk position whose point is on the chain is in `[6, 2 m + 6]`. -/
theorem key_range_chain (hp : p < 2 * C.m + 7) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : (C.sideWalk C.sideBeta).sidePt p t ∈ C.set) :
    6 ≤ p + t ∧ p + t ≤ 2 * C.m + 6 := by
  rcases auto pos_on_chain C with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
  · have_a
  grind

/-- A walk position with key `6` or `2 m + 6` is the top. -/
theorem top_of_key (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : p + t = 6 ∨ p + t = 2 * C.m + 6) :
    (C.sideWalk C.sideBeta).sidePt p t = C.top := by
  rcases h with h | h
  · obtain ⟨rfl, rfl⟩ := auto nat_add_frac_eq (k := 6)
    rw [Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_six]
  · obtain ⟨rfl, rfl⟩ := nat_add_frac_eq (k := 2 * C.m + 6) ht0 ht1 (by rw [h]; grind)
    rw [Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_tour _ le_rfl, Chain.sideTour_two_m]

set_option hygiene false

local macro "subst_h1" : tactic => `(tactic| (
    subst h1
    have hv : C.model.W.vtx ((p + 1) % C.model.W.n) = X := by
      grind
    rw [walk_n C] at hv
    rcases Nat.lt_or_ge (p + 1) (2 * C.m + 7) with h2 | h2))

local macro "have_hsp" : tactic => `(tactic| (
    have hsp : ∀ q u, (C.sideWalk C.sideBeta).sidePt q u = Geometry.lerp (C.model.W.vtx q)
        (C.model.W.vtx ((q + 1) % C.model.W.n)) u := fun _ _ => rfl))

section
variable (hT : TopOK P C V)
include hT

/-- **Every walk key of a point of a chain edge** is the key of its forward or backward
position, or (at the top) one of the two ends `6`, `2 m + 6` of the tour. -/
theorem keys_of_stop (hP : C.P.Simple) (hc : c < C.m)
    (hX : X ∈ C.chainEdge c) (hy : X.2 = (P.sheared.vtx V.hz).2) (hp : p < 2 * C.m + 7)
 (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpt : Geometry.lerp (C.model.W.vtx p) (C.model.W.vtx ((p + 1) % C.model.W.n))
      t = X) :
    p + t = C.model.key P.sheared ⟨wAOf V P.n c, V.hz + 1⟩ ∨
      p + t = C.model.key P.sheared ⟨wBOf V P.n c, V.hz + 1⟩ ∨
      (V.hz = V.tv ∧ (p + t = 6 ∨ p + t = 2 * C.m + 6)) := by
  have hXs : X ∈ C.set := ⟨c, hc, hX⟩
  have hS := C.sideS_lt C.sideBeta
  have_hsp
  -- normalise `t = 1`
  obtain ⟨p', t', hp', ht0', ht1', hk, hpt'⟩ : ∃ p' : ℕ, ∃ t' : ℝ, p' < 2 * C.m + 7 ∧ 0 ≤ t' ∧
      t' < 1 ∧ p' + t' = p + t ∧ (C.sideWalk C.sideBeta).sidePt p' t' = X := by
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst_h1
      · rw [Nat.mod_eq_of_lt h2] at hv
        refine ⟨p + 1, 0, h2, le_rfl, one_pos, by grind, ?_⟩
        grind
      · exfalso
        rw [show p + 1 = 2 * C.m + 7 by omega, Nat.mod_self] at hv
        have := (auto C.sideWalk_box_pt C.sideBeta (p := 0) _ le_rfl
          one_pos).1
        grind
    grind
  rw [← hk]
  obtain ⟨τ, hτ0, hτ1, ⟨wa, ⟨pa0, pa1, -⟩, pax, pak⟩, ⟨wb, ⟨pb0, pb1, -⟩, pbx, pbk⟩⟩ :=
    auto fwd_bwd_pos
  set κA := C.model.key P.sheared ⟨wAOf V P.n c, V.hz + 1⟩
  set κB := C.model.key P.sheared ⟨wBOf V P.n c, V.hz + 1⟩
  set τA := C.model.param P.sheared ⟨wAOf V P.n c, V.hz + 1⟩
  set τB := C.model.param P.sheared ⟨wBOf V P.n c, V.hz + 1⟩
  have hκA : κA = (wAOf V P.n c) + τA := rfl
  have hA : (C.sideWalk C.sideBeta).sidePt (wAOf V P.n c) τA = X := pax
  have hB : (C.sideWalk C.sideBeta).sidePt (wBOf V P.n c) τB = X := pbx
  -- the top
  have htop : ∀ q : ℕ, ∀ u : ℝ, 0 ≤ u → u < 1 → (C.sideWalk C.sideBeta).sidePt q u = X →
      (q + u = 6 ∨ q + u = 2 * C.m + 6) → V.hz = V.tv := by
    intro q u hu0 hu1 hq hk6
    have e := auto top_of_key
    rw [hq, ← hT.top] at e
    have := congrArg Prod.snd e
    rw [hy] at this
    exact (heights_ne hT hT.hv.hz_lt hT.tv_lt).1 this
  by_cases hA' : p' + t' = κA
  · grind
  by_cases hB' : p' + t' = κB
  · grind
  right; right
  rcases mirror_sum C hP wa hp' pa0 pa1 ht0' ht1' (by grind) (hA.trans hpt'.symm)
      (by grind) with ⟨n1, hn1⟩ | ⟨h6⟩ | ⟨h26⟩
  · -- the mirror of `κA` is `κB`, up to `2 m`
    have hAB : ∃ n2 : ℤ, κA + κB = 12 - 2 * C.sideS C.sideBeta + 2 * C.m * n2 := by
      rw [pak, pbk]
      set iA := (c + 2 * C.m - C.sideS C.sideBeta) % (2 * C.m)
      set iB := (2 * C.m - 1 - c + 2 * C.m - C.sideS C.sideBeta) % (2 * C.m)
      have e1 := Nat.mod_add_div (c + 2 * C.m - C.sideS C.sideBeta) (2 * C.m)
      have e2 := Nat.mod_add_div (2 * C.m - 1 - c + 2 * C.m - C.sideS C.sideBeta) (2 * C.m)
      set qa := (c + 2 * C.m - C.sideS C.sideBeta) / (2 * C.m)
      set qb := (2 * C.m - 1 - c + 2 * C.m - C.sideS C.sideBeta) / (2 * C.m)
      have e1r : (iA : ℝ) + 2 * C.m * qa + C.sideS C.sideBeta = c + 2 * C.m := by
        exact_mod_cast (by omega)
      have e2r : (iB : ℝ) + 2 * C.m * qb + C.sideS C.sideBeta + c + 1 = 4 * C.m := by
        exact_mod_cast (by omega)
      refine ⟨3 - qa - qb, ?_⟩
      push_cast; linarith
    obtain ⟨n2, hn2⟩ := hAB
    have hdiff : p' + t' - κB = 2 * C.m * (n1 - n2) := by
      grind
    have r1 := key_range_chain hp' ht0' ht1' (by grind)
    have r2 := key_range_chain wb pb0 pb1 (by grind)
    rw [← show κB = (wBOf V P.n c) + τB from rfl] at r2
    have hm0 : (0 : ℝ) < C.m := by grind
    have hlt : (n1 : ℝ) - n2 < 2 := by nlinarith
    have hgt : -2 < (n1 : ℝ) - n2 := by nlinarith
    have hne0 : (n1 : ℝ) - n2 ≠ 0 := by grind
    have hz1 : n1 - n2 < 2 := by exact_mod_cast hlt
    have hz2 : -2 < n1 - n2 := by exact_mod_cast hgt
    have hz3 : n1 - n2 ≠ 0 := by grind
    have hk6 : p' + t' = 6 ∨ p' + t' = 2 * C.m + 6 := by
      rcases (by omega : n1 - n2 = 1 ∨ n1 - n2 = -1) with h | h
      · right; rw [show (n1 : ℝ) - n2 = 1 by exact_mod_cast h] at hdiff; linarith
      · left; rw [show (n1 : ℝ) - n2 = -1 by exact_mod_cast h] at hdiff; linarith
    exact ⟨auto htop p' t', hk6⟩
  all_goals grind

/-- **The walk keys of a point of a side of the box** at a vertex height. -/
theorem keys_of_box (hh : hz < P.n)
    (hy : X.2 = (P.sheared.vtx hz).2) (hX : |X.1| = C.radius) (hp : p < 2 * C.m + 7)
 (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpt : Geometry.lerp (C.model.W.vtx p) (C.model.W.vtx ((p + 1) % C.model.W.n))
      t = X) :
    (X.1 = C.radius → p + t = C.model.key P.sheared ⟨3, hz + 1⟩) ∧
      (X.1 = -C.radius → p + t = C.model.key P.sheared ⟨1, hz + 1⟩) := by
  have hR := C.radius_pos
  have hyR := abs_lt.1 (vtx_snd_lt_radius hT.hv.CQ hh)
  have htx := abs_lt.1 C.abs_top_fst_lt_radius
  have htop := C.top_snd_lt_radius
  have_hsp
  -- normalise `t = 1`
  obtain ⟨p', t', hp', ht0', ht1', hk, hpt'⟩ : ∃ p' : ℕ, ∃ t' : ℝ, p' < 2 * C.m + 7 ∧ 0 ≤ t' ∧
      t' < 1 ∧ p' + t' = p + t ∧ (C.sideWalk C.sideBeta).sidePt p' t' = X := by
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst_h1
      · rw [Nat.mod_eq_of_lt h2] at hv
        refine ⟨p + 1, 0, h2, le_rfl, one_pos, by grind, ?_⟩
        grind
      · exfalso
        rw [show p + 1 = 2 * C.m + 7 by omega, Nat.mod_self] at hv
        have h0 := (C.sidePt_box C.sideBeta 0).1
        grind
    grind
  rw [← hk]
  -- the edge is a side of the box
  have hp3 : p' = 3 ∨ p' = 1 := by
    by_cases hb : p' ≤ 5 ∨ (p' = 2 * C.m + 6 ∧ 0 < t')
    · have := auto (auto C.sideWalk_box_pt C.sideBeta).2
      omega
    · exfalso
      push Not at hb
      have := abs_fst_lt_radius_of_mem (show X ∈ C.set by
          rcases (by omega : (6 ≤ p' ∧ p' < 2 * C.m + 6) ∨ p' = 2 * C.m + 6) with ⟨h6, h6'⟩ | h6
          · obtain ⟨i, rfl⟩ : ∃ i, p' = i + 6 := ⟨p' - 6, by omega⟩
            rwd [← hpt', C.sidePt_tour]
            refine ⟨tci C i, tci_lt C i, ?_⟩
            rw [← tour_seg C i]; exact ⟨t', ht0', ht1'.le, rfl⟩
          · have ht0'' : t' = 0 := by grind
            subst h6 ht0''
            rw [← hpt', Chazelle.Chain.sidePt_zero, C.sideWalk_vtx_tour _ le_rfl,
              Chain.sideTour_two_m]
            exact C.top_mem_set)
      grind
  constructor
  · intro hx
    rcases hp3 with rfl | rfl
    · rw [(C.sidePt_box C.sideBeta t').2.2.2.1] at hpt'
      have h2 := congrArg Prod.snd hpt'
      simp only at h2
      rw [key_box_right, hy] at *
      grind
    · rw [(C.sidePt_box C.sideBeta t').2.1] at hpt'
      grind
  · intro hx
    rcases hp3 with rfl | rfl
    · rw [(C.sidePt_box C.sideBeta t').2.2.2.1] at hpt'
      grind
    · rw [(C.sidePt_box C.sideBeta t').2.1] at hpt'
      rw [key_box_left]
      grind

/-- The positions of a stopping point are proper, and cover its keys. -/
def StopOK (P : Polygon) (C : Chain) (V : QV) (q : ℕ × ℕ × ℕ × ℕ) (X : Point) : Prop :=
  (∀ k, k < 4 → posK q k < 2 * C.m + 7 ∧ C.model.ProperPos P.sheared P.n ⟨posK q k, V.hz + 1⟩) ∧
  ∀ p, ∀ t, p < 2 * C.m + 7 → 0 ≤ t → t ≤ 1 →
    Geometry.lerp (C.model.W.vtx p) (C.model.W.vtx ((p + 1) % C.model.W.n)) t = X →
      ∃ k, k < 4 ∧ p + t = C.model.key P.sheared ⟨posK q k, V.hz + 1⟩

/-- **The stopping point on a chain edge.** -/
theorem stop_chain (hP : C.P.Simple) (hc : c < C.m)
    (hX : X ∈ C.chainEdge c) (hy : X.2 = (P.sheared.vtx V.hz).2) :
    StopOK P C V (posOf V P.n (0, c)) X := by
  obtain ⟨-, -, -, ⟨wa, pa, -⟩, ⟨wb, pb, -⟩⟩ := auto fwd_bwd_pos
  have htop : (P.sheared.vtx V.tv).2 = C.top.2 := by rw [hT.top]
  have hW6 : C.model.W.vtx 6 = C.top := C.sideWalk_vtx_six _
  have hWl : C.model.W.vtx (2 * C.m + 6) = C.top := by
    show (C.sideWalk C.sideBeta).vtx (2 * C.m + 6) = _
    rw [C.sideWalk_vtx_tour _ le_rfl, Chain.sideTour_two_m]
  have v6 : ∀ hz, hz = V.tv → hz < P.n → C.model.ProperPos P.sheared P.n ⟨6, hz + 1⟩ ∧
      C.model.key P.sheared ⟨6, hz + 1⟩ = 6 := by grind [vertex_pos]
  have vl : ∀ hz, hz = V.tv → hz < P.n →
      C.model.ProperPos P.sheared P.n ⟨2 * C.m + 6, hz + 1⟩ ∧
      C.model.key P.sheared ⟨2 * C.m + 6, hz + 1⟩ = 2 * C.m + 6 := by grind [vertex_pos]
  have hzn := hT.hv.hz_lt
  refine ⟨fun k hk => ?_, fun p t hp ht0 ht1 hpt => ?_⟩
  · unfold posOf
    simp only [ite_true]
    rcases_k
    · grind [posK]
    · grind [posK]
    · simp only [posK]
      split_ifs with h
      all_goals grind
    · simp only [posK]
      split_ifs with h
      · rw [hT.hv.m]; grind
      grind
  · rcases auto keys_of_stop with h | h | ⟨he, h | h⟩
    · exact ⟨0, by omega, by grind [posK, posOf]⟩
    · exact ⟨1, by omega, by grind [posK, posOf]⟩
    · refine ⟨2, by omega, ?_⟩
      grind [posK, posOf]
    · refine ⟨3, by omega, ?_⟩
      unfold posOf; simp only [ite_true, posK, ite_eq_left he]
      rw [hT.hv.m, (auto vl).2]; omega

/-- **The stopping point on a side of the box.** -/
theorem stop_box (hw : w = 1 ∨ w = 3)
    (hX : X = (if w = 3 then C.radius else -C.radius, (P.sheared.vtx V.hz).2)) :
    StopOK P C V (posOf V P.n (1, w)) X := by
  have hzn := hT.hv.hz_lt
  have hR := C.radius_pos
  have hyR := abs_lt.1 (vtx_snd_lt_radius hT.hv.CQ hzn)
  have hm1 := C.one_le
  have hq : ∀ k, posK (posOf V P.n (1, w)) k = w := fun k => by
    unfold posOf; rcases k with _ | _ | _ | _ <;> rfl
  refine ⟨fun k hk => ?_, fun p t hp ht0 ht1 hpt => ?_⟩
  · rw [hq]
    refine ⟨by omega, ?_⟩
    rcases hw with rfl | rfl
    · refine (edge_pos
        (b := (-C.radius, -C.radius)) (C.sideWalk_vtx_one _)
        (by exact C.sideWalk_vtx_two _)
        (by grind) ?_ ?_ hzn).1
      · apply div_nonneg_of_nonpos <;> linarith
      · simp only; rw [div_lt_one_of_neg (by linarith)]; linarith
    · refine (edge_pos
        (b := (C.radius, C.radius)) (C.sideWalk_vtx_three _)
        (by exact C.sideWalk_vtx_four _)
        (by grind) ?_ ?_ hzn).1
      · apply div_nonneg <;> linarith
      · simp only; rw [div_lt_one (by linarith)]; linarith
  · obtain ⟨k3⟩ := auto keys_of_box hT hzn _ _ hp ht0 ht1 hpt
    refine ⟨0, by omega, ?_⟩
    grind

end

/-- **The near end of a chord on the chain** gives a chain edge through its point. -/
theorem near_stop (hv : QVOK P C V) (hE : EndFacts P C V w h) (h1 : xpClass w = 1) :
    ∃ c, c < C.m ∧ chordSel C V w = (0, c) ∧ C.model.pos P.sheared ⟨w, h + 1⟩ ∈ C.chainEdge c := by
  obtain ⟨-, hc, -, hw, hp0, hp1⟩ := hE
  have hmem := (hc h1).1
  have hm1 := C.one_le
  rw [show C.model.pos P.sheared ⟨w, h + 1⟩ =
      (C.sideWalk C.sideBeta).sidePt w (C.model.param P.sheared ⟨w, h + 1⟩) from rfl] at hmem ⊢
  rcases auto pos_on_chain C with ⟨h6⟩ | ⟨rfl, h0⟩
  · refine ⟨tci C (w - 6), tci_lt C _, ?_, ?_⟩
    · unfold chordSel; rw [ite_eq_left (by rw [hv.m]; omega)]
    · obtain_i_4
      rwd [C.sidePt_tour, show i + 6 - 6 = i by omega, ← tour_seg C i]
      exact ⟨_, hp0, hp1.le, rfl⟩
  · refine ⟨tci C (2 * C.m - 1), tci_lt C _, ?_, ?_⟩
    · unfold chordSel; rw [ite_eq_right (by rw [hv.m]; omega), ite_eq_left (by rw [hv.m]), hv.m]
    · rw [h0, Chazelle.Chain.sidePt_zero, ← tour_seg C (2 * C.m - 1),
        C.sideWalk_vtx_tour _ le_rfl, show 2 * C.m - 1 + 1 = 2 * C.m by omega]
      exact ⟨1, zero_le_one, le_rfl, by simp⟩
