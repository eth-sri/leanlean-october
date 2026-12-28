module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OutputGeom

/-!
# WP-N, part 2: the interior walk and the side edges of a trapezoid

The walk of the interior model is `interiorWalk Q`: `Q` itself when its interior is on the left
of its edges, the reversed polygon otherwise (`revOf Q = true`).  Index arithmetic:

* `wv b n k`: the vertex of `Q` at walk vertex `k` (`walk_vtx`);
* `inp b n p`: the edge of `Q` carried by walk edge `p` (an involution, `inp_inp`);
* `nxt n p = (p + 1) % n`.

`walk_edge`: walk edge `p` runs from `Q.vtx (inp p)` to `Q.vtx (nxt (inp p))`, or backwards when
the walk is reversed.  Since the interior is on the left of the walk, the walk runs **down the
left side edge** of every trapezoid and **up the right side edge** (`walk_left`, `walk_right`).
-/

namespace Chazelle.Core.OutWalk

open Set Filter Topology Metric
open Chazelle.Mountain (TrapData orient)
open Chazelle.Jordan (simple_vtx_inj succIdx_lt)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext point_ext_iff)

@[expose] public section

variable {n p k e v : ℕ} {b : Bool} {W : Polygon} {t δ₀ : ℝ}

variable {Q : Polygon}

/-! ## Index arithmetic -/

/-- The vertex of `Q` at walk vertex `k` (`b`: the walk is reversed). -/
def wv (b : Bool) (n k : ℕ) : ℕ := if b then n - 1 - k else k

/-- The successor index `(p + 1) % n` (for `p < n`). -/
def nxt (n p : ℕ) : ℕ := if p + 1 < n then p + 1 else 0

attribute [grind =] nxt

/-- The edge of `Q` carried by walk edge `p`. -/
def inp (b : Bool) (n p : ℕ) : ℕ := if b then (if p + 1 < n then n - 2 - p else n - 1) else p

section
variable (hp : p < n)
include hp

/-- `nxt` is the successor modulo `n`. -/
theorem nxt_eq : nxt n p = (p + 1) % n := by
  unfold nxt
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · rw_p

/-- `nxt` stays below `n`. -/
theorem nxt_lt : nxt n p < n := by grind

/-- `inp` stays below `n`. -/
theorem inp_lt : inp b n p < n := by
  grind [inp]

end

/-- `wv` stays below `n`. -/
theorem wv_lt (hk : k < n) : wv b n k < n := by
  grind [wv]

section
variable (hp : p < n)
include hp

/-- `inp` is an involution below `n`. -/
theorem inp_inp : inp b n (inp b n p) = p := by
  grind [inp]

/-- The ends of a walk edge in terms of the carried edge. -/
theorem wv_inp :
    (b = false ∧ wv b n p = inp b n p ∧ wv b n (nxt n p) = nxt n (inp b n p)) ∨
      (b = true ∧ wv b n p = nxt n (inp b n p) ∧ wv b n (nxt n p) = inp b n p) := by
  grind [inp, wv]

end

/-! ## The walk -/

open Classical in
/-- Whether the interior walk of `Q` is the reversed polygon. -/
noncomputable def _root_.Chazelle.Polygon.revOf (Q : Polygon) : Bool := decide (¬ Q.LeftInside)

attribute [grind =] Polygon.revOf

/-- The interior walk has `n` vertices. -/
theorem walk_n (Q : Polygon) : Q.interiorWalk.n = Q.n := by
  grind [Polygon.n, Polygon.interiorWalk]

/-- The walk vertices are vertices of `Q`. -/
theorem walk_vtx (Q : Polygon) (hk : k < Q.n) :
    Q.interiorWalk.vtx k = Q.vtx (wv Q.revOf Q.n k) := by
  grind [Polygon.n, Polygon.vtx, wv, Polygon.interiorWalk]

/-- The walk successor. -/
theorem walk_succ (Q : Polygon) (hp : p < Q.n) :
    Q.interiorWalk.vtx ((p + 1) % Q.interiorWalk.n) = Q.vtx (wv Q.revOf Q.n (nxt Q.n p)) := by
  grind [nxt_eq, walk_vtx, walk_n]

/-! ## The direction of a walk edge next to an interior point -/

set_option hygiene false

local macro "have_h12_2" : tactic => `(tactic| (
    have h12 := D.isTrap.bot_lt.trans D.isTrap.lt_top
    have hy1 : D.y₁ < (D.y₁ + D.y₂) / 2 := by linarith
    have hy2 : (D.y₁ + D.y₂) / 2 < D.y₂ := by linarith
    have hlt := D.isTrap.edgeX_lt hQ D.free hy1 hy2))

local macro "have_hw" : tactic => `(tactic| (
    have hw := walk_left hQ D
    rw [← nxt_eq D.isTrap.hi] at hv
    rcases walk_ends (b := Q.revOf) D.isTrap.hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind <;>
      grind <;> grind
    all_goals grind))

local macro "have_hw_2" : tactic => `(tactic| (
    have hw := walk_right hQ D
    rw [← nxt_eq D.isTrap.hj] at hv
    rcases walk_ends (b := Q.revOf) D.isTrap.hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> grind <;>
      grind <;> grind
    all_goals grind))

local macro "have_hxb" : tactic => `(tactic| (
    have hxb : x ∈ ball (W.sidePt p t) r := by
      rw [mem_ball, dist_comm, Prod.dist_eq]
      simp only [hx, Real.dist_eq, sub_self, abs_zero]
      grind
    set a := W.vtx p with ha))

local macro "obtain_r_3" : tactic => `(tactic| (
    obtain ⟨r, hr⟩ := auto FactsInterior.edge_local
    set δ := min r δ₀ / 2 with hδ
    have hδ0 : 0 < δ := by grind
    have hδδ : δ < δ₀ := by grind))

local macro "have_h12_3" : tactic => `(tactic| (
    have h12 := D.isTrap.bot_lt.trans D.isTrap.lt_top
    set ym := (D.y₁ + D.y₂) / 2 with hym
    have hy1 : D.y₁ < ym := by grind
    have hy2 : ym < D.y₂ := by grind))

section
variable (hW : W.Simple) (hL : orient W = 1) (hp : p < W.n) (ht : t ∈ Ioo 0 1) (hδ₀ : 0 < δ₀)
include hW hL hp ht hδ₀

/-- If the points just right of a point `z` inside walk edge `p` are interior, the walk edge
goes down (interior on the left). -/
theorem walk_down
    (hint : ∀ δ, 0 < δ → δ < δ₀ →
      (((W.sidePt p t).1 + δ, (W.sidePt p t).2)) ∈ W.filled \ W.boundary) :
    (W.vtx ((p + 1) % W.n)).2 < (W.vtx p).2 := by
  obtain_r_3
  set x : Point := ((W.sidePt p t).1 + δ, (W.sidePt p t).2) with hx
  have_hxb
  set_b
  have hdet : det a b x = -δ * (b.2 - a.2) := by
    grind [Polygon.sidePt]
  rcases lt_trichotomy 0 (det a b x) with h | h | h
  · nlinarith
  all_goals grind

/-- If the points just left of a point `z` inside walk edge `p` are interior, the walk edge goes
up. -/
theorem walk_up
    (hint : ∀ δ, 0 < δ → δ < δ₀ →
      (((W.sidePt p t).1 - δ, (W.sidePt p t).2)) ∈ W.filled \ W.boundary) :
    (W.vtx p).2 < (W.vtx ((p + 1) % W.n)).2 := by
  obtain_r_3
  set x : Point := ((W.sidePt p t).1 - δ, (W.sidePt p t).2) with hx
  have_hxb
  set_b
  have hdet : det a b x = δ * (b.2 - a.2) := by
    grind [Polygon.sidePt]
  rcases lt_trichotomy 0 (det a b x) with h | h | h
  · nlinarith
  all_goals grind

end

/-! ## The walk along the side edges of a trapezoid -/

section
variable (hQ : Q.Simple) (D : TrapData Q)
include hQ

/-- A point of the open left side at a middle height, as a point of the open edge `i`. -/
theorem left_mid :
    ∃ t ∈ Ioo 0 1, lerp (Q.vtx D.i) (Q.vtx ((D.i + 1) % Q.n)) t =
      ((Q.edgeX D.i ((D.y₁ + D.y₂) / 2), (D.y₁ + D.y₂) / 2)) := by
  have_h12_3
  have hmem : ((Q.edgeX D.i ym, ym) : Point) ∈ Q.edge D.i :=
    D.isTrap.mem_edgeL hy1.le hy2.le rfl
  obtain ⟨t, ht0, ht1, hzt⟩ := hmem
  have hlt := D.isTrap.edgeX_lt hQ D.free hy1 hy2
  have hnv : ∀ k, k < Q.n → Q.vtx k ≠ ((Q.edgeX D.i ym, ym) : Point) := by
    intro k hk hkz
    exact auto D.isTrap.no_vertex k
  refine ⟨t, ⟨?_, ?_⟩, hzt.symm⟩
  · rcases ht0.lt_or_eq with h | h
    · omega
    · exfalso; apply hnv D.i D.isTrap.hi
      grind
  · rcases ht1.lt_or_eq with h | h
    · omega
    · exfalso; apply hnv _ (succIdx_lt Q D.isTrap.hi)
      grind

/-- A point of the open right side at a middle height, as a point of the open edge `j`. -/
theorem right_mid :
    ∃ t ∈ Ioo 0 1, lerp (Q.vtx D.j) (Q.vtx ((D.j + 1) % Q.n)) t =
      ((Q.edgeX D.j ((D.y₁ + D.y₂) / 2), (D.y₁ + D.y₂) / 2)) := by
  have_h12_3
  have hmem : ((Q.edgeX D.j ym, ym) : Point) ∈ Q.edge D.j :=
    D.isTrap.mem_edgeR hy1.le hy2.le rfl
  obtain ⟨t, ht0, ht1, hzt⟩ := hmem
  have hlt := D.isTrap.edgeX_lt hQ D.free hy1 hy2
  have hnv : ∀ k, k < Q.n → Q.vtx k ≠ ((Q.edgeX D.j ym, ym) : Point) := by
    intro k hk hkz
    exact auto D.isTrap.no_vertex k
  refine ⟨t, ⟨?_, ?_⟩, hzt.symm⟩
  · rcases ht0.lt_or_eq with h | h
    · omega
    · exfalso; apply hnv D.j D.isTrap.hj
      grind
  · rcases ht1.lt_or_eq with h | h
    · omega
    · exfalso; apply hnv _ (succIdx_lt Q D.isTrap.hj)
      grind

end

/-- The walk point of the open part of an edge of `Q`. -/
theorem walk_pt (he : e < Q.n) (ht : t ∈ Ioo 0 1) :
    ∃ t' ∈ Ioo 0 1, Q.interiorWalk.sidePt (inp Q.revOf Q.n e) t' =
      lerp (Q.vtx e) (Q.vtx ((e + 1) % Q.n)) t := by
  have hp := inp_lt (b := Q.revOf) he
  have hpp : inp Q.revOf Q.n (inp Q.revOf Q.n e) = e := inp_inp he
  unfold Polygon.sidePt
  rw [walk_vtx Q hp, walk_succ Q hp, ← nxt_eq he]
  rcases wv_inp (b := Q.revOf) hp with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · grind
  · rw [h1, h2, hpp, Geometry.lerp_symm]
    grind

section
variable (hQ : Q.Simple) (D : TrapData Q)
include hQ

/-- **The walk runs down the left side edge**: walk edge `inp i` starts at the upper end of the
left side edge `i` of the trapezoid. -/
theorem walk_left :
    (Q.vtx (wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.i)))).2 <
      (Q.vtx (wv Q.revOf Q.n (inp Q.revOf Q.n D.i))).2 := by
  obtain_hWs
  have hp := inp_lt (b := Q.revOf) D.isTrap.hi
  obtain ⟨t, ht, hzt⟩ := left_mid hQ D
  obtain ⟨t', ht', hz'⟩ := walk_pt D.isTrap.hi ht
  have hpW : inp Q.revOf Q.n D.i < Q.interiorWalk.n := by grind [walk_n]
  have_h12_2
  have := walk_down hWs hWo hpW ht' (sub_pos.2 hlt) fun δ hδ hδ' => by
    rw [hWf, hWb, hz', hzt]
    exact D.region_subset_interior hQ ⟨hy1, hy2, by grind⟩
  rwa [walk_succ Q hp, walk_vtx Q hp] at this

/-- **The walk runs up the right side edge**: walk edge `inp j` ends at the upper end of the
right side edge `j` of the trapezoid. -/
theorem walk_right :
    (Q.vtx (wv Q.revOf Q.n (inp Q.revOf Q.n D.j))).2 <
      (Q.vtx (wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.j)))).2 := by
  obtain_hWs
  have hp := inp_lt (b := Q.revOf) D.isTrap.hj
  obtain ⟨t, ht, hzt⟩ := right_mid hQ D
  obtain ⟨t', ht', hz'⟩ := walk_pt D.isTrap.hj ht
  have hpW : inp Q.revOf Q.n D.j < Q.interiorWalk.n := by grind [walk_n]
  have_h12_2
  have := walk_up hWs hWo hpW ht' (sub_pos.2 hlt) fun δ hδ hδ' => by
    rw [hWf, hWb, hz', hzt]
    exact D.region_subset_interior hQ ⟨hy1, hy2, by grind⟩
  rwa [walk_succ Q hp, walk_vtx Q hp] at this

end

/-- The two walk ends of the walk edge carrying edge `e`. -/
theorem walk_ends (he : e < n) :
    (wv b n (inp b n e) = e ∧ wv b n (nxt n (inp b n e)) = nxt n e) ∨
      (wv b n (inp b n e) = nxt n e ∧ wv b n (nxt n (inp b n e)) = e) := by
  grind [inp_inp, inp, wv_inp]

section
variable (hQ : Q.Simple) (D : TrapData Q)
include hQ

/-- The upper end of the left side edge is the start of its walk edge. -/
theorem walk_left_upper
    (hv : (v = D.i ∧ (Q.vtx ((D.i + 1) % Q.n)).2 < (Q.vtx v).2) ∨
      (v = (D.i + 1) % Q.n ∧ (Q.vtx D.i).2 < (Q.vtx v).2)) :
    wv Q.revOf Q.n (inp Q.revOf Q.n D.i) = v := by
  have_hw

/-- The lower end of the left side edge is the end of its walk edge. -/
theorem walk_left_lower
    (hv : (v = D.i ∧ (Q.vtx v).2 < (Q.vtx ((D.i + 1) % Q.n)).2) ∨
      (v = (D.i + 1) % Q.n ∧ (Q.vtx v).2 < (Q.vtx D.i).2)) :
    wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.i)) = v := by
  have_hw

/-- The lower end of the right side edge is the start of its walk edge. -/
theorem walk_right_lower
    (hv : (v = D.j ∧ (Q.vtx v).2 < (Q.vtx ((D.j + 1) % Q.n)).2) ∨
      (v = (D.j + 1) % Q.n ∧ (Q.vtx v).2 < (Q.vtx D.j).2)) :
    wv Q.revOf Q.n (inp Q.revOf Q.n D.j) = v := by
  have_hw_2

/-- The upper end of the right side edge is the end of its walk edge. -/
theorem walk_right_upper
    (hv : (v = D.j ∧ (Q.vtx ((D.j + 1) % Q.n)).2 < (Q.vtx v).2) ∨
      (v = (D.j + 1) % Q.n ∧ (Q.vtx D.j).2 < (Q.vtx v).2)) :
    wv Q.revOf Q.n (nxt Q.n (inp Q.revOf Q.n D.j)) = v := by
  have_hw_2
