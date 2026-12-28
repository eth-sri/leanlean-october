module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleRamLoad

/-!
# Lemma 3.6 (WP-H), part 16: the chords of the table, geometrically

The query compares the ends of the chords at the height of the ray with the origin through their
*class* (`xpClass`: left side of the box, right side, or a symbolic point of `Q`).  This file
shows that the class describes the end exactly:

* `end_class`: a point of walk edge `w` at the height of a vertex `h` below the top of the chain
  is `(xv w h, y_h)` (`xv`: `-r`, `r`, or the abscissa of the symbolic point `xpSym`); it is on
  the chain (and on the edge `symIdx (xpSym …)` of `Q`) iff its class is `1`.
* `chord_facts`: a chord record of a normal form is the horizontal chord of the domain between
  its two ends.
-/

namespace Chazelle.Core.OracleR

open OracleQ
open Chazelle.Visibility (rayPt hseg)

@[expose] public section

variable {h e w i eD : ℕ} {p z : Point} {t y a b y' a' b' : ℝ}

open Classical in
/-- **The abscissa of the end `(w, h + 1)`** by its class. -/
noncomputable def xv (P : Polygon) (C : Chain) (V : QV) (w h : ℕ) : ℝ :=
  if xpClass w = 0 then -C.radius else if xpClass w = 2 then C.radius else xpX P C V w h

/-- The chain data of the values. -/
structure TopOK (P : Polygon) (C : Chain) (V : QV) : Prop where
  hv : QVOK P C V
  top : P.sheared.vtx V.tv = C.top
  tv_lt : V.tv < P.n
  hD : P.sheared.DistinctHeights

variable {P : Polygon} {C : Chain} {V : QV}

theorem vtx_snd_lt_radius (hCQ : C.P = P.sheared) (hh : h < P.n) :
    |(P.sheared.vtx h).2| < C.radius := by
  have := Chazelle.Jordan.abs_snd_vtx_le_coordBound C.P (by rw [hCQ, show P.sheared.n = P.n from shear_n _ _]; omega)
  grind [Chain.radius]

theorem abs_fst_lt_radius_of_mem (hp : p ∈ C.set) : |p.1| < C.radius :=
  lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set hp).1 C.coordBound_lt_radius

/-- The chain edge `ci` is the edge `eIdx n s ci` of `Q`. -/
theorem chainEdge_eq_edge (hv : QVOK P C V) (ci : ℕ) :
    C.chainEdge ci = P.sheared.edge (eIdx P.n V.s ci) := by
  unfold Chain.chainEdge Chain.edgeIdx eIdx
  rw [hv.CQ, hv.s, show P.sheared.n = P.n from shear_n _ _]

/-- The edges of `Q` are not horizontal. -/
theorem edge_nonhoriz (hD : P.sheared.DistinctHeights) (he : e < P.n) (hn : 2 ≤ P.n) :
    (P.sheared.vtx e).2 ≠ (P.sheared.vtx ((e + 1) % P.sheared.n)).2 := by
  have_hQn
  refine hD _ _ (by omega) (auto Nat.mod_lt) ?_
  rw [hQn]
  intro h
  rcases Nat.lt_or_ge (e + 1) P.n with h' | h'
  · rw_mod_eq_of_lt_2
  · rw [show e + 1 = P.n by omega, Nat.mod_self] at h; omega

/-- **The ends by class.** -/
theorem end_class (hT : TopOK P C V) (hw : w < 2 * C.m + 7) (hh : h < P.n)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hy : (Geometry.lerp (C.model.W.vtx w)
      (C.model.W.vtx ((w + 1) % C.model.W.n)) t).2 = (P.sheared.vtx h).2)
    (hyt : (P.sheared.vtx h).2 ≤ C.top.2) :
    Geometry.lerp (C.model.W.vtx w)
        (C.model.W.vtx ((w + 1) % C.model.W.n)) t =
      (xv P C V w h, (P.sheared.vtx h).2) ∧
    (xpClass w = 1 → Geometry.lerp (C.model.W.vtx w)
        (C.model.W.vtx ((w + 1) % C.model.W.n)) t ∈ C.set ∧
      symIdx (xpSym C V P.n w h) < P.n ∧
      Geometry.lerp (C.model.W.vtx w)
        (C.model.W.vtx ((w + 1) % C.model.W.n)) t ∈
          P.sheared.edge (symIdx (xpSym C V P.n w h))) ∧
    (xpClass w ≠ 1 → Geometry.lerp (C.model.W.vtx w)
        (C.model.W.vtx ((w + 1) % C.model.W.n)) t ∉ C.set) := by
  have hv := hT.hv
  have hR := C.radius_pos
  have hyR := vtx_snd_lt_radius hv.CQ hh
  rw [abs_lt] at hyR
  have hm1 := C.one_le
  set y := (P.sheared.vtx h).2 with hydef
  -- the box and slit edges
  have hW : ∀ i, C.model.W.vtx i = (C.sideWalk C.sideBeta).vtx i := fun _ => rfl
  rw [walk_n C] at hy ⊢
  simp only [hW] at hy ⊢
  have notset : ∀ p : Point, |p.1| = C.radius → p ∉ C.set := fun p hp hm => by
    have := abs_fst_lt_radius_of_mem hm; linarith
  rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ (6 ≤ w ∧ w < 2 * C.m + 6) ∨
      w = 2 * C.m + 6) with rfl | rfl | rfl | rfl | rfl | rfl | ⟨h6⟩ | rfl
  · exfalso
    rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_zero, C.sideWalk_vtx_one] at hy
    grind [Chain.slitTop]
  · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_one, C.sideWalk_vtx_two] at hy ⊢
    have hx : xpClass 1 = 0 := rfl
    refine ⟨?_, by grind⟩
    all_goals grind [xv]
  · exfalso
    rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hy
    grind
  · rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_three, C.sideWalk_vtx_four] at hy ⊢
    have hx : xpClass 3 = 2 := rfl
    refine ⟨?_, by grind⟩
    all_goals grind [xv]
  · exfalso
    rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_four, C.sideWalk_vtx_five] at hy
    grind [Chain.slitTop]
  · exfalso
    rwd [Nat.mod_eq_of_lt, C.sideWalk_vtx_five, C.sideWalk_vtx_six] at hy
    simp only [Geometry.lerp, Chain.slitTop] at hy
    nlinarith
  · -- a tour edge
    obtain_i_4
    rwd [Nat.mod_eq_of_lt, show i + 6 + 1 = (i + 1) + 6 by ring,
      C.sideWalk_vtx_tour, C.sideWalk_vtx_tour] at hy ⊢
    have hseg : Geometry.lerp (C.sideTour C.sideBeta i) (C.sideTour C.sideBeta (i + 1)) t ∈
        C.chainEdge (tci C i) := by
      rw [← tour_seg C i]; exact ⟨t, ht0, ht1.le, rfl⟩
    have hcls : xpClass (i + 6) = 1 := by grind
    have hsym : xpSym C V P.n (i + 6) h = .onEdge (eIdx P.n V.s (tci C i)) h := by
      unfold xpSym; rw [ite_eq_left (by rw [hv.m]; omega), show i + 6 - 6 = i by omega]
    set e := eIdx P.n V.s (tci C i) with he
    have hen : e < P.n := auto Nat.mod_lt
    have hedge := hseg
    rw [chainEdge_eq_edge hv] at hedge
    set p := Geometry.lerp (C.sideTour C.sideBeta i) (C.sideTour C.sideBeta (i + 1)) t
    have hx : p.1 = xe P.sheared e h := by
      have := auto (rayPt_mem_edge_iff P.sheared (edge_nonhoriz hT.hD hen (by
          have := C.add_one_le; rw [hv.CQ, show P.sheared.n = P.n from shear_n _ _] at this; omega)) hy (Or.inl rfl)
        0).1
      grind
    refine ⟨?_, fun _ => ⟨⟨_, tci_lt C i, hseg⟩, by grind [symIdx], by rwa [hsym]⟩,
      by omega⟩
    grind [xpX, SymPt.eval, xv, xe]
  · -- up the slit: the top vertex
    rw [show (2 * C.m + 6 + 1) % (2 * C.m + 7) = 0 by
      rw [show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self],
      show 2 * C.m + 6 = 2 * C.m + 6 from rfl, C.sideWalk_vtx_tour _ le_rfl,
      C.sideTour_two_m, C.sideWalk_vtx_zero] at hy ⊢
    simp only [Geometry.lerp, Chain.slitTop] at hy
    have ht : t = 0 := by nlinarith
    subst ht
    have hcls : xpClass (2 * C.m + 6) = 1 := by grind
    have hsym : xpSym C V P.n (2 * C.m + 6) h = .vtx V.tv := by
      unfold xpSym; rw [ite_eq_right (by rw [hv.m]; omega)]
    rw [Geometry.lerp_zero]
    refine ⟨?_, fun _ => ⟨C.top_mem_set, by rw [hsym]; exact hT.tv_lt, ?_⟩,
      by omega⟩
    · grind [xpX, SymPt.eval, xv, TopOK.top]
    · rw [hsym]; show C.top ∈ Polygon.edge _ V.tv
      rw [← hT.top]; exact ⟨0, le_rfl, zero_le_one, by simp⟩

/-- Two horizontal segments with `a < b` are equal only if their data are. -/
theorem hseg_inj (hab : a < b) (ha'b' : a' ≤ b')
    (h : hseg y a b = hseg y' a' b') : y = y' ∧ a = a' ∧ b = b' := by
  have m1 : ((a, y) : Point) ∈ hseg y' a' b' := by grind [hseg]
  have m2 : ((b, y) : Point) ∈ hseg y' a' b' := by grind [hseg]
  have e1 : y = y' := m1.1
  subst e1
  exact ⟨rfl, le_antisymm (show ((a', y) : Point) ∈ hseg y a b by grind [hseg]).2.1 m1.2.1, le_antisymm m2.2.2 (show ((b', y) : Point) ∈ hseg y a b by grind [hseg]).2.2⟩

/-- The facts of one end of a chord. -/
def EndFacts (P : Polygon) (C : Chain) (V : QV) (w h : ℕ) : Prop :=
  C.model.pos P.sheared ⟨w, h + 1⟩ = (xv P C V w h, (P.sheared.vtx h).2) ∧
    (xpClass w = 1 → C.model.pos P.sheared ⟨w, h + 1⟩ ∈ C.set ∧
      symIdx (xpSym C V P.n w h) < P.n ∧
      C.model.pos P.sheared ⟨w, h + 1⟩ ∈ P.sheared.edge (symIdx (xpSym C V P.n w h))) ∧
    (xpClass w ≠ 1 → C.model.pos P.sheared ⟨w, h + 1⟩ ∉ C.set) ∧
    (w < 2 * C.m + 7 ∧ 0 ≤ C.model.param P.sheared ⟨w, h + 1⟩ ∧
      C.model.param P.sheared ⟨w, h + 1⟩ < 1)

/-- **A chord record is the horizontal chord of the domain between its two ends.** -/
theorem chord_facts (hT : TopOK P C V) {N : NF} (hN : C.model.IsNF P.sheared N)
    (hi : i < N.chords.length) :
    (N.chord i).h < P.n ∧ (P.sheared.vtx (N.chord i).h).2 ≤ C.top.2 ∧
    Chazelle.Chain.IsHChordIn C.dom (P.sheared.vtx (N.chord i).h).2
      (xv P C V (N.chord i).lp (N.chord i).h) (xv P C V (N.chord i).rp (N.chord i).h) ∧
    (N.chord i).toSet C.model P.sheared = hseg (P.sheared.vtx (N.chord i).h).2
      (xv P C V (N.chord i).lp (N.chord i).h) (xv P C V (N.chord i).rp (N.chord i).h) ∧
    EndFacts P C V (N.chord i).lp (N.chord i).h ∧ EndFacts P C V (N.chord i).rp (N.chord i).h := by
  have_hQn
  obtain ⟨hFam, -, hAtt, reg, -, -, -, -, -, hh, -⟩ := hN
  set ch := N.chord i with hch
  have hhn : ch.h < P.n := by have := hh i hi; grind
  obtain ⟨y', a, b, hH, hyt, hset⟩ := hFam.2.1 ⟨ch, by grind [NF.chord],
        rfl⟩
  obtain ⟨⟨hl1, hl2, hl3, hl4, -⟩, ⟨hr1, hr2, hr3, hr4, -⟩⟩ := hAtt i hi
  -- the two ends lie on the chord
  have hl : C.model.pos P.sheared ch.lpos ∈ hseg (P.sheared.vtx ch.h).2
      (C.model.pos P.sheared ch.lpos).1 (C.model.pos P.sheared ch.rpos).1 := hl4
  obtain ⟨ey⟩ := hseg_inj hH.lt hl.2.2 hset.symm
  have hnW := walk_n C
  have EL := auto end_class hT (w := ch.lp) _ hhn hl2 hl3 hl.1
  have ER := auto end_class hT (w := ch.rp) _ hhn hr2 hr3 hr4.1
  have xl : (C.model.pos P.sheared ch.lpos).1 = xv P C V ch.lp ch.h := congrArg Prod.fst EL.1
  have xr : (C.model.pos P.sheared ch.rpos).1 = xv P C V ch.rp ch.h := congrArg Prod.fst ER.1
  refine ⟨hhn, by grind, ?_, ?_, ⟨EL.1, EL.2.1, EL.2.2, by grind, hl2, hl3⟩,
    ⟨ER.1, ER.2.1, ER.2.2, by grind, hr2, hr3⟩⟩
  all_goals grind

/-! ## The comparisons of the program, geometrically -/

open Classical in
/-- **The effective origin**: the point where the ray enters the closed box (the origin itself if
it is in the box). -/
noncomputable def ζOf (C : Chain) (V : QV) (z : Point) : ℝ :=
  if V.σb = 1 then max z.1 (-C.radius) else min z.1 C.radius

/-- The origin is not past the box in the direction of the ray. -/
def NotPast (C : Chain) (V : QV) (z : Point) : Prop :=
  (V.σb = 1 → z.1 < C.radius) ∧ (V.σb ≠ 1 → -C.radius < z.1)

/-- A class-`1` end is strictly inside the box. -/
def EndGood (P : Polygon) (C : Chain) (V : QV) (w h : ℕ) : Prop :=
  xpClass w = 1 → |xpX P C V w h| < C.radius

theorem xpClass_cases (w : ℕ) : xpClass w = 0 ∨ xpClass w = 1 ∨ xpClass w = 2 := by
  grind

theorem endGtZ_iff (hσ : V.σb = 1) (hz : ZoOK C (sgnOf V.σb) z V.zo)
    (hnp : NotPast C V z) (he : EndGood P C V w h) :
    EndGtZ P C V w h ↔ ζOf C V z < xv P C V w h := by
  have hR := C.radius_pos
  have hzR := hnp.1 hσ
  unfold EndGtZ ζOf xv; rw [ite_eq_left hσ]
  rcases_xpClass_cases
  · grind
  · have hx := abs_lt.1 (he h1)
    grind [ZoOK, sgnOf]
  grind

theorem endLtZ_iff (hσ : V.σb ≠ 1) (hz : ZoOK C (sgnOf V.σb) z V.zo)
    (hnp : NotPast C V z) (he : EndGood P C V w h) :
    EndLtZ P C V w h ↔ xv P C V w h < ζOf C V z := by
  have hR := C.radius_pos
  have hzR := hnp.2 hσ
  unfold EndLtZ ζOf xv; rw [ite_eq_right hσ]
  rcases_xpClass_cases
  · grind
  · have hx := abs_lt.1 (he h1)
    grind [ZoOK, sgnOf]
  grind

theorem endGtD_iff (_he : EndGood P C V w h)
    (hD : |xe P.sheared eD V.hz| < C.radius) :
    EndGtD P C V eD w h ↔ xe P.sheared eD V.hz < xv P C V w h := by
  grind [xv, EndGtD]

/-- The ends of a chord are good. -/
theorem EndFacts.good (hE : EndFacts P C V w h) : EndGood P C V w h := by
  grind [EndGood, xv, abs_fst_lt_radius_of_mem, EndFacts]
