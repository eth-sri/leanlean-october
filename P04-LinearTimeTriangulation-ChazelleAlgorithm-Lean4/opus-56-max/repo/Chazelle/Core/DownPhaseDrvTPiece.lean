module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvTEnd

/-!
# Down-phase transition (D2), part 3: the piece of one chord record (T-R1, T-R2)

The RAM filter of the transition reads the chord records `(h, lp, rp)` of the canonical normal
form of the top chain `C` (chain model) and decides, by index arithmetic only:

* `innerE`: an end at chain walk edge `p` is **inner** if `c₀ ≤ p < c₀ + m` and it is not the
  interior walk vertex `w₀` (`p = c₀` with height vertex `h = idxI 0`);
* `keepT`: a record is kept iff one of its ends is inner;
* `mapE`: an end is mapped to the interior walk edge `p - c₀` (on the inner run) or to the last
  edge `m` (the edge `e_{n-1}`, which the chord crosses, or the vertex `w_m`);
* `trT`: the mapped triple `(h, mapE lp, mapE rp)`.

**`rec_kept`**: the mapped triple of a kept record describes an interior chord of `Q` inside the
chain chord (its piece, `Trans.pieces`), correctly attached.  **`rec_dropped`**: a dropped
record contains no interior chord.

Proof: an inner end is attached on the interior walk at the shifted position
(`Trans.Shift.sec_eq`), so it carries a piece (`Trans.piece_of_attach`, `piece_at_inner`); the
other end of the piece is the other end of the chord or a point of the open last edge
(`Trans.Top.boundary_dom`), and the mapped position has exactly that point (`other_end`, with
`inner_of_interior` for the ends of the chord that see the interior); attachment at a position
with the right point follows from the uniqueness of positions of the simple interior walk
(`attach_int`).
-/

namespace Chazelle.Core.DrvT

@[expose] public section

open Set Metric
open Chazelle.Chain (sideLeft IsHChordIn)
open Chazelle.Visibility (hseg)
open Chazelle.Geometry (lerp)

/-! ## The index functions of the filter -/

variable {q h p : ℕ} {s y a b y' a' b' u t : ℝ} {D c d : Set Point} {e z : Point} {x : ℕ × ℕ × ℕ}

/-- An end at chain walk edge `p` (height vertex `h`) is an inner end. -/
def innerE (li : Bool) (n c₀ h p : ℕ) : Bool :=
  decide (c₀ ≤ p ∧ p < c₀ + (n - 1) ∧ ¬ (p = c₀ ∧ h = idxI li n 0))

/-- The interior walk edge of an end. -/
def mapE (n c₀ p : ℕ) : ℕ := if c₀ ≤ p ∧ p < c₀ + (n - 1) then p - c₀ else n - 1

/-- A record is kept iff one of its ends is inner. -/
def keepT (li : Bool) (n c₀ : ℕ) (x : ℕ × ℕ × ℕ) : Bool :=
  innerE li n c₀ x.1 x.2.1 || innerE li n c₀ x.1 x.2.2

attribute [grind =] innerE mapE keepT

/-- The mapped triple. -/
def trT (n c₀ : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.1, mapE n c₀ x.2.1, mapE n c₀ x.2.2)

/-! ## Parameters and points -/

theorem paramI_succ (Q : Polygon) (q h : ℕ) :
    Q.interiorModel.param Q ⟨q, h + 1⟩ =
      if (Q.interiorWalk.vtx q).2 = (Q.interiorWalk.vtx ((q + 1) % Q.interiorWalk.n)).2
      then 0
      else ((Q.vtx h).2 - (Q.interiorWalk.vtx q).2) /
        ((Q.interiorWalk.vtx ((q + 1) % Q.interiorWalk.n)).2 - (Q.interiorWalk.vtx q).2) :=
  rfl

theorem paramC_succ (C : Chain) (Q : Polygon) (q h : ℕ) :
    C.model.param Q ⟨q, h + 1⟩ =
      if ((C.sideWalk C.sideBeta).vtx q).2 =
          ((C.sideWalk C.sideBeta).vtx ((q + 1) % (C.sideWalk C.sideBeta).n)).2 then 0
      else ((Q.vtx h).2 - ((C.sideWalk C.sideBeta).vtx q).2) /
        (((C.sideWalk C.sideBeta).vtx ((q + 1) % (C.sideWalk C.sideBeta).n)).2 -
          ((C.sideWalk C.sideBeta).vtx q).2) :=
  rfl

/-- The chord of a triple, in terms of the walk points. -/
theorem toSet_recOf (M : Model) (Q : Polygon) (x : ℕ × ℕ × ℕ) :
    (recOf x).toSet M Q = hseg (Q.vtx x.1).2 (M.W.sidePt x.2.1 (M.param Q ⟨x.2.1, x.1 + 1⟩)).1
      (M.W.sidePt x.2.2 (M.param Q ⟨x.2.2, x.1 + 1⟩)).1 := rfl

/-- The parameter of a point of a non-horizontal walk edge at a vertex height. -/
theorem param_of_lerp (M : Model) (Q : Polygon)
    (hne : (M.W.vtx q).2 ≠ (M.W.vtx ((q + 1) % M.W.n)).2)
    (hy : (lerp (M.W.vtx q) (M.W.vtx ((q + 1) % M.W.n)) s).2 = (Q.vtx h).2) :
    M.param Q ⟨q, h + 1⟩ = s := by
  show (if (M.W.vtx q).2 = (M.W.vtx ((q + 1) % M.W.n)).2 then 0
      else ((Q.vtx h).2 - (M.W.vtx q).2) /
        ((M.W.vtx ((q + 1) % M.W.n)).2 - (M.W.vtx q).2)) = s
  grind

/-- A horizontal segment inside another. -/
theorem hseg_sub (hab' : a' ≤ b') (h : hseg y' a' b' ⊆ hseg y a b) :
    y' = y ∧ a ≤ a' ∧ b' ≤ b := by
  have h1 := h (show ((a', y') : Point) ∈ hseg y' a' b' from ⟨rfl, le_rfl, hab'⟩)
  exact ⟨h1.1, h1.2.1, (h (show ((b', y') : Point) ∈ hseg y' a' b' from ⟨rfl, hab', le_rfl⟩)).2.2⟩

/-- A point of a horizontal segment off its open part is an end. -/
theorem hseg_end (h : IsHChordIn D y a b)
    (he : e ∈ hseg y a b) (heD : e ∉ D) : e = ((a, y)) ∨ e = ((b, y)) := by
  obtain ⟨hy, ha, hb⟩ := he
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · exfalso; apply heD
      rw [show e = ((e.1, y) : Point) from Prod.ext rfl hy]
      exact auto h.open_mem
    grind
  grind

/-- **Attachment of an interior chord at a position with the right point.** -/
theorem attach_int {Q : Polygon} (hQ : Q.Simple)
    (h : IsHChordIn (Q.filled \ Q.boundary) y a b) (hq : q < Q.n)
    (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpt : Q.interiorWalk.sidePt q u = ((a, y)) ∨
      Q.interiorWalk.sidePt q u = ((b, y))) :
    Q.interiorWalk.SideAttach (hseg y a b) q u := by
  obtain_hWs
  have_hIn
  have h' : IsHChordIn (Q.interiorWalk.filled \ Q.interiorWalk.boundary) y a b := by
    grind
  obtain ⟨ha, hb⟩ := FactsInterior.hchord_end_mem_boundary h'
  have hopen := FactsInterior.hchord_open h'
  have_hab
  have hseg_eq := FactsChain.hseg_eq_segment (y := y) h.lt.le
  have key : ∀ {e e' : Point}, WalkEnd Q.interiorWalk (hseg y a b) e →
      Q.interiorWalk.sidePt q u = e → Q.interiorWalk.SideAttach (hseg y a b) q u := by
    intro e e' hE hqe
    obtain ⟨p, t, hAt, hpt'⟩ := hE.1
    obtain ⟨hp, ht0, ht1, -⟩ := id hAt
    obtain ⟨rfl, rfl⟩ := auto FactsInterior.pos_unique hWs hp _ ht0 ht1 hu0 hu1
      (hpt'.trans hqe.symm)
    omega
  rcases hpt with hpt | hpt
  · refine key (e' := ((b, y) : Point)) ?_ hpt
    rw [hseg_eq]; exact auto FactsInterior.walkEnd
  · refine key (e' := ((a, y) : Point)) ?_ hpt
    rw [hseg_eq, Chazelle.Geometry.segment_comm]
    exact FactsInterior.walkEnd hWs hWo hab.symm hb (WalkAx.open_rev hopen)

variable {Q : Polygon} {C : Chain}

variable (hQ : Q.Simple) (T : Trans.Top Q C) (hD : Trans.DistinctH Q) {li : Bool}
  (hli : li = true ↔ Q.LeftInside)
include hQ T hD hli

omit hQ T hD hli in
/-- The interior walk vertices `0` and `m` are the ends of the last edge. -/
theorem iw_ends (_hQ : Q.Simple) (T : Trans.Top Q C) (_hD : Trans.DistinctH Q)
    (hli : li = true ↔ Q.LeftInside) :
    (Q.interiorWalk.vtx 0 = Q.vtx 0 ∨ Q.interiorWalk.vtx 0 = Q.vtx C.m) ∧
      (Q.interiorWalk.vtx C.m = Q.vtx 0 ∨ Q.interiorWalk.vtx C.m = Q.vtx C.m) := by
  have hmn := T.hm
  grind [Polygon.n, Polygon.vtx, Polygon.interiorWalk]

/-- **(E1) On the inner run** the interior parameter and point are the chain ones. -/
theorem inner_param (hp1 : c0 C li ≤ p) (hp2 : p < c0 C li + C.m) :
    Q.interiorModel.param Q ⟨p - c0 C li, h + 1⟩ = C.model.param Q ⟨p, h + 1⟩ ∧
      Q.interiorWalk.sidePt (p - c0 C li) (C.model.param Q ⟨p, h + 1⟩) =
        (C.sideWalk C.sideBeta).sidePt p (C.model.param Q ⟨p, h + 1⟩) := by
  have hmn := T.hm
  have hle := auto i0_le
  set j := p - c0 C li with hj
  have hjm : j < C.m := by omega
  have e1 : (C.sideWalk C.sideBeta).vtx p = Q.interiorWalk.vtx j := by
    rw [show p = j + c0 C li by omega]; exact vtx_c0 hQ T hD hli hjm.le
  have e2 : (C.sideWalk C.sideBeta).vtx ((p + 1) % (C.sideWalk C.sideBeta).n) =
      Q.interiorWalk.vtx ((j + 1) % Q.interiorWalk.n) := by
    rwd [Chain.sideWalk_n _ _, Nat.mod_eq_of_lt (by grind [c0]), Trans.iw_n, Nat.mod_eq_of_lt,
      show p + 1 = (j + 1) + c0 C li by omega]
    exact auto vtx_c0
  refine ⟨by grind [paramI_succ, paramC_succ], ?_⟩
  grind [Polygon.sidePt]

/-- The interior walk edges are not horizontal. -/
theorem iw_edge_ne (hq : q < Q.n) :
    (Q.interiorWalk.vtx q).2 ≠ (Q.interiorWalk.vtx ((q + 1) % Q.interiorWalk.n)).2 := by
  have hn3 := hQ.1
  rw [Trans.iw_n]
  refine iw_snd_ne T hD hli hq (auto Nat.mod_lt) ?_
  intro h
  rcases (show q + 1 < Q.n ∨ q + 1 = Q.n by omega) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at h; omega
  · rw [h1, Nat.mod_self] at h; omega

section
variable (hh : h < Q.n)
include hh

/-- **The `w₀` test**: the chain parameter at `c₀` vanishes iff the height vertex is `w₀`. -/
theorem paramC_c0_zero_iff :
    C.model.param Q ⟨c0 C li, h + 1⟩ = 0 ↔ h = idxI li Q.n 0 := by
  have_hmn_2
  have_hIn
  obtain ⟨e1, -⟩ := auto inner_param hQ T hD hli (h := h) le_rfl
  rw [← e1, Nat.sub_self, paramI_succ, ite_eq_right (iw_edge_ne hQ T hD hli (by omega))]
  rw [div_eq_zero_iff, or_iff_left (sub_ne_zero.2 (Ne.symm (iw_edge_ne hQ T hD hli (by omega)))), sub_eq_zero, auto iw_vtx_idx]
  constructor
  · intro h'
    by_contra hne
    exact hD _ _ hh (auto idxI_lt) hne h'
  grind

/-- **The test of the filter**: an inner end in geometric terms. -/
theorem innerE_iff :
    innerE li Q.n (c0 C li) h p = true ↔
      (c0 C li ≤ p ∧ p < c0 C li + C.m ∧
        ¬ (p = c0 C li ∧ C.model.param Q ⟨p, h + 1⟩ = 0)) := by
  have hmn := T.hm
  grind [paramC_c0_zero_iff]

end

omit hQ T hD hli in
theorem mapE_eq (T : Trans.Top Q C)
    (_hli : li = true ↔ Q.LeftInside) (p : ℕ) :
    mapE Q.n (c0 C li) p = if c0 C li ≤ p ∧ p < c0 C li + C.m then p - c0 C li else C.m := by
  have hmn := T.hm
  grind

section
variable (hc : c ∈ C.model.Adm) (hA : (C.sideWalk C.sideBeta).SideAttach c p t)
include hc hA

/-- **A piece at an inner end.** -/
theorem piece_at_inner
    (hp1 : c0 C li ≤ p)
    (hp2 : p < c0 C li + C.m) (hp3 : ¬ (p = c0 C li ∧ t = 0)) :
    ∃ y a b, IsHChordIn (Q.filled \ Q.boundary) y a b ∧ hseg y a b ⊆ c ∧
      ((C.sideWalk C.sideBeta).sidePt p t = ((a, y)) ∨
        (C.sideWalk C.sideBeta).sidePt p t = ((b, y))) := by
  have hmn := T.hm
  have H := auto shift_c0
  have_hIn
  set j := p - c0 C li with hj
  have hpj : p = j + c0 C li := by omega
  obtain ⟨hp, ht0, ht1, -⟩ := id hA
  have hpt : Q.interiorWalk.sidePt j t = (C.sideWalk C.sideBeta).sidePt p t := by
    rw [hpj, H.pt_eq T (by omega)]
  have hnD : Q.interiorWalk.sidePt j t ∉ C.dom := by
    rw [hpt]; exact (walkAx_chainModel (by rw [T.hP]; omega)).trace p hp t ht0 ht1.le
  obtain ⟨d, ⟨⟨y, a, b, hch, rfl⟩, c', hc', hdc⟩, hAd⟩ :=
    auto Trans.piece_of_attach hQ T _
      (mem_singleton c) (by
      refine ExtG.attach_of_sector hpt (fun x hx => ?_) (by omega) ht0 ht1 hA
      rw [hpj] at hx
      exact (H.sec_eq T hQ (by omega) ht0 ht1 (by grind) x).1 hx)
  rw [mem_singleton_iff.1 hc'] at hdc
  refine ⟨y, a, b, hch, hdc, ?_⟩
  rw [← hpt]
  exact hseg_end hch hAd.2.2.2.1 fun h => hnD (T.interior_sub_dom hQ h)

/-- **The ends of the chord that see the interior but are not inner** are `w₀` or `w_m`. -/
theorem special_end
    (hnear : ∃ r > 0, ∀ x ∈ c, x ≠ (C.sideWalk C.sideBeta).sidePt p t →
      dist x ((C.sideWalk C.sideBeta).sidePt p t) < r → x ∈ Q.filled \ Q.boundary)
    (hnI : ¬ (c0 C li ≤ p ∧ p < c0 C li + C.m ∧ ¬ (p = c0 C li ∧ t = 0))) :
    (p = c0 C li ∧ t = 0 ∧ (C.sideWalk C.sideBeta).sidePt p t = Q.interiorWalk.vtx 0) ∨
      (p = c0 C li + C.m ∧ t = 0 ∧
        (C.sideWalk C.sideBeta).sidePt p t = Q.interiorWalk.vtx C.m) := by
  obtain ⟨h1, h2, h3⟩ := auto inner_of_interior
  rcases h2.lt_or_eq with h2 | h2
  · have h4 : p = c0 C li ∧ t = 0 := by
      grind
    obtain ⟨rfl, rfl⟩ := h4
    left
    refine ⟨rfl, rfl, ?_⟩
    rw [Chazelle.Chain.sidePt_zero]
    have := vtx_c0 hQ T hD hli (Nat.zero_le _)
    grind
  · have ht := h3 h2
    subst ht
    right
    refine ⟨h2, rfl, ?_⟩
    rw [Chazelle.Chain.sidePt_zero, h2]
    have := vtx_c0 hQ T hD hli le_rfl
    grind

end

/-- **The point of the open last edge** at a vertex height is at the mapped position `m`. -/
theorem last_edge_pt (hs : s ∈ Ioo 0 1)
    (hy : (lerp (Q.vtx C.m) (Q.vtx 0) s).2 = (Q.vtx h).2) :
    0 ≤ Q.interiorModel.param Q ⟨C.m, h + 1⟩ ∧ Q.interiorModel.param Q ⟨C.m, h + 1⟩ < 1 ∧
      Q.interiorWalk.sidePt C.m (Q.interiorModel.param Q ⟨C.m, h + 1⟩) =
        lerp (Q.vtx C.m) (Q.vtx 0) s := by
  have hmn := T.hm
  have hwrap : (C.m + 1) % Q.interiorWalk.n = 0 := by rw [Trans.iw_n, ← hmn, Nat.mod_self]
  have hne := iw_edge_ne hQ T hD hli (q := C.m) (by omega)
  have hv0 := auto iw_vtx_idx hli (j := 0)
  have hvm := auto iw_vtx_idx hli (j := C.m)
  unfold idxI at hv0 hvm
  by_cases hl : li = true
  · rw [ite_eq_left hl] at hv0 hvm
    have hpar : Q.interiorModel.param Q ⟨C.m, h + 1⟩ = s := by
      refine param_of_lerp Q.interiorModel Q hne ?_
      grind [Polygon.interiorModel]
    grind [Polygon.sidePt]
  · have hpar : Q.interiorModel.param Q ⟨C.m, h + 1⟩ = 1 - s := by
      refine param_of_lerp Q.interiorModel Q hne ?_
      grind [Polygon.interiorModel]
    grind [Polygon.sidePt]

set_option hygiene false

local macro "have_hh" : tactic => `(tactic| (
    have hh' := hD C.m 0 (by omega) (by omega) (by omega)))

local macro "obtain_y_5" : tactic => `(tactic| (
    obtain ⟨y, a, b, hch, hcab, hy, heL, heR⟩ := rec_chord hcA hatt
    obtain ⟨hAL, hAR⟩ := hatt))

/-- **The mapped position of an end that is not inner** has the point of the corresponding
end of the piece: the end of the chord itself (if the chord sees the interior there) or the
crossing with the open last edge. -/
theorem other_end (hc : hseg y a b ∈ C.model.Adm)
    (hy : (Q.vtx h).2 = y)
    (hA : (C.sideWalk C.sideBeta).SideAttach (hseg y a b) p (C.model.param Q ⟨p, h + 1⟩))
    (hnI : ¬ (c0 C li ≤ p ∧ p < c0 C li + C.m ∧
      ¬ (p = c0 C li ∧ C.model.param Q ⟨p, h + 1⟩ = 0)))
 (hzy : z.2 = y)
    (hcase : (z = (C.sideWalk C.sideBeta).sidePt p (C.model.param Q ⟨p, h + 1⟩) ∧
        ∃ r > 0, ∀ x ∈ hseg y a b, x ≠ z → dist x z < r → x ∈ Q.filled \ Q.boundary) ∨
      (z ∈ C.dom ∧ z ∈ Q.boundary)) :
    0 ≤ Q.interiorModel.param Q ⟨mapE Q.n (c0 C li) p, h + 1⟩ ∧
      Q.interiorModel.param Q ⟨mapE Q.n (c0 C li) p, h + 1⟩ < 1 ∧
      Q.interiorWalk.sidePt (mapE Q.n (c0 C li) p)
        (Q.interiorModel.param Q ⟨mapE Q.n (c0 C li) p, h + 1⟩) = z := by
  have_hmn_2
  have_hIn
  rw [mapE_eq T hli]
  set t := C.model.param Q ⟨p, h + 1⟩ with ht
  have hA' := hA
  obtain ⟨hp, ht0, ht1, hmem, -⟩ := hA'
  rcases hcase with ⟨rfl, hnear⟩ | ⟨hzD, hzb⟩
  · rcases auto special_end with ⟨rfl, -, hpt⟩ | ⟨rfl, ht0'⟩
    · rwd [ite_eq_left]
      obtain ⟨e1⟩ := auto inner_param hQ T hD hli (h := h) le_rfl
      grind
    · rwd [ite_eq_right]
      have hpar : Q.interiorModel.param Q ⟨C.m, h + 1⟩ = 0 := by
        refine param_of_lerp Q.interiorModel Q (iw_edge_ne hQ T hD hli (by omega)) ?_
        grind [Polygon.interiorModel]
      grind [Polygon.sidePt]
  · obtain ⟨s, hs, rfl⟩ := T.boundary_dom hzb hzD
    have_hh
    rw [ite_eq_right (by
        rintro ⟨h1⟩
        have h3 : p = c0 C li ∧ t = 0 := by
          grind
        obtain ⟨rfl, ht0'⟩ := h3
        have hy0 : (Q.interiorWalk.vtx 0).2 = y := by rw [← show (C.sideWalk C.sideBeta).sidePt (c0 C li) t = Q.interiorWalk.vtx 0 by
                                                            rw [ht0', Chazelle.Chain.sidePt_zero]
                                                            have := vtx_c0 hQ T hD hli (Nat.zero_le _)
                                                            grind]; exact hmem.1
        rcases (auto iw_ends).1 with e | e <;> grind
        all_goals grind)]
    exact auto last_edge_pt

section
variable (_hQ : Q.Simple) (_T : Trans.Top Q C) (_hD : Trans.DistinctH Q)
include _hQ _T _hD

omit hQ T hD hli in
/-- The piece of a chord of the chain model, as a horizontal segment. -/
theorem piece_bounds
    (_hli : li = true ↔ Q.LeftInside)
    (hch' : IsHChordIn (Q.filled \ Q.boundary) y' a' b')
    (hsub : hseg y' a' b' ⊆ hseg y a b) : y' = y ∧ a ≤ a' ∧ b' ≤ b :=
  hseg_sub hch'.lt.le hsub

omit hQ T hD in
omit hli in
/-- The end of a piece is a boundary point of `Q`. -/
theorem piece_ends_bd
    (hch : IsHChordIn (Q.filled \ Q.boundary) y a b) :
    ((a, y)) ∈ Q.boundary ∧ ((b, y)) ∈ Q.boundary :=
  FactsInterior.hchord_end_mem_boundary hch

end

/-- **The mapped end of a record**: for a piece `[a', b'] × {y}` of the chord of a record and
an end of the record, the mapped position has the point of the corresponding end of the
piece.  `hcorr` says which end: the end `e` of the chord and the end `z` of the piece, with the
part of the chord between them outside the piece. -/
theorem mapped_end (hc : hseg y a b ∈ C.model.Adm)
    (hch : IsHChordIn C.dom y a b) (hy : (Q.vtx h).2 = y)
    (hA : (C.sideWalk C.sideBeta).SideAttach (hseg y a b) p (C.model.param Q ⟨p, h + 1⟩))
 (hch' : IsHChordIn (Q.filled \ Q.boundary) y a' b')
    (hsub : hseg y a' b' ⊆ hseg y a b)
    (hz : z = ((a', y)) ∧ (C.sideWalk C.sideBeta).sidePt p
        (C.model.param Q ⟨p, h + 1⟩) = ((a, y)) ∨
      z = ((b', y)) ∧ (C.sideWalk C.sideBeta).sidePt p
        (C.model.param Q ⟨p, h + 1⟩) = ((b, y))) :
    0 ≤ Q.interiorModel.param Q ⟨mapE Q.n (c0 C li) p, h + 1⟩ ∧
      Q.interiorModel.param Q ⟨mapE Q.n (c0 C li) p, h + 1⟩ < 1 ∧
      Q.interiorWalk.sidePt (mapE Q.n (c0 C li) p)
        (Q.interiorModel.param Q ⟨mapE Q.n (c0 C li) p, h + 1⟩) = z := by
  have_hmn_2
  have_hh
  obtain ⟨-, ha', hb'⟩ := auto piece_bounds
  have hlt' := hch'.lt
  obtain ⟨hzbA, hzbB⟩ := auto piece_ends_bd
  set t := C.model.param Q ⟨p, h + 1⟩ with ht
  have hA' := hA
  obtain ⟨hp, ht0, ht1, -⟩ := hA'
  by_cases hI : c0 C li ≤ p ∧ p < c0 C li + C.m ∧ ¬ (p = c0 C li ∧ t = 0)
  · -- an inner end: the piece there is this piece
    obtain ⟨h1, h2, h3⟩ := hI
    obtain ⟨y'', a'', b'', hch'', hsub'', hend⟩ := auto piece_at_inner
    obtain ⟨rfl, rfl, rfl⟩ := Merge.hseg_inj hch''.lt.le (Trans.one_piece hQ T hh' hch ⟨y'', a'', b'', hch'', rfl⟩ ⟨y, a', b', hch', rfl⟩
        hsub'' hsub)
    grind [inner_param]
  · -- not inner: the chord's end or the crossing with the last edge
    refine other_end hQ T hD hli hc hy hA hI (by grind) ?_
    rcases hz with ⟨rfl, hpt⟩ | ⟨rfl, hpt⟩
    · rcases ha'.lt_or_eq with hlt | heq
      · right
        exact ⟨hch.open_mem a' hlt (by linarith), hzbA⟩
      · left
        subst heq
        refine ⟨hpt.symm, b' - a, by linarith, fun x hx hxe hxd => ?_⟩
        obtain ⟨hxy, hxa, -⟩ := hx
        have hx1 : x.1 ≠ a := by grind
        have hd : |x.1 - a| < b' - a := by
          have := hxd
          rw [Prod.dist_eq, Real.dist_eq] at this
          grind
        rw [abs_of_nonneg (by linarith)] at hd
        rw [show x = ((x.1, y) : Point) from Prod.ext rfl hxy]
        exact auto hch'.open_mem _ _ (by linarith)
    · rcases hb'.lt_or_eq with hlt | heq
      · right
        exact ⟨hch.open_mem b' (by linarith) hlt, hzbB⟩
      · left
        subst heq
        refine ⟨hpt.symm, b' - a', by linarith, fun x hx hxe hxd => ?_⟩
        obtain ⟨hxy, -, hxb⟩ := hx
        have hd : |x.1 - b'| < b' - a' := by
          have := hxd
          rw [Prod.dist_eq, Real.dist_eq] at this
          grind
        rw [abs_of_nonpos (by linarith)] at hd
        rw [show x = ((x.1, y) : Point) from Prod.ext rfl hxy]
        exact hch'.open_mem _ (by linarith) (auto lt_of_le_of_ne)

omit hQ T hD hli in
/-- The chord of a record of the chain model, with its two ends. -/
theorem rec_chord
    (hcA : (recOf x).toSet C.model Q ∈ C.model.Adm)
    (hatt : (recOf x).Attached C.model Q) :
    ∃ y a b, IsHChordIn C.dom y a b ∧ (recOf x).toSet C.model Q = hseg y a b ∧
      (Q.vtx x.1).2 = y ∧
      (C.sideWalk C.sideBeta).sidePt x.2.1 (C.model.param Q ⟨x.2.1, x.1 + 1⟩) =
        ((a, y)) ∧
      (C.sideWalk C.sideBeta).sidePt x.2.2 (C.model.param Q ⟨x.2.2, x.1 + 1⟩) =
        ((b, y)) := by
  obtain ⟨y, a, b, hch, -, hcab⟩ := hcA
  have hcab' := hcab
  rw [toSet_recOf] at hcab'
  obtain ⟨hy⟩ := Merge.hseg_inj hch.lt.le hcab'.symm
  obtain ⟨⟨-, -, -, hmL, -⟩, ⟨-, -, -, hmR, -⟩⟩ := hatt
  grind [CRec.rpos, recOf, hseg, Chain.model, CRec.lpos]

section
variable (hx : x.1 < Q.n) (hcA : (recOf x).toSet C.model Q ∈ C.model.Adm)
  (hatt : (recOf x).Attached C.model Q)
include hx hcA hatt

/-- **A kept record**: its mapped triple is a correctly attached interior chord inside its
chord. -/
theorem rec_kept
    (hk : keepT li Q.n (c0 C li) x = true) :
    (recOf (trT Q.n (c0 C li) x)).toSet Q.interiorModel Q ∈ Q.interiorModel.Adm ∧
      (recOf (trT Q.n (c0 C li) x)).toSet Q.interiorModel Q ⊆
        (recOf x).toSet C.model Q ∧
      (recOf (trT Q.n (c0 C li) x)).Attached Q.interiorModel Q := by
  obtain_y_5
  rw [hcab] at hAL hAR hcA
  -- a piece, at an inner end
  have hpiece : ∃ a' b', IsHChordIn (Q.filled \ Q.boundary) y a' b' ∧
      hseg y a' b' ⊆ hseg y a b := by
    have hk' : innerE li Q.n (c0 C li) x.1 x.2.1 = true ∨
        innerE li Q.n (c0 C li) x.1 x.2.2 = true := by
      grind
    rcases hk' with hk' | hk'
    · obtain ⟨h1, h2, h3⟩ := (innerE_iff hQ T hD hli hx).1 hk'
      obtain ⟨y', a', b', hch', hsub, -⟩ := piece_at_inner hQ T hD hli hcA hAL h1 h2 h3
      obtain ⟨rfl, -⟩ := auto piece_bounds
      grind
    · obtain ⟨h1, h2, h3⟩ := (innerE_iff hQ T hD hli hx).1 hk'
      obtain ⟨y', a', b', hch', hsub, -⟩ := auto piece_at_inner
      obtain ⟨rfl, -⟩ := auto piece_bounds
      grind
  obtain ⟨a', b', hch', hsub⟩ := hpiece
  obtain ⟨hl0⟩ := mapped_end hQ T hD hli hcA hch hy (p := x.2.1) hAL hch' hsub
    (Or.inl ⟨rfl, heL⟩)
  obtain ⟨hr0⟩ := mapped_end hQ T hD hli hcA hch hy (p := x.2.2) hAR hch' hsub
    (Or.inr ⟨rfl, heR⟩)
  have hset : (recOf (trT Q.n (c0 C li) x)).toSet Q.interiorModel Q = hseg y a' b' := by
    grind [toSet_recOf, trT, Polygon.interiorModel]
  refine ⟨by grind [Polygon.interiorModel], by grind, by grind [recOf, trT, attach_int, Polygon.interiorModel, CRec.lpos], ?_⟩
  grind [CRec.rpos, recOf, trT, attach_int, Polygon.interiorModel]

/-- **A dropped record** contains no interior chord. -/
theorem rec_dropped
    (hk : keepT li Q.n (c0 C li) x = false)
 (hd : d ∈ Q.interiorModel.Adm)
    (hdc : d ⊆ (recOf x).toSet C.model Q) : False := by
  have_hmn_2
  have_hh
  obtain_y_5
  rw [hcab] at hAL hAR hcA hdc
  replace hAL : (C.sideWalk C.sideBeta).SideAttach (hseg y a b) x.2.1
      (C.model.param Q ⟨x.2.1, x.1 + 1⟩) := hAL
  replace hAR : (C.sideWalk C.sideBeta).SideAttach (hseg y a b) x.2.2
      (C.model.param Q ⟨x.2.2, x.1 + 1⟩) := hAR
  obtain ⟨y', a', b', hch', rfl⟩ := hd
  obtain ⟨hyy, ha'⟩ := auto piece_bounds
  rw [hyy] at hch' hdc
  have hlt' := hch'.lt
  obtain ⟨hzbA⟩ := auto piece_ends_bd
  have hlast : ∀ e : ℝ, a < e → e < b → ((e, y) : Point) ∈ Q.boundary →
      ∃ s ∈ Ioo 0 1, ((e, y) : Point) = lerp (Q.vtx C.m) (Q.vtx 0) s :=
    fun e h1 h2 hb => T.boundary_dom hb (hch.open_mem e h1 h2)
  -- an end of the piece at an end of the chord is `w₀` or `w_m`
  have hvL : a' = a → ((a, y) : Point) = Q.interiorWalk.vtx 0 ∨
      ((a, y) : Point) = Q.interiorWalk.vtx C.m := by
    intro heq
    subst heq
    have hnear : ∃ r > 0, ∀ z ∈ hseg y a' b, z ≠ (C.sideWalk C.sideBeta).sidePt x.2.1
        (C.model.param Q ⟨x.2.1, x.1 + 1⟩) →
        dist z ((C.sideWalk C.sideBeta).sidePt x.2.1
          (C.model.param Q ⟨x.2.1, x.1 + 1⟩)) < r → z ∈ Q.filled \ Q.boundary := by
      rw [heL]
      refine ⟨b' - a', by linarith, fun z hz hze hzd => ?_⟩
      obtain ⟨hzy, hza, -⟩ := hz
      have hz1 : z.1 ≠ a' := by grind
      have hd : |z.1 - a'| < b' - a' := by
        rw [Prod.dist_eq, Real.dist_eq] at hzd
        grind
      rw [abs_of_nonneg (by linarith)] at hd
      rw [show z = ((z.1, y) : Point) from Prod.ext rfl hzy]
      exact auto hch'.open_mem _ _ (by linarith)
    grind [special_end, innerE_iff]
  have hvR : b' = b → ((b, y) : Point) = Q.interiorWalk.vtx 0 ∨
      ((b, y) : Point) = Q.interiorWalk.vtx C.m := by
    intro heq
    subst heq
    have hnear : ∃ r > 0, ∀ z ∈ hseg y a b', z ≠ (C.sideWalk C.sideBeta).sidePt x.2.2
        (C.model.param Q ⟨x.2.2, x.1 + 1⟩) →
        dist z ((C.sideWalk C.sideBeta).sidePt x.2.2
          (C.model.param Q ⟨x.2.2, x.1 + 1⟩)) < r → z ∈ Q.filled \ Q.boundary := by
      rw [heR]
      refine ⟨b' - a', by linarith, fun z hz hze hzd => ?_⟩
      obtain ⟨hzy, -, hzb⟩ := hz
      have hd : |z.1 - b'| < b' - a' := by
        rw [Prod.dist_eq, Real.dist_eq] at hzd
        grind
      rw [abs_of_nonpos (by linarith)] at hd
      rw [show z = ((z.1, y) : Point) from Prod.ext rfl hzy]
      exact hch'.open_mem _ (by linarith) (auto lt_of_le_of_ne)
    grind [special_end, innerE_iff]
  -- heights
  have hends := auto iw_ends
  grind
