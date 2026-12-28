module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseExitEdge
public import Chazelle.Core.DownPhaseDrvCount
public import Chazelle.Core.DownPhaseHostChain
public import Chazelle.Core.DownPhaseDrvRObl

/-!
# Down phase, math (H-R1, H-R2): host descriptions of a region

The driver writes, for a region `R` of the interior family `S` of a counterclockwise polygon `Q`
(`LeftInside Q`, so the interior walk is `Q` itself), a host description `H` whose points, in
order, are the host keys `hk 0 < hk 1 < … < hk (nk - 1)` of `R` (design
`docs/design-downphase-driver.md` §4.2 (c)), each written as a symbolic point:

* a walk vertex `k` strictly inside an arc of `R` as `.vtx k`;
* an attachment key `p + t` of an exit chord of `R` (walk edge `p`, parameter `t ∈ [0, 1)`) as
  `.onEdge e h`, with `h` a vertex at the height of the chord and `e = p`, except at a vertex
  (`t = 0`) that ends an arc of `R`, where `e = p - 1 (mod n)` (the edge the arc arrives on).

This is `RepPt` (one point) and `HostRep` (the whole list).  Then (`DistinctHeights Q`):

* **H-R1** `hostPoly_of_rep`: `H.poly Q = hostPoly Q S R` (so a chain `⟨H.poly Q, (g + 1) % nk,
  nk - 1⟩` is `hostChain Q S R g`);
* **H-R2** `hostRegular_of_rep`: `HostRegular Q.n H`.

The clockwise case is the counterclockwise one for `Q.mir`, `mirF S`, `mir '' R`
(`DownDrv.hostPoly_desc_mir`, `DownDrv.extractOK_cw`).

Tools for the driver: `exitKey_not_vtxKey`, `not_arcGap_both` (an exit key does not both end
and start an arc gap), `arcGap_of_isArc_start`, `isArc_start_of_arcGap`, `arcGap_prev_of_isArc_end`,
`isArc_end_of_arcGap_prev` (arc gaps at an exit key are the arcs of `R` starting or ending there).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost

variable {N i n p q k h : ℕ} {li : Bool} {x y : ℝ} {s s' : SymPt}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- The index before `i`, cyclically modulo `N`. -/
def prevIdx (N i : ℕ) : ℕ := (i + N - 1) % N

attribute [grind =] prevIdx

theorem prevIdx_succ (hi : i < N) : prevIdx N ((i + 1) % N) = i := by
  unfold prevIdx
  by_cases h : i + 1 < N
  · rw [Nat.mod_eq_of_lt h, show i + 1 + N - 1 = i + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show i + 1 = N by omega, Nat.mod_self, show 0 + N - 1 = i by omega, Nat.mod_eq_of_lt hi]

theorem prevIdx_lt (hN : 0 < N) : prevIdx N i < N := Nat.mod_lt _ hN

theorem succ_prevIdx (hi : i < N) : (prevIdx N i + 1) % N = i := by
  unfold prevIdx
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rw [show (0 + N - 1) % N = N - 1 by rw [Nat.zero_add]; exact auto Nat.mod_eq_of_lt, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]
  · rw [show (i + N - 1) % N = i - 1 by
        rwd [show i + N - 1 = (i - 1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt], Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hi]

/-! ## Walk and polygon indices -/

open DrvR (ivB qE)

theorem ivB_lt (li : Bool) (hp : p < n) : ivB li n p < n := by
  grind [ivB]

theorem qE_lt (li : Bool) (hp : p < n) : qE li n p < n := by
  grind [qE]

/-- **The ends of a walk edge**: walk edge `p` joins the vertices `ivB p`, `ivB (p + 1)` of `Q`,
which are the ends of the edge `qE p` of `Q` (in one order or the other). -/
theorem edge_ends (li : Bool) (hn : 2 ≤ n) (hp : p < n) :
    (ivB li n p = qE li n p ∧ ivB li n ((p + 1) % n) = (qE li n p + 1) % n) ∨
      (ivB li n p = (qE li n p + 1) % n ∧ ivB li n ((p + 1) % n) = qE li n p) := by
  unfold ivB qE
  cases li with
  | false =>
    right
    simp only [Bool.false_eq_true, ite_false]
    by_cases h : p + 1 < n
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h, auto Nat.mod_eq_of_lt]
      omega
    · have hp' : p = n - 1 := by omega
      subst hp'
      rw [ite_eq_right h, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      omega
  | true =>
    grind

theorem ivB_inj (li : Bool) (hp : p < n) (hq : q < n) (h : ivB li n p = ivB li n q) :
    p = q := by
  unfold ivB at h; grind

/-- The interior walk lists the vertices of `Q` in the order `ivB`. -/
theorem walk_vtx (hli : li = true ↔ Q.LeftInside) (hk : k < Q.n) :
    Q.interiorWalk.vtx k = Q.vtx (ivB li Q.n k) := by
  grind [Polygon.n, ivB, Polygon.vtx, Polygon.interiorWalk]

theorem walk_n (Q : Polygon) : Q.interiorWalk.n = Q.n := Mir.interiorWalk_n Q

section
variable (hli : li = true ↔ Q.LeftInside) (hn : 3 ≤ Q.n) (hdh : Q.DistinctHeights) (hp : p < Q.n)
include hli hn hdh hp

/-- **The symbolic point of a position on a walk edge**: `.onEdge (qE p) h` evaluates to the
point of walk edge `p` at the height of `h`. -/
theorem eval_onEdge
    (t : ℝ)
    (hy : (Q.vtx h).2 = (Q.interiorWalk.sidePt p t).2) :
    (SymPt.onEdge (qE li Q.n p) h).eval Q = Q.interiorWalk.sidePt p t := by
  have hp1 : (p + 1) % Q.n < Q.n := Nat.mod_lt _ (by omega)
  have hv0 := walk_vtx hli hp
  have hv1 := walk_vtx hli hp1
  have hd :=
    hdh _ _ (ivB_lt li hp) (ivB_lt li hp1) (by
      intro h'
      have := ivB_inj li hp hp1 h'
      by_cases h1 : p + 1 < Q.n
      · rw_mod_eq_of_lt
      · rw [show p + 1 = Q.n by omega, Nat.mod_self] at this; omega)
  grind [SymPt.eval, Polygon.sidePt, edgeXAt, Visibility.xAt, edge_ends, walk_n, Polygon.edgeX]

/-- **The symbolic point of an arc end at a walk vertex**: `.onEdge (qE (p - 1)) h` evaluates to
walk vertex `p`. -/
theorem eval_onEdge_prev
    (hy : (Q.vtx h).2 = (Q.interiorWalk.vtx p).2) :
    (SymPt.onEdge (qE li Q.n ((p + Q.n - 1) % Q.n)) h).eval Q = Q.interiorWalk.vtx p := by
  have hq : (p + Q.n - 1) % Q.n < Q.n := auto Nat.mod_lt
  have hs : Q.interiorWalk.sidePt ((p + Q.n - 1) % Q.n) 1 = Q.interiorWalk.vtx p := by
    grind [Polygon.sidePt, succ_prevIdx, walk_n]
  grind [eval_onEdge]

end

/-! ## Representing host keys -/

/-- **The symbolic point `s` represents the host key `hk i` of `R`** (`li` the `LeftInside` bit;
see the module doc): a vertex key `k` as `.vtx (ivB k)`, an exit key `p + t` as
`.onEdge (qE e) h` with `h` at the height of the point and `e = p`, or `e = p - 1` for a vertex
key (`t = 0`) that ends an arc gap. -/
def RepPt (li : Bool) (Q : Polygon) (S : Set (Set Point)) (R : Set Point) (i : ℕ) (s : SymPt) :
    Prop :=
  (hk Q.interiorModel S R i ∈ vtxKeys Q.interiorModel S R ∧
      s = .vtx (ivB li Q.n ⌊hk Q.interiorModel S R i⌋₊)) ∨
    (hk Q.interiorModel S R i ∈ exitKeys Q.interiorModel S R ∧ ∃ h, h < Q.n ∧
      (Q.vtx h).2 = (hostPt Q.interiorModel.W (hk Q.interiorModel S R i)).2 ∧
      ((hk Q.interiorModel S R i = ⌊hk Q.interiorModel S R i⌋₊ ∧
          ArcGap Q.interiorModel S R (prevIdx (nk Q.interiorModel S R) i) ∧
          s = .onEdge (qE li Q.n ((⌊hk Q.interiorModel S R i⌋₊ + Q.n - 1) % Q.n)) h) ∨
        (¬ (hk Q.interiorModel S R i = ⌊hk Q.interiorModel S R i⌋₊ ∧
            ArcGap Q.interiorModel S R (prevIdx (nk Q.interiorModel S R) i)) ∧
          s = .onEdge (qE li Q.n ⌊hk Q.interiorModel S R i⌋₊) h)))

/-! ## Keys -/

/-- A vertex key is a walk vertex. -/
theorem vtxKey_nat {M : Model} {F : Set (Set Point)} {U : Set Point}
    (hx : x ∈ vtxKeys M F U) : x = ⌊x⌋₊ := by
  obtain ⟨k, -, rfl, -⟩ := hx
  rw [Nat.floor_natCast]

/-- **Keys with no walk vertex strictly between them** (cyclically): the second one is on the
walk edge of the first one, after it, or it is the next walk vertex. -/
theorem noInt_cases (hx0 : 0 ≤ x) (hxn : x < n) (hy0 : 0 ≤ y) (hyn : y < n)
    (hxy : x ≠ y) (h : ∀ k, k < n → ¬ sideInArc x y k) :
    (x < y ∧ ⌊y⌋₊ = ⌊x⌋₊) ∨ y = (((⌊x⌋₊ + 1) % n : ℕ)) := by
  set p := ⌊x⌋₊ with hp
  have hxp : x < p + 1 := Nat.lt_floor_add_one x
  have hpn : p < n := by
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hx0) hxn)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · -- `x < y`
    by_cases hfl : ⌊y⌋₊ = p
    · grind
    · right
      have hpy' : ((p + 1 : ℕ)) ≤ y :=
        le_trans (by exact_mod_cast (by
                         have : p ≤ ⌊y⌋₊ := Nat.floor_le_floor hlt.le
                         omega)) (Nat.floor_le hy0)
      have hp1n : p + 1 < n := by
        exact_mod_cast (lt_of_le_of_lt hpy' hyn)
      rcases hpy'.lt_or_eq with h1 | h1
      · grind [sideInArc]
      · rw [Nat.mod_eq_of_lt hp1n, h1]
  · -- `y < x`: the interval wraps
    right
    by_cases hp1 : p + 1 < n
    · grind [sideInArc]
    · rw_p
      push_cast
      rcases hy0.lt_or_eq with h0 | h0
      · exfalso
        apply h 0 (by omega)
        grind [sideInArc]
      grind

section

variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

section
variable (hi : i < nk Q.interiorModel S R)
include hi

/-- **An exit key does not both end an arc gap and start one**: the exit chord attached there
gives a chord gap on one of the two sides. -/
theorem not_arcGap_both
    (hx : hk Q.interiorModel S R i ∈ exitKeys Q.interiorModel S R)
    (hA : ArcGap Q.interiorModel S R i)
    (hB : ArcGap Q.interiorModel S R (prevIdx (nk Q.interiorModel S R) i)) : False := by
  set_I
  have_hF
  have_h3_2
  obtain ⟨c, hc, htouch, p, t, hAt, hxe⟩ := hx
  obtain ⟨j, hj, pa, pb, ta, tb, hAa, hAb, ea, eb, hne', -⟩ :=
    exit_chordGap hM hF hfin hR (by omega) hc htouch
  have_hgap
  have hxa : hk I S R i ∈ DownDrv.attachKeys I c := ⟨p, t, hAt, hxe⟩
  have_h1_2
  · have := hk_inj hM hF hfin hi hj e
    subst this
    exact auto not_arc_and_chord hM hF hfin _ hj hA hgap
  · rw [hk_inj hM hF hfin hi hsj e, prevIdx_succ hj] at hB
    exact auto not_arc_and_chord hM hF hfin _ hj hB hgap

/-- In an arc gap, no walk vertex lies strictly between the two keys. -/
theorem arcGap_noInt
    (hA : ArcGap Q.interiorModel S R i) (k : ℕ) (hkn : k < Q.interiorModel.W.n) :
    ¬ sideInArc (hk Q.interiorModel S R i)
      (hk Q.interiorModel S R ((i + 1) % nk Q.interiorModel S R)) k := by
  have h3 := auto three_le_nk
  intro hin
  obtain ⟨a, b, harc, hsub⟩ := hA
  refine auto hk_gap (walkAx_interiorModel hQ) hFam.2.1 hFam.1 hi
    (Or.inr ⟨k, hkn, rfl, a, b, harc, hsub k (Nat.cast_nonneg k) (by exact_mod_cast hkn) hin⟩)

end

omit hQ hFam hne hR in
/-- **H-R1, one point**: a representing symbolic point evaluates to the host point. -/
theorem rep_eval (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S)
 (hli : li = true ↔ Q.LeftInside)
    (hdh : Q.DistinctHeights)
 (hi : i < nk Q.interiorModel S R) (hs : RepPt li Q S R i s) :
    s.eval Q = hostPt Q.interiorModel.W (hk Q.interiorModel S R i) := by
  have hn3 := Chazelle.Jordan.simple_three_le hQ
  have hb := hostKeys_bounds (hk_mem (walkAx_interiorModel hQ) hFam.2.1 hFam.1 hi)
  have hW : Q.interiorModel.W = Q.interiorWalk := rfl
  rw [hW, walk_n] at hb
  rw [hW]
  rcases hs with ⟨hv, rfl⟩ | ⟨-, h, -, hy, (⟨hint, -, rfl⟩ | ⟨-, rfl⟩)⟩
  · obtain ⟨k, hk, hxk, -⟩ := hv
    rw [hxk, Nat.floor_natCast]
    rw [hW, walk_n] at hk
    show Q.vtx (ivB li Q.n k) = _
    rw [← walk_vtx hli hk]
    unfold hostPt
    rw [Nat.floor_natCast, sub_self, Chazelle.Chain.sidePt_zero]
  · set x := hk Q.interiorModel S R i
    have hp : ⌊x⌋₊ < Q.n := by
      have : (⌊x⌋₊ : ℝ) < Q.n := by grind
      exact_mod_cast this
    have hpt : hostPt Q.interiorWalk x = Q.interiorWalk.vtx ⌊x⌋₊ := by
      unfold hostPt; rw [← hint, sub_self, Chazelle.Chain.sidePt_zero]
    rw [hW, hpt] at hy
    rw [hpt]
    exact auto eval_onEdge_prev
  · set x := hk Q.interiorModel S R i
    exact eval_onEdge hli hn3 hdh (by exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hb.1) hb.2)) _ hy

/-- **H-R2, one host edge**: consecutive representing points satisfy `HostEdgeOK`. -/
theorem rep_edgeOK (hdh : Q.DistinctHeights)
    (hi : i < nk Q.interiorModel S R) (hs : RepPt li Q S R i s)
    (hs' : RepPt li Q S R ((i + 1) % nk Q.interiorModel S R) s') : HostEdgeOK Q.n s s' := by
  set I := Q.interiorModel with hI
  set N := nk I S R with hN
  have_hM_4
  have_hF
  have hn3 := Chazelle.Jordan.simple_three_le hQ
  have_h3_2
  have hsi : (i + 1) % N < N := Nat.mod_lt _ (by omega)
  have hWn : I.W.n = Q.n := walk_n Q
  have hbx := hostKeys_bounds (hk_mem hM hF hfin hi)
  have hby := hostKeys_bounds (hk_mem hM hF hfin hsi)
  rw [hWn] at hbx hby
  set x := hk I S R i with hx
  set y := hk I S R ((i + 1) % N) with hy
  have hprev := prevIdx_succ hi
  rcases gap_cases hM hF hfin hne hR (by omega) hi with hA | hC
  · -- an arc gap: the two keys are on one walk edge, or the second is the next walk vertex
    set p := ⌊x⌋₊ with hpdef
    have hp : p < Q.n := by
      exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hbx.1) hbx.2)
    -- the first point is `.vtx (ivB p)` or `.onEdge (qE p) _`
    have hs1 : s = .vtx (ivB li Q.n p) ∨ ∃ h, s = .onEdge (qE li Q.n p) h := by
      rcases hs with ⟨-, rfl⟩ | ⟨hxe, h, -, -, (⟨-, hB, -⟩ | ⟨-, rfl⟩)⟩
      all_goals grind [not_arcGap_both]
    have hE := edge_ends li (by omega) hp
    rcases noInt_cases hbx.1 hbx.2 hby.1 hby.2 (hk_succ_ne hM hF hfin (by omega) hi) (fun k hk =>
        arcGap_noInt hQ hFam hne hR hi hA k (by grind)) with ⟨hlt⟩ | hyv
    · -- same walk edge: `y` is not a vertex, so `s' = .onEdge (qE p) _`
      have hyni : y ≠ ⌊y⌋₊ := by
        intro h; have : p ≤ x := Nat.floor_le hbx.1
        grind
      grind [HostEdgeOK, RepPt, vtxKey_nat]
    · -- `y` is the next walk vertex
      have hyfl : ⌊y⌋₊ = (p + 1) % Q.n := by rw [hyv, Nat.floor_natCast]
      have hpm : ((p + 1) % Q.n + Q.n - 1) % Q.n = p := by
        have := prevIdx_succ hp
        grind
      grind [HostEdgeOK, RepPt, not_arcGap_both]
  · -- a chord gap: both points are on the chord, at its height
    obtain ⟨c, hc, p, p', t, t', hAt, hAt', ex, ey, -⟩ := hC
    obtain ⟨h0, -, a⟩ := hFam.2.2 c hc
    have hY : (hostPt I.W x).2 = (hostPt I.W y).2 := by
      rw [show hostPt I.W x = I.W.sidePt p t by rw [hx, ex, hostPt_eq _ hAt.2.1 hAt.2.2.1], show hostPt I.W y = I.W.sidePt p' t' by rw [hy, ey, hostPt_eq _ hAt'.2.1 hAt'.2.2.1]]
      have h1 := hAt.2.2.2.1
      have h2 := hAt'.2.2.2.1
      grind [Visibility.hseg]
    have key : ∀ j u, RepPt li Q S R j u → I.IsCut S (hk I S R j) →
        ∃ e h, u = .onEdge e h ∧ h < Q.n ∧ (Q.vtx h).2 = (hostPt I.W (hk I S R j)).2 := by
      intro j u hu hcut
      rcases hu with ⟨hv, -⟩ | ⟨-, h, hh, hyh, (⟨-, -, rfl⟩ | ⟨-, rfl⟩)⟩
      all_goals grind [Model.IsArc, vtxKeys]
    obtain ⟨e, h, rfl, hh, hyh⟩ := key i s hs ⟨c, hc, p, t, hAt, ex⟩
    obtain ⟨e', h', rfl, hh', hyh'⟩ := key _ s' hs' ⟨c, hc, p', t', hAt', ey⟩
    left
    by_contra hne'
    exact auto hdh h h'
