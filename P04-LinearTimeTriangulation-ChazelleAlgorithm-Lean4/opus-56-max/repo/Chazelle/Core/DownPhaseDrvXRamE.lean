module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXRamD

/-!
# Down phase, extraction (D6), RAM part 5: the bucket loop

* `bktBody_exec`: one arc of the region: if no arc was found yet and the position lies on the
  closure of this arc (`OnArcP`), the bucket `bktF` of the position for this arc;
* `bktS_exec`: the loop over the arcs of the region.
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK
open DrvR (ivB qE)

@[expose] public section

variable {li : Bool} {N : NF} {x : WPos} {AB j RA nRA : ℕ}

/-- The registers `bktS` writes. -/
def Bbkt (r : ℕ) : Bool :=
  decide ((217112 ≤ r ∧ r ≤ 217128) ∨ (217150 ≤ r ∧ r ≤ 217156) ∨ (217160 ≤ r ∧ r ≤ 217162))

attribute [grind =] Bbkt

theorem wr_bktBody : wr Bbkt bktBody = true := by decide

/-- The registers `posLtOn … dst` writes. -/
def Bon (dst r : ℕ) : Bool :=
  decide ((217150 ≤ r ∧ r ≤ 217156) ∨ (217160 ≤ r ∧ r ≤ 217162) ∨ r = dst)

attribute [grind =] Bon

open Classical in
theorem onArc_bits (Q : Polygon) (li : Bool) (N : NF) (j : ℕ) (x : WPos) :
    (if (if PosEq x (N.arc j).s then 1 else 0) < 1 then
      (if (if PosEq x (N.arc j).e then 1 else 0) < 1 then
        (if (if PosLt Q li (N.arc j).s (N.arc j).e then 1 else 0) < 1 then
          (if (if PosLt Q li (N.arc j).s x then 1 else 0) < 1 then
            (if (if PosLt Q li x (N.arc j).e then 1 else 0) < 1 then 0 else 1) else 1)
        else (if (if PosLt Q li (N.arc j).s x then 1 else 0) < 1 then 0 else
          (if (if PosLt Q li x (N.arc j).e then 1 else 0) < 1 then 0 else 1)))
      else 1) else 1 : ℕ) = if OnArcP Q li N j x then 1 else 0 := by
  grind [OnArcP]

open Classical in
theorem bktF_bits (A j : ℕ) (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (if (if a then 1 else 0) < 1 then (if (if b then 1 else 0) < 1 then
        (if (if c then 1 else 0) < 1 then 0 else 2 * j + 2) else 2 * ((j + 1) % A) + 1)
      else 2 * j + 1) = bktF A j a b c := by
  grind [bktF]

section body

variable {P : Polygon} {W : ℕ}

section
variable (d : Config) (hw : WordsBounded W d) (hG : P.GoodEnv)
include hw hG

set_option maxHeartbeats 8000000 in
open Classical in
/-- **One arc of the bucket loop.** -/
theorem bktBody_exec
    (hj : j < N.arcs.length) (hx : GoodPos P.sheared x)
    (hs : GoodPos P.sheared (N.arc j).s) (he : GoodPos P.sheared (N.arc j).e)
    (h14 : d.nmem (d.nreg 217114) = j)
    (m1 : d.nmem (AB + 5 * j + 1) = (N.arc j).s.edge) (m2 : d.nmem (AB + 5 * j + 2) = (N.arc j).s.hgt)
    (m3 : d.nmem (AB + 5 * j + 3) = (N.arc j).e.edge) (m4 : d.nmem (AB + 5 * j + 4) = (N.arc j).e.hgt)
    (hAW : AB + 5 * j + 4 ≤ W) (h2A : 2 * N.arcs.length + 2 ≤ W) (hnW : P.sheared.n ≤ W)
    (h13W : d.nreg 217113 + 1 ≤ W) (h14W : d.nreg 217114 + 1 ≤ W)
    (h20 : d.nreg 217020 = P.sheared.n) (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (h30 : d.nreg 217030 = N.arcs.length) (h31 : d.nreg 217031 = AB) (h44 : d.nreg 217044 = 2)
    (h10 : d.nreg 217110 = x.edge) (h11 : d.nreg 217111 = x.hgt) :
    runs P W bktBody d 300 d',
      d'.nreg 217113 = d.nreg 217113 + 1 ∧ d'.nreg 217114 = d.nreg 217114 + 1 ∧
      d'.nreg 217115 = (if d.nreg 217115 < 1 ∧ OnArcP P.sheared li N j x then 1 else d.nreg 217115) ∧
      d'.nreg 217112 = (if d.nreg 217115 < 1 ∧ OnArcP P.sheared li N j x then
        bktF N.arcs.length j (PosEq x (N.arc j).s) (PosEq x (N.arc j).e)
          (PosLt P.sheared li (N.arc j).s x) else d.nreg 217112) ∧
      FrameB Bbkt d d' := by
  have_hW1
  obtain ⟨d1, k1, e1, hk1, a16, a18, a19, a20, a21, f1⟩ := auto arcRd_exec (P := P) d
  have g1 := f1.1
  -- `eqS`, `eqE`
  obtain ⟨d2, k2, e2, hk2, n2⟩ := auto eq2S_exec (P := P) d1 e1.wb_right (a := 217110) (b := 217118)
    (c := 217111) (e := 217119) (dst := 217122)
  obtain ⟨d3, k3, e3, hk3, n3⟩ := auto eq2S_exec (P := P) d2 e2.wb_right (a := 217110) (b := 217120)
    (c := 217111) (e := 217121) (dst := 217123)
  have c18 : d3.nreg 217118 = (N.arc j).s.edge := by
    rwd [n3.other, n2.other, a18]
  have c19 : d3.nreg 217119 = (N.arc j).s.hgt := by
    rwd [n3.other, n2.other, a19]
  have c20 : d3.nreg 217120 = (N.arc j).e.edge := by
    rwd [n3.other, n2.other, a20]
  have c21 : d3.nreg 217121 = (N.arc j).e.hgt := by
    rwd [n3.other, n2.other, a21]
  have q3 : agreesOn r d3 d, Bbkt r = false := fun r hr => by
    rw [auto n3.other,
      auto n2.other,
      auto g1 r]
  have b22 : d3.nreg 217122 = if PosEq x (N.arc j).s then 1 else 0 := by
    rw [auto n3.other, n2.same, g1 217110 (by decide), g1 217111 (by decide), h10, h11, a18,
      a19]
    exact if_congr Iff.rfl rfl rfl
  have b23 : d3.nreg 217123 = if PosEq x (N.arc j).e then 1 else 0 := by
    rw [n3.same, auto n2.other, auto n2.other, auto n2.other,
      auto n2.other, g1 217110 (by decide), g1 217111 (by decide), h10, h11, a20, a21]
    exact if_congr Iff.rfl rfl rfl
  -- the three comparisons
  have hsx := posLtF_iff hG li hs.2.2 hs.2.1 hs.1.2.2 hx.2.1 hx.1.2.2
  have hse := posLtF_iff hG li hs.2.2 hs.2.1 hs.1.2.2 he.2.1 he.1.2.2
  have hxe := posLtF_iff hG li hx.2.2 hx.2.1 hx.1.2.2 he.2.1 he.1.2.2
  obtain ⟨d4, k4, e4, hk4⟩ := auto posLtOn_exec (P := P) d3 e3.wb_right (b := 217119)
    (c := 217120) (e := 217121) (dst := 217124) (li := li)
    _ _ _
    (by rw [c18]; exact hs.2.2)
  have f4 : FrameB (Bon 217124) d3 d4 := auto exec_frameB
  obtain ⟨d5, k5, e5, hk5⟩ := auto posLtOn_exec (P := P) d4 e4.wb_right (a := 217118) (b := 217119)
    (c := 217110) (e := 217111) (dst := 217125) (li := li)
    _
    _
    _
    (by rwd [f4.1, c18]; exact hs.2.2)
  have f5 : FrameB (Bon 217125) d4 d5 := auto exec_frameB
  obtain ⟨d6, k6, e6, hk6⟩ := auto posLtOn_exec (P := P) d5 e5.wb_right (a := 217110) (b := 217111)
    (c := 217120) (e := 217121) (dst := 217126) (li := li)
    _
    _
    _
    (by rwd [f5.1, f4.1, show d3.nreg 217110 = x.edge by
            rwd [n3.other, n2.other, g1, h10]]; exact hx.2.2)
  have f6 : FrameB (Bon 217126) d5 d6 := auto exec_frameB
  have b25 : d6.nreg 217125 = if PosLt P.sheared li (N.arc j).s x then 1 else 0 := by
    grind
  have q6 : agreesOn r d6 d, Bbkt r = false := fun r hr => by
    grind
  have b22' : d6.nreg 217122 = if PosEq x (N.arc j).s then 1 else 0 := by
    grind
  have b23' : d6.nreg 217123 = if PosEq x (N.arc j).e then 1 else 0 := by
    grind
  -- the arc test
  obtain ⟨d7, k7, e7, hk7, n7⟩ := auto onS_exec (P := P) d6 e6.wb_right
  have b27 : d7.nreg 217127 = if OnArcP P.sheared li N j x then 1 else 0 := by
    rw [n7.same, b22', b23', show d6.nreg 217124 = if PosLt P.sheared li (N.arc j).s (N.arc j).e then 1 else 0 by
        grind, b25, show d6.nreg 217126 = if PosLt P.sheared li x (N.arc j).e then 1 else 0 by
        grind]
    grind [onArc_bits]
  have q7 : agreesOn r d7 d, Bbkt r = false := fun r hr => by
    rw [auto n7.other, q6 r hr]
  -- the bucket
  have p15 : d7.nreg 217115 = d.nreg 217115 := by
    rwd [n7.other, f6.1, f5.1, f4.1,
      n3.other, n2.other, g1]
  have p12 : d7.nreg 217112 = d.nreg 217112 := by
    rwd [n7.other, f6.1, f5.1, f4.1,
      n3.other, n2.other, g1]
  obtain ⟨d8, k8, e8, hk8, v15, v12, f8⟩ : runs P W (.ifLtN 217115 217027
      (.ifLtN 217127 217027 .skip (bktFS ;; block [.constN 217115 1])) .skip) d7 20 d8,
    d8.nreg 217115 = (if d.nreg 217115 < 1 ∧ OnArcP P.sheared li N j x then 1
        else d.nreg 217115) ∧
      d8.nreg 217112 = (if d.nreg 217115 < 1 ∧ OnArcP P.sheared li N j x then
        bktF N.arcs.length j (PosEq x (N.arc j).s) (PosEq x (N.arc j).e)
          (PosLt P.sheared li (N.arc j).s x) else d.nreg 217112) ∧
      FrameB (fun r => decide (r = 217112 ∨ r = 217115 ∨ r = 217128)) d7 d8 := by
    have c27 : d7.nreg 217027 = 1 := by grind
    by_cases c1 : d.nreg 217115 < 1
    · by_cases c2 : OnArcP P.sheared li N j x
      · obtain ⟨d8, k8, e8, hk8, w12, f8⟩ := auto bktFS_exec (P := P) d7 e7.wb_right hj h2A c27
          _ _ (by
            rwd [n7.other, f6.1, f5.1, f4.1,
              n3.other, n2.other, a16])
        obtain ⟨d9, k9, e9, hk9, n9⟩ := x_const (P := P) d8 e8.wb_right 217115 1 hW1
        refine ⟨d9, _, auto .ifLtN_true _
              (auto .ifLtN_false _ (e8 ;; e9)), by omega, ?_, ?_, ?_⟩
        · rw [n9.same, auto ite_eq_left]
        · rwd [n9.other, w12, show d7.nreg 217122 = if PosEq x (N.arc j).s then 1 else 0 by
              rwd [n7.other, b22'], show d7.nreg 217123 = if PosEq x (N.arc j).e then 1 else 0 by
              rwd [n7.other, b23'], show d7.nreg 217125 = if PosLt P.sheared li (N.arc j).s x then 1 else 0 by
              rwd [n7.other, b25],
            ite_eq_left (show d.nreg 217115 < 1 ∧ OnArcP P.sheared li N j x from ⟨c1, c2⟩)]
          exact bktF_bits _ _ _ _ _
        · exact (FrameB.trans ⟨by grind,
            by grind,
            f8.2.2⟩ (auto exec_frameB))
      · refine ⟨d7, _, auto .ifLtN_true _
              (auto .ifLtN_true _ (.skip e7.wb_right)), by omega, ?_, ?_, FrameB.refl _ _⟩
        all_goals grind
    · refine ⟨d7, _, auto .ifLtN_false _ (.skip e7.wb_right), by omega, ?_, ?_, FrameB.refl _ _⟩
      all_goals grind
  have hw8 := e8.wb_right
  -- advance
  have p13 : d8.nreg 217113 = d.nreg 217113 := by
    rwd [f8.1, n7.other, f6.1, f5.1,
      f4.1, n3.other, n2.other, g1]
  have p14 : d8.nreg 217114 = d.nreg 217114 := by
    rwd [f8.1, n7.other, f6.1, f5.1,
      f4.1, n3.other, n2.other, g1]
  obtain ⟨d9, k9, e9, hk9, w13, w14, g9⟩ : runs P W (block [.addN 217114 217114 217027,
      .addN 217113 217113 217027]) d8 2 d9,
    d9.nreg 217113 = d.nreg 217113 + 1 ∧
      d9.nreg 217114 = d.nreg 217114 + 1 ∧
      keeps d9 d8 [217113, 217114] := by
    exec_block
    all_goals grind
  have ex : Exec P W bktBody d d9 (k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + (k8 + k9)))))))) := by
    exact e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; e7 ;; e8 ;; e9
  exact ⟨d9, _, ex, by omega, w13, w14, by grind,
    by grind, exec_frameB ex wr_bktBody⟩

set_option maxHeartbeats 4000000 in
open Classical in
/-- **`bktS`: the bucket of the position `⟨217110, 217111⟩`** (it lies on the closure of an arc
of the region). -/
theorem bktS_exec
    {ras : ℕ → ℕ} (hx : GoodPos P.sheared x)
    (hgood : ∀ j, j < N.arcs.length → GoodPos P.sheared (N.arc j).s ∧ GoodPos P.sheared (N.arc j).e)
    (hAm : ∀ j, j < N.arcs.length → d.nmem (AB + 5 * j + 1) = (N.arc j).s.edge ∧
      d.nmem (AB + 5 * j + 2) = (N.arc j).s.hgt ∧ d.nmem (AB + 5 * j + 3) = (N.arc j).e.edge ∧
      d.nmem (AB + 5 * j + 4) = (N.arc j).e.hgt)
    (hRm : ∀ t, t < nRA → d.nmem (RA + t) = ras t ∧ ras t < N.arcs.length)
    (hAW : ∀ j, j < N.arcs.length → AB + 5 * j + 4 ≤ W) (hRW : RA + nRA ≤ W)
    (h2A : 2 * N.arcs.length + 2 ≤ W) (hnW : P.sheared.n ≤ W)
    (h20 : d.nreg 217020 = P.sheared.n) (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (h30 : d.nreg 217030 = N.arcs.length) (h31 : d.nreg 217031 = AB) (h32 : d.nreg 217032 = nRA)
    (h33 : d.nreg 217033 = RA) (h44 : d.nreg 217044 = 2)
    (h10 : d.nreg 217110 = x.edge) (h11 : d.nreg 217111 = x.hgt)
    (hex : ∃ t, t < nRA ∧ OnArcP P.sheared li N (ras t) x) :
    runs P W bktS d (302 * nRA + 6) d', (∃ t, t < nRA ∧ OnArcP P.sheared li N (ras t) x ∧
        d'.nreg 217112 = bktF N.arcs.length (ras t) (PosEq x (N.arc (ras t)).s)
          (PosEq x (N.arc (ras t)).e) (PosLt P.sheared li (N.arc (ras t)).s x)) ∧
      FrameB Bbkt d d' := by
  obtain ⟨d0, k0, e0, hk0, a13, a14, a15, f0⟩ : runs P W (block [.constN 217113 0,
      .copyN 217114 217033, .constN 217115 0, .constN 217112 0]) d 4 d0,
    d0.nreg 217113 = 0 ∧ d0.nreg 217114 = RA ∧ d0.nreg 217115 = 0 ∧ FrameB Bbkt d d0 := by
    obtain ⟨d0, k0, e0, hk0, a13, a14, a15⟩ : runs P W (block [.constN 217113 0,
        .copyN 217114 217033, .constN 217115 0, .constN 217112 0]) d 4 d0,
      d0.nreg 217113 = 0 ∧ d0.nreg 217114 = RA ∧ d0.nreg 217115 = 0 := by
      exec_block
      all_goals grind
    exact ⟨d0, k0, e0, hk0, a13, a14, a15, auto exec_frameB⟩
  let Inv : ℕ → Config → Prop := fun t c => WordsBounded W c ∧ c.nreg 217113 = t ∧
    c.nreg 217032 = nRA ∧ c.nreg 217114 = RA + t ∧ c.nreg 217115 ≤ 1 ∧
    (c.nreg 217115 = 1 → ∃ t', t' < t ∧ OnArcP P.sheared li N (ras t') x ∧
      c.nreg 217112 = bktF N.arcs.length (ras t') (PosEq x (N.arc (ras t')).s)
        (PosEq x (N.arc (ras t')).e) (PosLt P.sheared li (N.arc (ras t')).s x)) ∧
    (c.nreg 217115 = 0 → ∀ t', t' < t → ¬ OnArcP P.sheared li N (ras t') x) ∧ FrameB Bbkt d c
  obtain ⟨d', k', e', ⟨-, -, -, -, h15, hfound, hnot, f'⟩, hk'⟩ := DrvR.forLoop (P := P) (W := W)
    (ir := 217113) (nr := 217032) (body := bktBody) Inv 300 nRA
    (by grind)
    (fun t c ht hc => by
      obtain ⟨hwc, c13, c32, c14, c15, cfound, cnot, cf⟩ := hc
      obtain ⟨hR1, hR2⟩ := hRm t ht
      obtain ⟨hgs, hge⟩ := hgood _ hR2
      obtain ⟨c', kb, eb, hkb, b13, b14, b15, b12, bf⟩ := auto bktBody_exec c hwc hG (li := li) hR2 hx hgs hge _
        _ _ _
        _ (hAW _ hR2)
      refine ⟨c', kb, eb, ⟨eb.wb_right, by omega, by grind, by omega, ?_,
        ?_, ?_, cf.trans bf⟩, hkb⟩
      all_goals grind)
    (j := 0) ⟨e0.wb_right, a13, by grind, by omega, by omega,
      by omega, by omega, f0⟩ (Nat.zero_le _)
  refine ⟨d', k0 + k', e0 ;; e', by
      grind, ?_, f'⟩
  grind
