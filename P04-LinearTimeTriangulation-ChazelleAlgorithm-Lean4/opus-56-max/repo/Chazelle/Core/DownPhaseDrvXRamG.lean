module

public import Chazelle.Core.DownPhaseDrvXRamF

/-!
# Down phase, extraction (D6), RAM part 7: a kept chord

`keptS_exec`: for a kept chord (left host point in `217055 … 217057`, right one in
`217070 … 217072`), `keptS` stores the triple `(h, pEdge sL, pEdge sR)` at `LxB + 3 cnt` and the
buckets `keyBkt` of the two interior end positions at `BkB + 2 cnt`.
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK
open Chazelle.Chain (sideInArc)
open DrvR (ivB qE keyBkt)

@[expose] public section

section kept

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A kept chord.** -/
theorem keptS_exec (d : Config) (hw : WordsBounded W d) (hG : P.GoodEnv) {li : Bool}
    (hli : li = true ↔ P.sheared.LeftInside) (hdh : P.sheared.DistinctHeights)
    (hn2 : 2 ≤ P.sheared.n) {N : NF} {sL sR : SymPt} {h LxB BkB cnt AB RA nRA : ℕ}
    {ras : ℕ → ℕ} (hsL : sL.Lt P.sheared.n) (hsR : sR.Lt P.sheared.n)
    (encL : EncV (d.nreg 217055) (d.nreg 217056) (d.nreg 217057) sL) (encR : Enc d sR)
    (hxL : GoodPos P.sheared ⟨pEdge li P.sheared.n sL, h + 1⟩)
    (hxR : GoodPos P.sheared ⟨pEdge li P.sheared.n sR, h + 1⟩)
    (hexL : ∃ t, t < nRA ∧ OnArcP P.sheared li N (ras t) ⟨pEdge li P.sheared.n sL, h + 1⟩)
    (hexR : ∃ t, t < nRA ∧ OnArcP P.sheared li N (ras t) ⟨pEdge li P.sheared.n sR, h + 1⟩)
    (hgood : ∀ j, j < N.arcs.length → GoodPos P.sheared (N.arc j).s ∧ GoodPos P.sheared (N.arc j).e)
    (hinc : ∀ j j', j < j' → j' < N.arcs.length →
      P.sheared.interiorModel.key P.sheared (N.arc j).s <
        P.sheared.interiorModel.key P.sheared (N.arc j').s)
    (hnext : ∀ j, j < N.arcs.length →
      P.sheared.interiorModel.key P.sheared (N.arc j).e =
        P.sheared.interiorModel.key P.sheared (N.arc ((j + 1) % N.arcs.length)).s)
    (hfree : ∀ j j', j < N.arcs.length → j' < N.arcs.length →
      ¬ sideInArc (P.sheared.interiorModel.key P.sheared (N.arc j).s)
        (P.sheared.interiorModel.key P.sheared (N.arc j).e)
        (P.sheared.interiorModel.key P.sheared (N.arc j').s))
    (hAm : ∀ j, j < N.arcs.length → d.nmem (AB + 5 * j + 1) = (N.arc j).s.edge ∧
      d.nmem (AB + 5 * j + 2) = (N.arc j).s.hgt ∧ d.nmem (AB + 5 * j + 3) = (N.arc j).e.edge ∧
      d.nmem (AB + 5 * j + 4) = (N.arc j).e.hgt)
    (hRm : ∀ t, t < nRA → d.nmem (RA + t) = ras t ∧ ras t < N.arcs.length)
    (hAW : ∀ j, j < N.arcs.length → AB + 5 * j + 4 ≤ W) (hRW : RA + nRA ≤ W)
    (h2A : 2 * N.arcs.length + 2 ≤ W) (hnW : P.sheared.n ≤ W)
    (h20 : d.nreg 217020 = P.sheared.n) (h26 : d.nreg 217026 = liV li) (h27 : d.nreg 217027 = 1)
    (h30 : d.nreg 217030 = N.arcs.length) (h31 : d.nreg 217031 = AB) (h32 : d.nreg 217032 = nRA)
    (h33 : d.nreg 217033 = RA) (h44 : d.nreg 217044 = 2)
    (h50 : d.nreg 217050 = h) (h53 : d.nreg 217053 = h + 1)
    (h38 : d.nreg 217038 = cnt) (h45 : d.nreg 217045 = LxB + 3 * cnt)
    (h46 : d.nreg 217046 = BkB + 2 * cnt)
    (hLW : LxB + 3 * cnt + 3 ≤ W) (hBW : BkB + 2 * cnt + 2 ≤ W) (hcW : cnt + 1 ≤ W) :
    runs P W keptS d (604 * nRA + 120) d',
      d'.nmem = upd (upd (upd (upd (upd d.nmem (LxB + 3 * cnt) h) (LxB + 3 * cnt + 1)
        (pEdge li P.sheared.n sL)) (LxB + 3 * cnt + 2) (pEdge li P.sheared.n sR)) (BkB + 2 * cnt)
          (keyBkt P.sheared N ⟨pEdge li P.sheared.n sL, h + 1⟩)) (BkB + 2 * cnt + 1)
          (keyBkt P.sheared N ⟨pEdge li P.sheared.n sR, h + 1⟩) ∧
      d'.nreg 217038 = cnt + 1 ∧ d'.nreg 217045 = LxB + 3 * (cnt + 1) ∧
      d'.nreg 217046 = BkB + 2 * (cnt + 1) ∧ FrameM Bkept d d' := by
  -- the buckets agree with `keyBkt`
  have hbkt : ∀ x t, t < nRA → GoodPos P.sheared x → OnArcP P.sheared li N (ras t) x →
      bktF N.arcs.length (ras t) (PosEq x (N.arc (ras t)).s) (PosEq x (N.arc (ras t)).e)
        (PosLt P.sheared li (N.arc (ras t)).s x) = keyBkt P.sheared N x := by
    intro x t ht hx hon
    exact (bkt_spec hli hdh hn2 rfl hinc hnext hfree ((hRm t ht).2) hx (by grind) (by grind) hon).symm
  -- step 1: save the right point, load the left one
  obtain ⟨d1, k1, e1, hk1, a70, a71, a72, a80, a81, a82⟩ : runs P W (block [.copyN 217080 217070, .copyN 217081 217071, .copyN 217082 217072,
        .copyN 217070 217055, .copyN 217071 217056, .copyN 217072 217057]) d 6 d1,
    d1.nreg 217070 = d.nreg 217055 ∧ d1.nreg 217071 = d.nreg 217056 ∧
      d1.nreg 217072 = d.nreg 217057 ∧ d1.nreg 217080 = d.nreg 217070 ∧
      d1.nreg 217081 = d.nreg 217071 ∧ d1.nreg 217082 = d.nreg 217072 := by
    exec_block <;> config_simp <;> grind
  have f1 : FrameB (fun r => decide ((217070 ≤ r ∧ r ≤ 217072) ∨ (217080 ≤ r ∧ r ≤ 217082))) d d1 :=
    exec_frameB e1 (by decide)
  obtain ⟨d2, k2, e2, hk2, v2, f2⟩ := peS_exec (P := P) d1 e1.wb_right hsL (by rw [enc_iff, a70, a71, a72]; omega) hnW
    (by grind) (by rw [(fun r hr => f1.1 r (by simp only [decide_eq_false_iff_not]; omega)) _ (by omega), h26]) (by grind)
    (by grind)
  have hw2 := e2.wb_right
  -- step 3: save it, restore the right point
  obtain ⟨d3, k3, e3, hk3, a84, b70, b71, b72⟩ : runs P W (block [.copyN 217084 217100, .copyN 217070 217080, .copyN 217071 217081,
        .copyN 217072 217082]) d2 4 d3,
    d3.nreg 217084 = d2.nreg 217100 ∧ d3.nreg 217070 = d2.nreg 217080 ∧
      d3.nreg 217071 = d2.nreg 217081 ∧ d3.nreg 217072 = d2.nreg 217082 := by
    exec_block <;> grind
  have f3 : FrameB (fun r => decide ((217070 ≤ r ∧ r ≤ 217072) ∨ r = 217084)) d2 d3 :=
    exec_frameB e3 (by decide)
  have q3 : agreesOn r d3 d, (r < 217070 ∨ (217072 < r ∧ r < 217080) ∨ (217087 < r ∧ r < 217100)) := fun r hr => by
    rw [f3.1 _ (by simp only [decide_eq_false_iff_not]; omega),
      f2.1 _ (by grind), (fun r hr => f1.1 r (by simp only [decide_eq_false_iff_not]; omega)) _ (by omega)]
  -- step 4: right interior edge
  obtain ⟨d4, k4, e4, hk4, v4, f4⟩ := peS_exec (P := P) d3 e3.wb_right hsR (by
      refine encR.congr ?_ ?_ ?_
      · rw [b70, f2.1 _ (by decide), a80]
      · rw [b71, f2.1 _ (by decide), a81]
      · rw [b72, f2.1 _ (by decide), a82]) hnW
    (by grind) (by rw [q3 _ (by omega), h26]) (by grind)
    (by grind)
  have hw4 := e4.wb_right
  -- step 5: the left position
  obtain ⟨d5, k5, e5, hk5, a85, a110, a111⟩ : runs P W (block [.copyN 217085 217100, .copyN 217110 217084, .copyN 217111 217053]) d4 3 d5,
    d5.nreg 217085 = d4.nreg 217100 ∧ d5.nreg 217110 = d4.nreg 217084 ∧
      d5.nreg 217111 = d4.nreg 217053 := by
    exec_block <;> grind
  have f5 : FrameB (fun r => decide (r = 217085 ∨ r = 217110 ∨ r = 217111)) d4 d5 :=
    exec_frameB e5 (by decide)
  have hw5 := e5.wb_right
  have q5 : agreesOn r d5 d, (r < 217070 ∨ (217072 < r ∧ r < 217080) ∨ (217087 < r ∧ r < 217100)) := fun r hr => by
    rw [f5.1 _ (by simp only [decide_eq_false_iff_not]; omega),
      f4.1 _ (by grind), q3 _ hr]
  have eR : d5.nreg 217085 = pEdge li P.sheared.n sR := by omega
  -- step 6: left bucket
  obtain ⟨d6, k6, e6, hk6, ⟨tL, htL, honL, v6⟩, f6⟩ := bktS_exec (P := P) d5 hw5 hG (li := li)
    (N := N) (x := ⟨pEdge li P.sheared.n sL, h + 1⟩) (AB := AB) (RA := RA) (nRA := nRA) (ras := ras)
    hxL hgood (by grind) (by grind) hAW hRW h2A hnW
    (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind)
    (by rw [a110, f4.1 _ (by decide), a84, v2])
    (by rw [a111, f4.1 _ (by decide), q3 _ (by omega), h53]) hexL
  have hw6 := e6.wb_right
  obtain ⟨d7, k7, e7, hk7, a86, c110, c111⟩ : runs P W (block [.copyN 217086 217112, .copyN 217110 217085, .copyN 217111 217053]) d6 3 d7,
    d7.nreg 217086 = d6.nreg 217112 ∧ d7.nreg 217110 = d6.nreg 217085 ∧
      d7.nreg 217111 = d6.nreg 217053 := by
    exec_block <;> grind
  have f7 : FrameB (fun r => decide (r = 217086 ∨ r = 217110 ∨ r = 217111)) d6 d7 :=
    exec_frameB e7 (by decide)
  have hw7 := e7.wb_right
  have q7 : agreesOn r d7 d, (r < 217070 ∨ (217072 < r ∧ r < 217080) ∨ (217087 < r ∧ r < 217100)) := fun r hr => by
    rw [f7.1 _ (by simp only [decide_eq_false_iff_not]; omega),
      f6.1 _ (by simp only [Bbkt, decide_eq_false_iff_not]; omega), q5 _ hr]
  obtain ⟨d8, k8, e8, hk8, ⟨tR, htR, honR, v8⟩, f8⟩ := bktS_exec (P := P) d7 hw7 hG (li := li)
    (N := N) (x := ⟨pEdge li P.sheared.n sR, h + 1⟩) (AB := AB) (RA := RA) (nRA := nRA) (ras := ras)
    hxR hgood (by grind) (by grind) hAW hRW h2A hnW
    (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind)
    (by rw [c110, f6.1 _ (by decide), eR])
    (by rw [c111, f6.1 _ (by decide), q5 _ (by omega), h53]) hexR
  have hw8 := e8.wb_right
  have kR : d8.nreg 217112 = keyBkt P.sheared N ⟨pEdge li P.sheared.n sR, h + 1⟩ := by
    grind
  -- values in `d8`
  have q8 : agreesOn r d8 d, (r < 217070 ∨ (217072 < r ∧ r < 217080) ∨ (217087 < r ∧ r < 217100)) := fun r hr => by
    rw [f8.1 _ (by simp only [Bbkt, decide_eq_false_iff_not]; omega), q7 _ hr]
  have m8 : d8.nmem = d.nmem := by grind
  have r45 : d8.nreg 217045 = LxB + 3 * cnt := by rw [q8 _ (by omega), h45]
  have r46 : d8.nreg 217046 = BkB + 2 * cnt := by rw [q8 _ (by omega), h46]
  have r38 : d8.nreg 217038 = cnt := by rw [q8 _ (by omega), h38]
  have r27 : d8.nreg 217027 = 1 := by rw [q8 _ (by omega), h27]
  have r50 : d8.nreg 217050 = h := by rw [q8 _ (by omega), h50]
  have r84 : d8.nreg 217084 = pEdge li P.sheared.n sL := by
    rw [f8.1 _ (by decide), f7.1 _ (by decide), f6.1 _ (by decide), show d5.nreg 217084 = pEdge li P.sheared.n sL by
        rw [f5.1 _ (by decide), f4.1 _ (by decide), a84, v2]]
  have r85 : d8.nreg 217085 = pEdge li P.sheared.n sR := by
    rw [f8.1 _ (by decide), f7.1 _ (by decide), f6.1 _ (by decide), eR]
  have r86 : d8.nreg 217086 = keyBkt P.sheared N ⟨pEdge li P.sheared.n sL, h + 1⟩ := by
    rw [f8.1 _ (by decide), a86, show d6.nreg 217112 = keyBkt P.sheared N ⟨pEdge li P.sheared.n sL, h + 1⟩ by
        grind]
  -- step 9: the stores
  obtain ⟨d9, k9, e9, hk9, m9, c38, c45, c46⟩ : runs P W (block [.copyN 217087 217112,
        .storeN 217045 217050, .addN 217045 217045 217027,
        .storeN 217045 217084, .addN 217045 217045 217027,
        .storeN 217045 217085, .addN 217045 217045 217027,
        .storeN 217046 217086, .addN 217046 217046 217027,
        .storeN 217046 217087, .addN 217046 217046 217027,
        .addN 217038 217038 217027]) d8 12 d9,
    d9.nmem = upd (upd (upd (upd (upd d.nmem (LxB + 3 * cnt) h) (LxB + 3 * cnt + 1)
        (pEdge li P.sheared.n sL)) (LxB + 3 * cnt + 2) (pEdge li P.sheared.n sR)) (BkB + 2 * cnt)
          (keyBkt P.sheared N ⟨pEdge li P.sheared.n sL, h + 1⟩)) (BkB + 2 * cnt + 1)
          (keyBkt P.sheared N ⟨pEdge li P.sheared.n sR, h + 1⟩) ∧
      d9.nreg 217038 = cnt + 1 ∧ d9.nreg 217045 = LxB + 3 * (cnt + 1) ∧
      d9.nreg 217046 = BkB + 2 * (cnt + 1) := by
    exec_block <;> config_simp <;> grind
  have ex : Exec P W keptS d d9 (k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + (k8 + k9)))))))) := by
    simp only [keptS, seqs_cons₂, seqs_one]
    exact e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6 ;; e7 ;; e8 ;; e9
  exact ⟨d9, _, ex, by
      omega, m9, c38, c45, c46, exec_frameM ex wrM_kept⟩
