module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvXRamH

/-!
# Down phase, extraction (D6), RAM part 9: one chord record

`chS_exec`: one chord record of `N_R`: if it is kept (`kR`), its interior triple and the buckets of
its two ends are stored at the current output positions (`stMem`); the chord pointer advances.
-/

namespace Chazelle.Core.DrvX

open Machine Machine.Stmt Programs BuildRam SignK
open Chazelle.Chain (sideInArc)
open DrvR (ivB qE keyBkt)

@[expose] public section

section ch

variable {P : Polygon} {W : ℕ} {v : XV} {N NR : NF} {ras : ℕ → ℕ} {A0 : ℕ} {mem0 : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
open Classical in
/-- **One chord record of `N_R`.** -/
theorem chS_exec (E : XE P W v N NR ras A0 mem0) (d : Config) (hw : WordsBounded W d)
    (hmem : sameBelow A0 d.nmem mem0) (hg : XG P v d) {i cnt : ℕ}
    (hi : i < v.K) (hcnt : cnt ≤ i) (h39 : d.nreg 217039 = i) (h40 : d.nreg 217040 = v.CB + 5 * i)
    (h38 : d.nreg 217038 = cnt) (h45 : d.nreg 217045 = v.LxB + 3 * cnt)
    (h46 : d.nreg 217046 = v.BkB + 2 * cnt) :
    runs P W chS d 24000 d', d'.nreg 217039 = i + 1 ∧ d'.nreg 217040 = v.CB + 5 * (i + 1) ∧
      (kR P v (NR.chord i) → d'.nmem = stMem P v N d.nmem cnt (NR.chord i) ∧
        d'.nreg 217038 = cnt + 1 ∧ d'.nreg 217045 = v.LxB + 3 * (cnt + 1) ∧
        d'.nreg 217046 = v.BkB + 2 * (cnt + 1)) ∧
      (¬ kR P v (NR.chord i) → d'.nmem = d.nmem ∧ d'.nreg 217038 = cnt ∧
        d'.nreg 217045 = v.LxB + 3 * cnt ∧ d'.nreg 217046 = v.BkB + 2 * cnt) ∧
      FrameM Bch d d' := by
  have hA0W : A0 ≤ W := by have := E.hA0; omega
  have hnW : P.sheared.n ≤ W := by have := E.hW; omega
  obtain ⟨hh1, hlp, hrp⟩ := E.hch i hi
  obtain ⟨mh, mlp, mrp⟩ := E.hNRm d.nmem hmem i hi
  have hCB := E.hCB i hi
  have hLx := E.hLx
  have hBk := E.hBk
  have hA0 := E.hA0
  -- step 1: read the record
  obtain ⟨d1, k1, e1, hk1, a50, a51, a52, a53, a60⟩ : runs P W (block [.loadN 217050 217040, .addN 217104 217040 217027, .loadN 217051 217104,
        .addN 217104 217104 217027, .loadN 217052 217104, .addN 217053 217050 217027,
        .copyN 217060 217051]) d 7 d1,
    d1.nreg 217050 = (NR.chord i).h ∧ d1.nreg 217051 = (NR.chord i).lp ∧
      d1.nreg 217052 = (NR.chord i).rp ∧ d1.nreg 217053 = (NR.chord i).h + 1 ∧
      d1.nreg 217060 = (NR.chord i).lp := by
    exec_block
    · config_simp; rw [h40, hg.r27]; omega
    · config_simp; rw [h40, hg.r27]; omega
    · config_simp; rw [h40, mh, hg.r27]; omega
    · refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> config_simp <;> simp only [h40, hg.r27]
      all_goals omega
  have f1 : FrameB (fun r => decide ((217050 ≤ r ∧ r ≤ 217053) ∨ r = 217060 ∨ r = 217104)) d d1 :=
    auto exec_frameB
  have g1 := auto hg.frameM (FrameB.toM f1)
  obtain ⟨d2, k2, e2, hk2, bL, encL, f2⟩ := clsS_exec (P := P) d1 e1.wb_right (auto E.hHost) E.hwf E.hlen
    (by have := E.hHB; omega) E.hW E.hm1 E.hmp E.hT hlp g1.r20 g1.r21 g1.r22 g1.r25 g1.r26 g1.r27 g1.r34 g1.r35
    g1.r41 g1.r42 g1.r44 a50 a60
  have hw2 := e2.wb_right
  obtain ⟨d3, k3, e3, hk3, a54, a55, a56, a57, b60⟩ : runs P W (block [.copyN 217054 217064, .copyN 217055 217070, .copyN 217056 217071,
        .copyN 217057 217072, .copyN 217060 217052]) d2 5 d3,
    d3.nreg 217054 = d2.nreg 217064 ∧ d3.nreg 217055 = d2.nreg 217070 ∧
      d3.nreg 217056 = d2.nreg 217071 ∧ d3.nreg 217057 = d2.nreg 217072 ∧
      d3.nreg 217060 = d2.nreg 217052 := by
    exec_block
    grind
  have f3 : FrameB (fun r => decide ((217054 ≤ r ∧ r ≤ 217057) ∨ r = 217060)) d2 d3 :=
    auto exec_frameB
  have g3 := auto (auto g1.frameM (FrameB.toM f2)).frameM (FrameB.toM f3)
  obtain ⟨d4, k4, e4, hk4, bR, encR, f4⟩ := auto clsS_exec (P := P) d3 e3.wb_right (h := (NR.chord i).h) (auto E.hHost) E.hwf E.hlen
    (by have := E.hHB; omega) E.hW E.hm1 E.hmp E.hT hrp g3.r20 g3.r21 g3.r22 g3.r25 g3.r26 g3.r27 g3.r34 g3.r35
    g3.r41 g3.r42 g3.r44
  have g4 := auto g3.frameM (FrameB.toM f4)
  have hbL : d4.nreg 217054 =
      if RegIn P.sheared.n v.H v.li v.m v.T v.β (NR.chord i).h (NR.chord i).lp then 1 else 0 := by
    grind
  -- the registers kept from `d`
  have q4 : agreesOn r d4 d, (r = 217038 ∨ r = 217039 ∨ r = 217040 ∨ r = 217045 ∨ r = 217046) := by grind
  obtain ⟨d5, k5, e5, hk5⟩ : runs P W (.ifLtN 217054 217027 (.ifLtN 217064 217027 .skip keptS) keptS) d4 19500 d5,
    (kR P v (NR.chord i) → d5.nmem = stMem P v N d.nmem cnt (NR.chord i) ∧
        d5.nreg 217038 = cnt + 1 ∧ d5.nreg 217045 = v.LxB + 3 * (cnt + 1) ∧
        d5.nreg 217046 = v.BkB + 2 * (cnt + 1)) ∧
      (¬ kR P v (NR.chord i) → d5.nmem = d.nmem ∧ d5.nreg 217038 = cnt ∧
        d5.nreg 217045 = v.LxB + 3 * cnt ∧ d5.nreg 217046 = v.BkB + 2 * cnt) ∧
      d5.nreg 217039 = i ∧ d5.nreg 217040 = v.CB + 5 * i := by
    by_cases hk : kR P v (NR.chord i)
    · obtain ⟨hxL, hxR, hexL, hexR⟩ := E.hkf i hi hk
      have hmpt := E.hmp
      obtain ⟨d5, k5, e5, hk5, m5, c38⟩ := auto keptS_exec d4 e4.wb_right E.hG E.hli E.hdh
        E.hn2 (sL := sPt P v (NR.chord i).lp) (sR := sPt P v (NR.chord i).rp) (LxB := v.LxB) (BkB := v.BkB) (cnt := cnt) (auto hpt_lt E.hwf _ (by have := tK_le (T := v.T) v.β E.hm1 (NR.chord i).lp; omega)) (auto hpt_lt E.hwf _ (by have := tK_le (T := v.T) v.β E.hm1 (NR.chord i).rp; omega)) (by
          rwd [f4.1, f4.1, f4.1, a55, a56, a57]
          exact (enc_iff _ _).1 encL) encR hxL hxR hexL hexR (fun j hj => E.hgood j (E.hA ▸ hj)) E.hinc E.hnext
        E.hfree (fun j hj => auto E.hAm d4.nmem _ j (E.hA ▸ hj))
        (fun t ht => ⟨auto E.hRm d4.nmem _ t,
          by rw [E.hA]; exact E.hras t ht⟩)
        (fun j hj => by have := E.hAW j (E.hA ▸ hj); omega) (by have := E.hRW; omega)
        (by rw [E.hA]; exact E.hA2) hnW g4.r20 g4.r26 g4.r27 (g4.r30.trans E.hA.symm) g4.r31
        g4.r32 g4.r33 g4.r44
      have p39 : d5.nreg 217039 = i := by
        grind
      have p40 : d5.nreg 217040 = v.CB + 5 * i := by
        grind
      have out : d5.nmem = stMem P v N d.nmem cnt (NR.chord i) := by
        rw [m5, show d4.nmem = d.nmem by grind]; rfl
      have hk5' : k5 ≤ 19448 := by have := E.hnRA; omega
      by_cases hl : RegIn P.sheared.n v.H v.li v.m v.T v.β (NR.chord i).h (NR.chord i).lp
      · exact ⟨d5, k5 + 2, .ifLtN_false (by rw [hbL, ite_eq_left hl, g4.r27]; omega) e5, by omega,
          by grind, by grind, p39, p40⟩
      · exact ⟨d5, k5 + 2 + 1, .ifLtN_true (by rw [hbL, ite_eq_right hl, g4.r27]; omega)
          (.ifLtN_false (by rw [bR, ite_eq_left (hk.resolve_left hl), g4.r27]; omega) e5), by omega,
          by grind, by grind, p39, p40⟩
    · exact ⟨d4, 0 + 1 + 1, .ifLtN_true (by rw [hbL, ite_eq_right fun h => hk (Or.inl h), g4.r27]; omega)
        (.ifLtN_true (by rw [bR, ite_eq_right fun h => hk (Or.inr h), g4.r27]; omega) (.skip e4.wb_right)), by grind⟩
  have hw5 := e5.wb_right
  obtain ⟨d6, k6, e6, hk6, w39, w40, w38⟩ : runs P W (block [.addN 217040 217040 217027, .addN 217040 217040 217027, .addN 217040 217040 217027,
        .addN 217040 217040 217027, .addN 217040 217040 217027, .addN 217039 217039 217027]) d5 6 d6,
    d6.nreg 217039 = i + 1 ∧ d6.nreg 217040 = v.CB + 5 * (i + 1) ∧
      d6.nreg 217038 = d5.nreg 217038 ∧ d6.nreg 217045 = d5.nreg 217045 ∧
      d6.nreg 217046 = d5.nreg 217046 := by
    have r27 := (auto g4.frameM (auto exec_frameM e5 (B := Bch))).r27
    exec_block
    all_goals grind
  have f6 : FrameB (fun r => decide (r = 217039 ∨ r = 217040)) d5 d6 := auto exec_frameB
  have ex : Exec P W chS d d6 (k1 + (k2 + (k3 + (k4 + (k5 + k6))))) := by
    exact e1 ;; e2 ;; e3 ;; e4 ;; e5 ;; e6
  have hk : k1 + (k2 + (k3 + (k4 + (k5 + k6)))) ≤ 24000 := by omega
  refine ⟨d6, _, ex, hk, w39, w40, fun hk => ?_, fun hk => ?_, exec_frameM ex wrM_ch⟩
  all_goals grind
