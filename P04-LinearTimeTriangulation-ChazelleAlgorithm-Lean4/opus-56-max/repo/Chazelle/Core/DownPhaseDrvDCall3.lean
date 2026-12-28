module

public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvDCall2
public import Chazelle.Core.RestoreTestMath

/-!
# Down-phase restoration rounds (D8), part 9: one call of the splitting step, the proof

**`call_step`**: on a region `r` with more than `4` exit chords, `callS sF` finds a sound chord
`t` (`Restore.FoundOK`), appends its triple at `B₀ + 3 i` and the buckets of its two ends at
`BK + 2 i`, `BK + 2 i + 1` (`i` the number of chords found so far), within the relative frame
`Restore.RF drvBands B₀` and `Bf - 10` steps.
-/

namespace Chazelle.Core.DrvD

open Machine Programs SignK BuildRam

@[expose] public section

variable {c₀ c : Config}

/-- The registers written by the appending part of a call. -/
def Bapp (r : ℕ) : Bool := BappT r || Bscan r || decide (r = 216022)

attribute [grind =] Bapp

theorem inDrv_app : InDrv Bapp := by
  grind [InDrv]

section
variable (r : ℕ)

theorem bapp_of_appT (h : BappT r = true) : Bapp r = true := by
  grind

theorem bapp_of_scan (h : Bscan r = true) : Bapp r = true := by
  grind

theorem bapp_of_22 (h : decide (r = 216022) = true) : Bapp r = true := by
  grind

theorem bapp_of_40 (h : decide (r = 216040) = true) : Bapp r = true := by
  grind

end

/-- The degree word of a region of `buildNF` bounds the number of chords. -/
theorem degOf_le {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {r : ℕ}
    (hr : r < L.length + 1) : Restore.degOf (BuildNF.buildNF M Q L E) r ≤ L.length := by
  unfold Restore.degOf
  grind [NF.region, BuildNF.buildNF, BuildNF.regChords]

set_option maxHeartbeats 16000000 in
/-- **One call of the splitting step.** -/
theorem call_step {E : REnv} (hE : RGood E c₀)
    {newL : List (ℕ × (ℕ × ℕ × ℕ))} (hI : RegI E c₀ newL c)
    (hr : c.nreg 216030 < E.R) (hhigh : 4 < Restore.degOf E.N (c.nreg 216030)) :
    ∃ c' k t, Exec E.P E.W (callS E.sF) c c' k ∧ k + 10 ≤ E.Bf ∧
      Restore.RF DrvR.drvBands E.B₀ c c' k ∧ WordsBounded E.W c' ∧
      Restore.FoundOK E.M E.Q E.N E.reg (c.nreg 216030) t ∧
      BktOK E.M E.Q E.N (newL ++ [(c.nreg 216030, t)]) (fun q => c'.nmem (E.BK + q)) ∧
      c'.nreg 216020 = newL.length + 1 ∧ c'.nreg 216021 = E.B₀ + 3 * (newL.length + 1) ∧
      c'.nreg 216022 = E.BK + 2 * (newL.length + 1) ∧
      ChordListAt c'.nmem E.B₀ ((newL ++ [(c.nreg 216030, t)]).map Prod.snd) ∧
      sameBelow E.B₀ c'.nmem c.nmem ∧
      (agreesOn q c' c, FixR q) ∧
      c'.nreg 216030 = c.nreg 216030 ∧ c'.nreg 216031 = c.nreg 216031 ∧
      c'.nreg 230001 = c.nreg 230001 := by
  set r := c.nreg 216030 with hrd
  set i := newL.length with hid
  have hGM := E.hGM hE.hG
  have hNF := hE.hNF
  have_hQn_2
  have hW3 : E.P.n + 3 ≤ E.W := by have := hE.hWh; grind
  have hRN := E.nRegions_N
  have hrN : r < E.N.nRegions := by omega
  -- the registers of `c`
  have RR := hI.regs
  have c001 := (RR _ (by grind)).trans hE.r001
  have c00 := (RR _ (by grind)).trans hE.r00
  have c01 := (RR _ (by grind)).trans hE.r01
  have c02 := (RR _ (by grind)).trans hE.r02
  have c03 := (RR _ (by grind)).trans hE.r03
  have c04 := (RR _ (by grind)).trans hE.r04
  have c12 := (RR _ (by grind)).trans hE.r12
  have c17 := (RR _ (by grind)).trans hE.r17
  -- sizes and bounds
  have hir : i ≤ r := by
    have := congrArg List.length hI.hfst
    grind [Restore.highList]
  have hKpos : 0 < E.L.length := by
    grind [degOf_le, REnv.R]
  have hBK : E.BK = E.B₀ + 3 * E.R := rfl
  have hA0B := hE.hA₀
  have hc0A := hE.alloc
  have hcA := hI.alloc
  have hroom : c.nreg ALLOC + E.Bf + 2 ≤ E.W := by
    have h1 := hI.room
    have h2 := hE.room
    have : E.Bf + 2 ≤ (E.Bf + 2) * (E.R - c.nreg 216030) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hBKi : E.BK + 2 * i + 2 ≤ c.nreg ALLOC := by omega
  have hB3i : E.B₀ + 3 * i + 3 ≤ E.BK := by omega
  -- the memory
  have hNW₀ := hE.hNW
  have hareas := Gran.nf_areas hNW₀
  have agree : ∀ a, a < E.A₀ → c.nmem a = E.m₀ a := fun a ha =>
    (hI.low a (by omega)).trans (hE.hlow a ha)
  -- 1. the arguments
  obtain ⟨c₁, k₁, e₁, hk₁, a0, a1, a2, a3, a4, a5, a6, f₁⟩ := argS_exec (P := E.P) c hI.wb
  have g₁ : agreesOn q c₁ c, ¬ (81000 ≤ q ∧ q ≤ 81006) := by grind
  have_A₁
  have agree₁ : ∀ a, a < E.A₀ → c₁.nmem a = E.m₀ a := by grind
  obtain ⟨hMD₁, hwf₁⟩ := Gran.desc_agree' hE.hwf hE.hMD agree₁
  have hNW₁ : NFWithin c₁.nmem E.H (c₁.nreg ALLOC) E.N := by
    rw [f₁.2.2.1, A₁]; exact (hNW₀.transport hI.low).mono (by omega)
  have hctx : c₁.nreg 81004 = E.ctx := by rw [a4, hI.rctx]
  have hγ' : c₁.nreg 81003 = E.γ := by omega
  have hd' : c₁.nreg 81005 = E.d0 := by omega
  have hone := desc_one hMD₁
  -- 2. the splitting step
  have hXh : E.X.holds E.P c₁.nmem E.ctx (c₁.nreg ALLOC) :=
    E.X.mono _ _ _ _ _ (by omega)
      (E.X.local_ _ _ _ _ _ (by grind) hE.hX)
  obtain ⟨c₂, k₂, e₂, hk₂, ⟨-, -, Ppost⟩, F₂⟩ := hE.hF E.P E.W c₁ e₁.wb_right
    ⟨hE.hG, hE.hWh, by grind, by rw [hγ', hctx]; exact hE.hcap _ agree₁,
      by grind [ModelDescWF],
      by grind,
      by grind,
      E.M, E.N, by grind, hGM, rfl, by grind, hNF,
      by rw [hd']; exact hE.hdeg, by rw [hγ']; exact hE.hsg, by omega⟩ (by grind [Restore.costF, REnv.Bf])
  beta_reduce at hk₂
  rw [hd', hγ'] at hk₂
  obtain ⟨hsnd, hcpl⟩ := Ppost E.M E.N E.reg (by grind)
    (by rw [show c₁.nreg 81001 = E.H by omega]; exact hNW₁.nfAt) hNF hE.hregs
  have hdegr : E.M.deg (E.N.F E.M E.Q) (E.reg r) = Restore.degOf E.N r :=
    Gran.deg_region hNF hE.hregs.1 hE.hregs.2.2.2 hrN
  have hflag := hcpl (by rw [show c₁.nreg 81006 = 4 by omega]; exact fullDegLe_interior (E.hQ hE.hG) ((goodShear_epsOf hE.hG.2).2.1))
    (by grind)
  obtain ⟨s1, s2, s3, s4⟩ := hsnd hflag
  rw [a2] at s4
  set t := (c₂.nreg 81008, c₂.nreg 81009, c₂.nreg 81010) with htd
  have hfound : Restore.FoundOK E.M E.Q E.N E.reg r t := ⟨s1, s2, s3, s4⟩
  have K2 : agreesOn q c₂ c, 210000 ≤ q → q < 220000 := fun q h1 h2 =>
    (find_keeps F₂ ((by omega))).trans (g₁ q (by omega))
  have mem₂ : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun a ha => by
    rwd [F₂.2.2.1, f₁.2.2.1]
  -- 3. the test
  set RB := c₀.nmem (E.H + 5) with hRB
  have hp : c₂.nreg 216031 = RB + 2 + 5 * r := by rwd [K2, hI.ptr]
  have hRBr := hareas.2.2.1 r hrN
  have hlp := arcList_lt hNW₀ hrN ((Restore.region_arc (walkAx_of_goodModel hGM) hNF hE.hregs (by
          refine ⟨(E.N.chord 0).toSet E.M E.Q, E.N.chord 0, ?_, rfl⟩
          unfold NF.chord
          have h0 : 0 < E.N.chords.length := by simp [BuildNF.buildNF]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0, Option.getD_some]
          exact List.getElem_mem h0) hrN).1)
  rw [← hRB] at hlp
  have hm2 : c₂.nmem (RB + 2 + 5 * r - 1) = c₀.nmem (RB + 5 * r + 1) := by
    rwd [show RB + 2 + 5 * r - 1 = RB + 5 * r + 1 by omega, mem₂,
      hI.low]
  obtain ⟨c₃, k₃, e₃, hk₃, m₃, d21, d20, d42, d43, d41, d400, d40, f₃⟩ := appT_exec (P := E.P)
    c₂ e₂.wb_right (d := E.B₀ + 3 * i) (n := i)
    (by rwd [K2, hI.dst])
    (by rwd [K2, hI.cnt])
    (by rwd [K2, c02]) (by rwd [K2, (RR _ (by grind)).trans hE.r05])
    hp (by rwd [K2, (RR _ (by grind)).trans hE.r16]) (by omega)
    (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have w₃ := e₃.wb_right
  rwd [show RB + 2 + 5 * r - 2 = RB + 5 * r by omega, mem₂, hI.low] at d42
  rw [hm2] at d43
  rwd [K2, c001] at d400
  have low₃ : sameBelow E.B₀ c₃.nmem c₀.nmem := fun a ha => by
    rwd [m₃, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, mem₂, hI.low a ha]
  have agree₃ := low₃
  -- the scan data
  have hscan : ∀ m, (sameBelow E.B₀ m c₀.nmem) → (∀ a, m a ≤ E.W) →
      ∀ s, s < 2 → ScanGood E.P E.W E.M E.N r (endPos t s) m E.MD (m (E.H + 4))
        (m (E.H + 7) + m (m (E.H + 5) + 5 * r + 1)) := by
    intro m hm hmW s hs
    obtain ⟨xe, x1, xp, -⟩ := endPos_props hfound hs
    obtain ⟨hMDm, hwfm⟩ := Gran.desc_agree' hE.hwf hE.hMD fun a ha => (hm a (by omega)).trans (hE.hlow a ha)
    exact scanGood_of hGM hE.hG hE.hWh hE.hok hE.hperm hE.hsort hKpos hE.hregs
      (hNW₀.transport hm) (by omega) (hwfm.mono (by omega)) hMDm (by unfold REnv.R at hr; omega) xe x1 xp
  have hNA : (E.N.region r).arcs.length = c₀.nmem (RB + 5 * r) :=
    ((hNW₀.nfAt.2.2.2.2.2.2.2.1 r hrN).1).symm
  -- 5. the first scan
  have S1 := hscan c₃.nmem agree₃ w₃.2 0 (by norm_num)
  have hH7 := hareas.1
  rw [agree₃ (E.H + 4) (by omega), agree₃ (E.H + 7) (by omega), agree₃ (E.H + 5) (by omega),
    ← hRB, agree₃ (RB + 5 * r + 1) (by omega)] at S1
  have r3 : agreesOn q c₃ c, BappT q = false → 210000 ≤ q → q < 220000 :=
    fun q hq h1 h2 => (f₃.1 q hq).trans (K2 q h1 h2)
  obtain ⟨c₄, k₄, e₄, hk₄, fd₀, f₄⟩ := scanS_exec S1 c₃ w₃ rfl (by rw [d40]; rfl) (by rw [d41]; rfl)
    (by omega) (by omega)
    (by rwd [r3, (RR _ (by grind)).trans hE.r14, ← agree₃])
    (by rwd [r3, c17]; rfl)
    (by rwd [r3, c02])
    (by rwd [r3, c03])
    (by omega) ((fun s hs => hex_of hGM hE.hok hE.hperm hE.hsort hKpos hE.hregs hrN hfound hs) 0 (by norm_num))
  have g₄ := f₄.1
  -- 6. the first bucket
  have d22 : c₄.nreg 216022 = E.BK + 2 * i := by
    rwd [g₄, r3, hI.dstB]
  obtain ⟨c₅, k₅, e₅, hk₅, m₅, d22', f₅⟩ := stB_exec (P := E.P) c₄ e₄.wb_right d22
    (by rwd [g₄, r3, c02])
    (by omega)
  have ex₆ := Exec.copyN (P := E.P) e₅.wb_right 216040 81010
  set c₆ := { c₅ with nreg := upd c₅.nreg 216040 (c₅.nreg 81010) } with hc₆
  have g56 : keeps c₆ c₅ [216040] := fun q hq => by
    rw [hc₆]; simp [hq]
  have g5 : keeps c₅ c₄ [216022] := fun q hq => f₅.1 q (by simpa using hq)
  -- 8. the second scan
  have agree₆ : sameBelow E.B₀ c₆.nmem c₀.nmem := fun a ha => by
    rwd [m₅, Machine.upd_other, f₄.2.2.1, agree₃ a ha]
  have S2 := hscan c₆.nmem agree₆ ex₆.wb_right.2 1 (by norm_num)
  rw [agree₆ (E.H + 4) (by omega), agree₆ (E.H + 7) (by omega), agree₆ (E.H + 5) (by omega),
    ← hRB, agree₆ (RB + 5 * r + 1) (by omega)] at S2
  have r6 : agreesOn q c₆ c, Bscan q = false → BappT q = false → q ≠ 216022 → q ≠ 216040 → 210000 ≤ q →
      q < 220000 := fun q h1 h2 h3 h4 h5 h6 => by
    rw [g56 q h4, g5 q h3, g₄ q h1, r3 q h2 h5 h6]
  obtain ⟨c₇, k₇, e₇, hk₇, fd₁, f₇⟩ := scanS_exec S2 c₆ ex₆.wb_right rfl (by
      rw [hc₆]; simp only [Machine.upd_same]
      rwd [g5, g₄, f₃.1]
      rfl) (by
      rwd [g56, g5, g₄, d41]
      rfl)
    (by rwd [g56, g5, g₄, d42, hNA])
    (by rwd [g56, g5, g₄, d43])
    (by rwd [r6,
      (RR _ (by grind)).trans hE.r14, ← agree₆ (E.H + 4) (by omega)])
    (by rwd [r6,
      c17]; rfl)
    (by rwd [r6,
      c02])
    (by rwd [r6,
      c03])
    (by rwd [g56, g5, g₄, d400]) ((fun s hs => hex_of hGM hE.hok hE.hperm hE.hsort hKpos hE.hregs hrN hfound hs) 1 (by norm_num))
  obtain ⟨c₈, k₈, e₈, hk₈, m₈, d22'', f₈⟩ := stB_exec (P := E.P) c₇ e₇.wb_right (by rwd [f₇.1, g56, d22'])
    (by rwd [f₇.1, r6, c02]) (by omega)
  -- the execution
  have m78 : c₈.nmem = upd (upd c₃.nmem (E.BK + 2 * i) (c₄.nreg 216053)) (E.BK + 2 * i + 1)
      (c₇.nreg 216053) := by
    rw [m₈, f₇.2.2.1]
    rw [m₅, f₄.2.2.1]
  have mlow : sameBelow E.B₀ c₈.nmem c.nmem := fun a ha => by
    rwd [m78, Machine.upd_other, Machine.upd_other, low₃ a ha,
      hI.low a ha]
  -- the frame
  have Fapp :=
    (f₃.mono bapp_of_appT).trans (((FrameB.toM f₄).mono bapp_of_scan).trans
      ((f₅.mono bapp_of_22).trans (((FrameB.toM (exec_frameB ex₆ (by decide))).mono bapp_of_40).trans
        (((FrameB.toM f₇).mono bapp_of_scan).trans (f₈.mono bapp_of_22)))))
  have G := Fapp.1
  have G3 : agreesOn q c₈ c₃, Bscan q = false → q ≠ 216022 → q ≠ 216040 :=
    fun q h1 h2 h3 => by
      rw [f₈.1 q (by simpa using h2), f₇.1 q h1, g56 q h3, g5 q h2, g₄ q h1]
  have fixq : ∀ q, FixR q → Bapp q = false := fun q hq => by
    unfold FixR at hq
    simp only [Bapp, BappT, Bscan, BuildRam.Bhalf, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  refine ⟨c₈, _, t, e₁ ;; e₂ ;; .ifLtN_true (by rw [K2 _ (by norm_num) (by norm_num), c03, hflag]; norm_num) (e₃ ;; e₄ ;; e₅ ;; ex₆ ;; e₇ ;; e₈), ?_, (rf_of_frameB inDrv_arg f₁).trans (((Restore.RF.of_frame F₂ (by omega)).mono find_bands le_rfl).trans (rf_of_frameM inDrv_app Fapp fun a ha => by
        rw [mlow a ha, mem₂ a (by omega)])), e₈.wb_right, hfound, ?_, ?_, ?_, ?_, ?_,
    mlow, fun q hq => ?_, ?_, ?_, ?_⟩
  · -- cost
    have hs1 : (scanK + 2) * (E.N.region r).arcs.length ≤ (scanK + 2) * (E.d0 + 1) :=
      Nat.mul_le_mul_left _ (by
        have h1 := Restore.arcs_le_deg hGM hNF hE.hregs hrN
        have h2 := hE.hdeg (E.reg r) (hE.hregs.1.1 r hrN)
        omega)
    have hBf : E.Bf = Restore.costF E.κf E.F E.G E.Hc E.d0 E.γ +
      2 * ((scanK + 2) * (E.d0 + 1)) + 60 := rfl
    unfold Restore.costF at hBf
    omega
  · -- buckets
    refine BktOK.snoc hI.hbk (fun q hq => ?_) ?_ ?_
    · rw [m78, Machine.upd_other _ _ _ (by omega), Machine.upd_other _ _ _ (by omega), m₃,
        Machine.upd_other _ _ _ (by omega), Machine.upd_other _ _ _ (by omega),
        Machine.upd_other _ _ _ (by omega), mem₂ _ (by omega)]
    · show ScanFound E.M E.Q E.N r (endPos t 0) (c₈.nmem (E.BK + 2 * i))
      rw [m78, Machine.upd_other _ _ _ (by omega), Machine.upd_same]
      omega
    · show ScanFound E.M E.Q E.N r (endPos t 1) (c₈.nmem (E.BK + 2 * i + 1))
      rw [m78, Machine.upd_same]
      omega
  · rw [G3 _ (by decide) (by norm_num) (by norm_num), d20]
  · rw [G3 _ (by decide) (by norm_num) (by norm_num), d21]; ring
  · omega
  · -- the list
    rw [List.map_append]
    have hlen : (newL.map Prod.snd).length = i := by rw [List.length_map]
    have hm8 : sameBelow E.BK c₈.nmem c₃.nmem := fun a ha => by
      rw [m78, Machine.upd_other _ _ _ (by omega), Machine.upd_other _ _ _ (by omega)]
    refine Gran.ChordListAt.snoc hI.list (fun a h1 h2 => ?_) ?_ ?_ ?_
    · rw [hm8 a (by omega), m₃, Machine.upd_other _ _ _ (by omega),
        Machine.upd_other _ _ _ (by omega), Machine.upd_other _ _ _ (by omega),
        mem₂ a (by omega)]
    · rw [hlen, hm8 _ (by omega), m₃, Machine.upd_other _ _ _ (by omega),
        Machine.upd_other _ _ _ (by omega), Machine.upd_same]
    · rw [hlen, hm8 _ (by omega), m₃, Machine.upd_other _ _ _ (by omega), Machine.upd_same]
    · rw [hlen, hm8 _ (by omega), m₃, Machine.upd_same]
  · rw [G q (fixq q hq), K2 q (by unfold FixR at hq; omega) (by unfold FixR at hq; omega)]
  · rw [G _ (by decide), K2 _ (by norm_num) (by norm_num)]
  · rw [G _ (by decide), K2 _ (by norm_num) (by norm_num)]
  · rw [G _ (by decide), (find_keeps F₂ (Or.inr rfl)).trans (g₁ _ (by omega))]
