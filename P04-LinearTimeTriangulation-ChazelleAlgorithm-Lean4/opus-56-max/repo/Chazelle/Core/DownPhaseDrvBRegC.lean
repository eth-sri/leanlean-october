module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBRegB

/-!
# Down-phase base (D9), RAM: one region of the region loop

`regB sH sE`: the region record (`rdS`), the host (`hostS sH`), `MX` (`mxS`), the point array
(`resPS`, the expansion `sE`), the points (`ptLoop`), the next region (`incS`).

**`regStep`**: `RegStepSpec (regB sH sE) κR` for the host RAM `sH` (`HostOK`) and the expansion
`sE` (`ExpOK`).
-/

namespace Chazelle.Core.DrvB

open Machine Programs SignK WalkKey
open BuildRam (FrameM FrameM.mono FrameM.trans FrameB.toM)
open DrvR (regHost)

@[expose] public section

variable {T : List (ℕ × (ℕ × ℕ × ℕ))} {E : BEnv} {c c' : Config} {r A₀ k κH κE : ℕ} {sH sE : Stmt}

/-- **One region.** -/
def regB (sH sE : Stmt) : Stmt :=
  rdS ;; hostS sH ;; mxS ;; resPS ;; sE ;; ptLoop ;; incS

/-! ## Facts -/

theorem bktOK_congr {M : Model} {Q : Polygon} {N : NF}
    {bk bk' : ℕ → ℕ} (h : DrvD.BktOK M Q N T bk) (he : sameBelow (2 * T.length) bk' bk) :
    DrvD.BktOK M Q N T bk' :=
  ⟨fun q hq => by rw [he q hq]; exact h.key q hq, fun q hq => by rw [he q hq]; exact h.arc q hq⟩

/-- The output survives a change of the registers outside `216020 … 216022` and of the memory
at or above the end of the output area. -/
theorem OutSt.congr (h : OutSt E c T)
    (hT : T.length ≤ 2 * E.P.n)
    (hr : agreesOn q c' c, 216020 ≤ q → q ≤ 216022)
    (hm : sameBelow (E.B₂ + 10 * E.P.n) c'.nmem c.nmem) : OutSt E c' T := by
  obtain ⟨a1⟩ := h
  have hBK : E.BK = E.B₂ + 6 * E.P.n := rfl
  refine ⟨by grind, ?_, ?_, ?_, fun hK => ?_, by grind, by grind⟩
  all_goals grind [ChordListAt, bktOK_congr]

section
variable (hE : BGood E)
include hE

/-- **At most `2 n` new chords.** -/
theorem newLB_len : (newLB E.li E.Q E.L E.E).length ≤ 2 * E.P.n := by
  rw [← hE.hQn]
  apply length_le_of_chords
  · rcases Nat.eq_zero_or_pos E.K with hK | hK
    · rw [auto newLB_zero]; exact (newL0_ok hE.hQ hE.hDH hE.hli).2.1
    · rw [auto newLB_pos]
      have := (newL_ok (hE.ctx hK)).2.1
      grind
  · intro x hx
    rw [newLB_eq_flatMap] at hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hx
    obtain ⟨S, R, hFam, hR⟩ := hE.regOK (List.mem_range.1 hr)
    exact (regList_sound hE.hQ hE.hDH hE.hli hFam hR (hE.pts_lt (List.mem_range.1 hr)) hxr).1

/-- **The tagged records of the regions `< r`** are at most `2 n`. -/
theorem TL_len (hr : r ≤ E.K + 1) :
    (E.TL r).length ≤ 2 * E.P.n := by
  have h1 := flatMap_range_length_mono (fun r' => (E.recs r').map fun x => (r', x)) hr
  have h2 : (E.TL (E.K + 1)).length = (newLB E.li E.Q E.L E.E).length := by
    rw [BEnv.TL_all]; grind [newLB]
  have := newLB_len hE
  unfold BEnv.TL at h2
  unfold BEnv.TL
  omega

end

theorem inDrv_of {B : ℕ → Bool} (h : ∀ r, B r = true → 10000 ≤ r ∧ r < 230000) : DrvD.InDrv B :=
  fun r hr => by grind

theorem inDrv_pt : DrvD.InDrv Bpt := by grind [inDrv_of]

/-- The step bound of one region. -/
def regK (E : BEnv) (κH κE : ℕ) : ℕ := κH + κE * (2 * E.S₀ + 1) + (ptK E.Cm + 8) * E.S₀ + 50


section exec

theorem rf21 (h : Frame {bDownDrv} c c' k)
    (hA : A₀ ≤ c.nreg ALLOC) : Restore.RF DrvR.drvBands A₀ c c' k :=
  (Restore.RF.of_frame h hA).mono (Finset.singleton_subset_iff.2 DrvR.bDownDrv_mem_drvBands) le_rfl

set_option maxHeartbeats 16000000 in
/-- **One region of the region loop.** -/
theorem regB_exec (hH : HostOK sH κH) (hX : ExpOK sE κE)
 (hE : BGood E) (hr : r < E.K + 1) (c : Config) (S : RSt E r c)
    (hroom : c.nreg ALLOC + regK E κH κE ≤ E.W) :
    ∃ c' k, Exec E.P E.W (regB sH sE) c c' k ∧ k ≤ regK E κH κE ∧ RSt E (r + 1) c' ∧
      Restore.RF DrvR.drvBands E.B₂ c c' k ∧
      (agreesOn q c' c, (FixB q ∨ q = 212013 ∨ q = 216006)) := by
  have R := S.regs
  have O := S.out
  have hn3 := hE.hn3
  have hS₀ := hE.hS₀ r hr
  have hTr := auto TL_len hE (r := r)
  have hTr1 := auto TL_len hE (r := r + 1)
  obtain ⟨a1, a2⟩ := hE.areas hr
  have hLP := hE.LP_lt hr
  have hAc := S.alloc
  have hBW := hE.hBW
  unfold regK at hroom
  have hmul : 8 * E.S₀ ≤ (ptK E.Cm + 8) * E.S₀ := by grind
  -- 1. the region record
  have hRP2 : E.RP r - 2 = E.m₀ (E.H + 5) + 5 * r := by unfold BEnv.RP; omega
  have hRP1 : E.RP r - 1 = E.m₀ (E.H + 5) + 5 * r + 1 := by unfold BEnv.RP; omega
  obtain ⟨c₁, k₁, e₁, hk₁, v34, v33, f₁⟩ := auto rdS_exec (P := E.P) c S.wb S.p31 R.d16 R.K
    _ R.c0 R.c1 R.c2
    (by rw [hRP1, auto O.low]; unfold BEnv.LP at hLP; omega)
  rw [hRP2, auto O.low] at v34
  rw [hRP1, auto O.low] at v33
  have g₁ : agreesOn q c₁ c, (q < 212032 ∨ 212034 < q) := by grind
  have hnR : c₁.nreg 212034 = E.nRg r := by
    rw [v34]; unfold BEnv.nRg
    split_ifs
    · rfl
    · exact (hE.nA_eq hr).symm
  have hlp : c₁.nreg 212033 = E.LP r := v33
  have R₁ : BRegs E c₁ := auto R.congr
  have_A₁
  -- 2. the host
  obtain ⟨c₂, k₂, H, e₂, hk₂, hHA, hwf, h21, h16, hpts, hHB1, hHB2, keep₂, F₂⟩ :=
    auto hostS_exec hH hE hr c₁ e₁.wb_right R₁ (by rw [auto g₁]; exact S.r14)
      fun a ha => by rw [f₁.2.2.1]; exact O.low a ha
  have hNPl : (E.pts r).length = (H.pts E.P.n).length := by rw [hpts, wlist_length]
  have hHl := host_len_le E.P.n H
  have K2 : agreesOn q c₂ c₁, (q < 215000 ∨ 216000 ≤ q) → q ≠ 212016 → q ≠ 212021 → q ≠ 212022 →
      q ≠ 212032 → q ≠ 212035 → q ≠ ALLOC := by
    grind
  have A₂ : c₂.nreg ALLOC ≤ c₁.nreg ALLOC + k₂ := F₂.2.2.2.2.2.2
  have A₂' : c₁.nreg ALLOC ≤ c₂.nreg ALLOC := F₂.2.2.2.2.2.1
  -- 3. `MX`
  obtain ⟨c₃, k₃, e₃, hk₃, v18, f₃⟩ := mxS_exec (P := E.P) c₂ e₂.wb_right
  have g₃ : keeps c₃ c₂ [212018] := by grind
  -- 4. the point array
  obtain ⟨c₄, k₄, e₄, hk₄, v15, vA₄, f₄, F₄⟩ := auto resPS_exec (P := E.P) c₃ e₃.wb_right
    (NP := (H.pts E.P.n).length) _
    (by rw [auto g₃, auto K2, R₁.c0])
  have g₄ : keeps c₄ c₃ [212015, 212035, 9999] := fun q a b d =>
    auto f₄.1 q
  set PA := c₃.nreg ALLOC with hPAd
  have hPA2 : PA = c₂.nreg ALLOC := by grind
  -- the registers kept from `c₁` to `c₄`
  have K4 : agreesOn q c₄ c₁, (q < 215000 ∨ 216000 ≤ q) → q ≠ 212015 → q ≠ 212016 → q ≠ 212018 →
      q ≠ 212021 → q ≠ 212022 → q ≠ 212032 → q ≠ 212035 → q ≠ 9999 := by grind
  -- 5. the expansion
  obtain ⟨c₅, k₅, e₅, hk₅, harr, hm₅, FM₅⟩ := auto hX E.P E.W c₄ H E.li e₄.wb_right
    _ hwf
    _
    _
    (by rw [auto K4]; exact R₁.li)
    (by rw [auto K4]; exact R₁.n)
    (by rw [auto K4]; exact R₁.c0)
    (by rw [auto K4]; exact R₁.c1)
    (by rw [auto K4]; exact R₁.c2)
  have g₅ : agreesOn q c₅ c₄, (q < 212023 ∨ 212031 < q) := fun q h =>
    auto FM₅.1 q
  have K5 : agreesOn q c₅ c₁, (FixB q ∨ q = 216031 ∨ q = 212033 ∨ q = 212034 ∨ q = 212013 ∨ q = 216006 ∨
      q = 212014 ∨ (216020 ≤ q ∧ q ≤ 216022)) := fun q hq => by
    unfold FixB at hq
    rw [auto g₅ q, auto K4 q]
  have A₄ : c₄.nreg ALLOC = PA + 3 * (H.pts E.P.n).length := vA₄
  have A₅ : c₅.nreg ALLOC = c₄.nreg ALLOC := auto g₅
  have hmem5 : sameBelow (c.nreg ALLOC) c₅.nmem c.nmem := fun a ha => by
    rw [auto hm₅ a, f₄.2.2.1, f₃.2.2.1, auto F₂.2.2.1 a,
      f₁.2.2.1]
  have S₅ : PtSt E r PA c₅ (E.TL r) := by
    refine ⟨e₅.wb_right, R₁.congr fun q hq => K5 q (Or.inl hq), ?_, fun hK => ?_, ?_, ?_, ?_,
      ?_, by omega, by omega, ?_⟩
    · rw [K5 _ (by simp), auto g₁]; exact S.p31
    · grind
    · grind
    · grind
    · grind
    · intro k hk
      rw [hNPl] at hk
      have := auto harr k
      rw [v15, ← hpts] at this
      cases hs : (E.pts r).getD k (.vtx 0) <;> rw [hs] at this <;> exact this
    · exact auto O.congr hTr _
        fun a ha => auto hmem5 a
  -- 6. the points
  obtain ⟨c₆, k₆, e₆, hk₆, S₆, FM₆, hm₆⟩ := ptLoop_exec hE hr c₅ S₅ (by rw [BEnv.TL_succ, List.length_append, List.length_map] at hTr1; omega)
  rw [← BEnv.TL_succ] at S₆
  have g₆ : agreesOn q c₆ c₅, Bpt q = false := FM₆.1
  -- 7. the next region
  have r06 : c₆.nreg 216006 = 5 := by
    rw [g₆ _ (by decide), K5 _ (by simp), auto g₁]; exact S.c6
  obtain ⟨c₇, k₇, e₇, hk₇, u14, u31, f₇⟩ := auto incS_exec (P := E.P) c₆ S₆.wb (show c₆.nreg 212014 = r by
      rw [g₆ _ (by decide), K5 _ (by simp), auto g₁]; exact S.r14) S₆.p31 S₆.regs.c0
  have g₇ : keeps c₇ c₆ [212014, 216031] := fun q a b =>
    auto f₇.1 q
  have A₆ : c₆.nreg ALLOC = c₅.nreg ALLOC := g₆ _ (by decide)
  have A₇ : c₇.nreg ALLOC = c₆.nreg ALLOC := auto g₇
  -- the cost
  have hk₅' : k₅ ≤ κE * (2 * E.S₀ + 1) := hk₅.trans (auto Nat.mul_le_mul_left)
  have hk₆' : k₆ ≤ (ptK E.Cm + 2) * E.S₀ + 3 :=
    hk₆.trans (by have := Nat.mul_le_mul_left (ptK E.Cm + 2) hS₀; omega)
  have hsplit : (ptK E.Cm + 8) * E.S₀ = (ptK E.Cm + 2) * E.S₀ + 6 * E.S₀ := by ring
  have RF₁ : Restore.RF DrvR.drvBands E.B₂ c c₁ k₁ :=
    DrvD.rf_of_frameB (inDrv_of (by grind)) f₁
  have RF₃ : Restore.RF DrvR.drvBands E.B₂ c₂ c₃ k₃ :=
    DrvD.rf_of_frameB (inDrv_of (by grind)) f₃
  have RF₅ : Restore.RF DrvR.drvBands E.B₂ c₄ c₅ k₅ :=
    DrvD.rf_of_frameM (inDrv_of (by grind)) FM₅
      fun a ha => auto hm₅ a
  have RF₆ : Restore.RF DrvR.drvBands E.B₂ c₅ c₆ k₆ :=
    DrvD.rf_of_frameM inDrv_pt FM₆ fun a ha => hm₆ a (Or.inl ha)
  have RF₇ : Restore.RF DrvR.drvBands E.B₂ c₆ c₇ k₇ :=
    DrvD.rf_of_frameB (inDrv_of fun q h => by simp only [decide_eq_true_eq] at h; omega) f₇
  refine ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by
      unfold regK; omega, ?_, RF₁.trans ((rf21 F₂ (by omega)).trans (RF₃.trans ((rf21 F₄ (by omega)).trans (RF₅.trans (RF₆.trans RF₇))))), fun q hq => by
      have hq' : FixB q ∨ q = 212013 ∨ q = 216006 := hq
      unfold FixB at hq
      rw [auto g₇ q, g₆ q (by
        simp only [Bpt, Bemit, Brec, DrvD.Bapp, DrvD.BappT, DrvD.Bscan, BuildRam.Bhalf, Bk,
          Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega),
        auto K5 q, auto g₁ q]⟩
  -- the state of the next region
  have v18 : c₇.nreg 212018 = max (c.nreg 212018) (H.pts E.P.n).length := by
    rw [auto g₇, g₆ _ (by decide), auto g₅,
      auto g₄, v18, h16,
      auto K2, auto g₁]
  refine ⟨e₇.wb_right, S₆.regs.congr fun q hq => auto g₇ q, by grind, u14,
    by rw [u31]; unfold BEnv.RP; ring, fun r' hr' => ?_, ?_, ?_, ?_⟩
  · rw [v18]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | h
    · exact (S.mx r' h).trans (le_max_left _ _)
    · subst h; omega
  · rw [v18]; exact auto max_le S.mxS
  · exact auto S₆.out.congr hTr1 fun q h1 h2 => auto g₇ q
  omega

end exec


/-- The constant of the per-point bound. -/
def ptA : ℕ := 10 * (visK + 2) + 20 * (DrvD.scanK + 2) + 3300

theorem ptK_le (C : ℕ) : ptK C + 8 ≤ ptA * (C + 1) := by
  unfold ptK dirK ptA; ring_nf; omega

/-- The constant of one region. -/
def κR (κH κE : ℕ) : ℕ := κH + 3 * κE + ptA + 50

attribute [grind =] κR

theorem regK_le (E : BEnv) (κH κE : ℕ) :
    regK E κH κE ≤ κR κH κE * (E.S₀ + 1) * (E.Cm + 1) := by
  unfold regK κR
  have h2 : (ptK E.Cm + 8) * E.S₀ ≤ ptA * (E.Cm + 1) * E.S₀ := Nat.mul_le_mul_right _ (ptK_le E.Cm)
  set X := E.S₀ + 1 with hXd
  set Y := E.Cm + 1 with hYd
  have e1 : κH ≤ κH * X * Y := by
    grind
  have e2 : κE * (2 * E.S₀ + 1) ≤ 3 * κE * X * Y := by
    grind
  have e3 : ptA * Y * E.S₀ ≤ ptA * X * Y := by
    calc ptA * Y * E.S₀ ≤ ptA * Y * X := auto Nat.mul_le_mul_left
      _ = ptA * X * Y := by ring
  have e4 : 50 ≤ 50 * X * Y := by
    grind
  have e5 : (κH + 3 * κE + ptA + 50) * X * Y = κH * X * Y + 3 * κE * X * Y + ptA * X * Y +
      50 * X * Y := by ring
  omega

/-- **One region of the region loop meets its contract.** -/
theorem regStep (hH : HostOK sH κH) (hX : ExpOK sE κE) :
    RegStepSpec (regB sH sE) (κR κH κE) := by
  intro E hE r c hr S hroom
  have hle := regK_le E κH κE
  obtain ⟨c'⟩ := auto regB_exec hH hX hE hr c
  grind

/-- **The region step**, from the host RAM and the expansion. -/
theorem regStepSpec_of (hHR : DrvR.HostRamSpec) (hEx : ExpSpec) :
    ∃ s κ, RegStepSpec s κ := by
  obtain ⟨sH, κH, hH⟩ := hostOK_of hHR
  obtain ⟨sE, κE, hX⟩ := expOK_of hEx
  exact ⟨regB sH sE, κR κH κE, regStep hH hX⟩
