module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRLvCall

/-!
# Down-phase driver (RAM side): one level, the region loop

**`lvBody_exec`**: one iteration of the region loop (`lvBody sH sR sX`: host RAM, region
procedure, extraction of region `j`, its table entry) keeps the invariant `LvInv` (from `j` to
`j + 1` regions) in at most `Kb` steps, allocating at most its steps.
**`lvLoop_exec`**: the region loop, from `LvInv … 0` to `LvInv … (K + 1)`.
-/

namespace Chazelle.Core.DrvR

open Machine Programs SignK BuildRam

@[expose] public section

section exec

variable {O : OracleIface} {sH sR sX : Stmt} {κH κR κX lam Kb j : ℕ} {c₁ c : Config}
  {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}

variable {P : Polygon} {W : ℕ}

set_option hygiene false

local macro "have_h21" : tactic => `(tactic| (
    have h21 : bandOf q ≠ bDownDrv := fun h => hq (h ▸ bDownDrv_mem_drvBands)
    have hr : q < 210000 ∨ 220000 ≤ q := by
      simp only [bandOf, bDownDrv] at h21; omega))

local macro "rw_auto_4" : tactic => `(tactic| (
    rw [auto kFix q (auto hb21 q)]
    exact fx q hq))

section
variable (hH : HostMeets sH κH) (hR : RegMeets O sR κR) (hX : ExtMeets sX κX) (hR1 : HostR1Spec)
  (hLM : LevelMathSpec) (ctx : LvCtx O P W c₁ L E reg lam)
  (hKb : 30 + κH + κR * (lemma41Nat (nextLvl lam) + 1) + κX * (lvNch (nextLvl lam) + 1) + lvNch (nextLvl lam) ≤ Kb)
  (hroom : c₁.nreg ALLOC + (L.length + 1) * Kb ≤ W)
include hH hR hX hR1 hLM ctx hKb hroom

open Classical in
set_option maxHeartbeats 8000000 in
/-- **One iteration of the region loop.** -/
theorem lvBody_exec
    (hj : j < L.length + 1) (hinv : LvInv O P W c₁ L E reg Kb j c) :
    ∃ c' k, Exec P W (lvBody sH sR sX) c c' k ∧ LvInv O P W c₁ L E reg Kb (j + 1) c' ∧
      k ≤ Kb ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  obtain ⟨hw, h10, h11, hfix, hmem, hrmem, hoth, hroth, hout, hA1, hA2, C, NR, γR, Lx, htot, hMx,
    hM0, hdat⟩ := hinv
  set Q := P.sheared with hQ
  set N := BuildNF.buildNF Q.interiorModel Q L E with hN
  set T := c₁.nreg 211009 with hT
  set A₁ := c₁.nreg ALLOC with hA₁
  set μ := nextLvl lam with hμ
  have hT9 : T + 3 * (L.length + 1) = A₁ := ctx.r09
  have fx := hfix
  have f05 := fx 210005 (by unfold LvFixed; omega)
  have f02 := fx 211002 (by unfold LvFixed; omega)
  have f04 := fx 211004 (by unfold LvFixed; omega)
  have f06 := fx 211006 (by unfold LvFixed; omega)
  have f08 := fx 211008 (by unfold LvFixed; omega)
  have f09 := fx 211009 (by unfold LvFixed; omega)
  have f14 := fx 211014 (by unfold LvFixed; omega)
  have f31 := fx 230001 (by unfold LvFixed; omega)
  have f30 := fx 230000 (by unfold LvFixed; omega)
  have hjr : j < N.nRegions := by rw [nRegions_bnf]; omega
  have hjK : (j + 1) * Kb ≤ (L.length + 1) * Kb := auto Nat.mul_le_mul_right
  have hjK' : (j + 1) * Kb = j * Kb + Kb := by ring
  -- the math of region `j`
  obtain ⟨hHwf, hHreg, hHsimp, -⟩ :=
    hR1 P L E reg j ctx.good ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.regs hjr
  have hsz := (hLM P L E reg lam ctx.good ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.wt
    ctx.regs).1
  obtain ⟨hH20, hrun, hpt3, hpt10⟩ := hsz j hjr
  set H := regHost (decide Q.LeftInside) Q.n N j with hHdef
  -- A: the arguments of the host RAM
  obtain ⟨cA, kA, eA, hkA, a00, a01, a02⟩ := lvRegA_exec (P := P) c hw
  have gA := exec_frameB eA wr_lvRegA
  have hwA := eA.wb_right
  have AA : cA.nreg ALLOC = c.nreg ALLOC := auto gA.1
  have hnfA : NFWithin cA.nmem (cA.nreg 215000) (cA.nreg ALLOC) N := by
    rw [a00, f05, gA.2.2.1, AA]
    exact (ctx.nf.transport hmem).mono (by omega)
  -- H: the host
  obtain ⟨cH, kH, eH, hkH, frH, keepH, b10, b10', hHA, b12⟩ := auto callH hH cA hwA ctx.good ctx.wh
    ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg hnfA (by rw [a02, f08]; exact ctx.r08)
    (by rw [a02, f08]; exact ctx.r08') _ hj
  have hwH := eH.wb_right
  have AH := frH.2.2.2.2.2.2
  have AH' := frH.2.2.2.2.2.1
  set HB := cH.nreg 215010 with hHB
  -- B: the arguments of the region procedure
  obtain ⟨cB, kB, eB, hkB, d00, d01, d02, d03, d04, d05⟩ := lvRegB_exec (P := P) cH hwH
  have gB := exec_frameB eB wr_lvRegB
  have hwB := eB.wb_right
  have AB : cB.nreg ALLOC = cH.nreg ALLOC := auto gB.1
  have kHq : agreesOn q cH c, bandOf q = bDownDrv → (q < 215000 ∨ 216000 ≤ q) :=
    fun q hq hr => (keepH q hq hr).trans (gA.1 q (by
      simp only [BregA, decide_eq_false_iff_not]; omega))
  have core : agreesOn q cH c, bandOf q ∉ ({bDownDrv} : Finset ℕ) → q ≠ ALLOC :=
    fun q hq hA => (frH.1 q hq hA).trans (gA.1 q (by
      simp only [Finset.mem_singleton, bandOf, bDownDrv] at hq
      simp only [BregA, decide_eq_false_iff_not]; omega))
  have mB : sameBelow (c.nreg ALLOC) cB.nmem c.nmem := fun a ha => by
    rwd [gB.2.2.1, frH.2.2.1, gA.2.2.1]
  have envB := auto ctx.envD
    (by rw [show coreReg 0 = 230000 from rfl, gB.1 _ (by decide), auto core]
        omega)
    (by rw [show coreReg 1 = 230001 from rfl, gB.1 _ (by decide), auto core]
        omega)
    fun a ha => (auto mB a).trans (hmem a ha)
  have g31 : cB.nreg 219205 = c₁.nreg (coreReg 1) := by
    rwd [d05, core]; exact f31
  have hXB : O.gradeCtx.holds P cB.nmem (c₁.nreg (coreReg 1)) (cB.nreg ALLOC) := by
    have := envB.2.2.2.2.1
    rwa [gB.1 _ (by decide), auto core, show coreReg 1 = 230001 from rfl,
      f31] at this
  have hcapB : P.n - 1 ≤ O.gradeCtx.cap P cB.nmem (c₁.nreg (coreReg 1)) := by
    have := envB.2.2.2.2.2
    rwa [gB.1 _ (by decide), auto core, show coreReg 1 = 230001 from rfl,
      f31] at this
  have hHrob : Robust (cB.nreg ALLOC) cB.nmem (fun m => HostAt m HB H) := by
    rw [AB, gB.2.2.1]; exact hostAt_robust hHA b10'
  have hroomR : cB.nreg ALLOC + κR * (lemma41Nat μ + 1) ≤ W := by
    omega
  -- R: the region procedure
  obtain ⟨cR, kR, eR, hkR, frR, keepR, e10, e11, e12, e12', hmwf, hmd, NRj, hNRj, hcj⟩ :=
    callR hR cB hwB ctx.good ctx.wh (HB := HB) d00 (by rw [d01, b12])
      (by rwd [d02, kHq, f02]; exact ctx.r02)
      (by rwd [d03, kHq, f04]; exact ctx.r04)
      (by rwd [d04, kHq, f06]; exact ctx.r06) g31 hXB
      (by have := nextLvl_lt ctx.h16; unfold nextLvl at this ⊢; omega)
      (mu_le_grades hcapB ctx.h16 ctx.hlp) (g0_facts μ).1 (g0_facts μ).2.1 (by grind)
      (le_trans ctx.big hcapB) hHrob (by rw [AB]; omega) hH20 hHwf hHreg hHsimp hpt3
      hrun hroomR
  have hwR := eR.wb_right
  have hkR' : kR ≤ κR * (lemma41Nat μ + 1) := hkR
  have AR := frR.2.2.2.2.2.2
  have AR' := frR.2.2.2.2.2.1
  have kRq : agreesOn q cR cH, bandOf q = bDownDrv → (q < 218000 ∨ 220000 ≤ q) → ¬(219200 ≤ q ∧ q ≤ 219205) := fun q hq hr hb => (keepR q hq hr).trans (gB.1 q (by
        simp only [BregB, decide_eq_false_iff_not]; omega))
  -- C: the arguments of the extraction
  obtain ⟨cC, kC, eC, hkC, x00, x01, x02, x03, x04, x05, x06⟩ := lvRegC_exec (P := P) cR hwR
  have gC := exec_frameB eC wr_lvRegC
  have hwC := eC.wb_right
  have AC : cC.nreg ALLOC = cR.nreg ALLOC := auto gC.1
  have mC : sameBelow (c.nreg ALLOC) cC.nmem c.nmem := fun a ha => by
    rwd [gC.2.2.1, frR.2.2.1, mB a ha]
  have hnfC : NFWithin cC.nmem (cC.nreg 217000) (cC.nreg ALLOC) N := by
    rwd [x00, kRq, kHq, f05]
    exact ((ctx.nf.transport fun a ha => (auto mC a).trans (hmem a ha)).mono (by omega))
  have hHrobC : Robust (cC.nreg ALLOC) cC.nmem (fun m => HostAt m HB H) := by
    rw [AC, gC.2.2.1]; exact hHrob.frame frR
  have hpt : (hostChainOf Q H hpt3).m + 1 ≤ 10 * 2 ^ μ + 8 := by
    rw [hostChainOf_m]; show (H.poly Q).n ≤ _; rw [DownMath.host_poly_n]; omega
  have hnch := nch_le hHsimp hcj e12 hpt rfl
  have hroomX : cC.nreg ALLOC + κX * (NRj.chords.length + 1) ≤ W := by
    have e2 : κX * (NRj.chords.length + 1) ≤ κX * (lvNch μ + 1) :=
      auto Nat.mul_le_mul_left
    omega
  -- X: the extraction
  obtain ⟨cX, kX, eX, hkX, frX, keepX, Lj, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10⟩ :=
    callX hX cC hwC ctx.good ctx.wh ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.regs hnfC
      (by rwd [x02, kRq, kHq, f08]
          exact ctx.r08)
      (by rwd [x02, kRq, kHq, f08]
          exact ctx.r08')
      (by rwd [x01, kRq, kHq, h10])
      hj (by rwd [x03, kRq]) x05 hHrobC
      (by omega) (by rw [x04, auto kRq]; omega)
      (auto hostChainOf_P) (auto hostChainOf_s) (auto hostChainOf_m)
      (by rw [AC, gC.2.2.1]; omega) (by rw [AC, gC.2.2.1]; omega)
      (by rw [x06, AC, gC.2.2.1]; omega) hcj.1 hroomX
  have hwX := eX.wb_right
  have AX := frX.2.2.2.2.2.2
  have AX' := frX.2.2.2.2.2.1
  have kXq : agreesOn q cX c, bandOf q = bDownDrv → q < 215000 := fun q hq hr => by
    rwd [keepX, gC.1 q (by simp only [BregC, decide_eq_false_iff_not]; omega),
      kRq, kHq]
  -- the length of the new kept list
  have hLj : Lj.length ≤ lvNch μ := by
    have h2 := len_le_of_kept y7 y8 (fun x hx => hx.1) hcj.1.1.1
    rw [Gran.ncard_F hcj.1] at h2
    exact h2.trans hnch
  have hlen_r : ∀ r, r < j → (Lx r).length ≤ lvNch μ := by
    intro r hr
    have hrr : r < N.nRegions := by omega
    obtain ⟨hok_r, -⟩ := hdat r hr
    have hok_r' := hok_r
    obtain ⟨hCP, -, hCm, -⟩ := hok_r'
    have simp_r := (hR1 P L E reg r ctx.good ctx.hL ctx.ok ctx.perm ctx.sort ctx.deg ctx.regs
      hrr).2.2.1
    have sz := (hsz r hrr).2.2.2
    rw [ctx.r06] at hok_r
    refine regOK_len hok_r (by grind) ?_
    rw [hCm, hCP, DownMath.host_poly_n]; omega
  have htot_le : ((List.range j).flatMap Lx).length ≤ j * lvNch μ := by
    simpa using List.sum_le_length_nsmul ((List.range j).map fun r => (Lx r).length) (lvNch μ)
        fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
          exact hlen_r r (List.mem_range.1 hr)
  -- E: the largest length
  obtain ⟨cE, kE, eE, hkE, z13⟩ := lvRegE_exec (P := P) cX hwX
  have gE := exec_frameB eE wr_lvRegE
  have hwE := eE.wb_right
  have kEq : keeps cE cX [211013] := fun q hq => gE.1 q (by simp only [BregE, decide_eq_false_iff_not]; omega)
  -- D: the table entry
  have hNK1 : (j + 1) * lvNch μ ≤ (j + 1) * Kb := auto Nat.mul_le_mul_left
  have hjm : (j + 1) * lvNch μ = j * lvNch μ + lvNch μ := by ring
  obtain ⟨cD, kD, eD, hkD, w12, w10, wp, wl, wb, wm, wrr, wrm, wout⟩ :=
    lvRegD_exec (P := P) cE hwE (T := T) (j := j) (ℓ := Lj.length)
      (tot := ((List.range j).flatMap Lx).length)
      (by rw [auto kEq, auto kXq]; omega)
      (by rw [auto kEq, auto kXq]; omega)
      (by rwd [kEq, kXq, f14]; exact ctx.r14)
      (auto kEq) (by rw [auto kEq]; omega) (auto kEq)
      (by rw [auto kEq, auto kXq]; omega)
      (by omega) (by omega) (by omega)
  have gD := exec_frameM eD wrM_lvRegD
  have hwD := eD.wb_right
  have kDq : keeps cD cE [211020, 211012, 211010] := fun q h1 h2 h3 =>
    gD.1 q (by simp only [BregD, decide_eq_false_iff_not]; omega)
  have AD : cD.nreg ALLOC = cX.nreg ALLOC := by
    rwd [kDq, kEq]
  -- the memory
  have hmD : ∀ a, a < c.nreg ALLOC → (a < T + 3 * j ∨ T + 3 * j + 3 ≤ a) →
      cD.nmem a = c.nmem a := fun a ha hb => by
    rwd [wm a hb, gE.2.2.1, frX.2.2.1, mC a ha]
  -- the registers outside the driver's bands
  have hob : agreesOn q cD c, bandOf q ∉ drvBands → q ≠ ALLOC := by
    intro q hq hA
    have_h21
    rwd [kDq, kEq,
      frX.1 q (fun h => hq (by
        have : ({bDownDrv, bSign, bLocate, bBuild, bSort} : Finset ℕ) ⊆ drvBands := by decide
        exact this h)) hA,
      gC.1 q (by simp only [BregC, decide_eq_false_iff_not]; omega),
      frR.1 q hq hA, gB.1 q (by simp only [BregB, decide_eq_false_iff_not]; omega),
      core q (by simp only [Finset.mem_singleton]; omega) hA]
  have hrob : ∀ q, bandOf q ∉ drvBands → cD.rreg q = c.rreg q := by
    intro q hq
    have_h21
    rw [wrr, gE.2.1 q (by simp only [BregE, decide_eq_false_iff_not]; omega),
      frX.2.1 q fun h => hq (by
        have : ({bDownDrv, bSign, bLocate, bBuild, bSort} : Finset ℕ) ⊆ drvBands := by decide
        exact this h),
      gC.2.1 q (by simp only [BregC, decide_eq_false_iff_not]; omega),
      frR.2.1 q hq, gB.2.1 q (by simp only [BregB, decide_eq_false_iff_not]; omega),
      frH.2.1 q (by simp only [Finset.mem_singleton]; omega),
      gA.2.1 q (by simp only [BregA, decide_eq_false_iff_not]; omega)]
  have hrm : sameBelow (c.nreg ALLOC) cD.rmem c.rmem := fun a ha => by
    rwd [wrm, gE.2.2.2.1, frX.2.2.2.1, gC.2.2.2.1, frR.2.2.2.1,
      gB.2.2.2.1, frH.2.2.2.1, gA.2.2.2.1]
  have hoD : cD.output = c.output := by
    rw [wout, gE.2.2.2.2, frX.2.2.2.2.1, gC.2.2.2.2, frR.2.2.2.2.1, gB.2.2.2.2, frH.2.2.2.2.1,
      gA.2.2.2.2]
  have kFix : agreesOn q cD c, bandOf q = bDownDrv → q < 215000 → q ≠ 211020 → q ≠ 211012 → q ≠ 211010 →
      q ≠ 211013 := fun q hq hr h1 h2 h3 h4 => by
    rw [auto kDq q, kEq q h4, kXq q hq hr]
  -- the cost
  have ex : Exec P W (lvBody sH sR sX) c cD (kA + (kH + (kB + (kR + (kC + (kX + (kE + kD))))))) :=
    eA ;; eH ;; eB ;; eR ;; eC ;; eX ;; eE ;; eD
  have hkX' : kX ≤ κX * (lvNch μ + 1) :=
    hkX.trans (auto Nat.mul_le_mul_left)
  refine ⟨cD, _, ex, ?_, by omega, by omega⟩
  have hb21 : ∀ q, (210000 ≤ q ∧ q < 215000) → bandOf q = bDownDrv := fun q hq => by
    simp only [bandOf, bDownDrv]; omega
  refine ⟨hwD, w10, ?_, ?_, fun a ha => by rwd [hmD]; exact hmem a ha,
    fun a ha => by rwd [hrm]; exact hrmem a ha,
    fun q hq hA => by rw [hob q hq hA]; exact hoth q hq hA,
    fun q hq => by rw [hrob q hq]; exact hroth q hq, by grind, by omega,
    by omega, ?_⟩
  · rw [auto kFix]; omega
  · intro q hq
    have hq' := hq
    rcases hq' with h | h | h | h | h
    · rw_auto_4
    · rw_auto_4
    · rw_auto_4
    · subst h; rw [auto hob]; omega
    · subst h; rw [auto hob]; omega
  · have m13 : cD.nreg 211013 = max (c.nreg 211013) Lj.length := by
      rwd [kDq, z13, y5, kXq]
    have hTj : T + 3 * j + 3 ≤ A₁ := by omega
    refine ⟨fun r => if r = j then hostChainOf Q H hpt3 else C r,
      fun r => if r = j then NRj else NR r, fun r => if r = j then cR.nreg 219212 else γR r,
      fun r => if r = j then Lj else Lx r, ?_, ?_, ?_, ?_⟩
    · rw [w12, List.range_succ, List.flatMap_append, List.length_append, show (List.range j).flatMap (fun r => if r = j then Lj else Lx r) =
          (List.range j).flatMap Lx from List.flatMap_congr fun r hr => by
            simp only [show r ≠ j by have := List.mem_range.1 hr; omega, ↓reduceIte],
        List.flatMap_singleton]
      grind
    · intro r hr
      rw [m13]
      by_cases h : r = j
      · simp only [h, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; have := auto hMx r; omega
    · rw [m13]
      rcases hM0 with h0 | ⟨r, hr, hr'⟩
      · by_cases hl : Lj.length = 0
        · omega
        · right; exact ⟨j, by omega, by grind⟩
      · right
        by_cases hl : Lj.length ≤ c.nreg 211013
        · exact ⟨r, by omega, by simp only [show r ≠ j by omega, ↓reduceIte]; omega⟩
        · exact ⟨j, by omega, by simp only [↓reduceIte]; omega⟩
    · intro r hr
      by_cases h : r = j
      · subst h
        simp only [↓reduceIte]
        refine ⟨⟨auto hostChainOf_P, auto hostChainOf_s, auto hostChainOf_m, hcj,
          by rw [ctx.r06]; omega, by rw [ctx.r06]; omega, y7, y8, y9,
          fun q hq => (y10 q hq).2⟩, ?_⟩
        refine ⟨wl, by grind, by grind, ?_, by grind,
          by grind, fun q hq => ?_⟩
        · rw [wp]
          exact clAt_congr y6 fun x hx1 hx2 => by rwd [wm, gE.2.2.1]
        · rwd [wb, wm, gE.2.2.1]
          exact (y10 q hq).1
      · simp only [h, ↓reduceIte]
        obtain ⟨h1, h2⟩ := auto hdat r
        refine ⟨h1, h2.transport (by omega) (fun a ha => ?_) (by omega)⟩
        obtain ⟨ha1, ha2⟩ := ha
        refine hmD a ha1 ?_
        grind

/-- **The region loop.** -/
theorem lvLoop_exec
    (hinv0 : LvInv O P W c₁ L E reg Kb 0 c) :
    ∃ c' k, Exec P W (lvLoop sH sR sX) c c' k ∧ LvInv O P W c₁ L E reg Kb (L.length + 1) c' ∧
      k ≤ (Kb + 2) * (L.length + 1) + 2 ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  obtain ⟨c', k, ex, hI, hk, hA⟩ := forLoopA
    (LvInv O P W c₁ L E reg Kb) Kb (L.length + 1)
    (fun j c h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun j c hj h => auto lvBody_exec) hinv0 (Nat.zero_le _)
  exact ⟨c', k, ex, hI, by omega, hA⟩
