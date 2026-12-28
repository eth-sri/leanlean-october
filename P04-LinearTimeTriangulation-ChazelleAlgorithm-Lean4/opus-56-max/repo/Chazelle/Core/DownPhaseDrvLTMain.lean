module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvLTGath

/-!
# Down-phase level tail (D12): `lvTailSpec`

**`lvTailSpec : DrvR.IntOraclesSpec O → DrvR.LvTailSpec O`**: the program `tailS sB sRd`
(`sB` the sorted build `buildNFSorted`, `sRd` the restoration rounds `DrvD.roundsSpec`) gathers
the kept lists of the region table (`gather_exec`), splices them into `(L, E)`
(`DrvR.splice_meets`; the precondition from `DrvLM.levelMathSpec`), runs the rounds at
`d₀ = regCap + 4`, `γ = 2^(⌈βμ⌉+12)`, and concludes `Inv(μ)` (`i3_step`), within
`κ (K + 1) (lemma41Nat μ + 1)` steps (`cost_le`, `DrvLC.lvCostSpec`).
-/

namespace Chazelle.Core.DrvLT

open Machine BuildRam
open SortL (seg)

@[expose] public section

theorem n_le_top (P : Polygon) : P.sheared.n ≤ 2 ^ topGrade P.n + 1 := by
  have_hQn
  have := auto Nat.le_pow_clog (b := 2) _ (P.n - 1)
  grind

theorem pow12 (e : ℕ) : 2 ^ (e + 12) = 4 * 2 ^ (e + 10) := by
  grind

set_option maxHeartbeats 64000000 in
/-- **D12: the tail of a level.** -/
theorem lvTailSpec {O : OracleIface} (hio : DrvR.IntOraclesSpec O) : DrvR.LvTailSpec O := by
  classical
  obtain ⟨sB, κB, hB⟩ := DrvR.sortedMeets_of buildNFSorted
  obtain ⟨κo, sRd, κRd, hRd⟩ := DrvD.roundsSpec hio
  obtain ⟨κc, hκc⟩ := DrvLC.lvCostSpec.2 κo
  refine ⟨tailS sB sRd, 300 + 48 * κc + 5 * DrvR.κSpl κB * κc + κRd 134 * κc, ?_⟩
  intro Kb P W c₁ c L E reg lam X hI3 hInv hroom
  obtain ⟨hw, -, h11, hfix, hlow, -, hnreg, -, -, hA1, -, C, NR, γR, Lx, h12, hMx, hMor, hreg⟩ :=
    hInv
  -- the registers of the context
  have hfx := hfix
  have c00 : c.nreg 210000 = lam := by rw [auto hfx, X.r00]
  have c01 : c.nreg 210001 = c₁.nreg 210001 := by grind
  have c02 : c.nreg 210002 = c₁.nreg 210002 := by grind
  have c03 : c.nreg 210003 = L.length := by rw [auto hfx, X.r03]
  have c04 : c.nreg 210004 = c₁.nreg 210004 := auto hfx
  have c07 : c.nreg 211007 = 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [auto hfx, X.r07]
  have c09 : c.nreg 211009 = c₁.nreg 211009 := auto hfx
  have hT := X.r09
  have hK := List.length_pos_iff_exists_mem.2 (List.exists_mem_of_ne_nil _ X.hL)
  have hnR : (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions = L.length + 1 :=
    nRegions_build _ _ _ _
  have hγ₀ : c₁.nreg 211006 + 128 ≤ 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [X.r06, pow12]; grind
  -- the math of the level
  obtain ⟨-, hlm⟩ := DrvLM.levelMathSpec P L E reg lam X.good X.hL X.ok X.perm X.sort X.deg X.wt
    X.regs
  obtain ⟨hsize, hok', hbk, hcode, hbcnt, hfam⟩ := hlm (c₁.nreg 211006) (c.nreg 211013) C NR γR
    Lx hγ₀ fun r hr => by
      rw [hnR] at hr
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, -⟩ := hreg r hr
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hMx r hr⟩
  rw [hnR] at hsize hok' hbk hcode hbcnt hfam
  -- the sizes
  have hlen : ∀ r, r < L.length + 1 → (Lx r).length ≤ DrvR.lvNch (DrvR.nextLvl lam) :=
    fun r hr => by
      have := hsize r hr
      rw [X.r06] at this
      exact le_lvNch this
  have hMν : c.nreg 211013 ≤ DrvR.lvNch (DrvR.nextLvl lam) := by
    rcases hMor with h | ⟨r, hr, h⟩
    · omega
    · rw [h]; exact hlen r hr
  obtain ⟨hc1, hc2, hc3⟩ := hκc (DrvR.nextLvl lam) (by unfold DrvR.nextLvl; rw [Setup.ceilBeta_eq]; have := X.h16; omega)
  have hcost := auto cost_le
    (κS := DrvR.κSpl κB) (κr := κRd 134) rfl (auto flat_length_le Lx) hMν _ hc1 hc2 (show (DrvR.lvNch (DrvR.nextLvl lam) + 1) *
      (DrvR.shCost κo (DrvR.lvGr (DrvR.nextLvl lam)) * DrvR.cuCost κo (DrvR.lvGr (DrvR.nextLvl lam)) *
        (cutGran (DrvR.lvGr (DrvR.nextLvl lam)) + Nat.clog 2 (DrvR.lvGr (DrvR.nextLvl lam)) + 1)) ≤
      κc * (lemma41Nat (DrvR.nextLvl lam) + 1) by
      refine le_trans (le_of_eq ?_) hc3; ring)
  obtain ⟨hW134⟩ := auto room_small (K := L.length) (κS := DrvR.κSpl κB) (κr := κRd 134) rfl hMν _ hc1
  set κ := 300 + 48 * κc + 5 * DrvR.κSpl κB * κc + κRd 134 * κc with hκ
  set B := κ * (L.length + 1) * (lemma41Nat (DrvR.nextLvl lam) + 1) with hBd
  set K₂ := ((List.range (L.length + 1)).flatMap Lx).length with hK₂d
  set L₂ := (List.range (L.length + 1)).flatMap Lx with hL₂d
  -- 1. the gather
  let G : GEnv := ⟨P, W, c.nreg ALLOC, c.nmem, c.nreg, c₁.nreg 211009, c₁.nreg ALLOC,
    L.length + 1, c.nreg 211013, P.sheared, BuildNF.buildNF P.sheared.interiorModel P.sheared L E, Lx⟩
  have hGK : G.K₂ = K₂ := rfl
  obtain ⟨cg, kg, xg, hkg0, wg, v20₀, v21₀, v22₀, v23, v24₀, Ag₀, keepg, lowg₀, CLg₀, bkg₀, RFg₀⟩ :=
    auto gather_exec (G := G) ⟨by show c₁.nreg 211009 + 3 * (L.length + 1) ≤ c₁.nreg ALLOC; omega,
      hA1, fun r hr => (hreg r hr).2, hMx, by show c.nreg ALLOC + 5 * G.K₂ + 1 ≤ W; omega⟩ hw rfl rfl rfl h12 h11 _ rfl c03
      (by show 4 * L.length + 3 ≤ W; omega) (by show 4 * c.nreg 211013 ≤ W; omega)
  have hkg : kg ≤ 8 * K₂ + (35 * c.nreg 211013 + 32) * (L.length + 1) + 26 := hkg0
  have v20 : cg.nreg 210020 = c.nreg ALLOC := v20₀
  have lowg : sameBelow (c.nreg ALLOC) cg.nmem c.nmem := lowg₀
  have CLg : ChordListAt cg.nmem (c.nreg ALLOC) L₂ := CLg₀
  have RFg : Restore.RF DrvR.drvBands (c.nreg ALLOC) c cg kg := RFg₀
  have gk := keepg
  have g01 : cg.nreg 210001 = c₁.nreg 210001 := by rwd [gk, c01]
  have g02 : cg.nreg 210002 = c₁.nreg 210002 := by rwd [gk, c02]
  have g03 : cg.nreg 210003 = L.length := by rwd [gk, c03]
  have g04 : cg.nreg 210004 = c₁.nreg 210004 := by rwd [gk, c04]
  have hTA : c₁.nreg 211009 ≤ c.nreg ALLOC := by omega
  have memg : sameBelow (c₁.nreg 211009) cg.nmem c₁.nmem := fun a ha => by
    rwd [lowg]; exact hlow a ha
  have hMD : ModelDescAt cg.nmem (c₁.nreg 210001) P.sheared P.sheared.interiorModel :=
    X.md cg.nmem memg
  have hone := DrvD.desc_one hMD
  have hmdA := X.mdA
  have hlA := X.lA
  have heA := X.eA
  have hbkOf : ∀ q, q < 2 * K₂ → DrvR.bkOf cg q =
      DrvR.keyBkt P.sheared (BuildNF.buildNF P.sheared.interiorModel P.sheared L E)
        (DrvR.endPos L₂ q) := fun q hq => by
    show cg.nmem (cg.nreg 210022 + q) = _
    rw [show cg.nreg 210022 = c.nreg ALLOC + 3 * K₂ from v22₀]; exact bkg₀ q hq
  have harcs : (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arcs.length ≤
      2 * L.length + 1 := DrvD.arcs_length_le (by rw [X.perm.length_eq, List.length_range])
  -- 2. the splice
  have hsplCost : DrvR.splCost κB cg = DrvR.κSpl κB * (L.length + K₂ + (4 * L.length + 3) + 1) *
      (Nat.clog 2 (4 * c.nreg 211013) + 1) := by
    unfold DrvR.splCost
    simp_rd_2
    rw [g03, show cg.nreg 210021 = K₂ from v21₀, v23, v24₀]
  obtain ⟨cs, ks, xs, hks, ⟨keepS, postS⟩, Fs⟩ := DrvR.splice_meets hB P W cg wg
    ⟨X.good, X.wh, by
      show ModelDescWF P (cg.nreg ALLOC) cg.nmem (cg.nreg 210001)
      rw [g01]
      exact ⟨by omega, by omega⟩,
      P.sheared.interiorModel, L, L₂, E, by
      show ModelDescAt cg.nmem (cg.nreg 210001) P.sheared P.sheared.interiorModel
      rw [g01]; omega, Or.inr ⟨P.sheared, (shearInvariance P.epsOf P).1 X.good.1, rfl⟩, by show cg.nreg 210003 = _; omega, by
      show cg.nreg 210002 + 3 * L.length ≤ cg.nreg ALLOC
      omega, by
      show ChordListAt cg.nmem (cg.nreg 210002) L
      rw [g02]; exact X.lmem cg.nmem memg, by
      show cg.nreg 210021 = _; omega, by
      show cg.nreg 210020 + 3 * L₂.length ≤ cg.nreg ALLOC
      omega, by
      show ChordListAt cg.nmem (cg.nreg 210020) L₂
      rw [v20]; omega, hok', by
      show cg.nreg 210004 + 2 * L.length ≤ cg.nreg ALLOC
      omega, by
      show seg cg.nmem (cg.nreg 210004) (2 * L.length) = E
      rw [g04]; exact X.emem cg.nmem memg, X.perm, X.sort, by
      show cg.nreg 210022 + 2 * L₂.length ≤ cg.nreg ALLOC
      omega,
      fun q hq => by
        show DrvR.bkOf cg q ≤ cg.nreg 210023
        rw [hbkOf q hq, v23]
        have := hbk q hq
        omega,
      fun q q' hq hq' hb => by
        rw [hbkOf q hq, hbkOf q' hq'] at hb
        exact auto hcode q q',
      fun b => by
        show DrvR.bcnt (DrvR.bkOf cg) (2 * L₂.length) b ≤ cg.nreg 210024
        rw [show cg.nreg 210024 = 4 * c.nreg 211013 from v24₀, auto DrvLM.bcnt_congr]
        exact hbcnt b⟩
    (by show cg.nreg ALLOC + DrvR.splCost κB cg ≤ W; omega)
  have hks' : ks ≤ DrvR.κSpl κB * (L.length + K₂ + (4 * L.length + 3) + 1) *
      (Nat.clog 2 (4 * c.nreg 211013) + 1) := by
    have h : ks ≤ DrvR.splCost κB cg := hks
    omega
  obtain ⟨p3, p2l, p2b, p2, p4l, p4b, pperm, psort, p5l, pNW⟩ := postS P.sheared.interiorModel L L₂
    (by show ModelDescAt cg.nmem (cg.nreg 210001) P.sheared P.sheared.interiorModel; rw [g01]; omega)
    (by show cg.nreg 210003 = _; omega)
    (by show ChordListAt cg.nmem (cg.nreg 210002) L; rw [g02]; exact X.lmem cg.nmem memg)
    (by show cg.nreg 210021 = _; omega)
    (by show ChordListAt cg.nmem (cg.nreg 210020) L₂; rw [v20]; omega)
  simp_rd
  have hLL : (L ++ L₂).length = L.length + L₂.length := List.length_append
  have As' : cs.nreg ALLOC ≤ cg.nreg ALLOC + ks := Fs.2.2.2.2.2.2
  set E' := seg cs.nmem (cs.nreg 210004) (2 * (L.length + L₂.length)) with hE'
  obtain ⟨fsub, fdeg, fsg, fcnt⟩ := hfam E' (by rw [hLL]; omega) psort
  -- 3. the arguments of the rounds
  obtain ⟨cr, kr0, xr0, hkr0, u00, u01, mr, fr⟩ := auto ltRd_exec (P := P) cs xs.wb_right
  have gr : keeps cr cs [216000, 216001] := fun q h1 h2 =>
    fr.1 q (by simp [h1, h2])
  have Ar : cr.nreg ALLOC = cs.nreg ALLOC := gr _ (by unfold ALLOC; omega) (by unfold ALLOC; omega)
  have r1 : cr.nreg 210001 = c₁.nreg 210001 := by
    rw [auto gr, auto keepS, g01]
  have rγ : cr.nreg 216001 = 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) := by
    rw [u01, auto keepS, show cg.nreg 211007 = 2 ^ (Cost.ceilBeta (DrvR.nextLvl lam) + 12) by
        rw [gk _ (by decide) (by decide), c07]]
  -- the frames so far
  have RFr : Restore.RF DrvR.drvBands (c.nreg ALLOC) cs cr kr0 :=
    DrvD.rf_of_frameB (fun r hr => by
      simp only [decide_eq_true_eq] at hr
      exact ⟨auto DrvD.mem_drvBands, by unfold ALLOC; omega⟩) fr
  have RF3 := RFg.trans (((Restore.RF.of_frame Fs (by omega)).mono DrvD.splBands_sub le_rfl).trans RFr)
  have memr : sameBelow (c₁.nreg 211009) cr.nmem c₁.nmem := fun a ha => by
    rw [auto RF3.2.2.1 a]; exact hlow a ha
  have hcore : ∀ i, i < 10000 → cr.nreg (coreReg i) = c₁.nreg (coreReg i) := fun i hi => by
    have hb : bandOf (coreReg i) ∉ DrvR.drvBands := by
      rw [DrvR.coreReg_band i hi]; exact DrvR.bCore_notin_drvBands
    rw [RF3.1 _ hb (DrvR.coreReg_ne_alloc i), hnreg _ hb (DrvR.coreReg_ne_alloc i)]
  have hst : DrvR.StateAt P cr (L ++ L₂) E' := by
    have r2 : cr.nreg 210002 = cs.nreg 210002 := auto gr
    have r3 : cr.nreg 210003 = cs.nreg 210003 := auto gr
    have r4 : cr.nreg 210004 = cs.nreg 210004 := auto gr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hok', by rw [hLL]; omega, psort, ?_⟩ <;>
      simp_rd_2
    · omega
    · rw [r1]; exact (X.md.transport memr).mono (by omega)
    · omega
    · omega
    · rw [r2, Ar, mr]; exact DrvD.chordListAt_robust p2 (by omega)
    · omega
    · rw [r4, Ar, mr, hLL]; exact DrvD.seg_robust (by omega)
    · rw [auto gr, Ar, mr]; omega
  -- 4. the rounds
  have hcostR : κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
      DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
      (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) =
      κRd 134 * (L.length + K₂ + 1) *
        (DrvR.shCost κo (DrvR.lvGr (DrvR.nextLvl lam)) *
          DrvR.cuCost κo (DrvR.lvGr (DrvR.nextLvl lam)) *
          (cutGran (DrvR.lvGr (DrvR.nextLvl lam)) +
            Nat.clog 2 (DrvR.lvGr (DrvR.nextLvl lam)) + 1)) := by
    rw [show rd cr bDownDrv 3 = L.length + K₂ by
        show cr.nreg 210003 = _
        rw [auto gr, p3], u00, rγ]
    unfold DrvR.lvGr
    ring
  obtain ⟨c', k₄, x₄, hk₄, ⟨keepR, postR⟩, F₄⟩ := hRd P W cr xr0.wb_right
    ⟨auto X.envD (auto hcore 0) (auto hcore 1), by omega,
      by omega, by rw [rγ]; exact X.big2, L ++ L₂, E', hst,
      by rw [u00]; exact fdeg, by rw [rγ]; omega⟩
    (by
      show cr.nreg ALLOC + κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
        DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
        (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) ≤ W
      omega)
  obtain ⟨L', E'', st', sub', deg', sg', cnt'⟩ := postR (L ++ L₂) E' hst
  have hk₄' : k₄ ≤ κRd (cr.nreg 216000) * (rd cr bDownDrv 3 + 1) *
      DrvR.shCost κo (cr.nreg 216001) * DrvR.cuCost κo (cr.nreg 216001) *
      (cutGran (cr.nreg 216001) + Nat.clog 2 (cr.nreg 216001) + 1) := hk₄
  rw [hcostR] at hk₄'
  refine ⟨c', kg + (ks + (kr0 + k₄)), Exec.seq xg (Exec.seq xs (Exec.seq xr0 x₄)), ?_,
    ((RF3.trans (Restore.RF.of_frame F₄ RF3.2.2.2.2.2.1)).mono subset_rfl (by omega)).to_frame, ?_, ?_⟩
  · -- the cost
    omega
  · -- the level register
    rw [keepR _ (Or.inl rfl), auto gr,
      auto keepS, show cg.nreg 210000 = lam by rw [auto gk, c00]]
  · -- `Inv(μ)`
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := st'
    refine ⟨s1, s2, L', E'', s3, s4, s5, s6, s7, s8, s9, s10, s11, deg', by rw [← rγ]; omega,
      ?_⟩
    exact i3_step X.h16 X.hlp hI3 (n_le_top P) X.r06 fcnt (by rw [u00] at cnt'; exact cnt')
