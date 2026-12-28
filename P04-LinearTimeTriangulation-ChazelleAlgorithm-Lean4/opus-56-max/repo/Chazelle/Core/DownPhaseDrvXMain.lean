module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvXRamK
public import Chazelle.Core.DownPhaseDrvXContracts
public import Chazelle.Core.DownPhaseDrvHMain

/-!
# Down phase, extraction (D6): the contract

`DrvX.extractRamSpec_of (hA : XEGlue) (hB : PostMath) : DrvR.ExtractRamSpec`: the program
`xS = setupS; padS; loopS; finS` with the cost constant `xKappa`.  Glue A gives the facts of the
run, the RAM lemmas run it, glue B and the record equality (`DrvH.nfAt_recs`,
`DrvH.regHost_congr`) give the postcondition for every readable `L', E', C', N_R'`.
-/

namespace Chazelle.Core.DrvX

open Machine BuildRam
open DrvR (regHost keyBkt OnArcKey endPos)

@[expose] public section

theorem keyBkt_congr {Q : Polygon} {N N' : NF} (ha : N.arcs = N'.arcs) (x : WPos) :
    keyBkt Q N x = keyBkt Q N' x := by
  obtain ⟨c, a, g, s, d, o, l⟩ := N
  obtain ⟨c'⟩ := N'
  simp only at ha
  subst ha
  rfl

theorem liV_decide {x : ℕ} (hx : x ≤ 1) : liV (decide (x = 1)) = x := by
  grind [liV]

set_option hygiene false

local macro "have_h21" : tactic => `(tactic| (
    have h21 : r / 10000 ≠ 21 := fun h => hr (by
      show r / 10000 ∈ ({bDownDrv, bSign, bLocate, bBuild, bSort} : Finset ℕ)
      rw [h]; decide)))

set_option maxHeartbeats 8000000 in
/-- **The extraction meets its contract**, given the two pieces of glue. -/
theorem extractRamSpec_of (hA : XEGlue) (hB : PostMath) : DrvR.ExtractRamSpec := by
  refine ⟨xS, xKappa, ?_⟩
  intro P W c hw hpre hroom
  obtain ⟨hG, hW, h02, hli2, L, E, C, NR, hLne, hL, hperm, hsort, hdeg, hNw, hr, hHost, hHBA, -,
    hCP, hCs, hCm, hMDwf, hMD, hCD, hNRw, hNR⟩ := hpre
  obtain ⟨XEh, SF⟩ := auto hA P W c L E C NR
  obtain ⟨sM3, sM4, sM5, sHB, sBR, sBN1, sR0, sPn, sMD, sm, sHB1, sBR3, sBN7, sR1, sRA, s7⟩ := SF
  set N := BuildNF.buildNF P.sheared.interiorModel P.sheared L E with hNdef
  set v := xvOf P c C N NR with hvdef
  have hK : v.K = NR.chords.length := rfl
  have hA0 := XEh.hA0
  -- set-up
  obtain ⟨d1, k1, e1, hk1, a20, a21, a22, a25, a26, a27, a28, a30, a31, a32, a33, a34, a35, a36,
      a37, a41, a42, a44, a38, a39, a40, a43, a45, a46, a47, a99, m1⟩ :=
    auto setupS_exec c hw (h00 := rfl) (h01 := rfl) (h02 := rfl) (h03 := rfl) (h05 := rfl)
      (h06 := rfl) sM3 sM4 rfl sHB sBR rfl sBN1 rfl rfl rfl sR0 rfl
  have hn : P.sheared.n = P.n := shear_n _ P
  obtain ⟨d2, k2, e2, hk2, n2⟩ := auto padS_exec (P := P) d1 e1.wb_right a43 a47 a27 (Nat.zero_le _)
  have o2 : keeps d2 d1 [217043] := fun r hr => n2.other hr
  have m2 : d2.nmem = c.nmem := by rw [n2.2.2.1, m1]
  -- the loop
  obtain ⟨d3, k3, e3, hk3, g3, c38, cm, cl, cb, f3⟩ := auto loopS_exec XEh d2 e2.wb_right
    _ ((show XG P v d1 by
        refine ⟨by omega, a21, a22, ?_, by rw [a26]; exact (liV_decide h02).symm, a27, a28,
          a30, a31, a32, a33, a34, a35, a36, a37, a41, a42, a44⟩
        rw [a25]
        show _ = tS C.m C.topIdx C.sideBeta
        unfold tS
        by_cases hb : C.sideBeta = true
        all_goals grind).congr fun r hr => o2 r (by
      rintro rfl; revert hr; decide)) ((auto o2 217039).trans a39)
    ((auto o2 217040).trans a40) ((auto o2 217038).trans a38)
    ((auto o2 217045).trans a45) ((auto o2 217046).trans a46)
  have hw3 := e3.wb_right
  -- the outputs
  obtain ⟨d4, k4, e4, hk4, b10, b11, b12, g4, m4⟩ : runs P W finS d3 3 d4,
    d4.nreg 217010 = d3.nreg 217036 ∧ d4.nreg 217011 = d3.nreg 217038 ∧
      d4.nreg 217012 = d3.nreg 217037 ∧
      keeps d4 d3 [217010, 217011, 217012] ∧
      d4.nmem = d3.nmem := by
    exec_block
    refine ⟨by omega, ?_, ?_, ?_, fun r h1 h2 h3 => ?_, rfl⟩ <;> config_simp
    simp only [Machine.upd_other _ _ _ h1, Machine.upd_other _ _ _ h2, Machine.upd_other _ _ _ h3]
  have ex : Exec P W xS c d4 (k1 + (k2 + (k3 + k4))) := by
    exact e1 ;; e2 ;; e3 ;; e4
  have fm := exec_frameM ex wrM_x
  have hal : d4.nreg ALLOC = c.nreg ALLOC + 5 * NR.chords.length := by
    show d4.nreg 9999 = _
    rwd [g4, f3.1, o2]
    exact a99
  have hlen := xL_length_le P v NR v.K
  refine ⟨d4, k1 + (k2 + (k3 + k4)), ex, ?_, ⟨fun q hq1 hq2 => ?_, ?_⟩, ?_⟩
  · -- cost
    show _ ≤ xKappa * (c.nmem (c.nreg 217006) + 1)
    rw [sBR]; unfold xKappa
    omega
  · -- registers of the band outside the reserved range
    refine fm.1 q ?_
    simp only [Bx, decide_eq_false_iff_not]
    have : q / 10000 = 21 := hq1
    omega
  · -- the outputs
    intro L' E' C' NR' reg' hLne' hL' hperm' hsort' hNat' hregs' hCP' hCs' hCm' hNRat' hNR'
    obtain ⟨rc, ra, rr⟩ := DrvH.nfAt_recs hNw.nfAt hNat'
    have hreg : regHost (decide (c.nreg 217002 = 1)) P.sheared.n N (c.nreg 217001) =
        regHost (decide (c.nreg 217002 = 1)) P.sheared.n
          (BuildNF.buildNF P.sheared.interiorModel P.sheared L' E') (c.nreg 217001) :=
      auto DrvH.regHost_congr
    have hP : C'.P = C.P := by grind
    have hCC : C' = C := by
      have hs : C'.s = C.s := by omega
      have hm : C'.m = C.m := by grind
      cases C; cases C'
      grind
    subst hCC
    obtain ⟨rcR, -⟩ := DrvH.nfAt_recs hNRw.nfAt hNRat'
    obtain ⟨pS, pN, pA, pO⟩ := hB P (decide (c.nreg 217002 = 1)) L' E' reg' (c.nreg 217001) C'
      NR' v ⟨hG, by grind, hLne', hL', hperm', hsort', hregs',
          by have := hr; simp only [NF.nRegions] at this ⊢; grind, hCP', hCs',
          hCm', hNR'⟩ rfl rfl rfl rfl hreg
    rw [show xL P v NR' NR'.chords.length = xL P v NR v.K by
        show _ = xL P v NR NR.chords.length
        unfold xL kl xT
        rw [← rcR]
        simp only [show ∀ t, NR'.chord t = NR.chord t from fun t => by simp only [NF.chord, rcR]]] at pS pN pA pO
    have e10 : d4.nreg 217010 = c.nreg ALLOC := b10.trans g3.r36
    have e12 : d4.nreg 217012 = c.nreg ALLOC + 3 * NR.chords.length := b12.trans g3.r37
    refine ⟨xL P v NR v.K, by omega, by omega, by omega, by omega, by omega,
      by rwa [m4, e10], pS, pN, pA,
      fun q hq => ⟨?_, pO q hq⟩⟩
    rw [m4, e12, ← keyBkt_congr ra]
    exact cb q hq
  · -- the frame
    refine ⟨fun r hr hra => fm.1 r ?_, fun r hr => (exec_frameM2 ex wrM2_x) r ?_, fun a ha => ?_, fun a _ => ?_,
      fm.2.2.2, ?_, ?_⟩
    · have_h21
      have h99 : r ≠ 9999 := hra
      simp only [Bx, decide_eq_false_iff_not]; omega
    · have_h21
      simp only [BxR, decide_eq_false_iff_not]; omega
    · rw [m4]; exact cm a ha
    · rw [fm.2.2.1]
    all_goals omega
