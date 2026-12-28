module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBEnv
public import Chazelle.Core.DownPhaseDrvBSize
public import Chazelle.Core.DownPhaseDrvDRound2

/-!
# Down-phase base (D9): the facts of a region for the RAM

For a region `r < K + 1` of the region loop (`BEnv`, `BGood`):

* `far_found`: after the far-end scan over walk edges containing the far walk edge `farW`, the
  best candidate is `farW`;
* `BGood.far_ok`: an emitted index `(k, d)` has a vertex `i`, an interior direction, and its far
  walk edge lies in one of the ranges of the region;
* `BGood.scan_ok`, `BGood.hex_ok` (`K > 0`): the arc scans of the ends of a record are well posed
  and find a match;
* `BGood.ld_ok`: the ranges of the region in memory (`LdOK`).
-/

namespace Chazelle.Core.DrvB

open Chazelle.Visibility (DirInterior chordEnd OpenEdgePt)
open DrvR (qE ivB)

@[expose] public section

variable {Q : Polygon} {li : Bool} {i d f bw bq j t r k s : ℕ} {m : ℕ → ℕ} {x : ℕ × ℕ × ℕ}

/-- **The far-end scan finds the far walk edge**: if the scanned walk edges contain `farW`, the
best candidate is `farW`. -/
theorem far_found (hQ : Q.Simple) (hDH : Q.DistinctHeights)
    (hi : i < Q.n) (hdir : DirInterior Q i (sgnD d)) {ES : ℕ → Prop}
    (hES : ES (farW li Q i d)) (hb : BestOK Q Q.n i (sgnD d) li ES f bw bq) :
    f = 1 ∧ bw = farW li Q i d := by
  obtain ⟨hf1, hf2, hf3⟩ := hb
  obtain ⟨hfw, hfo⟩ := farW_spec hQ hDH li hi hdir
  obtain ⟨q, hcq, -, hoq⟩ := far_cand hQ hDH hi (sgnD_cases d) hdir
  have hq :=
    openEdge_unique hQ hcq.1 (DownMath.qE_lt li hfw) hoq hfo
  have hf : f = 1 := by
    grind
  obtain ⟨a1, a2, -⟩ := hf2 hf
  exact ⟨hf, farW_eq hQ hDH li hi hdir a1 (auto scan_min hQ hDH hi (sgnD_cases d) hdir hfw hES hfo a2)⟩

/-- The ends of the arcs of `buildNF` are on walk edges. -/
theorem arc_edges_lt {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}
 (B : BaseCtx Q L E reg li)
    (hj : j < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length) :
    ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s.edge < Q.n ∧
      ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e.edge < Q.n := by
  have_hE
  rw [DrvD.arcs_length (M := Q.interiorModel) (Q := Q) (E := E) B.hK] at hj
  have hs := DrvD.arc_s B.hK hj
  have he := DrvD.arc_e B.hK hj
  obtain ⟨sn, -⟩ := evPos_ok B (DrvD.gs_lt_len hj)
  obtain ⟨en, -⟩ := evPos_ok B (Nat.mod_lt (DrvD.gs Q.interiorModel Q L E j + 1) hE)
  grind

namespace BGood

variable {E : BEnv} (hE : BGood E)
include hE

omit hE in
theorem getD_mem (_hE : BGood E) {l : List ℕ} (ht : t < l.length) : l.getD t 0 ∈ l := by
  grind

/-- **An emitted index**: a vertex `i`, an interior direction, and the far walk edge in one of
the ranges of the region. -/
theorem far_ok (hr : r < E.K + 1) (hkd : (k, d) ∈ emIdx E.Q (E.pts r)) :
    ∃ i, qvx E.Q ((E.pts r).getD k (.vtx 0)) = some i ∧ i < E.P.n ∧ d ≤ 1 ∧
      DirInterior E.Q i (sgnD d) ∧
      ESr E.P.n (E.stF r) (E.cntF r) (E.nRg r) 0 (farW E.li E.Q i d) := by
  obtain ⟨S, R, hFam, hR⟩ := hE.regOK hr
  obtain ⟨i, hi, hin, hk, hd, -, -, hdir, -⟩ := emIdx_facts hE.hQ hFam hR (hE.pts_lt hr) hkd
  obtain ⟨hfw, hfo⟩ := farW_spec hE.hQ hE.hDH E.li hin hdir
  have hQn := hE.hQn
  refine ⟨i, hi, by omega, hd, hdir, ?_⟩
  rcases Nat.eq_zero_or_pos E.K with hK | hK
  · refine Or.inl ⟨0, by grind [BEnv.nRg], farW E.li E.Q i d, ?_, ?_⟩
    · grind [BEnv.cntF]
    · unfold BEnv.stF; rw [ite_eq_left hK, Nat.zero_add, auto Nat.mod_eq_of_lt]
  · have B := hE.ctx hK
    have_hr
    -- the record
    set x := recAt E.li E.Q (E.pts r) (k, d) with hx
    have hxm : x ∈ regList E.li E.Q (regPts E.li E.Q.n E.N r) := by
      rw [← pts_pos hK]; exact List.mem_map_of_mem hkd
    obtain ⟨hRo, hl⟩ := region_facts (B.rc hr') hE.hli
    obtain ⟨-, -, -, -, hpl, hpr, -⟩ := auto regList_sound hE.hQ hE.hDH hE.hli B.fam
    -- the far end
    set y := if d = 0 then (recOf x).rpos else (recOf x).lpos with hy
    have hye : y.edge = farW E.li E.Q i d := by
      rw [hy, show x = vtrip E.li E.Q.n i d (farW E.li E.Q i d) by
          grind [recAt]]; unfold vtrip; split_ifs <;> rfl
    have hyp : E.I.ProperPos E.Q E.Q.n y := by grind
    obtain ⟨j, hjm, hj, hcl⟩ := auto ends_on_arcs B hr' hxm (y := y)
    rw [show E.I.key E.Q y = (farW E.li E.Q i d) + E.I.param E.Q y by
        grind [Model.key]] at hcl
    obtain ⟨u, hu⟩ := closedArc_range B hj hfw hyp.1 hyp.2.1 hcl
    obtain ⟨t, ht⟩ := List.mem_iff_getElem.1 hjm
    refine Or.inl ⟨t, by unfold BEnv.nRg; grind, u, ?_, ?_⟩
    all_goals grind [BEnv.arcR, BEnv.cntF, BEnv.stF]

/-- The words of the descriptor agree. -/
theorem desc_m (hm : ∀ a, a < E.B₂ → m a = E.m₀ a) :
    ModelDescAt m E.MD E.Q E.I ∧ ModelDescWF E.P E.B₂ m E.MD := by
  have h1 := DrvD.desc_one hE.hMD
  have hMDW := hE.hMDW
  refine ⟨?_, ⟨by omega, fun h0 => ?_⟩⟩
  · rcases hE.hMD with ⟨h0, -⟩ | ⟨-, h2⟩
    all_goals grind [ModelDescAt]
  grind

/-- The handle words and the region records lie below `B₂`. -/
theorem areas (hr : r < E.K + 1) :
    E.H + 7 < E.B₂ ∧ E.m₀ (E.H + 5) + 5 * r + 4 < E.B₂ := by
  have h := Gran.nf_areas hE.hNF
  exact ⟨h.1, h.2.2.1 r (by rw [hE.nRegions]; omega)⟩

set_option hygiene false

local macro "have_hxm" : tactic => `(tactic| (
    have hxm : x ∈ regList E.li E.Q (regPts E.li E.Q.n E.N r) := by
      unfold BEnv.recs at hx; rwa [pts_pos hK] at hx))

section
variable (hK : 0 < E.K) (hr : r < E.K + 1) (hx : x ∈ E.recs r)
include hK hr hx

/-- **The arc scans of the ends of a record are well posed** (`K > 0`). -/
theorem scan_ok
    (hm : ∀ a, a < E.B₂ → m a = E.m₀ a) (_hmW : ∀ a, m a ≤ E.W)
    (hs : s < 2) :
    DrvD.ScanGood E.P E.W E.I E.N r (DrvD.endPos x s) m E.MD (E.m₀ (E.H + 4)) (E.LP r) := by
  have B := hE.ctx hK
  have_hr
  have hGM : E.I.GoodModel := Or.inr ⟨E.Q, hE.hQ, rfl⟩
  obtain ⟨hRo, hl⟩ := region_facts (B.rc hr') hE.hli
  have_hxm
  obtain ⟨-, -, -, hatt, hpl, hpr, -⟩ := regList_sound hE.hQ hE.hDH hE.hli B.fam hRo hl hxm
  obtain ⟨hMDm, hwfm⟩ := hE.desc_m hm
  have hBW : E.B₂ ≤ E.W := by have := hE.hBW; omega
  have hQn := hE.hQn
  have hp : E.I.ProperPos E.Q E.P.n (DrvD.endPos x s) ∧ (DrvD.endPos x s).edge < E.I.W.n := by
    rcases_s
    · rw [← hQn]; exact ⟨hpl, hatt.1.1⟩
    · rw [← hQn]; exact ⟨hpr, hatt.2.1⟩
  have h := DrvD.scanGood_of hGM hE.hG hE.hWh hE.hok hE.hperm hE.hsort hK hE.hregs
    (hE.hNF.transport hm) hBW hwfm hMDm hr hp.2 (by grind [DrvD.endPos]) hp.1
  obtain ⟨a1, a2⟩ := hE.areas hr
  rw [hm (E.H + 4) (by omega), hm (E.H + 7) (by omega), hm (E.H + 5) (by omega),
    hm (E.m₀ (E.H + 5) + 5 * r + 1) (by omega)] at h
  exact h

/-- **The arc scans of the ends of a record find a match** (`K > 0`). -/
theorem hex_ok
    (hs : s < 2) :
    ∃ j ∈ (E.N.region r).arcs, DrvD.matchB E.N.arcs.length j
      (DrvD.tA E.I E.Q E.N (DrvD.endPos x s) j) (DrvD.tB E.I E.Q E.N (DrvD.endPos x s) j) =
        true := by
  have B := hE.ctx hK
  have_hr
  have_hxm
  refine scan_hex B hr' hxm ?_
  rcases_s
  · exact Or.inl rfl
  · exact Or.inr rfl

end

section
variable (hr : r < E.K + 1)
include hr

/-- **A region has at most five arcs** (degree at most `4`). -/
theorem arcs_le5 : (E.N.region r).arcs.length ≤ 5 := by
  rcases Nat.eq_zero_or_pos E.K with hK | hK
  · grind [NF.region, BuildNF.arcList, BuildNF.buildNF, BuildNF.regArcs]
  · have_hr
    have h1 := arcs_length_le (hE.ctx hK) hr'
    have h2 := hE.hdeg (E.reg r) (hE.hregs.1.1 r hr')
    grind

theorem nRg_le5 : E.nRg r ≤ 5 := by
  grind [arcs_le5, BEnv.nRg]

/-- **A region has an arc.** -/
theorem arcs_pos : 0 < (E.N.region r).arcs.length := by
  rcases Nat.eq_zero_or_pos E.K with hK | hK
  · grind [NF.region, BuildNF.arcList, BuildNF.buildNF, BuildNF.regArcs]
  · have hNF : E.I.IsNF E.Q E.N := DownMath.isNF_build hE.hQ hE.hok hE.hperm hE.hsort
    exact (Restore.region_arc (walkAx_interiorModel hE.hQ) hNF hE.hregs ⟨_, (DownMath.chordPos_attach hNF (show 0 < E.N.nChords by rwa [DownMath.nChords_build hE.hQ hE.hok hE.hperm hE.hsort])
          (Or.inl rfl)).1⟩ (by rw [hE.nRegions]; omega)).1

/-- The arc list of a region lies below `B₂`. -/
theorem LP_lt : E.LP r < E.B₂ := by
  have := DrvD.arcList_lt hE.hNF (by rw [hE.nRegions]; omega)
    (hE.arcs_pos hr)
  unfold BEnv.LP; omega

/-- The number of arcs of a region in memory. -/
theorem nA_eq :
    (E.N.region r).arcs.length = E.m₀ (E.m₀ (E.H + 5) + 5 * r) := by
  exact ((hE.hNF.nfAt.2.2.2.2.2.2.2.1 r (by
      have := hE.nRegions; unfold NF.nRegions at this; omega)).1).symm

/-- **The ranges of a region in memory.** -/
theorem ld_ok (c : Config)
    (hm : ∀ a, a < E.B₂ → c.nmem a = E.m₀ a) (h12 : c.nreg 212012 = E.K)
    (h14 : c.nreg 216014 = E.m₀ (E.H + 4)) (h33 : 0 < E.K → c.nreg 212033 = E.LP r)
    (ht : t < E.nRg r) :
    LdOK c E.P.n t (E.stF r t) (E.cntF r t) ∧
      (0 < c.nreg 212012 → c.nreg 216014 + 5 * c.nmem (c.nreg 212033 + t) + 3 ≤ E.W) ∧
      (0 < c.nreg 212012 → c.nreg 212033 + E.nRg r ≤ E.W) := by
  rcases Nat.eq_zero_or_pos E.K with hK | hK
  · grind [LdOK, BEnv.cntF, BEnv.stF]
  · have_hr
    have htn : t < (E.N.region r).arcs.length := by
      unfold BEnv.nRg at ht; grind
    have hBW : E.B₂ ≤ E.W := by have := hE.hBW; omega
    set j := (E.N.region r).arcs.getD t 0 with hjd
    have hjA := ((hE.hregs.2.2.1.2.2.2 r hr' j).1 (getD_mem hE htn)).1
    have hlp : E.LP r + t < E.B₂ := DrvD.arcList_lt hE.hNF hr' htn
    have hAB := (Gran.nf_areas hE.hNF).2.2.2.2.1 j hjA
    obtain ⟨-, a1, -, a3, -⟩ := hE.hNF.nfAt.2.2.2.2.2.2.1 j hjA
    obtain ⟨sn⟩ := arc_edges_lt (hE.ctx hK) hjA
    have hQn := hE.hQn
    unfold LdOK
    rw [h33 hK, h14, show c.nmem (E.LP r + t) = j by
        rw [hm _ hlp]; exact ((hE.hNF.nfAt.2.2.2.2.2.2.2.1 r (by
                           grind [NF.nRegions])).2.2.2.1 t htn)]
    have hlast : E.LP r + E.nRg r ≤ E.B₂ := by
      have := auto DrvD.arcList_lt hE.hNF hr' (t := (E.N.region r).arcs.length - 1)
      unfold BEnv.nRg; grind [BEnv.LP]
    grind [NF.arc, BEnv.arcR, BEnv.cntF, BEnv.stF, arcCnt]
