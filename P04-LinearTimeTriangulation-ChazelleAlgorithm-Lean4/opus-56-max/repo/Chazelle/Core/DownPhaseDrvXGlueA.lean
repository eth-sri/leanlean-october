module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXContracts
public import Chazelle.Core.DownPhaseDrvXPos2
public import Chazelle.Core.DownPhaseDrvXKept

/-!
# Down phase, extraction (D6): glue A

**`xeGlue : XEGlue`**: from the precondition of `DrvR.ExtractRamSpec`, the facts `XE` of the run
(values `xvOf`, arc list `rasOf`) and the set-up facts `SetupFacts`.

* memory facts: `NFAt`, `HostAt`, `ChainDescAt` through `Robust`, bounds by `Restore.nf_bounds`;
* the model descriptor describes a chain (`Restore.chainModel_ne_interior`), so `ChainWF` gives
  `HostWF` and `≤ 64` host items;
* the arcs of `N`: `XHyp.arc_facts`, `DownMath.regArcs_facts`;
* the kept chords: `XCtx.kept_iff`, `XCtx.kept_pos`, `onArc_iff`;
* the record ends of `N_R`: `XCtx.chord_data` (`lp, rp < 2 m + 7`).
-/

namespace Chazelle.Core.DrvX

open BuildNF
open DrvR (regHost OnArcKey)

@[expose] public section

variable {r j : ℕ}

/-- An empty region has an empty host. -/
theorem ga_regHost_nil (li : Bool) (n : ℕ) (N : NF) (r : ℕ) (h : (N.region r).arcs.length = 0) :
    regHost li n N r = [] := by
  grind [DrvR.walkItems, regHost]

/-- An end on an arc of the region is on one of the arcs of the arc list, by comparisons. -/
theorem ga_onArc {P : Polygon} {li : Bool} {N : NF}
    (hli : li = true ↔ P.sheared.LeftInside) (hdh : P.sheared.DistinctHeights)
    (hn : 2 ≤ P.sheared.n)
    (hgood : ∀ j, j < N.arcs.length → GoodPos P.sheared (N.arc j).s ∧ GoodPos P.sheared (N.arc j).e)
    (hras : ∀ t, t < (N.region r).arcs.length → (N.region r).arcs.getD t 0 < N.arcs.length)
    {x : WPos} (hx : GoodPos P.sheared x) (hj : j ∈ (N.region r).arcs)
    (ho : OnArcKey P.sheared N j x) :
    ∃ t, t < (N.region r).arcs.length ∧ OnArcP P.sheared li N (rasOf N r t) x := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hj
  have hjA := hras t ht
  rw [auto List.getD_eq_getElem] at hjA
  refine ⟨t, ht, ?_⟩
  rw [show rasOf N r t = (N.region r).arcs[t] by
      grind [rasOf]]
  exact (onArc_iff hli hdh hn hx (by grind) (by grind)).1 ho

/-- **Glue A.** -/
theorem xeGlue : XEGlue := by
  intro P W c L E C NR hG hWh hb1 hbit hLne hok hperm hsort hdeg hNW hr hHost hHB hCP hCs hCm
    hMDwf hMDa hCDa hNRW hNR hroom
  have_hQ
  have hdh : P.sheared.DistinctHeights := (goodShear_epsOf hG.2).2.1
  have_hn
  have hn3 : 3 ≤ P.sheared.n := by have := hQ.1; omega
  have hWn : 256 * P.n + 16 ≤ W := hWh
  have hli : decide (c.nreg 217002 = 1) = true ↔ P.sheared.LeftInside := by
    grind
  obtain ⟨-, -, -, reg, hRC, hCS, hAO, hRO, -⟩ := auto DownMath.isNF_build
  have X : XHyp P (decide (c.nreg 217002 = 1)) L E reg (c.nreg 217001) C NR :=
    ⟨hG, hli, hLne, hok, hperm, hsort, ⟨hRC, hCS, hAO, hRO⟩, hr, hCP, hCs, hCm, hNR⟩
  obtain ⟨i0, g, Y⟩ := X.ctx
  obtain ⟨hgood, hinc, hnext, hfree⟩ := X.arc_facts
  obtain ⟨hras1, -⟩ := DownMath.regArcs_facts hQ hok hperm hsort X.hK X.hregs hr
  have hras : ∀ t, t < ((buildNF P.sheared.interiorModel P.sheared L E).region (c.nreg 217001)).arcs.length →
      ((buildNF P.sheared.interiorModel P.sheared L E).region (c.nreg 217001)).arcs.getD t 0 <
        (buildNF P.sheared.interiorModel P.sheared L E).arcs.length := by grind
  -- memory
  obtain ⟨b1, -, b3, b4, b5, -⟩ := Restore.nf_bounds hNW
  obtain ⟨c1, c2, -⟩ := Restore.nf_bounds hNRW
  unfold xKappa at hroom
  have hA0W : c.nreg ALLOC ≤ W := by omega
  have hK := hNRW.holds.1
  -- the model descriptor is a chain descriptor
  have hCD := hCDa.holds
  obtain ⟨hlen64, hwfP, -⟩ := auto (hMDwf.2 (by
      rcases hMDa.holds with ⟨h0, -⟩ | ⟨-, -, hI⟩
      · omega
      · exact absurd hI (Restore.chainModel_ne_interior C _))).2
  have hwf : HostWF P.sheared.n (regHost (decide (c.nreg 217002 = 1)) P.sheared.n
      (buildNF P.sheared.interiorModel P.sheared L E) (c.nreg 217001)) := by
    grind
  have hmp : C.m + 1 = ((regHost (decide (c.nreg 217002 = 1)) P.sheared.n
      (buildNF P.sheared.interiorModel P.sheared L E) (c.nreg 217001)).pts P.sheared.n).length := by
    rw [hCm, hCP]; simp [Host.poly, Polygon.n]
  have hptsle := Host.pts_length_le hwf
  have hptsle' : (regHost (decide (c.nreg 217002 = 1)) P.sheared.n
      (buildNF P.sheared.interiorModel P.sheared L E) (c.nreg 217001)).length * P.sheared.n ≤
      64 * P.sheared.n := Nat.mul_le_mul_right _ hlen64
  -- the region has an arc
  have hnRA1 : 1 ≤ ((buildNF P.sheared.interiorModel P.sheared L E).region (c.nreg 217001)).arcs.length := by
    grind [ga_regHost_nil]
  have hnRA32 := regHost_length_ge (decide (c.nreg 217002 = 1)) P.sheared.n
    (buildNF P.sheared.interiorModel P.sheared L E) (c.nreg 217001)
  have hreg4 := b4 _ hr
  have hRA := b5 _ hr _ (show ((buildNF P.sheared.interiorModel P.sheared L E).region
    (c.nreg 217001)).arcs.length - 1 < _ by omega)
  have hA1 : 1 ≤ (buildNF P.sheared.interiorModel P.sheared L E).arcs.length := by
    grind
  have hAB := b3 _ (show (buildNF P.sheared.interiorModel P.sheared L E).arcs.length - 1 < _ by omega)
  refine ⟨⟨hG, hli, hdh, by omega, by omega, rfl, by show _ + 5 * NR.chords.length ≤ W; omega,
    hHost, hwf, hlen64, hHB, C.one_le, hmp, C.topIdx_le, ?_, ?_, ?_, rfl,
    hgood, hinc, hnext, hfree, ?_, ?_, hras, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl⟩, ?_⟩
  · -- the chord records of `N_R`
    intro mm hmm i hi
    have h := ((hNRW mm hmm).2.2.2.2.2.1 i hi)
    grind [xvOf]
  · intro i hi; exact c2 i hi
  · intro i hi
    obtain ⟨A, B, -, -, hh, -, hl, hrr, -⟩ := Y.chord_data hi
    have h1 := hl.1
    have h2 := hrr.1
    rw [C.sideWalk_n] at h1 h2
    exact ⟨by omega, by show _ ≤ 2 * C.m + 6; omega, by show _ ≤ 2 * C.m + 6; omega⟩
  · -- the arc records of `N`
    intro mm hmm j hj
    have h := ((hNW mm hmm).2.2.2.2.2.2.1 j hj)
    grind [xvOf]
  · -- the arc list of the region
    intro mm hmm t ht
    have h := ((hNW mm hmm).2.2.2.2.2.2.2.1 _ hr).2.2.2.1 t ht
    rw [auto hmm (c.nreg 217000 + 5), auto hmm (c.nreg 217000 + 7),
      auto hmm (c.nmem (c.nreg 217000 + 5) + 5 * c.nreg 217001 + 1)] at h
    exact h
  · grind [xvOf]
  · grind [xvOf]
  · grind [xvOf]
  · grind [xvOf]
  · -- the kept chords
    intro i hi hk
    obtain ⟨-, -, -, hpl, hpr, ⟨j1, hj1, ho1⟩, ⟨j2, hj2, ho2⟩⟩ := Y.kept_pos hi ((Y.kept_iff hi).1 hk)
    have hgp : ∀ p, P.sheared.interiorModel.ProperPos P.sheared P.sheared.n
        (xPos P.sheared.n (regHost (decide (c.nreg 217002 = 1)) P.sheared.n
          (buildNF P.sheared.interiorModel P.sheared L E) (c.nreg 217001)) (decide (c.nreg 217002 = 1))
          C.m C.topIdx C.sideBeta (NR.chord i).h p) →
        GoodPos P.sheared (xPos P.sheared.n (regHost (decide (c.nreg 217002 = 1)) P.sheared.n
          (buildNF P.sheared.interiorModel P.sheared L E) (c.nreg 217001)) (decide (c.nreg 217002 = 1))
          C.m C.topIdx C.sideBeta (NR.chord i).h p) := fun p hp => by
      refine ⟨hp, by simp [xPos], ?_⟩
      refine pEdge_lt _ (hpt_lt hwf (by omega) ?_)
      have := tK_le C.sideBeta C.one_le (T := C.topIdx) p
      omega
    exact ⟨hgp _ hpl, hgp _ hpr, auto ga_onArc hli hdh _ hgood hras (hgp _ hpl) hj1 ho1,
      auto ga_onArc hli hdh _ hgood hras (hgp _ hpr)⟩
  · -- the set-up facts
    refine ⟨hCD.2.2.2.1, hCD.2.2.2.2.1, hCD.2.2.2.2.2, (hHost.holds).1, hK, hNW.holds.2.1,
      ((hNW.holds.2.2.2.2.2.2.2.1 _ hr).1), by omega, by have := hMDwf.1; omega, ?_, by omega,
      by omega, by omega, by omega, by grind [xvOf], by omega⟩
    omega
