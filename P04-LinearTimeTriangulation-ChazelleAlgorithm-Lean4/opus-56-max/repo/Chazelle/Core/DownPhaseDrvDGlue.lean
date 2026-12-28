module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvDScan
public import Chazelle.Core.DownPhaseDrvDRMath
public import Chazelle.Core.RestoreRegArc
public import Chazelle.Core.GranNFBounds
public import Chazelle.Core.NFLocateSpec

/-!
# Down-phase restoration rounds (D8), part 6: the scan of a new chord end is well posed

For the normal form `N = BuildNF.buildNF M Q L E` in memory and a chord `t` found for region `r`
(`Restore.FoundOK`):

* `scanGood_of`: the scan data (`ScanGood`) of an end `x` of `t` in region `r`, read from the
  normal-form layout (`NFAt`): the arc list of `r` and the arc records, below the bound;
* `hex_of`: some arc of `r` matches each end of `t` (`exists_closedArc`, `match_of_closedArc`);
* `endPos_*`: the ends of `t` as scan inputs.
-/

namespace Chazelle.Core.DrvD

open BuildNF (wposOf)

@[expose] public section

variable {m : ℕ → ℕ} {B E' r s W H MD : ℕ} {N : NF} {t : ℕ × ℕ × ℕ} {reg : ℕ → Set Point}

variable {M : Model} {P : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-- The arc list of a region lies below the bound of a robust normal form. -/
theorem arcList_lt (h : NFWithin m B E' N)
    (hr : r < N.nRegions) {t : ℕ} (ht : t < (N.region r).arcs.length) :
    m (B + 7) + m (m (B + 5) + 5 * r + 1) + t < E' := by
  have hB := (Gran.nf_areas h).1
  exact Gran.robust_addr3
    (v := (N.region r).arcs.getD t 0) (by
      have := (Gran.nf_areas h).2.2.1 r hr; omega) fun m' hm' => by
      have := ((h m' hm').2.2.2.2.2.2.2.1 r hr).2.2.2.1 t ht
      grind

/-- The ends of a found chord are proper positions of the walk at a vertex height. -/
theorem endPos_props
    (hf : Restore.FoundOK M P.sheared N reg r t) (hs : s < 2) :
    (endPos t s).edge < M.W.n ∧ 1 ≤ (endPos t s).hgt ∧ M.ProperPos P.sheared P.n (endPos t s) ∧
      M.W.SideAttach ((recOf t).toSet M P.sheared) (endPos t s).edge
        (M.param P.sheared (endPos t s)) := by
  have_hQn
  have hA : M.W.SideAttach ((recOf t).toSet M P.sheared) (endPos t s).edge
      (M.param P.sheared (endPos t s)) := by
    rcases_s
    · exact hf.1.1
    · exact hf.1.2
  have hh : (endPos t s).hgt = t.1 + 1 := by grind [endPos]
  obtain ⟨he, h0, h1, -⟩ := id hA
  refine ⟨he, by omega, ⟨h0, h1, ?_⟩, hA⟩
  have := hf.2.1
  omega

set_option hygiene false

local macro "refine_chord_2" : tactic => `(tactic| (
    refine ⟨(N.chord 0).toSet M P.sheared, N.chord 0, ?_, rfl⟩
    unfold NF.chord
    have h0 : 0 < N.chords.length := by simp [hN, BuildNF.buildNF]; omega))

/-- **The scan data of an end of a chord of region `r`.** -/
theorem scanGood_of (hGM : M.GoodModel) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hok : M.ChordTriplesOK P.sheared L) (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (M.codeLe P.sheared L)) (hK : 0 < L.length)
    (hregs : M.NFRegs P.sheared (BuildNF.buildNF M P.sheared L E) reg)
    (hNW : NFWithin m H B (BuildNF.buildNF M P.sheared L E)) (hBW : B ≤ W)
    (hwf : ModelDescWF P B m MD) (hMD : ModelDescAt m MD P.sheared M)
    (hr : r < L.length + 1) {x : WPos} (hxe : x.edge < M.W.n) (hx1 : 1 ≤ x.hgt)
    (hxp : M.ProperPos P.sheared P.n x) :
    ScanGood P W M (BuildNF.buildNF M P.sheared L E) r x m MD (m (H + 4))
      (m (H + 7) + m (m (H + 5) + 5 * r + 1)) := by
  obtain ⟨hNF, -⟩ := auto BuildNF.isNF_goodModel
  set N := BuildNF.buildNF M P.sheared L E with hN
  have hR : N.nRegions = L.length + 1 := by simp [hN, NF.nRegions, BuildNF.buildNF]
  have hr' : r < N.nRegions := by omega
  obtain ⟨hnA, -⟩ := Restore.region_arc (walkAx_of_goodModel hGM) hNF hregs (by
      refine_chord_2
      grind) hr'
  obtain ⟨hDW, hCW⟩ := auto NFLoc.locChainWF_of
  have hA : 0 < N.arcs.length := lt_of_le_of_lt (Nat.zero_le _) ((hregs.2.2.1.2.2.2 r hr' _).1 (show (N.region r).arcs.getD 0 0 ∈ (N.region r).arcs by
        grind)).1
  refine ⟨hG, hWh, hDW, hCW, hMD, hxe, hx1, hxp, ?_, ?_, fun t ht => ?_, fun j hj => ?_⟩
  · have := auto arcList_lt hNW hr' (t := (N.region r).arcs.length - 1)
    omega
  · have := auto (Gran.nf_areas hNW).2.2.2.2.1 (N.arcs.length - 1)
    omega
  · have := (hNW.nfAt.2.2.2.2.2.2.2.1 r hr').2.2.2.1 t ht
    omega
  · have hjA := ((hregs.2.2.1.2.2.2 r hr' j).1 hj).1
    obtain ⟨-, a1⟩ := hNW.nfAt.2.2.2.2.2.2.1 j hjA
    obtain ⟨-, -, -, -, -, -, -, hpp⟩ := hNF.2.2.2
    obtain ⟨hps, hpe⟩ := hpp j hjA
    rw [show P.sheared.n = P.n from shear_n _ _] at hps hpe
    have hA' := arcs_length (M := M) (Q := P.sheared) (E := E) hK
    have he := arc_e hK (show j < (M.gapStarts P.sheared L E).length by grind)
    refine ⟨hjA, ?_, ?_, ?_, ?_, hps, hpe, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · rw [he, BuildRam.wposOf_hgt]; omega
    · rw [he]; exact BuildRam.edge_lt hok (by
                   have hmem : E.getD ((gs M P.sheared L E j + 1) % E.length) 0 ∈ E := by
                     grind
                   grind)

/-- **Some arc of region `r` matches each end of a chord found for `r`.** -/
theorem hex_of (hGM : M.GoodModel) (hok : M.ChordTriplesOK P.sheared L)
    (hperm : E.Perm (List.range (2 * L.length))) (hsort : E.Pairwise (M.codeLe P.sheared L))
    (hK : 0 < L.length)
    (hregs : M.NFRegs P.sheared (BuildNF.buildNF M P.sheared L E) reg)
    (hr : r < (BuildNF.buildNF M P.sheared L E).nRegions)
    (hf : Restore.FoundOK M P.sheared (BuildNF.buildNF M P.sheared L E) reg r t) (hs : s < 2) :
    ∃ j ∈ ((BuildNF.buildNF M P.sheared L E).region r).arcs,
      matchB (BuildNF.buildNF M P.sheared L E).arcs.length j
        (tA M P.sheared (BuildNF.buildNF M P.sheared L E) (endPos t s) j)
        (tB M P.sheared (BuildNF.buildNF M P.sheared L E) (endPos t s) j) = true := by
  obtain ⟨hNF, -⟩ := auto BuildNF.isNF_goodModel
  set N := BuildNF.buildNF M P.sheared L E with hN
  have hElen : E.length = 2 * L.length := by rw [hperm.length_eq, List.length_range]
  obtain ⟨-, -, -, hA⟩ := auto endPos_props
  obtain ⟨j, hj, hjA, hcl⟩ := exists_closedArc (walkAx_of_goodModel hGM) hNF hregs (by
      refine_chord_2
      grind) hr hf.2.2.1 hf.2.2.2 hA
  refine ⟨j, hj, auto match_of_closedArc hK _ hjA hcl (by simp [tA]; rfl)
    (by simp [tB]; rfl)⟩
