module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseMathOrd
public import Chazelle.Core.DownPhaseDrvSplice
public import Chazelle.Core.NFBuildValid

/-!
# Down phase, math (H-R1): the region records of `buildNF` and the host keys

For `N = buildNF I Q L E` (interior model `I` of `Q`, valid sorted input) and a region
correspondence `reg` of `N` (`Restore.NFRegs`):

* the arcs of region `r` (`(N.region r).arcs`) are arcs of `reg r`, listed in increasing order of
  their start keys, and every arc of `reg r` is listed (`regArcs_isArc`, `regArcs_sorted`,
  `regArcs_complete`);
* the ends of the arcs are chord positions `lpos`/`rpos` of chord records (`arc_pos`);
* a chord position is an attachment of its chord, at the height of its height vertex
  (`chordPos_attach`); two chord positions with the same key are equal (`chordPos_eq`,
  distinct heights); `DrvR.atVtx` tests whether a chord position is at a walk vertex
  (`atVtx_iff`).
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open BuildNF (buildNF wposOf)

variable {i r j : ℕ}

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-- A **chord position** of `N`: an end (`lpos` or `rpos`) of one of its chord records. -/
def ChordPos (N : NF) (x : WPos) : Prop :=
  ∃ i, i < N.nChords ∧ (x = (N.chord i).lpos ∨ x = (N.chord i).rpos)

/-! ## Chord positions -/

section

variable {M : Model} {N : NF}

/-- **A chord position is an attachment of its chord**, at the height of its height vertex. -/
theorem chordPos_attach (hN : M.IsNF Q N) (hi : i < N.nChords) {x : WPos}
    (hx : x = (N.chord i).lpos ∨ x = (N.chord i).rpos) :
    (N.chord i).toSet M Q ∈ N.F M Q ∧
      M.W.SideAttach ((N.chord i).toSet M Q) x.edge (M.param Q x) ∧
      M.key Q x = x.edge + M.param Q x ∧ x.hgt = (N.chord i).h + 1 ∧ (N.chord i).h < Q.n ∧
      (M.W.sidePt x.edge (M.param Q x)).2 = (Q.vtx (N.chord i).h).2 := by
  obtain ⟨-, -, hatt, reg, -, -, -, -, -, hh, -⟩ := hN
  have hA : M.W.SideAttach ((N.chord i).toSet M Q) x.edge (M.param Q x) := by
    rcases hx with rfl | rfl
    · exact (hatt i hi).1
    · exact (hatt i hi).2
  refine ⟨⟨N.chord i, by
      unfold NF.chord; rw [auto List.getD_eq_getElem]; grind, rfl⟩, hA, rfl, by rcases hx with rfl | rfl <;> rfl, hh i hi, ?_⟩
  exact hA.2.2.2.1.1

end

/-! ## The region records of `buildNF` -/

section
variable (hQ : Q.Simple) (hL : Q.interiorModel.ChordTriplesOK Q L)
  (hperm : E.Perm (List.range (2 * L.length))) (hsort : E.Pairwise (Q.interiorModel.codeLe Q L))
include hQ hL hperm hsort

theorem isNF_build :
    Q.interiorModel.IsNF Q (buildNF Q.interiorModel Q L E) :=
  (BuildNF.isNF_goodModel (auto Or.inr) hL hperm hsort).1

theorem nChords_build :
    (buildNF Q.interiorModel Q L E).nChords = L.length := by
  grind [NF.nChords, buildNF]

end

/-- The arcs of region `r` of `buildNF` in record order. -/
theorem region_arcs_build (_hK : 0 < L.length) (hr : r < L.length + 1) :
    ((buildNF Q.interiorModel Q L E).region r).arcs =
      BuildNF.regArcs Q.interiorModel Q L E r := by
  grind [NF.region, buildNF]

/-- **The arcs of a region are listed in increasing record order.** -/
theorem region_arcs_sorted (hK : 0 < L.length) (hr : r < L.length + 1) :
    ((buildNF Q.interiorModel Q L E).region r).arcs.Pairwise (· < ·) := by
  rw [region_arcs_build hK hr]
  exact (List.pairwise_lt_range).filter _

/-- **The ends of an arc record are chord positions.** -/
theorem arc_pos (hQ : Q.Simple) (hL : Q.interiorModel.ChordTriplesOK Q L)
    (hperm : E.Perm (List.range (2 * L.length)))
    (hsort : E.Pairwise (Q.interiorModel.codeLe Q L)) (hK : 0 < L.length)
    (hj : j < (buildNF Q.interiorModel Q L E).arcs.length) :
    ChordPos (buildNF Q.interiorModel Q L E) ((buildNF Q.interiorModel Q L E).arc j).s ∧
      ChordPos (buildNF Q.interiorModel Q L E) ((buildNF Q.interiorModel Q L E).arc j).e := by
  set N := buildNF Q.interiorModel Q L E
  have harc := DownDrv.buildNF_arc hK ((show N.arcs.length = (Q.interiorModel.gapStarts Q L E).length by
        rw [DownDrv.buildNF_arcs hK, List.length_map]) ▸ hj)
  have hE : E.length = 2 * L.length := by rw [hperm.length_eq, List.length_range]
  set m := (Q.interiorModel.gapStarts Q L E).getD j 0 with hm
  have hpos : ∀ u, u < E.length → ChordPos N (wposOf L (E.getD u 0)) := by
    intro u hu
    have hc : E.getD u 0 < 2 * L.length := by
      exact auto List.mem_range.1
    refine ⟨E.getD u 0 / 2, (auto nChords_build) ▸ (by omega), ?_⟩
    rw [show N.chord (E.getD u 0 / 2) = BuildNF.chordRec Q.interiorModel Q L E
        (E.getD u 0 / 2) by
        show ((List.range L.length).map (BuildNF.chordRec Q.interiorModel Q L E)).getD _ _ = _
        grind]
    unfold wposOf
    split_ifs
    · left; rfl
    · right; rfl
  have he : N.arc j = _ := harc
  constructor
  · grind [Core.Model.gapStarts, BuildSort.kap, BuildNF.evs]
  · rw [show (N.arc j).e = wposOf L (E.getD ((m + 1) % E.length) 0) by grind]
    exact hpos _ (auto Nat.mod_lt)
