module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBFam
public import Chazelle.Core.DownPhaseDrvDScan

/-!
# Down-phase base (D9): the ends of a new chord on the arcs of its region

For `K > 0` the base locates both ends of every new chord on the closed arcs of its region (the
buckets of the splice, through the arc scan `DrvD.scanS` of the restoration rounds), and finds
the far end by a scan over the walk edges of the arcs of the region.

* `ends_on_arcs`: both ends of an emitted record lie on closed arcs of the region
  (`Restore.attach_closedArc`, the arc records `ArcsOK`);
* `scan_hex`: the arc scan finds a match (`DrvD.match_of_closedArc`);
* `arcCnt`: the walk edges `s.edge, …, e.edge` of an arc (cyclically); `last_arc_edges`: the last
  (wrapping) arc of `buildNF` starts and ends on distinct walk edges; **`closedArc_range`**: a
  position on a closed arc lies on one of its walk edges.
-/

namespace Chazelle.Core.DrvB

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open Chazelle.Visibility (DirInterior chordEnd chordSet chords OpenEdgePt)
open DrvR (ivB qE walkItems regHost)
open BuildNF (wposOf)

variable {r m w j p : ℕ} {x : ℕ × ℕ × ℕ} {y : WPos}

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {li : Bool}

/-! ## The ends of a new chord -/

section
variable (B : BaseCtx Q L E reg li) (hr : r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions)
  (hx : x ∈ regList li Q (regPts li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r))
  (hy : y = (recOf x).lpos ∨ y = (recOf x).rpos)
include B hr hx hy

/-- **Both ends of an emitted record lie on closed arcs of its region.** -/
theorem ends_on_arcs :
    ∃ j ∈ ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs,
      j < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length ∧
      Restore.ClosedArc (Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s)
        (Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e)
        (Q.interiorModel.key Q y) := by
  set N := BuildNF.buildNF Q.interiorModel Q L E with hN
  obtain_hR_2
  obtain ⟨hcQ, hcS, hcR, hatt, -⟩ := auto regList_sound B.hQ B.hdh B.hli B.fam
  obtain ⟨a, b, harc, hcl⟩ := Restore.attach_closedArc (walkAx_interiorModel B.hQ) B.fam.2.1 B.fam.1 ⟨_, (DownMath.chordPos_attach (DownMath.isNF_build B.hQ B.hL B.hperm B.hsort) (show 0 < N.nChords by rw [DownMath.nChords_build B.hQ B.hL B.hperm B.hsort]; exact B.hK)
        (Or.inl rfl)).1⟩
    (B.hregs.1.1 r hr) (chords_family B.hQ hcQ) hcS hcR (show Q.interiorModel.W.SideAttach ((recOf x).toSet Q.interiorModel Q) y.edge
      (Q.interiorModel.param Q y) by
      rcases hy with rfl | rfl
      · exact hatt.1
      · exact hatt.2)
  obtain ⟨j, hj, hjr⟩ := B.hregs.2.2.1.2.2.1 r hr a b harc
  refine ⟨j, auto (B.hregs.2.2.1.2.2.2 r hr j).2, hj, ?_⟩
  grind [Model.key]

/-- **The arc scan of an end of an emitted record finds a match.** -/
theorem scan_hex :
    ∃ j ∈ ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs,
      DrvD.matchB (BuildNF.buildNF Q.interiorModel Q L E).arcs.length j
        (DrvD.tA Q.interiorModel Q (BuildNF.buildNF Q.interiorModel Q L E) y j)
        (DrvD.tB Q.interiorModel Q (BuildNF.buildNF Q.interiorModel Q L E) y j) = true := by
  obtain ⟨j, hjm, hj, hcl⟩ := auto ends_on_arcs
  exact ⟨j, hjm, auto DrvD.match_of_closedArc B.hK (by rw [B.hperm.length_eq, List.length_range]; have := B.hK; omega)⟩

end

/-! ## The walk edges of an arc -/

/-- The number of walk edges `s.edge, s.edge + 1, …, e.edge` (cyclically) of an arc. -/
def arcCnt (n : ℕ) (a : ARec) : ℕ := (a.e.edge + n - a.s.edge) % n + 1

/-- The event positions of a valid list are on walk edges, with parameters in `[0, 1)`. -/
theorem evPos_ok (B : BaseCtx Q L E reg li) (hm : m < E.length) :
    (wposOf L (E.getD m 0)).edge < Q.n ∧ 0 ≤ Q.interiorModel.param Q (wposOf L (E.getD m 0)) ∧
      Q.interiorModel.param Q (wposOf L (E.getD m 0)) < 1 := by
  obtain ⟨hp, h0, h1, -⟩ := BuildNF.attach_wposOf B.hL (show E.getD m 0 < 2 * L.length by simpa using B.hperm.mem_iff.1 (by
                                                  grind))
  rw [show Q.interiorModel.W.n = Q.n from DownMath.walk_n Q] at hp
  grind

/-- The key of a position on a walk edge determines its edge. -/
theorem edge_of_key {M : Model} {Q : Polygon} {x : WPos} (h0 : 0 ≤ M.param Q x)
    (h1 : M.param Q x < 1) (hk : w ≤ M.key Q x) (hk' : M.key Q x < w + 1) :
    x.edge = w := by
  unfold Model.key at hk hk'
  have a' : x.edge < w + 1 := by exact_mod_cast (show (x.edge : ℝ) < w + 1 by linarith)
  have b' : w < x.edge + 1 := by exact_mod_cast (show (w : ℝ) < x.edge + 1 by linarith)
  omega

/-- **The last arc of `buildNF` starts and ends on distinct walk edges** (otherwise every event,
in particular both ends of the first chord, would lie on one walk edge). -/
theorem last_arc_edges (B : BaseCtx Q L E reg li) :
    ((BuildNF.buildNF Q.interiorModel Q L E).arc
        ((BuildNF.buildNF Q.interiorModel Q L E).arcs.length - 1)).s.edge ≠
      ((BuildNF.buildNF Q.interiorModel Q L E).arc
        ((BuildNF.buildNF Q.interiorModel Q L E).arcs.length - 1)).e.edge := by
  set I := Q.interiorModel with hI
  have_hE
  obtain ⟨hA0, hlast⟩ := DrvD.gs_last (M := I) (Q := Q) (L := L) hE
  rw [DrvD.arcs_length (M := I) (Q := Q) (E := E) B.hK]
  set j := (I.gapStarts Q L E).length - 1 with hj
  have hs := auto DrvD.arc_s (M := I) (Q := Q) (E := E) B.hK (j := j)
  have he := auto DrvD.arc_e (M := I) (Q := Q) (E := E) B.hK (j := j)
  rw [hlast, Nat.sub_add_cancel hE, Nat.mod_self] at he
  rw [hlast] at hs
  rw [hs, he]
  intro hedge
  set w := (wposOf L (E.getD (E.length - 1) 0)).edge with hw
  obtain ⟨-, p00, p01⟩ := evPos_ok B hE
  obtain ⟨-, pl0, pl1⟩ := evPos_ok B (show E.length - 1 < E.length by omega)
  -- every event is on walk edge `w`
  have hall : ∀ m, m < E.length → (wposOf L (E.getD m 0)).edge = w := by
    intro m hm
    obtain ⟨-, q0, q1⟩ := evPos_ok B hm
    have k1 := DrvD.kE_mono B.hsort (Nat.zero_le m) hm
    have k2 := auto DrvD.kE_mono B.hsort (show m ≤ E.length - 1 by omega)
    unfold DrvD.kE at k1 k2
    refine edge_of_key q0 q1 ?_ ?_
    · have : w ≤ I.key Q (wposOf L (E.getD 0 0)) := by
        unfold Model.key; rw [← hedge]; linarith
      linarith
    · have : I.key Q (wposOf L (E.getD (E.length - 1) 0)) < w + 1 := by
        unfold Model.key; linarith
      linarith
  -- the two ends of chord `0`
  have h0 : 0 ∈ E := B.hperm.mem_iff.2 (List.mem_range.2 (by have := B.hK; omega))
  have h1 : 1 ∈ E := B.hperm.mem_iff.2 (List.mem_range.2 (by have := B.hK; omega))
  obtain ⟨m0, hm0, e0⟩ := List.mem_iff_getElem.1 h0
  obtain ⟨m1, hm1, e1⟩ := List.mem_iff_getElem.1 h1
  have w0 := hall m0 hm0
  have w1 := hall m1 hm1
  rw [show E.getD m0 0 = 0 by
      grind] at w0
  rw [show E.getD m1 0 = 1 by
      grind] at w1
  rwd [BuildNF.wposOf_even] at w0
  rwd [BuildNF.wposOf_odd] at w1
  have hlt := BuildNF.pos_lt' (walkAx_interiorModel B.hQ) B.hL B.hK
  grind [CRec.rpos, CRec.lpos]

set_option hygiene false

local macro "have_h1_6" : tactic => `(tactic| (
    have h1 : s.edge ≤ p := by
      have : (s.edge : ℝ) < p + 1 := by linarith
      have : s.edge < p + 1 := by exact_mod_cast this
      omega))

local macro "have_h2" : tactic => `(tactic| (
    have h2 : p ≤ e.edge := by
      have : (p : ℝ) < e.edge + 1 := by linarith
      have : p < e.edge + 1 := by exact_mod_cast this
      omega))

/-- **A position on a closed arc lies on one of the walk edges of the arc.** -/
theorem closedArc_range (B : BaseCtx Q L E reg li)
    (hj : j < (BuildNF.buildNF Q.interiorModel Q L E).arcs.length) {t : ℝ} (hp : p < Q.n)
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hc : Restore.ClosedArc (Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s)
      (Q.interiorModel.key Q ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e) (p + t)) :
    ∃ u, u < arcCnt Q.n ((BuildNF.buildNF Q.interiorModel Q L E).arc j) ∧
      (((BuildNF.buildNF Q.interiorModel Q L E).arc j).s.edge + u) % Q.n = p := by
  set I := Q.interiorModel with hI
  set N := BuildNF.buildNF I Q L E with hN
  have_hE
  have hA := DrvD.arcs_length (M := I) (Q := Q) (E := E) B.hK
  rw [hN, hA] at hj
  obtain ⟨sn, s0, s1⟩ := evPos_ok B (DrvD.gs_lt_len hj)
  obtain ⟨en, e0, e1⟩ := evPos_ok B (Nat.mod_lt (DrvD.gs I Q L E j + 1) hE)
  rw [← DrvD.arc_s B.hK hj] at sn s0 s1
  rw [← DrvD.arc_e B.hK hj] at en e0 e1
  set s := (N.arc j).s with hsd
  set e := (N.arc j).e with hed
  have ks : I.key Q s = s.edge + I.param Q s := rfl
  have ke : I.key Q e = e.edge + I.param Q e := rfl
  unfold arcCnt
  rw [← hsd, ← hed]
  by_cases hlt : j + 1 < (I.gapStarts Q L E).length
  · -- an arc that does not wrap
    have hk := DrvD.key_s_lt_e B.hK hE hlt
    rw [← hN, ← hsd, ← hed] at hk
    have hin : I.key Q s ≤ p + t ∧ p + t ≤ I.key Q e := by
      grind [sideInArc, Restore.ClosedArc]
    have_h1_6
    have_h2
    refine ⟨p - s.edge, ?_, ?_⟩
    · rw [show e.edge + Q.n - s.edge = (e.edge - s.edge) + Q.n by omega, Nat.add_mod_right,
        auto Nat.mod_eq_of_lt]
      omega
    · rw [show s.edge + (p - s.edge) = p by omega, Nat.mod_eq_of_lt hp]
  · -- the last arc wraps
    have hjl : j = (I.gapStarts Q L E).length - 1 := by omega
    have hks := DrvD.key_s_last (M := I) (Q := Q) B.hK hE
    have hke := DrvD.key_e_last (M := I) (Q := Q) B.hK hE
    rw [← hN, ← hjl, ← hsd] at hks
    rw [← hN, ← hjl, ← hed] at hke
    have hge : I.key Q e ≤ I.key Q s := by
      rw [hks, hke]; exact auto DrvD.kE_mono B.hsort (Nat.zero_le _)
    have hne := last_arc_edges B
    rw [← hN, hA, ← hjl, ← hsd, ← hed] at hne
    have_hse
    have hor : I.key Q s ≤ p + t ∨ p + t ≤ I.key Q e := by
      grind [sideInArc, Restore.ClosedArc]
    rw [auto Nat.mod_eq_of_lt]
    rcases hor with h | h
    · have_h1_6
      refine ⟨p - s.edge, by omega, ?_⟩
      rw [show s.edge + (p - s.edge) = p by omega, Nat.mod_eq_of_lt hp]
    · have_h2
      refine ⟨p + Q.n - s.edge, by omega, ?_⟩
      rw [show s.edge + (p + Q.n - s.edge) = p + Q.n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hp]
