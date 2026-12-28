module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTKey
public import Chazelle.Core.RestoreCompleteInt

/-!
# WP-E, the candidate test on the RAM, part 5: the positions the test compares

The test compares keys of positions at heights of chords (the ends of exit chords, the ends of
the arcs of a region of a nonempty family, the candidate and its arrival position).  Such points
are strictly inside the height band of the box (`chord_height_lt`), so the positions are valid
inputs of `offCmp` (`PosOK`).

* `posOK_of_attach`: a position at which an admissible chord is attached.
* `chord_posOK`: the ends of the chord records of a normal form.
* `arc_posOK`: the ends of the arc records of a nonempty family.
* `endpoints_lt`: the left end of an attached record is left of its right end.
* `exit_block`: an attached record whose left (right) end is the candidate vertex contains ray
  points near it in direction `1` (`-1`): the completeness half of the exit scan.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc sideLeft sideKey_inj)
open Chazelle.Visibility (rayPt)
open Sweep

variable {c : Set Point} {Q : Polygon} {n i j p : ℕ} {M : Model} {r cr : CRec}

/-- The points of an admissible chord of a chain model are strictly inside the height band of
the box. -/
theorem chord_height_lt {C : Chain} (hP : C.P.Simple)
    (hc : c ∈ C.model.Adm) {z : Point} (hz : z ∈ c) : |z.2| < C.radius := by
  obtain ⟨y, a, b, hH, rfl⟩ := adm_hchord (auto Or.inl) hc
  have hy := hz.1
  have hm : (((a + b) / 2, y) : Point) ∈ C.model.D :=
    hH.open_mem _ (by linarith [hH.lt]) (by linarith [hH.lt])
  have := (C.dom_subset_box hm).2
  grind

/-- **A position at which an admissible chord is attached** is a valid input of `offCmp`. -/
theorem posOK_of_attach {C : Chain} (hP : C.P.Simple) {x : WPos}
 (hc : c ∈ C.model.Adm)
    (hA : C.model.W.SideAttach c x.edge (C.model.param Q x)) (hh : x.hgt ≤ n) :
    PosOK C Q n x :=
  posOK_of hA.1 ⟨hA.2.1, hA.2.2.1, hh⟩ (chord_height_lt hP hc hA.2.2.2.1)

variable {C : Chain} {P : Polygon} {N : NF}

theorem chord_mem_list (hi : i < N.nChords) : N.chord i ∈ N.chords := by
  unfold NF.chord
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  grind

section
variable (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
include hP hNF

/-- **The ends of the chord records** are valid inputs of `offCmp`. -/
theorem chord_posOK
    (hi : i < N.nChords) :
    PosOK C P.sheared P.n (N.chord i).lpos ∧ PosOK C P.sheared P.n (N.chord i).rpos := by
  obtain ⟨hFam, -, hat, reg, -, -, -, -, -, hh, -⟩ := hNF
  have_hQ_3
  have hhn : (N.chord i).h + 1 ≤ P.n := by grind
  exact ⟨posOK_of_attach hP (hFam.2.1 ⟨_, chord_mem_list hi, rfl⟩) (hat i hi).1 hhn, posOK_of_attach hP (hFam.2.1 ⟨_, chord_mem_list hi, rfl⟩) (hat i hi).2 hhn⟩

/-- **The ends of the arc records** of a nonempty family are valid inputs of `offCmp`. -/
theorem arc_posOK
    (hne : (N.F C.model P.sheared).Nonempty) (hj : j < N.arcs.length) :
    PosOK C P.sheared P.n (N.arc j).s ∧ PosOK C P.sheared P.n (N.arc j).e := by
  obtain_hFam
  have key : ∀ x : WPos, C.model.ProperPos P.sheared P.sheared.n x →
      C.model.IsCut (N.F C.model P.sheared) (C.model.key P.sheared x) →
      PosOK C P.sheared P.n x := by
    intro x hx hcut
    obtain ⟨c, hc, p, t, hA, hk⟩ := hcut
    obtain ⟨hpp, htt⟩ := sideKey_inj hx.1 hx.2.1 hA.2.1 hA.2.2.1 hk
    rw [← hpp, ← htt] at hA
    exact posOK_of_attach hP (hFam.2.1 hc) hA (by rw [← show P.sheared.n = P.n from shear_n _ _]; exact hx.2.2)
  grind

end

section
variable (hM : WalkAx M)
include hM

/-- **The left end of an attached admissible record is left of its right end.** -/
theorem endpoints_lt
    (hadm : r.toSet M Q ∈ M.Adm) (hr : r.Attached M Q) :
    (M.pos Q r.lpos).1 < (M.pos Q r.rpos).1 := by
  obtain_hA
  by_contra_hle
  grind

/-- **The exit scan is complete**: an attached admissible record whose left end is the walk vertex
`(p, 0)` contains ray points arbitrarily close to the vertex in direction `1`; one whose right end
is the vertex, in direction `-1`. -/
theorem exit_block
    (hadm : cr.toSet M Q ∈ M.Adm) (hat : cr.Attached M Q) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hend : (σ = 1 ∧ cr.lp = p ∧ M.param Q cr.lpos = 0) ∨
      (σ = -1 ∧ cr.rp = p ∧ M.param Q cr.rpos = 0))
    (hav : ∀ᶠ s in 𝓝[>] 0, rayPt (M.W.sidePt p 0) σ s ∉ cr.toSet M Q) : False := by
  have hlt := auto endpoints_lt
  have_epl
  rcases hend with ⟨rfl, hl, h0⟩ | ⟨rfl, hl, h0⟩
  · have hA := hat.1
    rw [hl, h0] at hA
    obtain ⟨d, -, hall, -⟩ := auto attached_opposite
    obtain ⟨s, hs0, -, hx⟩ := hall _ hat.2.2.2.2.1
    grind
  · have hA := hat.2
    rw [hl, h0] at hA
    obtain ⟨d, -, hall, -⟩ := auto attached_opposite
    obtain ⟨s, hs0, -, hx⟩ := hall _ hat.1.2.2.2.1
    grind
