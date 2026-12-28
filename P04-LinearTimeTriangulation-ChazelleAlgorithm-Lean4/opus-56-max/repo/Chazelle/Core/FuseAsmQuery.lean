module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepLocal
public import Chazelle.Core.GranNF
public import Chazelle.Core.SpecMerge
public import Chazelle.Core.SweepQuery
public import Chazelle.Core.SweepDetect2

/-!
# WP-F fusion assembly, part 1: the chord-end queries

The fusion asks the sweep, for every chord record `(h, lp, rp)` of the normal form of side `i`,
the queries `(lp, h + 1, 1)` (the left end, direction `+1`) and `(rp, h + 1, 0)` (the right end,
direction `-1`).  They are valid sweep queries (`QueryOK`) and their points are the ends of the
chord (`queryOK_ends`): the record is attached (its ends are proper positions whose left sectors
the chord enters) and admissible (`augChords`: at a height `≤` the top of the chain).
-/

namespace Chazelle.Core.FuseAsm

@[expose] public section

open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt hseg)
open Chazelle.Merge (lend rend lend_hseg rend_hseg hseg_inj)

variable {x z : Point} {σ t : ℝ}

/-- **The chord-end queries.** -/
theorem queryOK_ends (J : Merge.Junction) (Q : Polygon) (i : ℕ) (r : CRec)
    (hA : r.Attached (J.sideChain i).model Q)
    (hadm : r.toSet (J.sideChain i).model Q ∈ (J.sideChain i).model.Adm)
    (hh : r.h < Q.n) :
    QueryOK J Q i (r.lp, r.h + 1, 1) ∧ QueryOK J Q i (r.rp, r.h + 1, 0) ∧
      (J.sideChain i).model.pos Q r.lpos = lend (r.toSet (J.sideChain i).model Q) ∧
      (J.sideChain i).model.pos Q r.rpos = rend (r.toSet (J.sideChain i).model Q) := by
  set C := J.sideChain i
  set M := C.model
  obtain ⟨y, a, b, hIH, hytop, hc⟩ := hadm
  have hab := hIH.lt
  obtain ⟨⟨hpl, htl0, htl1, hml, rl, hrl, hsl⟩, ⟨hpr, htr0, htr1, hmr, rr, hrr, hsr⟩⟩ := hA
  have el : M.pos Q r.lpos = M.W.sidePt r.lp (M.param Q r.lpos) := rfl
  have er : M.pos Q r.rpos = M.W.sidePt r.rp (M.param Q r.rpos) := rfl
  rw [← el] at hml hsl
  rw [← er] at hmr hsr
  have hml' := hml
  obtain ⟨-, -, hlr⟩ := hml'
  obtain ⟨-, ha⟩ := hseg_inj hlr (rfl.symm.trans hc)
  -- the end points
  have pl : M.pos Q r.lpos = (a, y) := by
    grind [hseg]
  have pr : M.pos Q r.rpos = (b, y) := by
    grind [hseg]
  have hL : lend (r.toSet M Q) = (a, y) := by rw [hc, lend_hseg hab.le]
  have hR : rend (r.toSet M Q) = (b, y) := by rw [hc, rend_hseg hab.le]
  -- the sectors
  have secL : sideLeft M.W r.lp (M.param Q r.lpos) (rayPt (M.pos Q r.lpos) 1 1) := by
    set s := min (rl / 2) ((b - a) / 2)
    have hs : 0 < s := by grind
    have h := auto hsl _ (show rayPt (M.pos Q r.lpos) 1 s ∈ r.toSet M Q by
        grind [hseg]) _ (by
        rw [Prod.dist_eq]; simp [rayPt, abs_of_pos hs]
        grind)
    exact (Sweep.sideLeft_rayPt_iff _ _ _ 1 hs one_pos).1 h
  have secR : sideLeft M.W r.rp (M.param Q r.rpos) (rayPt (M.pos Q r.rpos) (-1) 1) := by
    set s := min (rr / 2) ((b - a) / 2)
    have hs : 0 < s := by grind
    have h := auto hsr _ (show rayPt (M.pos Q r.rpos) (-1) s ∈ r.toSet M Q by
        grind [hseg]) _ (by
        rw [Prod.dist_eq]; simp [rayPt, abs_of_pos hs]
        grind)
    exact (Sweep.sideLeft_rayPt_iff _ _ _ (-1) hs one_pos).1 h
  refine ⟨⟨hpl, by grind, by grind, htl0, htl1, ?_, ?_⟩,
    ⟨hpr, by grind, by grind, htr0, htr1, ?_, ?_⟩,
    by grind⟩
  all_goals grind [CRec.rpos, dirOf, CRec.lpos]

/-- **Equal chords have equal records** (for attached records of a model with the walk axioms and
a height polygon with distinct vertex heights): the heights fix `h`, the ends fix the points of
the positions, and an admissible chord is attached at most once at each of its points
(`WalkAx.attach_unique`).  So removing duplicate triples removes duplicate chords. -/
theorem rec_eq_of_toSet {M : Model} (hM : WalkAx M) {Q : Polygon} (hQ : Q.DistinctHeights)
    {r r' : CRec} (hA : r.Attached M Q) (hA' : r'.Attached M Q) (hadm : r.toSet M Q ∈ M.Adm)
    (hh : r.h < Q.n) (hh' : r'.h < Q.n) (he : r.toSet M Q = r'.toSet M Q) :
    r.h = r'.h ∧ r.lp = r'.lp ∧ r.rp = r'.rp := by
  obtain ⟨hy, hl⟩ := hseg_inj (by
      obtain ⟨⟨-, -, -, hml, -⟩, -⟩ := hA
      exact hml.2.1.trans hml.2.2) he
  have el : ∀ (s : CRec), M.pos Q s.lpos = M.W.sidePt s.lp (M.param Q s.lpos) := fun _ => rfl
  have er : ∀ (s : CRec), M.pos Q s.rpos = M.W.sidePt s.rp (M.param Q s.rpos) := fun _ => rfl
  have pyl : (M.pos Q r.lpos).2 = (Q.vtx r.h).2 := by exact hA.1.2.2.2.1.1
  have pyl' : (M.pos Q r'.lpos).2 = (Q.vtx r'.h).2 := by exact hA'.1.2.2.2.1.1
  have pyr : (M.pos Q r.rpos).2 = (Q.vtx r.h).2 := by exact hA.2.2.2.2.1.1
  have pyr' : (M.pos Q r'.rpos).2 = (Q.vtx r'.h).2 := by exact hA'.2.2.2.2.1.1
  exact ⟨by
      by_contra hne'; exact hQ _ _ hh hh' hne' hy, (auto hM.attach_unique hadm hA.1 (he ▸ hA'.1)).1, (auto hM.attach_unique hadm hA.2 (he ▸ hA'.2)).1⟩

section
variable (J : Merge.Junction) (i : ℕ)

/-- The side chains share the ambient polygon of the junction. -/
theorem sideChain_P : (J.sideChain i).P = J.P := by
  unfold Merge.Junction.sideChain; split_ifs <;> rfl

/-- The domain of `C` at heights `≤ top(Cᵢ)` lies in the domain of `Cᵢ`. -/
theorem dom_side (hx : x ∈ J.whole.dom)
    (hx2 : x.2 ≤ (J.sideChain i).top.2) : x ∈ (J.sideChain i).dom := by
  unfold Merge.Junction.sideChain at hx2 ⊢
  split_ifs at hx2 ⊢
  · exact Sweep.dom_left J hx hx2
  · exact Sweep.dom_right J hx hx2

end

theorem lerp_rayPt (z : Point) (σ T s : ℝ) :
    Geometry.lerp z (rayPt z σ T) s = rayPt z σ (s * T) := by
  grind

/-- **A free direction at a point of `Cᵢ` has a departure position** in the walk of `Cᵢ`
(`arrivalPos` finds it): some position at the point has the direction in its left sector. -/
theorem arrival_of_free (J : Merge.Junction) (hP : J.P.Simple) (i : ℕ)
    (hσ : σ = 1 ∨ σ = -1) (hz : z ∈ (J.sideChain i).set) (hz2 : z.2 ≤ (J.sideChain i).top.2)
    (hf : J.whole.FreeAt z σ) :
    ∃ p t, Sweep.Arrival (J.sideChain i).model.W z (-σ) p t := by
  set C := J.sideChain i
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hf
  have hu0 : 0 < u := hu
  set T := u / 2
  obtain ⟨p, t, hp, ht0, ht1, hpt, hl⟩ :=
    auto C.sideSees_chordEnd (by grind [sideChain_P]) C.sideBeta (show z ≠ rayPt z σ T by
      grind) _ (by
      intro s hs
      rw [lerp_rayPt]
      have hm : rayPt z σ (s * T) ∈ J.whole.dom := hsub ⟨mul_pos hs.1 (by positivity), by
        have := hs.2; rw [show T = u / 2 from rfl]; nlinarith⟩
      grind [dom_side]) (Or.inl hz)
  have_hpt
  have := (Sweep.sideLeft_rayPt_iff _ p t σ (by positivity) one_pos).1 (show sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ T) by
      grind)
  grind

/-! ## Queries at points found by `arrivalPos` -/

/-- **A query from a departure position**: a position with the direction `dirOf ρ` in its left
sector (`Sweep.Arrival` for `-dirOf ρ`, as `arrivalPos` reports it), written with the height code
`h + 1` of the point, is a valid sweep query at that point. -/
theorem queryOK_of_arrival (J : Merge.Junction) (Q : Polygon) (i : ℕ) {p h ρ : ℕ}
 (hA : Sweep.Arrival (J.sideChain i).model.W z (-dirOf ρ) p t)
    (hpar : (J.sideChain i).model.param Q ⟨p, h + 1⟩ = t) (hh : h + 1 ≤ Q.n)
    (hz2 : z.2 ≤ (J.sideChain i).top.2) :
    QueryOK J Q i (p, h + 1, ρ) ∧ (J.sideChain i).model.pos Q ⟨p, h + 1⟩ = z := by
  obtain ⟨hp⟩ := hA
  have hpos : (J.sideChain i).model.pos Q ⟨p, h + 1⟩ = z := by
    rw [Gran.pos_eq_sidePt]; grind
  grind [QueryOK]
