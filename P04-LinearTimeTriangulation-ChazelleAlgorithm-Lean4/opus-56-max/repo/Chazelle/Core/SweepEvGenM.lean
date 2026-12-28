module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks
public import Chazelle.Core.SweepIoLHit5
public import Chazelle.Core.SweepIoQPos
public import Chazelle.Core.SweepEvSym
public import Chazelle.Core.RestoreTestMath

/-!
# The sweep (WP-D), stage 3: the genuineness check, mathematics

The hit `w = rayPt a σ τ` of the model of `C₁` from a point `a` of the domain is genuine iff the
reverse ray from `w` (direction `-σ`) leaves the domain beyond `a`, i.e. `τ < hitParam w (-σ)`
(`genuine_iff_rev`); with the hit `h` of the reverse ray this compares the abscissas of `h` and
`a` (`genuine_iff_abs`).  The reverse local hit (the answer stage's (`SweepIo`) `localHit`) yields `h` as the least
of its candidates (`lh_min`).

The arrival position of `w`: its point is `w`, it lies on the chain or on a vertical side of the
box (`arr_facts`), and with a positive height code naming its height it satisfies the conditions
of completeness of the local hit (`lhGeo_pos`, `lhGeo_fix`).
-/

namespace Chazelle.Core.SweepEv

open Set Programs SweepIo Sweep
open Chazelle.Visibility (rayPt rayPt_fst)
open Chazelle.Chain (sideLeft)

@[expose] public section

/-! ## The reverse ray -/

variable {C : Chain} {p a z w : Point} {σ τ τm : ℝ} {Q P : Polygon} {N h e h' o D : ℕ} {x : WPos}
  {M : Model}

theorem rayPt_rev (a : Point) (σ τ u : ℝ) : rayPt (rayPt a σ τ) (-σ) u = rayPt a σ (τ - u) := by
  grind

/-- Points of the chain or of the boundary of its box are off its domain. -/
theorem not_dom_of_onCB (h : C.OnCB p) : p ∉ C.dom := by
  intro hd
  have hb := C.dom_subset_box hd
  rw [Chazelle.Chain.mem_box_iff] at hb
  rcases_h
  · exact C.not_mem_set_of_mem_dom hd h
  all_goals grind

section
variable (hσ : σ = 1 ∨ σ = -1) (ha : a ∈ C.dom) (hw : rayPt a σ τ ∉ C.dom) (h0 : 0 < τ)
  (htop : a.2 ≤ C.top.2) (hfree : C.FreeAt (rayPt a σ τ) (-σ))
include hσ ha hw h0 htop hfree

/-- **Genuineness by the reverse ray**: for `a` in the domain and `w = rayPt a σ τ` off it, the
hit is genuine iff the reverse ray from `w` leaves the domain beyond `a`. -/
theorem genuine_iff_rev :
    Genuine C a σ τ ↔ τ < C.hitParam (rayPt a σ τ) (-σ) := by
  obtain ⟨hT, hTD, hin⟩ := auto Merge.hit_of_freeAt C _ _ hfree
  set T := C.hitParam (rayPt a σ τ) (-σ) with hTd
  constructor
  · grind [rayPt_rev, Genuine]
  · intro hlt
    refine ⟨h0, fun s hs1 hs2 => ?_, hw⟩
    have := hin (τ - s) (by linarith) (by linarith)
    rwa [rayPt_rev, show τ - (τ - s) = s by ring] at this

/-- **Genuineness by abscissas**: the hit `h` of the reverse ray lies beyond `a`. -/
theorem genuine_iff_abs :
    (σ = 1 → (Genuine C a σ τ ↔
      (rayPt (rayPt a σ τ) (-σ) (C.hitParam (rayPt a σ τ) (-σ))).1 < a.1)) ∧
    (σ = -1 → (Genuine C a σ τ ↔
      a.1 < (rayPt (rayPt a σ τ) (-σ) (C.hitParam (rayPt a σ τ) (-σ))).1)) := by
  rw [auto genuine_iff_rev]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩ <;> subst h1 <;> grind <;>
    constructor <;> grind <;> linarith

end

/-- **The least candidate of the local hit is the hit**: candidates are positive parameters of
points of the chain or of the box boundary, and the hit is a candidate. -/
theorem lh_min {L : Set ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hz : z.2 ≤ C.top.2) (hL : ∀ τ ∈ L, 0 < τ ∧ C.OnCB (rayPt z σ τ))
    (hfree : C.FreeAt z σ) (hmem : C.hitParam z σ ∈ L) (hτm : τm ∈ L)
    (hmin : ∀ τ' ∈ L, τm ≤ τ') : τm = C.hitParam z σ := by
  obtain ⟨-, -, hin⟩ := auto Merge.hit_of_freeAt C
  grind [not_dom_of_onCB]

/-! ## The arrival position -/

/-- **The arrival position of a hit** below the top: its point is the hit, it is of the class of
the local hit (a vertical side of the box, or a point of the chain on a walk edge `≥ 6`), and the
hit is off the domain. -/
theorem arr_facts
    (he : x.edge < C.model.W.n) (hpp : C.model.ProperPos Q N x)
    (harr : Arrival C.model.W w σ x.edge (C.model.param Q x))
    (hy : |w.2| < C.radius) (htop : w.2 ≤ C.top.2) :
    C.model.pos Q x = w ∧ PosClass C Q x ∧
      ((x.edge = 1 ∨ x.edge = 3) ∨ (6 ≤ x.edge ∧ C.model.pos Q x ∈ C.set)) ∧
      w ∉ C.dom := by
  have hpos : C.model.pos Q x = w := by
    exact harr.2.2.2.1
  have hcl := auto posClass_of he hpp.1 hpp.2.1
  have_hW_4
  refine ⟨hpos, hcl, by
      rcases hcl with h | ⟨h6, hlt⟩ | ⟨hend, hz⟩
      · omega
      · refine Or.inr ⟨h6, ?_⟩
        rw [pos_eq_sidePt', hW]
        have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := x.edge - 6) _ _ hpp.1 hpp.2.1
        grind
      · refine Or.inr ⟨by omega, ?_⟩
        rw [pos_eq_sidePt', hW, hend, hz]
        exact C.sideWalk_tour_pt_mem C.sideBeta le_rfl (fun _ => rfl)
          le_rfl one_pos, ?_⟩
  rw [← hpos]
  rcases auto posClass_pt hcl hpp.1 hpp.2.1 with h | ⟨h, -⟩
  · exact not_dom_of_onCB (Or.inl h)
  · exact not_dom_of_onCB (Or.inr (Or.inl h))

/-- A positive normalised height code names the height of the point. -/
theorem hgt_of_pos (hx : x.hgt = h + 1)
    (hpar : M.param Q x ≠ 0) : (Q.vtx h).2 = (M.pos Q x).2 := by
  rw [Model.pos_snd fun he => hpar (Model.param_horizontal he)]
  grind [Model.hgtY]

/-- **The vertex fix**: a vertex position gets a positive height code naming its height; the
parameter (`0`) and the point are kept. -/
theorem vtx_fix (hht : (Q.vtx h').2 = (M.pos Q ⟨e, 0⟩).2) :
    M.param Q ⟨e, h' + 1⟩ = 0 ∧ M.pos Q ⟨e, h' + 1⟩ = M.pos Q ⟨e, 0⟩ := by
  grind [Model.pos, Model.param]

/-- The two copies `6` and `2m + 6` of the top of a chain have the same point. -/
theorem pos_top_copies (C : Chain) (Q : Polygon) :
    C.model.pos Q ⟨2 * C.m + 6, 0⟩ = C.model.pos Q ⟨6, 0⟩ := by
  rw [pos_eq_sidePt', pos_eq_sidePt']
  simp only [show C.model.param Q ⟨2 * C.m + 6, 0⟩ = 0 from rfl, show C.model.param Q ⟨6, 0⟩ = 0 from rfl, Chazelle.Chain.sidePt_zero, show C.model.W = C.sideWalk C.sideBeta from rfl]
  rw [C.sideWalk_vtx_tour C.sideBeta le_rfl, auto C.sideWalk_vtx_tour C.sideBeta (i := 0), C.sideTour_two_m, C.sideTour_zero]

/-- The height code of a symbolic point (`i` for a vertex, `h` for a point of an edge at the
height of vertex `h`). -/
theorem symHgt {c : Config} {s : SymPt} (hs : c.SymPtIn o s)
    (hl : s.Lt P.n) :
    (if c.nreg o = 0 then c.nreg (o + 1) else c.nreg (o + 2)) < P.n ∧
      (P.sheared.vtx (if c.nreg o = 0 then c.nreg (o + 1) else c.nreg (o + 2))).2 =
        (s.eval P.sheared).2 := by
  cases s with
  | vtx i =>
    obtain ⟨h0, h1⟩ := hs
    rw [ite_eq_left h0, h1]
    exact ⟨hl, rfl⟩
  | onEdge e h =>
    obtain ⟨h0, -, h2⟩ := hs
    rwd [ite_eq_right, h2]
    exact ⟨hl.2, rfl⟩

/-! ## Region bounds -/

/-- **Arcs and exit chords of the regions** of a normal form of degree `≤ D`. -/
theorem region_bounds {N : NF} (hP : C.P.Simple)
    (hNF : C.model.IsNF Q N) (hdeg : C.model.DegLe (N.F C.model Q) D) :
    (∀ r, r < N.nRegions → (N.region r).arcs.length ≤ D + 1) ∧
      (∀ r, r < N.nRegions → (N.region r).chords.length ≤ D) := by
  have hNF' := hNF
  obtain_reg
  · have := auto Restore.arcs_le_deg
    have_hdeg
  · have := auto Restore.chords_le_deg
    have_hdeg
