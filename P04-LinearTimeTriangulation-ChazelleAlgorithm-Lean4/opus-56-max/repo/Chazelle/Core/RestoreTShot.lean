module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTHoles
public import Chazelle.Core.RestoreTXCmp
public import Chazelle.Core.DownPhaseOracleHit
public import Chazelle.Core.SweepPrimArr
public import Chazelle.Core.RestoreTChainLeft
public import Chazelle.Core.DownPhaseDropWt
public import Chazelle.Core.ShotListGMain

/-!
# WP-E, the candidate test on the RAM: the shot

The candidate test shoots from the candidate `x` with the model-generic wrapper
`ShotListG.shotListG gKey xcR sh RS0` over the arc array of the region (`arcBuild`), cut by the
holes of the candidate (`holeS`).  This file establishes the wrapper's precondition `ShotPreG`
from the run state.

* `innerPt_mi_edge`: a point strictly inside an edge of the interior walk of a polygon with
  distinct heights is an inner point of the interior model.
* `tArr_rs`: the arrival step.  The shooter returns *some* proper position of the hit point; in a
  chain model a point of the chain has a position on each side of the chain, and the chord of the
  test is attached only at the one whose left sector the ray arrives in.  In a chain model the
  test replaces the returned position by the arrival position (the primitive
  `SweepPrim.arrivalPos`); in the interior model (a simple walk) the position is unique.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim NFLoc ShotList ShotListG
open Chazelle.Geometry (lerp)

/-! ## Inner points of the interior model -/

variable {Q : Polygon} {p q h n γ t B v : ℕ} {x : WPos}

theorem iv_inj (hp : p < Q.n) (hq : q < Q.n) (h : IOrc.iv Q p = IOrc.iv Q q) :
    p = q := by
  unfold IOrc.iv at h; grind

/-- **A point strictly inside an edge of the interior walk is an inner point** of the interior
model, when `Q` has distinct heights: its height is strictly between the heights of the edge's
ends, and its abscissa between theirs. -/
theorem innerPt_mi_edge (hD : Q.DistinctHeights) (hn : 3 ≤ Q.n)
    (hp : p < Q.n) (h0 : 0 < Q.interiorModel.param Q ⟨p, h⟩)
    (h1 : Q.interiorModel.param Q ⟨p, h⟩ < 1) :
    Q.interiorModel.InnerPt (Q.interiorModel.pos Q ⟨p, h⟩) := by
  set t := Q.interiorModel.param Q ⟨p, h⟩
  have hq : (p + 1) % Q.n < Q.n := auto Nat.mod_lt
  have hn' : Q.interiorModel.W.n = Q.n := IOrc.mi_n
  have va : Q.interiorModel.W.vtx p = Q.vtx (IOrc.iv Q p) := IOrc.iw_vtx hp
  have vb : Q.interiorModel.W.vtx ((p + 1) % Q.n) = Q.vtx (IOrc.iv Q ((p + 1) % Q.n)) :=
    IOrc.iw_vtx hq
  have hy :=
    hD _ _ (IOrc.iv_lt hp) (IOrc.iv_lt hq) fun e => (succ_ne (by omega) hp) (auto iv_inj)
  rw [show Q.interiorModel.pos Q ⟨p, h⟩ =
      lerp (Q.vtx (IOrc.iv Q p)) (Q.vtx (IOrc.iv Q ((p + 1) % Q.n))) t by
      unfold Model.pos
      grind [Model.wa, Model.wb]]
  set a := Q.vtx (IOrc.iv Q p)
  set b := Q.vtx (IOrc.iv Q ((p + 1) % Q.n))
  unfold Model.InnerPt
  simp only [Geometry.lerp_fst, Geometry.lerp_snd]
  refine ⟨?_, ?_⟩
  · rcases lt_or_gt_of_ne hy with hab | hab
    · refine ⟨p, (p + 1) % Q.n, by omega, by omega, ?_, ?_⟩
      · rw [va]; nlinarith
      · rw [vb]; nlinarith
    · refine ⟨(p + 1) % Q.n, p, by omega, by omega, ?_, ?_⟩
      · rw [vb]; nlinarith
      · rw [va]; nlinarith
  · rcases le_total a.1 b.1 with hab | hab
    · refine ⟨p, (p + 1) % Q.n, by omega, by omega, ?_, ?_⟩
      · rw [va]; nlinarith
      · rw [vb]; nlinarith
    · refine ⟨(p + 1) % Q.n, p, by omega, by omega, ?_, ?_⟩
      · rw [vb]; nlinarith
      · rw [va]; nlinarith


/-! ## Walk points of a chain model lie between the vertical sides of the box -/

section
variable (C : Chain)

theorem chain_vtx_abs_fst (hp : p < C.model.W.n) :
    |(C.model.W.vtx p).1| ≤ C.radius := by
  have_hn_2
  have htop : |C.top.1| ≤ C.radius := (C.abs_le_coordBound_of_mem_set C.top_mem_set).1.trans C.coordBound_lt_radius.le
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ 6 ≤ p) with
    rfl | rfl | rfl | rfl | rfl | rfl | h6
  · exact htop
  · rw [C.sideWalk_vtx_one]; grind
  · rw [C.sideWalk_vtx_two]; grind
  · rw [C.sideWalk_vtx_three]; grind
  · rw [C.sideWalk_vtx_four]; grind
  · exact htop
  · obtain_i
    rwd [C.sideWalk_vtx_tour, Chain.sideTour]
    exact (C.abs_le_coordBound_of_mem_set (C.vertex_mem_set (C.sideIdx_le _ _))).1.trans C.coordBound_lt_radius.le

/-- **A point of the walk of a chain model is within the vertical sides of the box.** -/
theorem chain_pos_abs_fst (Q : Polygon)
    (he : x.edge < C.model.W.n) (h0 : 0 ≤ C.model.param Q x)
    (h1 : C.model.param Q x ≤ 1) : |(C.model.pos Q x).1| ≤ C.radius := by
  unfold Model.pos
  simp only [Model.wa, Model.wb, Geometry.lerp_fst]
  have ha := abs_le.1 (chain_vtx_abs_fst C he)
  have hb := abs_le.1 (chain_vtx_abs_fst C (auto Nat.mod_lt (x.edge + 1)))
  rw [abs_le]
  constructor <;> nlinarith

/-- **An inner point of a chain model**: a point of the walk strictly inside the height band of
the box. -/
theorem innerPt_chain_walk (Q : Polygon)
    (he : x.edge < C.model.W.n) (h0 : 0 ≤ C.model.param Q x)
    (h1 : C.model.param Q x ≤ 1) (hy : |(C.model.pos Q x).2| < C.radius) :
    C.model.InnerPt (C.model.pos Q x) := by
  have hx := abs_le.1 (auto chain_pos_abs_fst C Q)
  have_v1

/-- **The box vertices are on the boundary of the height band**: walk vertices `0 … 5` of a
chain model are at height `± radius`. -/
theorem chain_box_vtx_abs (hp : p < 6) :
    |(C.model.W.vtx p).2| = C.radius := by
  have hR : 0 ≤ C.radius := (abs_nonneg _).trans
    ((C.abs_le_coordBound_of_mem_set C.top_mem_set).1.trans C.coordBound_lt_radius.le)
  rw [show C.model.W = C.sideWalk C.sideBeta from rfl]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact abs_of_nonneg hR
  · rw [C.sideWalk_vtx_one]; grind
  · rw [C.sideWalk_vtx_two]; grind
  · rw [C.sideWalk_vtx_three]; grind
  · rw [C.sideWalk_vtx_four]; grind
  · exact abs_of_nonneg hR

end

/-- **A position the tests compare**: a proper position inside the height band of the box (for
a chain model). -/
theorem posG_of_band {M : Model} (he : x.edge < M.W.n)
    (hp : M.ProperPos Q n x)
    (hy : ∀ C : Chain, M = C.model → |(M.pos Q x).2| < C.radius) : M.PosG Q n x := by
  refine ⟨he, hp, fun C hM h0 => ?_⟩
  by_contra h6
  have hv : M.pos Q x = M.W.vtx x.edge := by
    obtain ⟨e, g⟩ := x
    subst h0
    show Geometry.lerp (M.wa e) (M.wb e) 0 = _
    grind [Model.wa]
  grind [chain_box_vtx_abs]

/-! ## The arcs of the region are pieces of the shot -/

section arcs

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ : Config}

section
variable (hE : TGood P W M N c₀)
include hE

/-- **One end of an arc record**, normalised: a normalised position on a walk edge, a vertex or
an inner point. -/
theorem TGood.end_ok
    (hx : M.ProperPos P.sheared P.sheared.n x) (hk : M.key P.sheared x < M.W.n)
    (hy : ∀ C : Chain, M = C.model → |(M.pos P.sheared x).2| < C.radius) :
    NormPos M P.sheared P.n (M.normOf P.sheared x) ∧ (M.normOf P.sheared x).edge < M.W.n ∧
      ((M.normOf P.sheared x).hgt = 0 ∨ M.InnerPt (M.pos P.sheared (M.normOf P.sheared x))) := by
  have_hQn
  rw [hQn] at hx
  obtain ⟨hN, he, hpos, -, hcase⟩ := normOf_facts hx
  have hkey : M.key P.sheared x = x.edge + M.param P.sheared x := rfl
  have hxe : x.edge < M.W.n := by
    have : (x.edge : ℝ) < M.W.n := by linarith [hx.1]
    exact_mod_cast this
  refine ⟨hN, by omega, ?_⟩
  rcases hcase with h0 | hp
  · omega
  right
  rw [hpos]
  have hp' : 0 < M.param P.sheared x := by
    unfold Core.Model.normOf at hp; grind [Model.param]
  rcases_kind
  · grind [Core.Model.ProperPos, innerPt_chain_walk]
  · subst hM
    obtain ⟨e⟩ := x
    exact innerPt_mi_edge (ShootCut.goodEnv_distinct hE.hG) (by rw [hQn]; exact hE.hG.1.1)
      (by rw [IOrc.mi_n] at hxe; omega) hp' hx.2.1

/-- **The arcs of the region are pieces of the shot** of weight at most `γ`. -/
theorem TGood.arc_piece (hne : (N.F M P.sheared).Nonempty)
    (hsg : M.Semigranular (N.F M P.sheared) γ)
    (ht : t < (N.region (c₀.nreg 83002)).arcs.length) :
    PieceOK M P.sheared P.n (nArc M P.sheared N (c₀.nreg 83002) t) ∧
      M.arcWt (M.key P.sheared (nArc M P.sheared N (c₀.nreg 83002) t).1)
        (M.key P.sheared (nArc M P.sheared N (c₀.nreg 83002) t).2) ≤ γ := by
  set r := c₀.nreg 83002
  obtain ⟨-, -, -, reg, hRC, -, hArcs, -, -, -, hpp⟩ := hE.hNF
  set j := arcAt N r t with hjdef
  obtain ⟨hj, -⟩ := (hArcs.2.2.2 r hE.hr j).1 (by grind [arcAt])
  obtain ⟨hjr, harc⟩ := hArcs.1 j hj
  obtain ⟨-, ha, -, hb, -⟩ := harc
  have hs := auto hE.end_ok _ ha (hE.arc_abs hne hj).1
  have he := auto hE.end_ok _ hb (hE.arc_abs hne hj).2
  have_hQn
  refine ⟨⟨hs.1, he.1, hs.2.1, he.2.1, hs.2.2, he.2.2⟩, ?_⟩
  simp only [nArc]
  rw [(normOf_facts (show M.ProperPos P.sheared P.n (N.arc j).s by grind)).2.2.2.1, (normOf_facts (show M.ProperPos P.sheared P.n (N.arc j).e by grind)).2.2.2.1]
  exact (BoxT.arcWt_le_weight (hArcs.1 j hj).2).trans (hsg _ (hRC.1 _ hjr))

end

end arcs

/-! ## The shot block -/

section shot

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- The copies into the shot block `RS0 = 84000`: model descriptor, arc array (address, count),
origin (edge, height code), direction, weight bound, context. -/
def shL : List (ℕ × ℕ) := [(84000, 83000), (84001, 83081), (84002, 83031), (84004, 83005),
  (84005, 83006), (84006, 83008), (84007, 83003), (84008, 83004)]

/-- **Filling the shot block** (the origin kind `2`: a walk position). -/
def shPrep : Stmt := block (SweepPrim.copies shL) ;; .instr (.constN 84003 2)

/-- The registers `shPrep` writes. -/
def shW : List ℕ := [84000, 84001, 84002, 84003, 84004, 84005, 84006, 84007, 84008]

theorem shW_scr : ∀ r ∈ shW, Scr r := by
  intro r hr; simp only [shW, List.mem_cons, List.not_mem_nil, or_false] at hr; grind

section
variable (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
include hE hI

theorem shPrep_rs :
    RS P W c₀ shPrep c 9 (fun c' => (∀ p ∈ shL, c'.nreg p.1 = c.nreg p.2) ∧
      c'.nreg 84003 = 2 ∧ Out c c' shW) := by
  obtain ⟨c₁, e₁, h1, h2, h3, h4, h5, h6⟩ := SweepPrim.copies_exec (P := P) shL c hI.hw
    (by simp only [shL, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    (by simp [shL])
  obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.constN e₁.wb_right 84003 2 (by
    have := hE.hW; grind))
  have o₁ : Out c c₁ shW := ⟨fun r hr => h2 r (by
    simp only [shW, shL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hr ⊢; omega), h3, h4, h5, h6⟩
  have ho : Out c c₂ shW := (o₁.trans o₂).mono fun r hr => by
    grind [shW]
  refine RS.out hI shW_scr (e₁ ;; e₂) (by simp [shL]) ho ⟨fun p hp => ?_, v₂, ho⟩
  have hp1 : p.1 ≠ 84003 := by
    simp only [shL, List.mem_cons, List.not_mem_nil, or_false] at hp
    grind
  rw [auto o₂.1, h1 p hp]

/-- **The precondition of the shot wrapper** at a configuration of the run whose shot block is
filled: model descriptor, arc array of the region (`arcBuild`), origin the candidate, direction,
weight bound, context (`shPrep`), and the holes of the candidate (`holeS`). -/
theorem shotPre_of {X : MemCtx} {Ok : Polygon → Model → Prop}
 (hX : X.holds P c₀.nmem (c₀.nreg 83004) (c₀.nreg ALLOC))
    (hcap : c₀.nreg 83003 ≤ X.cap P c₀.nmem (c₀.nreg 83004)) (hXl : X.CapLocal) (hOk : Ok P M)
    (hne : (N.F M P.sheared).Nonempty) (hsg : M.Semigranular (N.F M P.sheared) (c₀.nreg 83003))
 (h00 : c.nreg 84000 = c₀.nreg 83000) (h01 : c.nreg 84001 = B)
    (h02 : c.nreg 84002 = (N.region (c₀.nreg 83002)).arcs.length) (h03 : c.nreg 84003 = 2)
    (h04 : c.nreg 84004 = c₀.nreg 83005) (h05 : c.nreg 84005 = c₀.nreg 83006)
    (h07 : c.nreg 84007 = c₀.nreg 83003) (h08 : c.nreg 84008 = c₀.nreg 83004)
    (hB : B + 4 * (N.region (c₀.nreg 83002)).arcs.length ≤ c.nreg ALLOC)
    (harr : ∀ j, j < (N.region (c₀.nreg 83002)).arcs.length →
      ShotList.arcAt c.nmem B j = nArc M P.sheared N (c₀.nreg 83002) j)
    (hho : HoleOut M P.sheared c (M.pos P.sheared ⟨c₀.nreg 83005, c₀.nreg 83006⟩)) :
    ShotPreG X Ok RS0 P W M (TInv W c₀) (YR M) c := by
  have hm := hI.hm
  obtain ⟨hMD, hwf⟩ := hI.modelDesc hE
  rw [show c.nreg 83000 = c₀.nreg 83000 from auto hI.hin] at hMD hwf
  have hX' : X.holds P c.nmem (c₀.nreg 83004) (c.nreg ALLOC) :=
    X.mono _ _ _ _ _ hI.hA (auto X.local_ _ _ _ _ _ _ hX)
  have hcap' :=
    auto hXl
  have hreg :=
    hreg_keep hE.hwfMD hE.hMD hE.hreg hm
  set x : WPos := ⟨c₀.nreg 83005, c₀.nreg 83006⟩ with hxdef
  have hyR : YR M (M.pos P.sheared x).2 := fun C hM =>
    lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (hE.hxC C hM)).2 C.coordBound_lt_radius
  -- the origin is a vertex or an inner point
  obtain ⟨h9, hhl, hcov, -⟩ := hho
  refine ⟨hE.hG, hE.hW, ?_, ?_, ?_, ?_, ?_, hI, hOk, ?_, h9, ?_, hhl, Origin.walk x,
    ⟨h03, h04, h05⟩, ⟨hE.hxe, hE.hxp.2.2⟩, by
      rcases hE.hxc with h0 | hp
      · grind
      right
      refine ⟨?_, fun y hy => by cases hy; exact hE.hxp⟩
      show M.InnerPt (M.pos P.sheared x)
      rcases_kind
      · subst hM
        exact innerPt_chain_walk C P.sheared hE.hxe hE.hxp.1 hE.hxp.2.1.le (hyR C rfl)
      · subst hM
        have he := hE.hxe
        rw [IOrc.mi_n] at he
        exact innerPt_mi_edge (ShootCut.goodEnv_distinct hE.hG) (by rw [show P.sheared.n = P.n from shear_n _ _]; exact hE.hG.1.1) he hp hE.hxp.2.1, hyR, ?_⟩
  · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · intro j hj
    change j < c.nreg 84002 at hj
    rw [h02] at hj
    show PieceOK M P.sheared P.n (ShotList.arcAt c.nmem (c.nreg 84001) j) ∧
      M.arcWt (M.key P.sheared (ShotList.arcAt c.nmem (c.nreg 84001) j).1)
        (M.key P.sheared (ShotList.arcAt c.nmem (c.nreg 84001) j).2) ≤ c.nreg 84007
    rw [h01, harr j hj, h07]
    exact auto hE.arc_piece
  · exact avoid_of_cover hcov (by grind [holeList, holeAt]) _ _ _

end

end shot

/-! ## The arrival step -/

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-- The copies of the arrival step: descriptor, returned position, reversed direction code. -/
def arrL : List (ℕ × ℕ) := [(50200, 83020), (50201, 83012), (50202, 83013), (50203, 83120)]

/-- The arrival step in a chain model. -/
def tArrC : Stmt := .instr (.subN 83120 83023 83008) ;; (block (copies arrL) ;;
  SweepPrim.arrivalPos) ;; .instr (.copyN 83012 50211) ;; .instr (.copyN 83013 50212)

/-- **The arrival step**: in a chain model, the arrival position of the hit point. -/
def tArr : Stmt := .ifLtN 83021 83023 tArrC .skip

theorem rho_dir (hv : v ≤ 1) : -dirOf (1 - v) = dirOf v := by
  grind [dirOf]

/-- **The arrival step.**  From a proper position `f` (registers `83012`, `83013`) of a point at
which, in a chain model, an arrival position of the ray exists: in a chain model the registers
hold an arrival position of the same point afterwards; in the interior model they are unchanged.
Only `83012`, `83013`, `83120` of band `bRestore` change. -/
theorem tArr_rs (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hp : M.ProperPos P.sheared P.n ⟨c.nreg 83012, c.nreg 83013⟩) (he : c.nreg 83012 < M.W.n)
    (hy : ∀ C : Chain, M = C.model →
      |(M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩).2| < C.radius)
    (hex : ∀ C : Chain, M = C.model → ∃ p t, Sweep.Arrival M.W
      (M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩) (dirOf (c₀.nreg 83008)) p t)
    (hroom : c.nreg ALLOC + 35000 ≤ W) :
    RS P W c₀ tArr c 35012 (fun c' =>
      M.ProperPos P.sheared P.n ⟨c'.nreg 83012, c'.nreg 83013⟩ ∧ c'.nreg 83012 < M.W.n ∧
      M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩ = M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩ ∧
      (∀ C : Chain, M = C.model → Sweep.Arrival M.W
        (M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩) (dirOf (c₀.nreg 83008)) (c'.nreg 83012)
        (M.param P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩)) ∧
      (M = P.sheared.interiorModel → c'.nreg 83012 = c.nreg 83012 ∧ c'.nreg 83013 = c.nreg 83013) ∧
      Agr c c' [83012, 83013, 83120]) := by
  rcases hE.kind with ⟨h0, C₀, hM₀⟩ | ⟨h1, hMi, -⟩
  · -- a chain model
    obtain ⟨H, C, hC, hM, hwf, hsimp, -⟩ := hI.chainS hE hM₀
    subst hM
    obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.subN hI.hw 83120 83023 83008)
    obtain ⟨hI₁, rf₁⟩ := hI.regs e₁.wb_right (fun r hr => auto o₁.1 r) o₁.2.1 o₁.2.2.1 o₁.2.2.2.1 o₁.2.2.2.2 (k := 1)
    have k₁ : keeps c₁ c [83120] := fun r hr => auto o₁.1 r
    have_hA₁
    have f12 : c₁.nreg 83012 = c.nreg 83012 := by grind
    obtain ⟨c₂', c₂, k₂, q, -, -, ex₂, hk₂, hout, hf₂⟩ := auto callPrim SweepPrim.arrivalPos_meets arrL
      (by simp only [arrL, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl | rfl | rfl) r (rfl | rfl | rfl | rfl) <;> simp)
      (by simp [arrL]) (by simp [arrL]) (src := 83020) (by simp [arrL]) e₁.wb_right hE.hG hE.hW
      (by rw [hA₁, o₁.2.2.1, auto k₁ 83020]; omega) (by rwa [o₁.2.2.1, auto k₁ 83020]) fun c' h1 _ _ => by
        have q1 := h1 (50201, 83012) (by simp [arrL])
        have q2 := h1 (50202, 83013) (by simp [arrL])
        simp only at q1 q2
        refine ⟨⟨by omega, by grind, by grind⟩, by omega, hE.hWm C rfl⟩
    have q2 := q (50202, 83013) (by simp [arrL])
    have q3 := q (50203, 83120) (by simp [arrL])
    unfold SweepPrim.ArrOut SweepPrim.ArrRes at hout
    rw [q (50201, 83012) (by simp [arrL]), q2, q3, f12, show c₁.nreg 83013 = c.nreg 83013 by grind, show c₁.nreg 83120 = 1 - c₀.nreg 83008 by rwd [v₁, hI.h23, hI.hin], rho_dir hE.hσ] at hout
    obtain ⟨hfl, hyes, hno⟩ := hout
    obtain ⟨hpe, hpp, harr⟩ := auto hyes
    have T₂ := hI₁.prim ex₂.wb_right hf₂
    -- copy the arrival position back
    obtain ⟨c₃, e₃, v₃, o₃⟩ := out_instr (P := P) (Exec.copyN ex₂.wb_right 83012 50211)
    obtain ⟨hI₃, rf₃⟩ := T₂.1.regs e₃.wb_right (fun r hr => auto o₃.1 r) o₃.2.1 o₃.2.2.1 o₃.2.2.2.1 o₃.2.2.2.2 (k := 1)
    obtain ⟨c₄, e₄, v₄, o₄⟩ := out_instr (P := P) (Exec.copyN e₃.wb_right 83013 50212)
    obtain ⟨hI₄, rf₄⟩ := hI₃.regs e₄.wb_right (fun r hr => auto o₄.1 r) o₄.2.1 o₄.2.2.1 o₄.2.2.2.1 o₄.2.2.2.2 (k := 1)
    refine ⟨c₄, 1 + (k₂ + (1 + 1)) + 1,
      .ifLtN_true (by rw [hI.h21, hI.h23, h0]; omega) (e₁ ;; ex₂ ;; e₃ ;; e₄), by grind [arrL], hI₄,
      auto ((rf₁.trans (T₂.2.1.trans (rf₃.trans rf₄)))).mono, ?_⟩
    show _ ∧ _
    rw [show c₄.nreg 83012 = c₂.nreg 50211 by rwd [o₄.1, v₃], show c₄.nreg 83013 = c₂.nreg 50212 by rwd [v₄, o₃.1]]
    refine ⟨hpp, hpe, harr.2.2.2.1, by grind, fun h => absurd h
      (chainModel_ne_interior C P.sheared), fun r h1 h2 hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [auto o₄.1 r, auto o₃.1 r,
      T₂.2.2 r h1 h2, k₁ r hr.2.2]
  · -- the interior model: nothing to do
    refine RS.ifF (by rw [hI.h21, hI.h23, h1]; omega) (RS.skip (K := 0) hI ⟨hp, he, rfl, fun C hC => absurd (hC.symm.trans hMi)
      (chainModel_ne_interior C P.sheared), by omega, Agr.refl _ _⟩) |>.mono
      (by omega) fun _ h => h
