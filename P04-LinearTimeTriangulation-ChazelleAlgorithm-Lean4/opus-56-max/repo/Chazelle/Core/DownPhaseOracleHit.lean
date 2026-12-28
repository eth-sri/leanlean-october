module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleArc
public import Chazelle.Core.ShootCutOrig

/-!
# WP-M (E7-B, part 4): hit points, origins and inner points

The interior shooter answers with a position of the interior walk, but the chain shooter it
calls answers with a position of the walk of a chain model, possibly on the other side of the
double boundary.  Both name points of the boundary of `Q`, i.e. symbolic points of `Q` that are
vertices or lie strictly inside an edge (`BSym`):

* `hitSym C e h`: the boundary symbolic point of a chain-model position on the chain
  (`hitSym_spec`: it evaluates to the position, and is a boundary point);
* `iPos Q s`: the interior-walk position of a boundary symbolic point (`iPos_spec`: proper,
  on the walk, evaluating to the point).

Inner points (`Model.InnerPt`, finding G2): every point within the coordinate bound of `Q` is an
inner point of a chain model of `Q` (`innerPt_chain`), and inner points of the interior model lie
within that bound (`innerPt_interior_bound`).
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideE)
open Chazelle.Geometry (lerp lerp_zero lerp_one)
open Chazelle.Visibility (xAt)

variable {s : SymPt} {q e p h : ℕ} {a b y t : ℝ} {z : Point}

variable {Q : Polygon}

/-! ## Boundary symbolic points -/

/-- **A boundary symbolic point** of `Q`: a vertex, or a point of an edge strictly between the
heights of its ends. -/
def BSym (Q : Polygon) : SymPt → Prop
  | .vtx q => q < Q.n
  | .onEdge e h => e < Q.n ∧ h < Q.n ∧
      (((Q.vtx e).2 < (Q.vtx h).2 ∧ (Q.vtx h).2 < (Q.vtx ((e + 1) % Q.n)).2) ∨
        ((Q.vtx ((e + 1) % Q.n)).2 < (Q.vtx h).2 ∧ (Q.vtx h).2 < (Q.vtx e).2))

theorem BSym.lt (h : BSym Q s) : s.Lt Q.n := by
  cases s with
  | vtx q => exact h
  | onEdge e h' => exact ⟨h.1, h.2.1⟩

theorem iv_iv (hq : q < Q.n) : iv Q (iv Q q) = q := by
  grind [iv]

/-- The edge of the interior walk carrying the edge `e` of `Q`. -/
noncomputable def iEdge (Q : Polygon) (e : ℕ) : ℕ := by
  classical
  exact if Q.LeftInside then e else if e + 1 < Q.n then Q.n - 2 - e else Q.n - 1

theorem iEdge_lt (hn : 2 ≤ Q.n) (he : e < Q.n) : iEdge Q e < Q.n := by
  grind [iEdge]

/-- The two ends of the interior walk edge `iEdge e` are the ends of the edge `e` of `Q`. -/
theorem iEdge_ends (hn : 3 ≤ Q.n) (he : e < Q.n) :
    (iv Q (iEdge Q e) = e ∧ iv Q ((iEdge Q e + 1) % Q.n) = (e + 1) % Q.n) ∨
      (iv Q (iEdge Q e) = (e + 1) % Q.n ∧ iv Q ((iEdge Q e + 1) % Q.n) = e) := by
  unfold iEdge iv
  by_cases hL : Q.LeftInside
  · grind
  · simp only [hL, ↓reduceIte]
    right
    by_cases h1 : e + 1 < Q.n
    · simp only [h1, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (show Q.n - 2 - e + 1 < Q.n by omega), Nat.mod_eq_of_lt h1]
      omega
    · simp only [h1, ↓reduceIte]
      rw [show Q.n - 1 + 1 = Q.n by omega, Nat.mod_self, show e + 1 = Q.n by omega, Nat.mod_self]
      omega

/-- **The interior-walk position of a boundary symbolic point.** -/
noncomputable def iPos (Q : Polygon) : SymPt → WPos
  | .vtx q => ⟨iv Q q, 0⟩
  | .onEdge e h => ⟨iEdge Q e, h + 1⟩

section
variable (hp : p < Q.n)
include hp

theorem mi_wa : Q.interiorModel.wa p = Q.vtx (iv Q p) := iw_vtx hp

theorem mi_wb :
    Q.interiorModel.wb p = Q.vtx (iv Q ((p + 1) % Q.n)) := by
  unfold Model.wb
  rw [mi_n]
  exact iw_vtx (auto Nat.mod_lt)

end

/-- The parameter of a height strictly between the heights of the ends. -/
theorem param_between (h : (a < y ∧ y < b) ∨ (b < y ∧ y < a)) :
    0 < (y - a) / (b - a) ∧ (y - a) / (b - a) < 1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · exact div_pos (by linarith) (by linarith)
    · rw_div_lt_one
  · constructor
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [div_lt_one_of_neg (by linarith)]; linarith

/-- **The interior position of a boundary symbolic point** is proper, on the walk, and evaluates
to the point. -/
theorem iPos_spec (hD : Q.DistinctHeights) (hn : 3 ≤ Q.n) (hs : BSym Q s) :
    Q.interiorModel.ProperPos Q Q.n (iPos Q s) ∧ (iPos Q s).edge < Q.n ∧
      Q.interiorModel.pos Q (iPos Q s) = s.eval Q := by
  cases s with
  | vtx q =>
    refine ⟨⟨le_rfl, zero_lt_one, Nat.zero_le _⟩, iv_lt hs, ?_⟩
    show lerp (Q.interiorModel.wa (iv Q q)) (Q.interiorModel.wb (iv Q q)) 0 = Q.vtx q
    rw [lerp_zero, mi_wa (iv_lt hs), iv_iv hs]
  | onEdge e h =>
    obtain ⟨he, hh⟩ := hs
    have hp := iEdge_lt (by omega) he
    have hwa := mi_wa hp
    have hwb := mi_wb hp
    have hpar : 0 < Q.interiorModel.param Q ⟨iEdge Q e, h + 1⟩ ∧
        Q.interiorModel.param Q ⟨iEdge Q e, h + 1⟩ < 1 := by
      grind [param_between, Model.param, iEdge_ends]
    refine ⟨⟨hpar.1.le, hpar.2, by grind [iPos]⟩, hp, ?_⟩
    rw [show iPos Q (.onEdge e h) = ⟨iEdge Q e, h + 1⟩ from rfl, auto ShootCut.pos_eq_onEdge Q.interiorModel hD _
        (sp₁ := .vtx (iv Q (iEdge Q e))) (sp₂ := .vtx (iv Q ((iEdge Q e + 1) % Q.n))) hwa hwb
        (iv_lt hp) (iv_lt (auto Nat.mod_lt)) (by grind [HostEdgeOK, iEdge_ends]) (by grind [iEdge_ends])]
    congr 1
    rcases iEdge_ends hn he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · grind [ShootCut.edgeOf]
    · rw [e1, e2]
      simp only [ShootCut.edgeOf]
      rw [ite_eq_right]
      intro hc
      -- `e = (e + 2) mod n` is impossible for `n ≥ 3`
      have : e = (e + 2) % Q.n := by
        grind
      rcases (show e + 2 < Q.n ∨ e + 2 = Q.n ∨ e + 2 = Q.n + 1 by omega) with h1 | h1 | h1
      · rw_mod_eq_of_lt
      · rw [h1, Nat.mod_self] at this; omega
      · rw [h1, Nat.add_mod_left, auto Nat.mod_eq_of_lt] at this; omega

/-! ## Hit points of a chain model -/

section chain

variable (C : Chain)

/-- The vertex of `Q = C.P` at the walk vertex `e` (`6 ≤ e ≤ 2m + 6`) of the chain model. -/
noncomputable def cVtx (e : ℕ) : ℕ := (C.s + C.sideIdx C.sideBeta (e - 6)) % C.P.n

/-- **The boundary symbolic point of a chain-model position on the chain.** -/
noncomputable def hitSym (e h : ℕ) : SymPt := by
  classical
  exact if e < 6 ∨ 2 * C.m + 6 ≤ e then .vtx ((C.s + C.topIdx) % C.P.n)
    else if h = 0 ∨ h - 1 = cVtx C e then .vtx (cVtx C e)
    else .onEdge (ShootCut.edgeOf C.P.n (.vtx (cVtx C e)) (.vtx (cVtx C (e + 1)))) (h - 1)

theorem cVtx_lt (e : ℕ) : cVtx C e < C.P.n := Nat.mod_lt _ C.n_pos

theorem cm_vtx_tour (h6 : 6 ≤ e) (he : e ≤ 2 * C.m + 6) :
    C.model.W.vtx e = C.P.vtx (cVtx C e) := by
  obtain ⟨i, rfl⟩ : ∃ i, e = i + 6 := ⟨e - 6, by omega⟩
  show_sideWalk
  rwd [C.sideWalk_vtx_tour]
  grind [cVtx, Chain.vertex, Chain.sideTour, Chain.edgeIdx]

/-- The points of the walk edges `0 … 5` of a chain model (the box and the slit down) are not
on the chain. -/
theorem box_pos_not_mem (he : e < 6) (_ht0 : 0 ≤ t) (ht1 : t < 1) :
    lerp (C.model.W.vtx e) (C.model.W.vtx ((e + 1) % C.model.W.n)) t ∉
      C.set := by
  intro hmem
  have hb := C.set_subset_box hmem
  have htop := C.snd_le_top_of_mem_set hmem
  have hR := C.radius_pos
  have hTR := C.top_snd_lt_radius
  have hm := C.one_le
  rw [chainModel_n C] at hmem hb htop
  simp only [Chain.mem_box_iff] at hb
  interval_cases e
  · rwd [Nat.mod_eq_of_lt] at hb
    have e0 : C.model.W.vtx 0 = C.slitTop := rfl
    have e1 : C.model.W.vtx 1 = (-C.radius, C.radius) := rfl
    grind [Chain.slitTop]
  · rwd [Nat.mod_eq_of_lt] at hb
    have e0 : C.model.W.vtx 1 = (-C.radius, C.radius) := rfl
    have e1 : C.model.W.vtx 2 = (-C.radius, -C.radius) := rfl
    grind
  · rwd [Nat.mod_eq_of_lt] at hb
    have e0 : C.model.W.vtx 2 = (-C.radius, -C.radius) := rfl
    have e1 : C.model.W.vtx 3 = (C.radius, -C.radius) := rfl
    grind
  · rwd [Nat.mod_eq_of_lt] at hb
    have e0 : C.model.W.vtx 3 = (C.radius, -C.radius) := rfl
    have e1 : C.model.W.vtx 4 = (C.radius, C.radius) := rfl
    grind
  · rwd [Nat.mod_eq_of_lt] at hb
    have e0 : C.model.W.vtx 4 = (C.radius, C.radius) := rfl
    have e1 : C.model.W.vtx 5 = C.slitTop := rfl
    grind [Chain.slitTop]
  · rwd [Nat.mod_eq_of_lt, show C.model.W.vtx 5 = C.slitTop from rfl, show (C.model.W.vtx 6) = C.top from C.sideWalk_vtx_six _] at htop
    simp only [Chain.slitTop, Chazelle.Geometry.lerp_snd] at htop
    nlinarith

/-- **The boundary symbolic point of a hit**: a proper chain-model position (edge `< 2m + 7`)
whose point lies on the chain is a boundary symbolic point of `Q = C.P` with that point. -/
theorem hitSym_spec (hD : C.P.DistinctHeights)
    (hp : C.model.ProperPos C.P C.P.n ⟨e, h⟩) (he : e < 2 * C.m + 7)
    (hmem : C.model.pos C.P ⟨e, h⟩ ∈ C.set) :
    BSym C.P (hitSym C e h) ∧ (hitSym C e h).eval C.P = C.model.pos C.P ⟨e, h⟩ := by
  have hm := C.one_le
  have hnP := C.add_one_le
  have hpar0 := hp.1
  have hpar1 := hp.2.1
  unfold hitSym
  by_cases hbox : e < 6
  · exfalso
    exact auto box_pos_not_mem C
  by_cases hslit : 2 * C.m + 6 ≤ e
  · -- the slit up from the top: the point is the top
    have_he
    simp only [hbox, hslit, or_true, ↓reduceIte]
    refine ⟨Nat.mod_lt _ C.n_pos, ?_⟩
    have htop := C.snd_le_top_of_mem_set hmem
    unfold Model.pos at htop ⊢
    rw [show C.model.wa e = C.top by
        unfold Model.wa
        rw [he', auto cm_vtx_tour C]
        unfold cVtx
        rw [show 2 * C.m + 6 - 6 = 2 * C.m by omega, C.sideIdx_two_m]; rfl, show C.model.wb e = C.slitTop by
        unfold Model.wb; rw [chainModel_n C, he', show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self]; rfl] at htop ⊢
    simp only [Chain.slitTop, Chazelle.Geometry.lerp_snd] at htop
    have hTR := C.top_snd_lt_radius
    rw [show C.model.param C.P ⟨e, h⟩ = 0 by nlinarith, lerp_zero]; rfl
  simp only [hbox, hslit, or_self, ↓reduceIte]
  -- a walk edge of the double boundary
  have hwa : C.model.wa e = C.P.vtx (cVtx C e) := auto cm_vtx_tour C
  have hwb : C.model.wb e = C.P.vtx (cVtx C (e + 1)) := by
    unfold Model.wb; rwd [chainModel_n C, Nat.mod_eq_of_lt]
    grind [cm_vtx_tour]
  -- the two ends are consecutive vertices of the chain
  have hstep := C.sideTour_step C.sideBeta (e - 6)
  have e7 : e + 1 - 6 = e - 6 + 1 := by omega
  have hcons : HostEdgeOK C.P.n (.vtx (cVtx C e)) (.vtx (cVtx C (e + 1))) := by
    simp only [HostEdgeOK, cVtx, e7]
    grind
  have hnh : (C.model.wa e).2 ≠ (C.model.wb e).2 := by
    rw [hwa, hwb]; exact hD _ _ (cVtx_lt C e) (cVtx_lt C (e + 1)) (by
                       unfold cVtx
                       rw [e7]
                       intro hc
                       have := C.sideEdgeIdx_inj (C.sideIdx_le C.sideBeta (e - 6)) (C.sideIdx_le C.sideBeta (e - 6 + 1)) hc
                       omega)
  by_cases hv : h = 0 ∨ h - 1 = cVtx C e
  · simp only [hv, ↓reduceIte]
    refine ⟨cVtx_lt C e, ?_⟩
    grind [SymPt.eval, Model.pos, Model.param]
  · simp only [hv, ↓reduceIte]
    push Not at hv
    obtain ⟨h0, hne'⟩ := hv
    obtain_h
    simp only [Nat.add_sub_cancel] at hne' ⊢
    have hh' : h' < C.P.n := by have := hp.2.2; grind
    refine ⟨?_, (ShootCut.pos_eq_onEdge C.model hD (by omega)
        (sp₁ := .vtx (cVtx C e)) (sp₂ := .vtx (cVtx C (e + 1))) hwa hwb (cVtx_lt C e)
        (cVtx_lt C (e + 1)) hcons hnh).symm⟩
    -- the parameter is in `(0, 1)`: the height lies strictly between the ends
    have hpar : C.model.param C.P ⟨e, h' + 1⟩ =
        ((C.P.vtx h').2 - (C.P.vtx (cVtx C e)).2) /
          ((C.P.vtx (cVtx C (e + 1))).2 - (C.P.vtx (cVtx C e)).2) := by
      grind [Model.param]
    have hpos0 : 0 < C.model.param C.P ⟨e, h' + 1⟩ := by
      rcases hpar0.lt_or_eq with hlt | heq
      · omega
      · exfalso
        have := hD _ _ hh' (cVtx_lt C e) hne'
        grind
    have hbt : ((C.P.vtx (cVtx C e)).2 < (C.P.vtx h').2 ∧
        (C.P.vtx h').2 < (C.P.vtx (cVtx C (e + 1))).2) ∨
        ((C.P.vtx (cVtx C (e + 1))).2 < (C.P.vtx h').2 ∧
          (C.P.vtx h').2 < (C.P.vtx (cVtx C e)).2) := by
      rw [hpar] at hpos0 hpar1
      set a := (C.P.vtx (cVtx C e)).2
      set b := (C.P.vtx (cVtx C (e + 1))).2
      set y := (C.P.vtx h').2
      rcases lt_or_gt_of_ne (show b - a ≠ 0 from by
          rw [hwa, hwb] at hnh; exact sub_ne_zero.2 (Ne.symm hnh)) with hd | hd
      · right
        have h1 := (div_pos_iff.1 hpos0)
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · linarith
        · rw [div_lt_one_of_neg hd] at hpar1
          grind
      · left
        have h1 := (div_pos_iff.1 hpos0)
        rcases h1 with ⟨h1⟩ | ⟨h1⟩
        · rw [div_lt_one hd] at hpar1
          grind
        grind
    -- the edge of `Q` carrying the walk edge
    simp only [ShootCut.edgeOf]
    split_ifs with hcase
    · grind [BSym, cVtx_lt]
    · refine ⟨cVtx_lt C (e + 1), hh', ?_⟩
      have hc2 : cVtx C e = (cVtx C (e + 1) + 1) % C.P.n := by
        simp only [HostEdgeOK] at hcons
        omega
      grind

end chain

/-! ## Inner points -/

/-- **Points within the coordinate bound are inner points of a chain model** (the box band). -/
theorem innerPt_chain (C : Chain) (h1 : |z.1| ≤ C.P.coordBound)
    (h2 : |z.2| ≤ C.P.coordBound) : C.model.InnerPt z := by
  have hR := C.coordBound_lt_radius
  have_v1

/-- **Inner points of the interior model lie within the coordinate bound of `Q`.** -/
theorem innerPt_interior_bound (h : Q.interiorModel.InnerPt z) :
    |z.1| ≤ Q.coordBound ∧ |z.2| ≤ Q.coordBound := by
  obtain ⟨⟨p, q, hp, hq, hp1, hq1⟩, ⟨p', q', hp', hq', hp1'⟩⟩ := h
  rw [mi_n] at hp hq hp' hq'
  have hv : ∀ r, r < Q.n → (Q.interiorModel.W.vtx r) = Q.vtx (iv Q r) := fun r hr => iw_vtx hr
  rw [hv p hp] at hp1
  rw [hv q hq] at hq1
  have a1 := abs_le.1 (Jordan.abs_snd_vtx_le_coordBound Q (iv_lt hp))
  have a2 := abs_le.1 (Jordan.abs_snd_vtx_le_coordBound Q (iv_lt hq))
  have a3 := abs_le.1 (Jordan.abs_fst_vtx_le_coordBound Q (iv_lt hp'))
  have a4 := abs_le.1 (Jordan.abs_fst_vtx_le_coordBound Q (iv_lt hq'))
  grind
