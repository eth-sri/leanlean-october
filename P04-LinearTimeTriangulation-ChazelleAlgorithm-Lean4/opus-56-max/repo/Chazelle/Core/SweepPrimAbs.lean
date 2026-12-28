module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimCls

/-!
# Sweep RAM primitives (WP-D2), part 10: abscissae of walk positions (`absKey`, `absCmp`)

`absLt` of design-merge-v2 §9.6 item 4 (the `a ∈ e` test, the before-the-endpoint test, ordering
hits along a ray) compares the abscissae of two walk positions, possibly of different chain
models of one host.  It is split in two primitives:

* `absKey`: for a walk position `x` of `chainModel C`, an **abscissa record** (`AbsRec`): kind
  `0` (the abscissa is `-radius`: the left side of the box), `2` (`+radius`: the right side), or
  `1` and a symbolic point of `Qof P` with the same abscissa (a vertex of the chain, the top of the
  chain for a point of the slit, or the point `onEdge E h` of the edge `E` of `Q` carrying the
  host edge, for a point inside a tour edge at the height of vertex `h`).
* `absCmp`: the bit `x₁ < x₂` of two abscissa records (one sign-kernel test at most).

The edge `E` (`hostEdgeIdx`) is read off the two host points of the tour edge (regular hosts,
`HostRegular`: consecutive host points are both on the line of one edge of `Q`,
`hostEdge_onLine`).
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideE sideLeft)

@[expose] public section

/-! ## The line of an edge of `Q` -/

variable {Q P : Polygon} {E n q i hc W e r : ℕ} {s₁ s₂ : SymPt} {H : Host} {C : Chain}
  {c : Config} {x R : ℝ}

/-- The point lies on the line of edge `E` of `Q` (as a graph over the height). -/
def OnLine (Q : Polygon) (E : ℕ) (p : Point) : Prop := p.1 = Q.edgeX E p.2

theorem onLine_lerp {a b : Point} (ha : OnLine Q E a) (hb : OnLine Q E b)
    (t : ℝ) : OnLine Q E (Geometry.lerp a b t) := by
  grind [Visibility.xAt, Polygon.edgeX, OnLine]

theorem onLine_left (Q : Polygon) (E : ℕ) : OnLine Q E (Q.vtx E) := by
  unfold OnLine Polygon.edgeX; rw [Visibility.xAt_left]

theorem onLine_right (h : (Q.vtx E).2 ≠ (Q.vtx ((E + 1) % Q.n)).2) :
    OnLine Q E (Q.vtx ((E + 1) % Q.n)) := by
  unfold OnLine Polygon.edgeX; rw [Visibility.xAt_right h]

theorem onLine_onEdge (Q : Polygon) (E h : ℕ) : OnLine Q E ((SymPt.onEdge E h).eval Q) := rfl

/-- **The edge of `Q` of a host edge**, as the machine reads it off the two host points. -/
def hostEdgeIdx (n : ℕ) : SymPt → SymPt → ℕ
  | .onEdge e _, _ => e
  | .vtx _, .onEdge e _ => e
  | .vtx i, .vtx j => if j = (i + 1) % n then i else j

theorem hostEdgeOK_symm (h : HostEdgeOK n s₁ s₂) : HostEdgeOK n s₂ s₁ := by
  cases s₁ <;> cases s₂ <;> grind [HostEdgeOK] <;> omega

theorem edge_heights_ne (hD : Q.DistinctHeights) (hn : 2 ≤ Q.n)
    (hE : E < Q.n) : (Q.vtx E).2 ≠ (Q.vtx ((E + 1) % Q.n)).2 := by
  refine hD _ _ hE (auto Nat.mod_lt) ?_
  intro h
  rcases Nat.lt_or_ge (E + 1) Q.n with h' | h'
  · rw_mod_eq_of_lt_2
  · rw [show E + 1 = Q.n by omega, Nat.mod_self] at h; omega

set_option hygiene false

local macro "obtain_c₂_6" : tactic => `(tactic| (
    obtain ⟨c₂, e₂, h₂⟩ := auto fin 0 _ (by grind [AbsRec])))

local macro "simp_HostEdgeOK" : tactic => `(tactic| (
    simp only [HostEdgeOK, hostEdgeIdx, SymPt.Lt, SymPt.eval] at hok hl₁ hl₂ ⊢))

/-- **Both ends of a non-horizontal host edge lie on the line of the edge `hostEdgeIdx`.** -/
theorem hostEdge_onLine (hD : Q.DistinctHeights) (hn : 2 ≤ Q.n)
    (hl₁ : s₁.Lt Q.n) (hl₂ : s₂.Lt Q.n) (hok : HostEdgeOK Q.n s₁ s₂)
    (hnh : (s₁.eval Q).2 ≠ (s₂.eval Q).2) :
    hostEdgeIdx Q.n s₁ s₂ < Q.n ∧ OnLine Q (hostEdgeIdx Q.n s₁ s₂) (s₁.eval Q) ∧
      OnLine Q (hostEdgeIdx Q.n s₁ s₂) (s₂.eval Q) := by
  cases s₁ with
  | onEdge e h =>
    cases s₂ with
    | vtx j =>
      simp_HostEdgeOK
      refine ⟨hl₁.1, onLine_onEdge Q e h, ?_⟩
      rcases hok with rfl | rfl
      all_goals grind [edge_heights_ne, onLine_right, onLine_left]
    | onEdge e' h' =>
      simp only [HostEdgeOK, hostEdgeIdx, SymPt.Lt, SymPt.eval] at hok hl₁ hl₂ hnh ⊢
      grind [edgeXAt, OnLine]
  | vtx i =>
    cases s₂ with
    | onEdge e h =>
      simp_HostEdgeOK
      refine ⟨hl₂.1, ?_, onLine_onEdge Q e h⟩
      rcases hok with rfl | rfl
      all_goals grind [edge_heights_ne, onLine_right, onLine_left]
    | vtx j =>
      simp_HostEdgeOK
      grind [edge_heights_ne, onLine_right, onLine_left]

/-- The heights of `Qof P` are distinct in a good environment. -/
theorem distinct_Qof (hG : P.GoodEnv) : P.sheared.DistinctHeights :=
  (goodShear_epsOf hG.2).2.1

/-! ## Abscissa records -/

/-- **An abscissa record** at `r`: kind `0` (`x = -R`), `2` (`x = R`), or `1` and a symbolic
point of `Qof P` in range at `r + 1` with abscissa `x`, `|x| < R`. -/
def AbsRec (P : Polygon) (c : Config) (r : ℕ) (x R : ℝ) : Prop :=
  0 < R ∧ ((c.nreg r = 0 ∧ x = -R) ∨ (c.nreg r = 2 ∧ x = R) ∨
    (c.nreg r = 1 ∧ |x| < R ∧ ∃ s, c.SymPtIn (r + 1) s ∧ s.Lt P.n ∧ (s.eval P.sheared).1 = x))


/-! ## The point inside a tour edge -/

theorem getD_of_getElem? {α : Type} {l : List α} {a d : α} (h : l[q]? = some a) :
    l.getD q d = a := by
  grind

/-- **The abscissa of a point inside a tour edge** is that of the point `onEdge E (h - 1)` of the
edge `E = hostEdgeIdx` of `Q` carrying the host edge. -/
theorem tour_abs (hG : P.GoodEnv) (_hCP : C.P = H.poly P.sheared)
    (hreg : HostRegular P.n H) (hNn : C.P.n = (H.pts P.n).length) (hi : i < 2 * C.m)
    (h1 : (H.pts P.n)[(C.s + C.sideIdx C.sideBeta i) % (H.pts P.n).length]? = some s₁)
    (h2 : (H.pts P.n)[(C.s + C.sideIdx C.sideBeta (i + 1)) % (H.pts P.n).length]? = some s₂)
    (hl₁ : s₁.Lt P.n) (hl₂ : s₂.Lt P.n)
    (hv₁ : s₁.eval P.sheared = C.model.W.vtx (i + 6))
    (hv₂ : s₂.eval P.sheared = C.model.W.vtx ((i + 1) + 6))
    (ht : 0 < C.model.param P.sheared ⟨i + 6, hc⟩) :
    hostEdgeIdx P.n s₁ s₂ < P.n ∧
      (C.model.pos P.sheared ⟨i + 6, hc⟩).1 =
        ((SymPt.onEdge (hostEdgeIdx P.n s₁ s₂) (hc - 1)).eval P.sheared).1 := by
  have_hQn
  have hn3 := hG.1.1
  set N := (H.pts P.n).length with hN
  have hN0 : 0 < N := by grind
  set L := H.pts P.n
  -- the host edge
  have hok : HostEdgeOK P.n s₁ s₂ := by
    have hstep := C.sideTour_step C.sideBeta i
    have hmod : ∀ a, ((a % N) + 1) % N = (a + 1) % N := by grind
    rcases hstep with h | h
    · have := hreg ((C.s + C.sideIdx C.sideBeta i) % N) (Nat.mod_lt _ hN0)
      rw [getD_of_getElem? h1, hmod, show C.s + C.sideIdx C.sideBeta i + 1 =
        C.s + C.sideIdx C.sideBeta (i + 1) by omega, getD_of_getElem? h2] at this
      omega
    · have := hreg ((C.s + C.sideIdx C.sideBeta (i + 1)) % N) (Nat.mod_lt _ hN0)
      rw [getD_of_getElem? h2, hmod, show C.s + C.sideIdx C.sideBeta (i + 1) + 1 =
        C.s + C.sideIdx C.sideBeta i by omega, getD_of_getElem? h1] at this
      exact hostEdgeOK_symm this
  -- the walk edge
  have hwa : C.model.wa (i + 6) = s₁.eval P.sheared := hv₁.symm
  have hwb : C.model.wb (i + 6) = s₂.eval P.sheared := by
    rw [hv₂]; show (C.sideWalk C.sideBeta).vtx ((i + 6 + 1) % (C.sideWalk C.sideBeta).n) = _
    rw [C.sideWalk_next_tour _ hi]; rfl
  have hne := ne_of_param_pos ht
  rw [hwa, hwb] at hne
  have hD := distinct_Qof hG
  rw [← hQn] at hok hl₁ hl₂ ⊢
  obtain ⟨hE, hon₁⟩ := auto hostEdge_onLine hD _ hl₁ hl₂ hok hne
  refine ⟨hE, ?_⟩
  have hpos : OnLine P.sheared (hostEdgeIdx P.sheared.n s₁ s₂) (C.model.pos P.sheared ⟨i + 6, hc⟩) := by
    grind [onLine_lerp, Model.pos]
  rw [hpos]
  have hne' : (C.model.wa (i + 6)).2 ≠ (C.model.wb (i + 6)).2 := by
    grind
  rw [Model.pos_snd hne']
  have_hc1_2
  obtain_h_2
  rfl


/-! ## The machine: the edge of a host edge -/

/-- The edge `hostEdgeIdx n s₁ s₂` of the host points in the slots `50130` and `50136` into
`50142` (scratch `50140`, `50141`). -/
def edgeIdxS : Stmt :=
  .ifLtN 50130 50032
    (.ifLtN 50136 50032
      (block [.addN 50140 50131 50032, .inputSize 50141] ;;
        .ifLtN 50140 50141 .skip (.instr (.constN 50140 0)) ;;
          .ifLtN 50140 50137 (.instr (.copyN 50142 50137))
            (.ifLtN 50137 50140 (.instr (.copyN 50142 50137)) (.instr (.copyN 50142 50131))))
      (.instr (.copyN 50142 50137)))
    (.instr (.copyN 50142 50131))

theorem edgeIdxS_exec (c : Config) (hw : WordsBounded W c)
    (hW : P.n + 1 ≤ W) (h32 : c.nreg 50032 = 1) (h1 : c.SymPtIn 50130 s₁)
    (h2 : c.SymPtIn 50136 s₂) (hl₁ : s₁.Lt P.n) (hl₂ : s₂.Lt P.n) :
    runs P W edgeIdxS c 12 c', c'.nreg 50142 = hostEdgeIdx P.n s₁ s₂ ∧
      keeps c' c [50140, 50141, 50142] := by
  cases s₁ with
  | onEdge e h =>
    obtain ⟨k1, k2, -⟩ := h1
    refine auto spec_ifLtN_false _ (spec_instr (auto Exec.copyN)
      (by grind [hostEdgeIdx]))
  | vtx i =>
    obtain ⟨k1, k2⟩ := h1
    refine spec_ifLtN_true (by omega) ?_
    cases s₂ with
    | onEdge e h =>
      obtain ⟨j1, j2, -⟩ := h2
      refine auto spec_ifLtN_false _ (spec_instr (auto Exec.copyN)
        (by grind [hostEdgeIdx]))
    | vtx j =>
      obtain ⟨j1⟩ := h2
      have k2' : c.nreg 50131 = i := k2
      simp only [SymPt.Lt] at hl₁ hl₂
      have e₁ := auto Exec.addN (P := P) hw 50140 50131 50032
      set c₁ := { c with nreg := upd c.nreg 50140 (c.nreg 50131 + c.nreg 50032) }
        with hc₁
      have e₂ := auto Exec.inputSize (P := P) e₁.wb_right 50141
      set c₂ := { c₁ with nreg := upd c₁.nreg 50141 P.n } with hc₂
      have q40 : c₂.nreg 50140 = i + 1 := by grind
      have q41 : c₂.nreg 50141 = P.n := by grind
      have r₂ : keeps c₂ c [50140, 50141] := by grind
      obtain ⟨c₃, k₃, e₃, hk₃⟩ : runs P W (.ifLtN 50140 50141 .skip
          (.instr (.constN 50140 0))) c₂ 3 c₃,
        c₃.nreg 50140 = (i + 1) % P.n ∧
          keeps c₃ c₂ [50140] := by
        by_cases hl : i + 1 < P.n
        · exact auto spec_ifLtN_true _ (spec_skip e₂.wb_right
            ⟨by omega, by rw [q40, Nat.mod_eq_of_lt hl], by omega⟩)
        · refine spec_ifLtN_false (by omega) (spec_instr (auto Exec.constN e₂.wb_right) fun _ => ⟨by omega, ?_, by grind⟩)
          simp only [upd_same]
          rw [show i + 1 = P.n by omega, Nat.mod_self]
      have eb : Exec P W (block [.addN 50140 50131 50032, .inputSize 50141]) c c₂ 2 :=
        Exec.block_cons e₁ (Exec.block_cons e₂ (Exec.block_nil e₂.wb_right))
      have fin : ∀ a, a = 50137 ∨ a = 50131 → ∃ c₄, Exec P W (.instr (.copyN 50142 a)) c₃ c₄ 1 ∧
          c₄.nreg 50142 = c₃.nreg a ∧ keeps c₄ c [50140, 50141, 50142] := fun a ha =>
        ⟨_, Exec.copyN e₃.wb_right _ _, by simp, by grind⟩
      by_cases ha : (i + 1) % P.n < j
      · obtain ⟨c₄, e₄, v₄, r₄⟩ := fin 50137 (Or.inl rfl)
        refine ⟨c₄, _, auto .ifLtN_true _ (eb ;; e₃ ;; auto .ifLtN_true), by omega, ?_, r₄⟩
        grind [hostEdgeIdx]
      by_cases hb : j < (i + 1) % P.n
      · obtain ⟨c₄, e₄, v₄, r₄⟩ := fin 50137 (Or.inl rfl)
        refine ⟨c₄, _, auto .ifLtN_true _ (eb ;; e₃ ;; auto .ifLtN_false _ (auto .ifLtN_true)),
          by omega, ?_, r₄⟩
        grind [hostEdgeIdx]
      · obtain ⟨c₄, e₄, v₄, r₄⟩ := fin 50131 (Or.inr rfl)
        refine ⟨c₄, _, auto .ifLtN_true _ (eb ;; e₃ ;; auto .ifLtN_false _ (auto .ifLtN_false)),
          by omega, ?_, r₄⟩
        grind [hostEdgeIdx]


/-! ## The machine: `absKey` -/

/-- Output the point `onEdge (50142) (h - 1)`. -/
def outE : Stmt :=
  block [.constN 50210 1, .constN 50211 1, .copyN 50212 50142, .subN 50213 50202 50032]
/-- The abscissa of the top of the chain (a point of the slit). -/
def absTop : Stmt :=
  .instr (.constN 50120 0) ;; tvLoad 50211 ;; .instr (.constN 50210 1)
/-- The box block: the left side, the right side, or the slit. -/
def absBox : Stmt :=
  .ifLtN 50201 50082 (.instr (.constN 50210 0))
    (.ifLtN 50201 50084 (.instr (.constN 50210 2)) absTop)
/-- A tour vertex. -/
def absVtx : Stmt :=
  .instr (.subN 50120 50201 50081) ;; tvLoad 50211 ;; .instr (.constN 50210 1)
/-- Inside a tour edge. -/
def absTour : Stmt :=
  tvLoad 50130 ;; .instr (.addN 50120 50120 50032) ;; tvLoad 50136 ;;
    edgeIdxS ;; outE
/-- Inside a tour edge or the up-slit edge. -/
def absInt : Stmt :=
  block [.subN 50120 50201 50081, .addN 50143 50053 50053] ;;
    .ifLtN 50120 50143 absTour absTop

/-- **The primitive `absKey`.** -/
def absKey : Stmt := pHead ;; classify absBox absVtx absInt

theorem wr_absKey : wr Bprim absKey = true := by decide

theorem absTop_exec (c : Config)
    (hE : CEnv P W H C c) :
    runs P W absTop c (27 * H.length + 45) c', AbsRec P c' 50210 C.top.1 C.radius := by
  have e₁ := auto Exec.constN (P := P) hE.wb 50120 0
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sp, isp, lsp, vsp, -⟩ := auto tvLoad_exec _ (auto hE.step) (i := 0)
    (by simp) _ (dst := 50211)
  refine ⟨_, _, e₁ ;; e₂ ;; Exec.constN (P := P) e₂.wb_right 50210 1 (by have := hE.hW; omega), by omega, C.radius_pos, Or.inr (Or.inr ⟨by simp,
    C.abs_top_fst_lt_radius, sp, auto symPtIn_of_eq, lsp, ?_⟩)⟩
  rw [vsp, zero_add, walk_vtx_six]

theorem absBox_exec (c : Config)
    (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e)
    (hd : c.nreg 10502 = dirCode C.model e) (he : e < 6)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) :
    runs P W absBox c (27 * H.length + 50) c',
      AbsRec P c' 50210 (C.model.pos P.sheared ⟨e, hc⟩).1 C.radius := by
  have hne := ne_of_param_pos ht
  have hdir : dirCode C.model e ≠ 0 := by
    grind [dirCode]
  rw [chain_dirCode_small C he] at hdir
  have hW := hE.hW
  obtain ⟨-, e1, -, e3, -, e5, -⟩ := C.sidePt_box C.sideBeta (C.model.param P.sheared ⟨e, hc⟩)
  have hpos : C.model.pos P.sheared ⟨e, hc⟩ =
      (C.sideWalk C.sideBeta).sidePt e (C.model.param P.sheared ⟨e, hc⟩) := rfl
  by_cases h1 : e < 2
  · have he1 : e = 1 := by grind
    subst he1
    refine ⟨_, _, .ifLtN_true (by rw [h01, hE.r82]; omega) (auto Exec.constN hE.wb),
      by omega, C.radius_pos, Or.inl ⟨by simp, ?_⟩⟩
    rw [hpos, e1]
  by_cases h3 : e < 4
  · have he3 : e = 3 := by grind
    subst he3
    refine ⟨_, _, .ifLtN_false (by rw [h01, hE.r82]; omega) (.ifLtN_true
      (by rw [h01, hE.r84]; omega) (auto Exec.constN hE.wb)), by omega, C.radius_pos,
      Or.inr (Or.inl ⟨by simp, ?_⟩)⟩
    rw [hpos, e3]
  · have he5 : e = 5 := by grind
    subst he5
    obtain ⟨c', k', ex, hk⟩ := absTop_exec c hE
    refine ⟨c', _, .ifLtN_false (by rw [h01, hE.r82]; omega) (.ifLtN_false
      (by rw [h01, hE.r84]; omega) ex), by omega, ?_⟩
    grind

theorem absVtx_exec (c : Config)
    (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e) (he6 : 6 ≤ e)
    (hen : e < 2 * C.m + 7) (hpar : C.model.param P.sheared ⟨e, hc⟩ = 0) :
    runs P W absVtx c (27 * H.length + 45) c',
      AbsRec P c' 50210 (C.model.pos P.sheared ⟨e, hc⟩).1 C.radius := by
  have_e₁_2
  have_hv_3
  refine ⟨_, _, e₁ ;; e₂ ;; Exec.constN (P := P) e₂.wb_right 50210 1 (by have := hE.hW; omega), by omega, C.radius_pos, Or.inr (Or.inr ⟨by simp, ?_,
    sp, auto symPtIn_of_eq, lsp, ?_⟩)⟩
  · rw [hv]
    exact lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (by rwd [walk_vtx_tour]; exact C.vertex_mem_set (C.sideIdx_le _ _))).1 C.coordBound_lt_radius
  grind


theorem absInt_exec (c : Config)
    (hE : CEnv P W H C c) (hreg : HostRegular P.n H) (h01 : c.nreg 50201 = e)
    (h02 : c.nreg 50202 = hc) (he6 : 6 ≤ e) (hen : e < 2 * C.m + 7)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) (ht1 : C.model.param P.sheared ⟨e, hc⟩ < 1)
    (hhn : hc ≤ P.n) :
    runs P W absInt c (60 * H.length + 200) c',
      AbsRec P c' 50210 (C.model.pos P.sheared ⟨e, hc⟩).1 C.radius := by
  have hW := hE.hW
  have hNW := hE.NW
  have hNn := hE.n_eq
  have hmN := C.m_lt
  obtain_c₁
  have_hE₁
  by_cases hlt : e - 6 < 2 * C.m
  · set i := e - 6 with hi
    obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, s₁, i₁, l₁, v₁, x₁⟩ := auto tvLoad_exec c₁ hE₁ q20
      hlt.le (dst := 50130)
    have_e₃
    have_q02
    have_q32
    obtain ⟨q10, q11⟩ := q
    refine ⟨c₆, _, e₁ ;; auto .ifLtN_true _ (e₂ ;; e₃ ;; e₄ ;;
          e₅ ;; e₆), by omega, C.radius_pos, Or.inr (Or.inr ⟨q10,
      lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (by
        rw [pos_eq_sidePt]
        rw [show e = i + 6 by omega] at ht ht1 ⊢
        exact auto C.sideWalk_tour_pt_mem _ hlt.le _ ht.le)).1 C.coordBound_lt_radius,
      _, q11, ⟨hEi, by omega⟩, ?_⟩)⟩
    grind
  · have_he
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := absTop_exec c₁ hE₁
    refine ⟨c₂, _, e₁ ;; auto .ifLtN_false, by omega, ?_⟩
    subst_he
    rw [pos_eq_sidePt, show C.model.W = C.sideWalk C.sideBeta from rfl]
    grind


/-! ## The contracts -/

/-- The input condition of `absKey`: that of `leftSec` and a regular host. -/
def AbsKeyIn (P : Polygon) (W : ℕ) (C : Chain) (c : Config) : Prop :=
  LeftIn P W C c ∧ ∀ H', HostAt c.nmem (c.nmem (c.nreg 50200)) H' → HostRegular P.n H'

/-- The output condition of `absKey`: an abscissa record of the point of `(e, h)`, with the radius
of the chain's box. -/
def AbsKeyOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  AbsRec P c' 50210 (C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩).1 C.radius

/-- **Contract of `absKey`** (at most `16700` steps). -/
theorem absKey_meets : Meets absKey primBands (PrimPre AbsKeyIn) (PrimPost AbsKeyOut)
    (fun _ _ => 16700) := by
  refine prim_meets (by grind) wr_absKey ?_
  intro P W H C c₀ c hC hE ⟨⟨hen, ⟨hp0, hp1, hhn⟩, hy⟩, hreg⟩ hinp
  have_hn_2
  have hlen := hE.hlen
  obtain ⟨c'⟩ := classify_exec c₀ c hE hinp hen hp0 hhn hy
    (fun c₂ hE₂ g₂ d₂ he hpos => auto absBox_exec c₂ hE₂ (auto g₂ 50201))
    (fun c₂ hE₂ g₂ h6 hpar => auto absVtx_exec c₂ hE₂ (auto g₂ 50201))
    fun c₂ hE₂ g₂ _ h6 hpos => auto absInt_exec c₂ hE₂ (hreg H hC.1) (auto g₂ 50201)
      (auto g₂ 50202)
  grind [AbsKeyOut]

/-- **`absCmp`**: the bit `x₁ < x₂` of the abscissa records at `50201` and `50205` into `50210`. -/
def absCmp : Stmt :=
  .instr (.constN 50032 1) ;;
    .ifLtN 50201 50032
      (.ifLtN 50205 50032 (.instr (.constN 50210 0)) (.instr (.constN 50210 1)))
      (.ifLtN 50032 50201 (.instr (.constN 50210 0))
        (.ifLtN 50205 50032 (.instr (.constN 50210 0))
          (.ifLtN 50032 50205 (.instr (.constN 50210 1))
            (kbit 50202 50206 50202 0 50210))))

theorem wr_absCmp : wr Bprim absCmp = true := by decide

section
variable (h : AbsRec P c r x R)
include h

/-- The kind of an abscissa record is `0`, `1` or `2`. -/
theorem AbsRec.kind :
    c.nreg r ≤ 2 := by
  rcases h.2 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

theorem AbsRec.le :
    -R ≤ x ∧ x ≤ R := by
  grind [AbsRec]

end

/-- **Contract of `absCmp`** (at most `260` steps): for any abscissa records of `x₁`, `x₂` with a
common radius, the bit of `x₁ < x₂`. -/
theorem absCmp_meets : Meets absCmp primBands
    (fun P W c => P.GoodEnv ∧ P.n + 3 ≤ W ∧
      ∃ x₁ x₂ R, AbsRec P c 50201 x₁ R ∧ AbsRec P c 50205 x₂ R)
    (fun P c c' => ∀ x₁ x₂ R, AbsRec P c 50201 x₁ R → AbsRec P c 50205 x₂ R →
      BitIs c' 50210 (x₁ < x₂))
    (fun _ _ => 260) := by
  intro P W c hw ⟨hG, hW, y₁, y₂, R₀, hy₁, hy₂⟩ hroom
  have e₁ := auto Exec.constN (P := P) hw 50032 1
  set c₁ := { c with nreg := upd c.nreg 50032 1 } with hc₁
  have r₁ : keeps c₁ c [50032] := by grind
  have p₁ : c₁.nreg 50032 = 1 := by grind
  have k₁ := hy₁.kind
  have k₂ := hy₂.kind
  -- the answer as a function of the kinds, when it does not need the kernel
  have fin : ∀ v, v ≤ 1 → (∀ x₁ x₂ R : ℝ, AbsRec P c 50201 x₁ R → AbsRec P c 50205 x₂ R →
      (v = 1 ↔ x₁ < x₂)) → ∃ c₂, Exec P W (.instr (.constN 50210 v)) c₁ c₂ 1 ∧
      ∀ x₁ x₂ R : ℝ, AbsRec P c 50201 x₁ R → AbsRec P c 50205 x₂ R →
        BitIs c₂ 50210 (x₁ < x₂) := fun v hv hvt =>
    ⟨_, auto Exec.constN e₁.wb_right, fun x₁ x₂ R h₁ h₂ =>
      ⟨by grind, by grind⟩⟩
  have frame : ∀ c₂ k, Exec P W absCmp c c₂ k → Frame primBands c c₂ k := fun c₂ k ex =>
    auto frame_of_frameB (exec_frameB ex wr_absCmp)
  have u01 : c₁.nreg 50201 = c.nreg 50201 := by grind
  have u05 : c₁.nreg 50205 = c.nreg 50205 := by grind
  by_cases a0 : c.nreg 50201 < 1
  · by_cases b0 : c.nreg 50205 < 1
    · obtain_c₂_6
      have ex : Exec P W absCmp c c₂ _ :=
        e₁ ;; auto .ifLtN_true _ (auto .ifLtN_true)
      grind
    · obtain ⟨c₂, e₂, h₂⟩ := fin 1 le_rfl (by grind [AbsRec])
      have ex : Exec P W absCmp c c₂ _ :=
        e₁ ;; auto .ifLtN_true _ (auto .ifLtN_false)
      grind
  have t0 : ¬ c₁.nreg 50201 < c₁.nreg 50032 := by omega
  by_cases a2 : 1 < c.nreg 50201
  · obtain_c₂_6
    have ex : Exec P W absCmp c c₂ _ :=
      e₁ ;; .ifLtN_false t0 (auto .ifLtN_true)
    grind
  by_cases b0 : c.nreg 50205 < 1
  · obtain_c₂_6
    have ex : Exec P W absCmp c c₂ _ :=
      e₁ ;; .ifLtN_false t0 (auto .ifLtN_false _ (auto .ifLtN_true))
    grind
  by_cases b2 : 1 < c.nreg 50205
  · obtain ⟨c₂, e₂, h₂⟩ := fin 1 le_rfl fun x₁ x₂ R h₁ h₂ => by
      have hR := h₁.1
      rcases h₂.2 with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ <;> [omega; skip; omega]
      rcases h₁.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hx, -⟩ <;> [omega; omega; skip]
      grind
    have ex : Exec P W absCmp c c₂ _ :=
      e₁ ;; .ifLtN_false t0 (auto .ifLtN_false _ (auto .ifLtN_false _
        (auto .ifLtN_true)))
    grind
  obtain ⟨-, h₁⟩ := hy₁
  obtain ⟨-, h₂⟩ := hy₂
  rcases h₁ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, s₁, i₁, l₁, -⟩ <;> [omega; omega; skip]
  rcases h₂ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, s₂, i₂, l₂, -⟩ <;> [omega; omega; skip]
  have i₁' : c₁.SymPtIn 50202 s₁ := auto symPtIn_of_eq
  have i₂' : c₁.SymPtIn 50206 s₂ := auto symPtIn_of_eq
  obtain ⟨c₂, k₂', e₂, hk₂, f₂, b₂, t₂⟩ := auto kbit_exec (op := 0) (dst := 50210) hG hW c₁ e₁.wb_right
    _ _ _ _ _ l₁ l₂ l₁ i₁' i₂' i₁'
  have ex : Exec P W absCmp c c₂ _ :=
    e₁ ;; .ifLtN_false t0 (auto .ifLtN_false _ (auto .ifLtN_false _ (auto .ifLtN_false)))
  refine ⟨c₂, _, ex, by grind, fun x₁ x₂ R h₁ h₂ => ⟨b₂, ?_⟩, auto frame⟩
  rw [t₂]
  simp only [SignTest]
  obtain ⟨-, h₁⟩ := h₁
  obtain ⟨-, h₂⟩ := h₂
  rcases h₁ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, s₁', i₁'', -, v₁⟩ <;> [omega; omega; skip]
  rcases h₂ with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, s₂', i₂'', -, v₂⟩ <;> [omega; omega; skip]
  rw [symPtIn_unique i₁ i₁'', symPtIn_unique i₂ i₂'', v₁, v₂]
