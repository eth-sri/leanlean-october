module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimAbs
public import Chazelle.Core.SweepIoPrim

/-!
# The sweep (WP-D), stages 2–3: the symbolic point of a tour position (`symAt`)

A shot of the model of `C₁` from an end `a` of a chord of `N₂` (a walk position of the model of
`C₂`) needs `a` as a symbolic point of `Q` (an `Origin.sym`).  `symAt` (a primitive in the calling
convention of `SweepPrimDir`: descriptor in `50200`, position `(e, h)` in `50201, 50202`) returns
it in `50210 … 50212` for a tour position (`6 ≤ e < 2m + 6`) with a normalised height code
(`h = 0` iff the parameter is `0`):

* `h = 0`: the host point of the tour vertex `e - 6` (`tvLoad`);
* `h > 0`: the point `onEdge E (h - 1)` of the edge `E` of `Q` carrying the host edge
  (`edgeIdxS`), which is the point itself (`tour_abs` and the height of the code).

`callSym`: the call from the sweep's registers (`SweepIo.IRS` run step).
-/

namespace Chazelle.Core

namespace SweepPrim

open Machine Machine.Stmt Programs SignK

@[expose] public section

/-! ## The point -/

variable {H : Host} {C : Chain} {i hc e : ℕ}

/-- **A tour position inside an edge is the point `onEdge E (h - 1)`.** -/
theorem tour_pt {P : Polygon} (hG : P.GoodEnv) (hCP : C.P = H.poly P.sheared)
    (hreg : HostRegular P.n H) (hNn : C.P.n = (H.pts P.n).length) (hi : i < 2 * C.m)
    {s₁ s₂ : SymPt}
    (h1 : (H.pts P.n)[(C.s + C.sideIdx C.sideBeta i) % (H.pts P.n).length]? = some s₁)
    (h2 : (H.pts P.n)[(C.s + C.sideIdx C.sideBeta (i + 1)) % (H.pts P.n).length]? = some s₂)
    (hl₁ : s₁.Lt P.n) (hl₂ : s₂.Lt P.n)
    (hv₁ : s₁.eval P.sheared = C.model.W.vtx (i + 6))
    (hv₂ : s₂.eval P.sheared = C.model.W.vtx ((i + 1) + 6))
    (ht : 0 < C.model.param P.sheared ⟨i + 6, hc⟩) :
    hostEdgeIdx P.n s₁ s₂ < P.n ∧
      C.model.pos P.sheared ⟨i + 6, hc⟩ =
        (SymPt.onEdge (hostEdgeIdx P.n s₁ s₂) (hc - 1)).eval P.sheared := by
  obtain ⟨hE⟩ := auto tour_abs
  grind [SymPt.eval, Model.pos, Model.param]

/-! ## The machine -/

/-- Output the point `onEdge (50142) (h - 1)` into `50210 … 50212`. -/
def outS : Stmt := block [.constN 50210 1, .copyN 50211 50142, .subN 50212 50202 50032]

/-- A tour vertex: its host point. -/
def symVtx : Stmt := .instr (.subN 50120 50201 50081) ;; tvLoad 50210

/-- Inside a tour edge: the point of the edge of `Q` carrying the host edge. -/
def symInt : Stmt :=
  .instr (.subN 50120 50201 50081) ;; tvLoad 50130 ;;
    .instr (.addN 50120 50120 50032) ;; tvLoad 50136 ;; edgeIdxS ;; outS

/-- The core: by the (normalised) height code. -/
def symCore : Stmt := .ifLtN 50202 50032 symVtx symInt

/-- **The primitive `symAt`.** -/
def symAt : Stmt := pHead ;; symCore

theorem wr_symAt : wr Bprim symAt = true := by decide

theorem symVtx_exec {P : Polygon} {W : ℕ} (c : Config)
    (hE : CEnv P W H C c) (h01 : c.nreg 50201 = e) (he6 : 6 ≤ e)
    (hen : e < 2 * C.m + 7) (hpar : C.model.param P.sheared ⟨e, hc⟩ = 0) :
    runs P W symVtx c (27 * H.length + 41) c', ∃ s, c'.SymPtIn 50210 s ∧ s.Lt P.n ∧
        s.eval P.sheared = C.model.pos P.sheared ⟨e, hc⟩ := by
  have e₁ := Exec.subN (P := P) hE.wb 50120 50201 50081
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sp, isp, lsp, vsp, -⟩ := auto tvLoad_exec _ (hE.step e₁ (by decide)) (i := e - 6)
    (by simp [h01, hE.r81]) _ (dst := 50210)
  have_hv_3
  exact ⟨c₂, _, e₁ ;; e₂, by omega, sp, isp, lsp, by grind⟩

theorem symInt_exec {P : Polygon} {W : ℕ} (c : Config)
    (hE : CEnv P W H C c) (hreg : HostRegular P.n H) (h01 : c.nreg 50201 = e)
    (h02 : c.nreg 50202 = hc) (he6 : 6 ≤ e) (hen : e < 2 * C.m + 6)
    (ht : 0 < C.model.param P.sheared ⟨e, hc⟩) (hhn : hc ≤ P.n) :
    runs P W symInt c (60 * H.length + 200) c', ∃ s, c'.SymPtIn 50210 s ∧ s.Lt P.n ∧
        s.eval P.sheared = C.model.pos P.sheared ⟨e, hc⟩ := by
  have hW := hE.hW
  have hNn := hE.n_eq
  have hNW := hE.NW
  have hmN := C.m_lt
  set i := e - 6 with hi
  have hlt : i < 2 * C.m := by omega
  have_e₁_4
  have q20 : c₁.nreg 50120 = i := by
    show upd c.nreg 50120 (c.nreg 50201 - c.nreg 50081) 50120 = i
    rw [upd_same, h01, hE.r81]
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, s₁, i₁, l₁, v₁, x₁⟩ := auto tvLoad_exec c₁ (hE.step e₁ (by decide)) q20
    hlt.le (dst := 50130)
  have_e₃
  have q02 : c₅.nreg 50202 = hc := by
    rwd [r₅, f₄.1, hc₃]
    simp only
    rwd [upd_other, f₂.1, hc₁]
    grind
  have q32 : c₅.nreg 50032 = 1 := by
    rwd [r₅, hE₄.r32]
  obtain ⟨hEi⟩ := tour_pt hE.hG hE.hP hreg hNn hlt x₁ x₂ l₁ l₂ v₁ v₂ (show 0 < C.model.param P.sheared ⟨i + 6, hc⟩ by
      grind)
  have_hc1_2
  obtain ⟨c₆, k₆, e₆, hk₆⟩ : runsEq P W outS c₅ 3 c₆,
    c₆.SymPtIn 50210 (.onEdge (hostEdgeIdx P.n s₁ s₂) (hc - 1)) := by
    unfold outS
    have hw₅ := e₅.wb_right
    exec_block
    all_goals grind [Config.SymPtIn]
  have ex : Exec P W symInt c c₆ (1 + (k₂ + (1 + (k₄ + (k₅ + k₆))))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆
  grind [SymPt.Lt]

/-- The input condition of `symAt`: a tour position with a normalised height code, a regular
host. -/
def SymIn (P : Polygon) (_ : ℕ) (C : Chain) (c : Config) : Prop :=
  6 ≤ c.nreg 50201 ∧ c.nreg 50201 < 2 * C.m + 6 ∧
    C.model.ProperPos P.sheared P.n ⟨c.nreg 50201, c.nreg 50202⟩ ∧
    (c.nreg 50202 = 0 ↔ C.model.param P.sheared ⟨c.nreg 50201, c.nreg 50202⟩ = 0) ∧
    ∀ H', HostAt c.nmem (c.nmem (c.nreg 50200)) H' → HostRegular P.n H'

/-- The output condition of `symAt`: the symbolic point of the position. -/
def SymOut (P : Polygon) (C : Chain) (c c' : Config) : Prop :=
  ∃ s, c'.SymPtIn 50210 s ∧ s.Lt P.n ∧
    s.eval P.sheared = C.model.pos P.sheared ⟨c.nreg 50201, c.nreg 50202⟩

/-- **Contract of `symAt`.** -/
theorem symAt_meets : Meets symAt primBands (PrimPre SymIn) (PrimPost SymOut)
    (fun _ _ => 1000 + 60 * 0 + 30000) := by
  refine prim_meets (K := 30200) (by grind) wr_symAt ?_
  intro P W H C c₀ c hC hE ⟨h6, hen, ⟨hp0, hp1, hhn⟩, hnorm, hreg⟩ hinp
  have hlen := hE.hlen
  have_i01
  unfold SymOut symCore
  by_cases hz : c.nreg 50202 < c.nreg 50032
  · obtain ⟨c', k, ex, hk, s, hs⟩ := auto symVtx_exec c hE i01 h6 _ (hnorm.1 (by rw [← i02]; rw [hE.r32] at hz; omega))
    exact ⟨c', _, .ifLtN_true hz ex, by omega, s, hs⟩
  · have hc0 : c₀.nreg 50202 ≠ 0 := by rw [← i02]; rw [hE.r32] at hz; omega
    obtain ⟨c', k, ex, hk, s, hs⟩ := auto symInt_exec c hE (hreg H hC.1)
    exact ⟨c', _, .ifLtN_false hz ex, by omega, s, hs⟩

end

end SweepPrim

namespace SweepEv

open Machine Machine.Stmt Programs SweepIo SweepPrim

@[expose] public section

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- A symbolic point survives a copy of its three words. -/
theorem symPtIn_transport {c c' : Config} {r r' : ℕ} {s : SymPt} (h : c.SymPtIn r s)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) : c'.SymPtIn r' s := by
  cases s with
  | vtx i => grind [Config.SymPtIn]
  | onEdge e k => grind [Config.SymPtIn]

/-- `symAt` on the descriptor `dsc`, the position `(re, rh)`, output at `o … o + 2`. -/
def callSym (dsc re rh o : ℕ) : Stmt :=
  callP [(50200, dsc), (50201, re), (50202, rh)] symAt [(o, 50210), (o + 1, 50211), (o + 2, 50212)]

set_option maxRecDepth 20000 in
theorem callSym_irs {dsc re rh o : ℕ} {C : Chain} (hI : IInv W c₀ c)
    (hctx : ChainCtx P W c dsc C)
    (hr : 240000 ≤ dsc ∧ dsc < 250000 ∧ 240000 ≤ re ∧ re < 250000 ∧ 240000 ≤ rh ∧ rh < 250000)
    (ho : 240700 ≤ o ∧ o + 2 < 250000) (h6 : 6 ≤ c.nreg re) (hen : c.nreg re < 2 * C.m + 6)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg re, c.nreg rh⟩)
    (hnorm : c.nreg rh = 0 ↔ C.model.param P.sheared ⟨c.nreg re, c.nreg rh⟩ = 0)
    (hroom : c.nreg ALLOC + 31006 ≤ W) :
    IRS P W c₀ (callSym dsc re rh o) c 31006
      (fun c' => (∃ s, c'.SymPtIn o s ∧ s.Lt P.n ∧
          s.eval P.sheared = C.model.pos P.sheared ⟨c.nreg re, c.nreg rh⟩) ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → (r < o ∨ o + 2 < r) → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  refine (callP_irs symAt_meets
      primBands_oracle hI
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (by grind)
      (fun c₁ hm hA e1 e2 => by
        simp_mem_cons
        refine primPre_of (auto hctx.transport) ⟨?_, ?_, ?_, ?_, ?_⟩
        · omega
        · omega
        · grind
        · grind
        · rw [hm, g0]; exact hctx.hostReg)
      (by omega)).mono (by simp) ?_
  rintro_c
  obtain ⟨g0, g1, g2⟩ := e1
  obtain ⟨k0, k1, k2⟩ := f1
  obtain_H_2
  obtain ⟨s, hs, hsl, hse⟩ := hpost H C (by rwa [hm, g0])
  rw [g1, g2] at hse
  refine ⟨⟨s, auto symPtIn_transport, hsl, hse⟩, fun r hr h0 hra => hk r hr
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]; omega)
    hra, hA, hm'⟩
