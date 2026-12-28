module

public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLHit
public import Chazelle.Core.RestoreTShot

/-!
# The sweep RAM (WP-D), answers: the local hit, part 2 (arcs, holes, shot)

The facts the shot wrapper needs: the gathered arcs are pieces of weight at most `γ`
(`nArc_piece`), the holes at a position on a vertical box side (`boxHole`), the shot block.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam WalkEmbed
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)
open OracleQ (sj sk ek succP predP)

@[expose] public section

variable {n γ a e h E : ℕ} {C : Chain} {N : NF} {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ}
  {X : MemCtx} {Ok : Polygon → Model → Prop} {rs : List ℕ} {σ t R₀ : ℝ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Heights of walk positions -/

/-- **A position with a positive parameter off the horizontal box edges** lies strictly inside the
height band of the box. -/
theorem pos_abs_lt (C : Chain) (Q : Polygon) {x : WPos}
    (he : x.edge < C.model.W.n) (hp : C.model.ProperPos Q n x)
    (h0 : 0 < C.model.param Q x) (hb : x.edge ≠ 0 ∧ x.edge ≠ 2 ∧ x.edge ≠ 4) :
    |(C.model.pos Q x).2| < C.radius := by
  have_hn_2
  have_hpos
  set t := C.model.param Q x
  have ht1 := hp.2.1
  have hT := C.top_snd_lt_radius
  have hT' : -C.radius < C.top.2 := by
    have := lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set C.top_mem_set).2 C.coordBound_lt_radius
    grind
  obtain ⟨-, b1, -, b3, -, b5, b6⟩ := C.sidePt_box C.sideBeta t
  rcases (by omega : x.edge = 1 ∨ x.edge = 3 ∨ x.edge = 5 ∨ (6 ≤ x.edge ∧ x.edge < 2 * C.m + 6) ∨
    x.edge = 2 * C.m + 6) with h | h | h | ⟨h1⟩ | h
  · rw [hpos, h, b1]; simp only; rw [abs_lt]; constructor <;> nlinarith
  · rw [hpos, h, b3]; simp only; rw [abs_lt]; constructor <;> nlinarith
  · rw [hpos, h, b5]; simp only; rw [abs_lt]; constructor <;> nlinarith
  · exact lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (by
        rw [hpos, show x.edge = (x.edge - 6) + 6 by omega]
        exact C.sideWalk_tour_pt_mem C.sideBeta (by omega) (by omega) hp.1 ht1)).2 C.coordBound_lt_radius
  · rw [hpos, h, b6]; simp only; rw [abs_lt]; constructor <;> nlinarith

/-! ## The gathered arcs are pieces -/

/-- **The normalised arc of a valid normal form** is a piece of the shot of weight at most `γ`. -/
theorem nArc_piece (hP : C.P.Simple) (hNF : C.model.IsNF P.sheared N)
 (hsg : C.model.Semigranular (N.F C.model P.sheared) γ)
    (ha : a < N.arcs.length) :
    ShotList.PieceOK C.model P.sheared P.n (nArc C.model P.sheared N a) ∧
      C.model.arcWt (C.model.key P.sheared (nArc C.model P.sheared N a).1)
        (C.model.key P.sheared (nArc C.model P.sheared N a).2) ≤ γ := by
  obtain ⟨⟨hps, hse, -⟩, ⟨hpe, hee, -⟩⟩ := arc_end_facts hP hNF ha
  obtain ⟨-, -, -, reg, hRC, -, hArcs, -⟩ := hNF
  obtain ⟨hreg, harc⟩ := hArcs.1 a ha
  have endok : ∀ u : WPos, C.model.ProperPos P.sheared P.n u →
      u.edge < C.model.W.n →
      ShotList.NormPos C.model P.sheared P.n (C.model.normOf P.sheared u) ∧
        (C.model.normOf P.sheared u).edge < C.model.W.n ∧
        ((C.model.normOf P.sheared u).hgt = 0 ∨
          C.model.InnerPt (C.model.pos P.sheared
            (C.model.normOf P.sheared u))) := by
    intro u hu hue
    obtain ⟨hN, he', hpos', -, hcase⟩ := Restore.normOf_facts hu
    refine ⟨hN, by omega, ?_⟩
    rcases hcase with h | h
    · omega
    · right
      set v := C.model.normOf P.sheared u
      exact Restore.innerPt_chain_walk C P.sheared (by omega) hN.1.1 hN.1.2.1.le
        (pos_abs_lt C P.sheared (by omega) hN.1 h (by
          refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
          · have := Model.param_horizontal (Q := P.sheared) (x := v)
              (ShootCut.box_horizontal (C := C) (by omega))
            linarith))
  obtain ⟨n1, n2, n3⟩ := endok _ hps hse
  obtain ⟨m1, m2, m3⟩ := endok _ hpe hee
  refine ⟨⟨n1, m1, n2, m2, n3, m3⟩, ?_⟩
  unfold_nArc
  exact (arcWt_le_weight _ harc).trans (hsg _ (hRC.1 _ hreg))

/-! ## The hole at a position on a vertical side of the box -/

/-- **The edge of a position inside a vertical side of the box** is a hole covering it, near it. -/
theorem boxHole_ok (C : Chain) (hP : C.P.Simple) (Q : Polygon) (he : e = 1 ∨ e = 3)
    (h0 : 0 < C.model.param Q ⟨e, h⟩) (h1 : C.model.param Q ⟨e, h⟩ < 1) :
    Restore.Cover C.model Q [(⟨e, 0⟩, ⟨e + 1, 0⟩)] (C.model.pos Q ⟨e, h⟩) ∧
      Restore.Near C.model Q [(⟨e, 0⟩, ⟨e + 1, 0⟩)] (C.model.pos Q ⟨e, h⟩) := by
  have_hn_2
  have hm := C.one_le
  have kv : ∀ q : ℕ, C.model.key Q ⟨q, 0⟩ = q := by grind [Model.key, Model.param]
  have k0 := kv e
  have k1 : C.model.key Q ⟨e + 1, 0⟩ = ((e + 1 : ℕ)) := by grind
  refine ⟨fun p t hp ht0 ht1 hz => ?_, fun g hg p τ hp hτ0 hτ1 hc => ?_⟩
  · obtain ⟨rfl, rfl⟩ := SweepPrim.wall_unique C hP he h0 h1 hp ht0 ht1 hz
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    grind [sideInArc]
  · obtain ⟨t₂, h20, h21, h2⟩ := Restore.edge_keys C.model.W (e := e) (by omega) hp hτ0 hτ1
      (by rwd [Nat.mod_eq_of_lt]; grind)
    exact ⟨e, by omega, ⟨_, h0.le, h1.le, rfl⟩, t₂, h20, h21, h2⟩

/-! ## The shot as a run step -/

/-- The shot block of the answers. -/
def RS : ℕ := 241300

attribute [grind =] RS

theorem regsOK_RS : ShotList.RegsOK RS := by
  unfold ShotList.RegsOK RS; norm_num

/-- **The shot** as a run step: the post `ShotPost`, writing only the oracle bands and the shot
block `RS … RS + 299`. -/
theorem shot_irs
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) (hI : IInv W c₀ c) (pre : ShotList.ShotPre X Ok RS P W c)
    (hroom : c.nreg ALLOC + ShotList.shotCost (F (c.nreg (RS + 7))) (c.nreg (RS + 2)) ≤ W) :
    IRS P W c₀ (ShotList.shotList sh RS) c (ShotList.shotCost (F (c.nreg (RS + 7))) (c.nreg (RS + 2)))
      (fun c' => ShotList.ShotPost RS P c c' ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ ALLOC → ¬ (RS ≤ r ∧ r < RS + 300)) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  obtain ⟨c', k, ex, hk, hpost, hfr⟩ := ShotList.shotList_execR hsh hBs hXl regsOK_RS c hI.hw pre hroom
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hfr
  have hio : ∀ r, bandOf r ∉ ioBands → bandOf r ∉ oracleBands ∧ ¬ (RS ≤ r ∧ r < RS + 300) :=
    fun r hr => ⟨by grind, fun h => hr (by
      rw [band_sw (by unfold RS at h; omega) (by unfold RS at h; omega)]; exact bSweep_mem)⟩
  refine ⟨c', k, ex, hk, ⟨ex.wb_right, fun q hq => ?_, le_trans hI.hA f6,
    fun a ha => (f3 a (lt_of_lt_of_le ha hI.hA)).trans (hI.hm a ha),
    fun a ha => (f4 a (lt_of_lt_of_le ha hI.hA)).trans (hI.hrm a ha)⟩,
    ⟨by grind, by grind,
      f5, f6, f7⟩, hpost, by omega, f6, f3⟩
  unfold IFix at hq
  rw [f1 q (not_oracle_sw (by omega) (by omega)) (by grind)
    (by unfold RS; omega)]
  exact hI.hin q hq

/-! ## Transport of the context -/

/-- **The local-hit context survives** a step keeping its registers, the memory below the
allocator, and not lowering the allocator. -/
theorem LCtx.transport {C : Chain} {N : NF} {E : ℕ} {c c' : Config} (h : LCtx P W C N E c)
    (hr : agreesOn r c' c, r = lMD ∨ r = lCD ∨ r = lNF ∨ r = TBR ∨ r = TLR)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hA : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    LCtx P W C N E c' := by
  obtain ⟨hG, hWh, hctx, hcd, hmd, hmwf, hm0, hP, hNW, hE, hNF, htab, hbig, hTB, hTW⟩ := h
  have rCD := hr lCD (Or.inr (Or.inl rfl))
  have rTB := hr TBR (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rcases hmd with ⟨-, H, C', hC', hMC⟩ | ⟨h1, -⟩
  swap
  · omega
  obtain ⟨w1⟩ := ShotList.modelDesc_keep hmwf hm0 hC' hm hA
  refine ⟨hG, hWh, hctx.transport rCD hm hA, by rw [rCD, hr lMD (Or.inl rfl), hcd], ?_, by grind,
    by grind, hP, by rw [hr lNF (Or.inr (Or.inr (Or.inl rfl)))]; exact hNW.transport (by grind),
    by omega, hNF, by grind, by grind, by rwa [rTB],
    by rw [rTB, hr TLR (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]; omega⟩
  all_goals grind [ModelDescAt]

/-! ## The gather of the three regions -/

/-- The gather of the list at `lL` (three regions). -/
def lhGather : Stmt := block [.copyN gNF lNF, .copyN gL lL, .copyN gC K3] ;; gather lCD

/-- The registers of the gather call. -/
def GCall (r : ℕ) : Prop := sw 1000 ≤ r ∧ r ≤ sw 1021

attribute [grind =] GCall

section
variable (hI : IInv W c₀ c) (hK : Consts c₀)
include hI hK

set_option maxRecDepth 20000 in
/-- **The gather of the three regions** of the local hit. -/
theorem lhGather_irs
    (hL : LCtx P W C N E c) (hrs3 : rs.length = 3)
    (hrs : ∀ r ∈ rs, r < N.nRegions)
    (hlist : ∀ i, i < 3 → c.nmem (c.nreg lL + i) = rs.getD i 0)
    (hLA : c.nreg lL + 3 ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + (3 + gatherK N rs) ≤ W) :
    IRS P W c₀ lhGather c (3 + gatherK N rs) (fun c' =>
      c'.nreg gBase = c.nreg ALLOC ∧ c'.nreg gK = (regArcs N rs).length ∧
      c'.nreg ALLOC = c.nreg ALLOC + 4 * (regArcs N rs).length ∧
      (∀ k, k < (regArcs N rs).length → ShotList.arcAt c'.nmem (c.nreg ALLOC) k =
        nArc C.model P.sheared N ((regArcs N rs).getD k 0)) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ GCall r → r ≠ ALLOC)) := by
  refine IRS.seq (K₂ := gatherK N rs) (IRS.block _ hI (by grind [okB, okI])) ?_ |>.mono (by simp) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have v1 : c₁.nreg gNF = c.nreg lNF ∧ c₁.nreg gL = c.nreg lL ∧ c₁.nreg gC = 3 := by
    rw [hc1]
    refine_script
    · simp only [regB, regI, upd, gNF, gL, gC, lNF, lL, K3, sw]; simp
    · simp only [regB, regI, upd, gNF, gL, gC, lNF, lL, K3, sw]; simp
    · simp only [regB, regI, upd, gNF, gL, gC, lNF, lL, K3, sw]; exact (hK.fix hI).2.2.2.2.2.2
  have k1 : keeps c₁ c [gNF, gL, gC] := by
    intro r h1 h2 h3; rw [hc1]
    exact regB_other _ _ _ (by grind [dstI])
  have_hm1
  have_hA1
  have hL1 : LCtx P W C N E c₁ := by grind [LCtx.transport]
  refine (gather_irs hI₁ hK hL1.hctx (by grind) hL1.hP hL1.hNF hL1.hNW
    (by grind) hL1.hE hrs
    (by grind)
    (by omega) (by omega)
    (by omega)).mono le_rfl ?_
  rintro c' ⟨⟨w1, w2, w3, w4, w5, w6, -⟩, -⟩
  rw [hA1] at w1 w3 w4 w5
  refine ⟨w1, w2, w3, w4, by grind, fun r hr hg hra => ?_⟩
  rw [w6 r hr (by grind) hra]
  exact k1 r (by grind)
    (by grind) (by grind)

/-! ## The holes -/

def lO : ℕ := sw 1120

/-- The hole of a position on a vertical box side: its edge. -/
def boxL : List Instr := [.constN 241309 1, .copyN 241310 lE, .addN 241311 lE K1]

/-- The holes at `x`: the edge on a vertical box side, else `chainH`. -/
def lhHoles : Stmt :=
  .ifLtN lE K6 (block boxL)
    (block [.copyN 243005 lE, .copyN 243006 lH] ;; normS lCD 243005 243006 lO ;;
      block [.copyN 243020 lCD, .constN 243022 0, .constN 243023 1] ;; chainH)

/-- The registers the holes write (outside the oracle bands). -/
def HSet (r : ℕ) : Prop := (241309 ≤ r ∧ r ≤ 241315) ∨ (243000 ≤ r ∧ r < 243200) ∨ r = lO ∨
  r = lO + 1

attribute [grind =] lO HSet

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The holes** at the position `x = (lE, lH)`. -/
theorem lhHoles_irs (hctx : ChainCtx P W c lCD C)
    (he : c.nreg lE < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg lE, c.nreg lH⟩)
    (hy : |(C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩).2| < C.radius)
    (hloc : (c.nreg lE = 1 ∨ c.nreg lE = 3) ∨
      (6 ≤ c.nreg lE ∧ C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩ ∈ C.set))
    (hroom : c.nreg ALLOC + 11200 ≤ W) :
    IRS P W c₀ lhHoles c 11200 (fun c' =>
      HoleOut C.model P.sheared c' (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ HSet r → r ≠ ALLOC) ∧
      c'.nreg ALLOC = c.nreg ALLOC ∧ c'.nmem = c.nmem) := by
  have hK₀ := hK.fix hI
  obtain ⟨k0, k1, k6, k4, k5, k2, k3⟩ := hK₀
  set x : WPos := ⟨c.nreg lE, c.nreg lH⟩ with hx
  have_hn_2
  have hm1 := C.one_le
  unfold lhHoles
  by_cases hbox : c.nreg lE < c.nreg K6
  · rw [k6] at hbox
    refine (IRS.ifT (by omega) (IRS.block _ hI (by
        simp only [boxL, okB, okI, regI, upd, lE, K1, sw]
        grind))).mono (by simp [boxL]) ?_
    rintro c' rfl
    have v9 : regB c.nmem boxL c.nreg 241309 = 1 := by
      simp only [boxL, regB, regI, upd, lE, K1, sw]; simp
    have v10 : regB c.nmem boxL c.nreg 241310 = c.nreg lE := by
      simp only [boxL, regB, regI, upd, lE, K1, sw]; simp
    have v11 : regB c.nmem boxL c.nreg 241311 = c.nreg lE + 1 := by
      simp only [boxL, regB, regI, upd, lE, K1, sw]; grind
    have vo : ∀ r, r ≠ 241309 → r ≠ 241310 → r ≠ 241311 → regB c.nmem boxL c.nreg r = c.nreg r :=
      fun r h1 h2 h3 => regB_other _ _ _ (by grind [boxL, dstI])
    set c' := { c with nreg := regB c.nmem boxL c.nreg } with hc'
    have hl : ShotList.holeList c' 241300 = [(⟨c.nreg lE, 0⟩, ⟨c.nreg lE + 1, 0⟩)] := by
      grind [ShotList.holeList, ShotList.holeAt]
    obtain ⟨hcov⟩ := boxHole_ok C hctx.2.2.2.2.1 P.sheared (by omega) (ShootCut.box_param_pos' C P.sheared hbox hpp.1 hy) hpp.2.1
    grind [HoleOut]
  · -- a point of the chain: `chainH`
    rw [k6] at hbox
    have hxC : C.model.pos P.sheared x ∈ C.set := by
      grind
    refine (IRS.ifF (by omega) ?_).mono (K := 11198) (by omega) fun _ h => h
    -- copy the position
    have hok1 : okB W c.nmem [.copyN 243005 lE, .copyN 243006 lH] c.nreg :=
      ⟨iscr_sw (by norm_num) (by norm_num), iscr_sw (by norm_num) (by norm_num), trivial⟩
    refine IRS.seq (IRS.block _ hI hok1) ?_ |>.mono (K := 2 + (11015 + (3 + 100))) (by omega)
      fun _ h => h
    rintro c₁ hI₁ - - hc1
    have v15 : c₁.nreg 243005 = c.nreg lE := by
      rw [hc1]; simp only [regB, regI, upd, lE, lH, sw]; simp
    have v16 : c₁.nreg 243006 = c.nreg lH := by
      rw [hc1]; simp only [regB, regI, upd, lE, lH, sw]; simp
    have k1o : keeps c₁ c [243005, 243006] := by
      intro r h1 h2; rw [hc1]
      exact regB_other _ _ _ (by grind [dstI])
    have_hm1
    have_hA1
    have hctx1 : ChainCtx P W c₁ lCD C := hctx.transport (by grind) (by grind) hA1.ge
    -- normalise it
    refine IRS.seq (normS_exact (normS_irs hI₁
      (hK.fix hI₁) hctx1 (by grind)
      (by grind)
      (by omega) (by grind) (by omega)
      (by omega)) (by grind)) ?_
    rintro c₂ hI₂ - - ⟨⟨n25, n26, k2, -⟩, hA2, hm2⟩
    obtain ⟨hNP, hne, hnpos, -, hncase⟩ := Restore.normOf_facts hpp
    have hu2 : (⟨c₂.nreg 243005, c₂.nreg 243006⟩ : WPos) = C.model.normOf P.sheared x := by
      rw [n25, n26, v15, v16]; unfold nhgt
      rcases hn' : C.model.normOf P.sheared x with ⟨e'⟩
      grind
    have hctx2 := hctx1.transport
      (k2 _ (not_oracle_sw (by grind) (by grind))
        (by grind) (by grind) (by grind)
        (by grind)) (by grind) hA2.ge
    -- the descriptor and the constants
    refine IRS.seq (IRS.block _ hI₂ ⟨iscr_sw (by norm_num) (by norm_num), ⟨by grind, Nat.zero_le _⟩,
          ⟨by grind, by omega⟩, trivial⟩) ?_
    rintro c₃ hI₃ - - hc3
    have v20 : c₃.nreg 243020 = c₂.nreg lCD := by
      rw [hc3]; simp only [regB, regI, upd, lCD, sw]; simp
    have k3o : keeps c₃ c₂ [243020, 243022, 243023] := by
      intro r h1 h2 h3; rw [hc3]
      exact regB_other _ _ _ fun i hi => by
        simp_mem_cons_3
        rcases hi with rfl | rfl | rfl <;> simp only [dstI] <;> omega
    have_hm3
    have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := k3o _ (by grind) (by grind)
      (by grind)
    have h35 : c₃.nreg 243005 = c₂.nreg 243005 := by grind
    obtain ⟨-, -, hwf, ⟨H, hCD, -⟩, hP, hWm⟩ := hctx2
    -- the holes
    obtain ⟨c', k, ex, hk, hout, hOut⟩ := chainH_exec hI₃.hw
      (by rwa [v20, hm3]) (by rw [v20, hA3]; exact hwf.1) hP hWm (by rw [hc3]; simp only [regB, regI, upd, lCD, sw]; simp) (by rw [hc3]; simp only [regB, regI, upd, lCD, sw]; simp)
      (by rw [h35, show c₃.nreg 243006 = c₂.nreg 243006 by grind, hu2]; exact hNP.1) (by omega)
      (by grind) (by grind)
    have hHL : ∀ r, r ∈ holeL → HSet r := by
      intro r hr
      simp_holeL
      unfold HSet; omega
    refine IRS.ofExec hI₃ ex (by omega) (fun r hr hra => hOut.1 r fun h => hr (by
      have := hHL r h; rcases this with h | h | h | h <;> grind)) hOut.2.1
      (fun a _ => by rw [hOut.2.2.1]) hOut.2.2.2.1 hOut.2.2.2.2
      (by rw [hOut.1 ALLOC fun h => by have := hHL _ h; unfold HSet ALLOC lO sw at this; omega])
      (by rw [hOut.1 ALLOC fun h => by have := hHL _ h; unfold HSet ALLOC lO sw at this; omega];
          omega) ⟨?_, fun r hr hh hra => ?_, ?_, ?_⟩
    · grind
    · rw [hOut.1 r (by grind), k3o r (by grind)
        (by grind) (by grind),
        k2 r hr (by grind) (by grind)
          (by grind) hra,
        k1o r (by grind) (by grind)]
    · rw [hOut.1 ALLOC fun h => by have := hHL _ h; unfold HSet ALLOC lO sw at this; omega, hA3, hA2,
        hA1]
    · rw [hOut.2.2.1, hm3, hm2, hm1]

end

/-! ## The shot and its hit -/

/-- The hit of a shot at a set off the domain containing the exit point is the exit point. -/
theorem firstHit_exit (C : Chain) {A : Set Point} {z : Point} (hσ : σ = 1 ∨ σ = -1)
    (hzt : z.2 ≤ C.top.2) (hf : C.FreeAt z σ) (hA : A ⊆ C.domᶜ) (hF : FirstHit A z σ t)
    (hT : rayPt z σ (C.hitParam z σ) ∈ A) : t = C.hitParam z σ := by
  obtain ⟨hT0, -, hdom⟩ := Merge.hit_of_freeAt C hzt hσ hf
  grind [FirstHit]

/-- The shot block preparation. -/
def shPrepL : List Instr :=
  [.copyN 241300 lMD, .copyN 241301 gBase, .copyN 241302 gK, .constN 241303 2, .copyN 241304 lE,
    .copyN 241305 lH, .copyN 241306 lD, .copyN 241307 (sw 5), .copyN 241308 (sw 10)]

/-- Offer the hit of the shot. -/
def lhOffer : Stmt := .ifLtN K0 241320 (offerF accA lCD 241321 241322 lT lD lN lO) .skip

/-- The shot of the local hit and the offer of its hit. -/
def lhShotOffer (sh : Stmt) : Stmt :=
  block shPrepL ;; ShotList.shotList sh RS ;; lhOffer

theorem shPrepL_val (m f : ℕ → ℕ) :
    regB m shPrepL f 241300 = f lMD ∧ regB m shPrepL f 241301 = f gBase ∧
    regB m shPrepL f 241302 = f gK ∧ regB m shPrepL f 241303 = 2 ∧
    regB m shPrepL f 241304 = f lE ∧ regB m shPrepL f 241305 = f lH ∧
    regB m shPrepL f 241306 = f lD ∧ regB m shPrepL f 241307 = f (sw 5) ∧
    regB m shPrepL f 241308 = f (sw 10) ∧
    (∀ q, (q < 241300 ∨ 241308 < q) → regB m shPrepL f q = f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => regB_other _ _ _ fun i hi => by
    simp only [shPrepL, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]⟩ <;>
  · simp only [shPrepL, regB, regI, upd, lMD, gBase, gK, lE, lH, lD, sw]; simp

/-- The cost of the shot and its offer. -/
def shotOfferK (Fg K : ℕ) : ℕ := 9 + (ShotList.shotCost Fg K + (offerFK + 2))

attribute [grind =] shotOfferK

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The shot of the local hit** and the offer of its hit (filtered). -/
theorem lhShotOffer_irs
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {Mod : ℕ → Chain}
    {L : Set ℝ} (hI : IInv W c₀ c) (hK : Consts c₀) (hL : LCtx P W C N E c)
    (hX : X.holds P c₀.nmem (c₀.nreg (sw 10)) (c₀.nreg ALLOC))
    (hcap : c₀.nreg (sw 5) ≤ X.cap P c₀.nmem (c₀.nreg (sw 10)))
    (hOk : Ok P C.model)
    (hsg : C.model.Semigranular (N.F C.model P.sheared) (c₀.nreg (sw 5)))
    (he : c.nreg lE < C.model.W.n)
    (hpp : C.model.ProperPos P.sheared P.n ⟨c.nreg lE, c.nreg lH⟩)
    (hy : |(C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩).2| < C.radius)
    (hrs : ∀ a ∈ regArcs N rs, a < N.arcs.length)
    (hgK : c.nreg gK = (regArcs N rs).length)
    (hAB : c.nreg gBase + 4 * (regArcs N rs).length ≤ c.nreg ALLOC)
    (harcs : ∀ k, k < (regArcs N rs).length → ShotList.arcAt c.nmem (c.nreg gBase) k =
      nArc C.model P.sheared N ((regArcs N rs).getD k 0))
    (hho : HoleOut C.model P.sheared c (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩))
    (hacc : AccOK P accA Mod R₀ (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩)
      (dirOf (c.nreg lD)) L c)
    (htag : c.nreg lT ≤ 2) (hMod : Mod (c.nreg lT) = C) (hR : C.radius = R₀)
    (hn : c.nreg lN = 2 * C.m + 7)
    (hroom : c.nreg ALLOC + shotOfferK (F (c₀.nreg (sw 5))) (regArcs N rs).length ≤ W) :
    IRS P W c₀ (lhShotOffer sh) c (shotOfferK (F (c₀.nreg (sw 5))) (regArcs N rs).length)
      (fun c' => ∃ L', AccOK P accA Mod R₀ (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩)
          (dirOf (c.nreg lD)) L' c' ∧
        (L' = L ∨ ∃ τ, L' = insert τ L ∧ 0 < τ ∧
          C.OnCB (rayPt (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) (dirOf (c.nreg lD)) τ)) ∧
        (C.FreeAt (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) (dirOf (c.nreg lD)) →
          (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩).2 ≤ C.top.2 →
          rayPt (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) (dirOf (c.nreg lD))
              (C.hitParam (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) (dirOf (c.nreg lD))) ∈
            ShotList.loSet C.model P.sheared c.nmem (c.nreg gBase) (regArcs N rs).length
              (ShotList.holeList c RS) →
          C.hitParam (C.model.pos P.sheared ⟨c.nreg lE, c.nreg lH⟩) (dirOf (c.nreg lD)) ∈ L') ∧
        (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ (RS ≤ r ∧ r < RS + 300) → (r < accA ∨ accA + 12 < r) →
          r ≠ lO → r ≠ lO + 1 → r ≠ ALLOC) ∧
        c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  set x : WPos := ⟨c.nreg lE, c.nreg lH⟩ with hx
  set z := C.model.pos P.sheared x with hz
  set σ := dirOf (c.nreg lD) with hσ
  set K := (regArcs N rs).length with hKd
  have hWh := hL.hWh
  refine IRS.seq (K₂ := ShotList.shotCost (F (c₀.nreg (sw 5))) K + (offerFK + 2))
    (IRS.block shPrepL hI (by
      simp only [shPrepL, okB, okI]
      grind)) ?_ |>.mono (by simp [shPrepL, shotOfferK]) fun _ h => h
  rintro c₁ hI₁ - - hc1
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, po⟩ := shPrepL_val c.nmem c.nreg
  have_hm1
  have q1 : agreesOn q c₁ c, (q < 241300 ∨ 241308 < q) := fun q hq => by
    rw [hc1]; grind
  have_hA1
  have c0 : c₁.nreg RS = c.nreg lMD := by rw [hc1]; grind
  have c1' : c₁.nreg (RS + 1) = c.nreg gBase := by rw [hc1]; grind
  have_c2
  have c7 : c₁.nreg (RS + 7) = c₀.nreg (sw 5) := by
    rw [hc1]; show regB _ _ _ 241307 = _; exact hI.hin _ (by grind)
  have c8 : c₁.nreg (RS + 8) = c₀.nreg (sw 10) := by
    rw [hc1]; show regB _ _ _ 241308 = _; exact hI.hin _ (by grind)
  have hhl : ShotList.holeList c₁ RS = ShotList.holeList c RS := by
    unfold ShotList.holeList ShotList.holeAt
    grind
  have hori : c₁.OriginIn (RS + 3) (.walk x) := by
    refine_script
    · rw [hc1]; grind
    · rw [hc1]; grind
    · rw [hc1]; grind
  -- 2. the precondition of the shot
  have hL1 := hL.transport (fun r hr => q1 r (by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> grind))
    (by grind) hA1.ge
  have hlow := hI₁.hm
  have hmd := hL1.hmd
  have hm0 := hL1.hm0
  have hmwf := hL1.hmwf
  have hreg := hL1.hctx.hostReg
  obtain ⟨-, -, hwfC, ⟨H, hCD, -⟩, hP, hWm⟩ := hL1.hctx
  have hcd1 := hL1.hcd
  obtain ⟨ho3, ho2, hcov, hnear⟩ := hho
  have h9 : c₁.nreg (RS + 9) = c.nreg 241309 := by grind
  have hRS1 : c₁.nreg RS + 1 = c₁.nreg lCD := by grind
  refine IRS.seq (shot_irs hsh hBs hXl hI₁ (by
      refine ⟨hL.hG, hWh, by
          rw [c8]
          exact X.mono _ _ _ _ _ hI₁.hA (X.local_ _ _ _ _ _ (by grind) hX), by
          rw [c7, c8, hXl P c₀.nmem c₁.nmem _ _ (by omega) hX]; omega, by grind,
        by grind,
        by omega, by omega, H, C, by rwa [hRS1],
        by grind, hOk, hWm, fun j hj => ?_, fun j hj => ?_, .walk x, hori,
        ⟨he, hpp.2.2⟩, Or.inr ⟨Restore.innerPt_chain_walk C P.sheared he hpp.1 hpp.2.1.le hy,
          by grind⟩, hy, ?_⟩
      · rw [c2'] at hj
        rw [c1', hm1, harcs j hj, c7]
        exact nArc_piece hP hL.hNF hsg (hrs _ (getD_mem_of_lt hj))
      · rw [h9] at hj
        rw [q1 (RS + 10 + 2 * j) (by grind), q1 (RS + 11 + 2 * j) (by grind)]
        exact ho2 j hj
      · rw [hhl, c1', c2', hm1]
        refine Restore.avoid_of_cover hcov (fun g hg => ?_) _ _ _
        unfold ShotList.holeList at hg
        grind [ShotList.holeAt]) (by rw [c7, c2', hA1]; grind)) ?_
    |>.mono (by rw [c7, c2']) fun _ h => h
  rintro c₂ hI₂ - hAb ⟨hpost, k2, hA2, hm2⟩
  obtain ⟨hfl, A, hlo, hhi, hyes, hno⟩ := hpost C.model (.walk x) (by grind) hori
  have hσ6 : dirOf (c₁.nreg (RS + 6)) = σ := by
    congr 1; rw [hc1]; grind
  rw [hσ6, show Origin.eval C.model P.sheared (Origin.walk x) = z from rfl] at hyes hno
  rw_c1
  have_keep2
  have_keepc
  have t2 : c₂.nreg lT = c.nreg lT := keepc _ (by unfold lT sw; norm_num) (by unfold lT sw; norm_num)
    (by unfold lT RS sw; omega)
  have d2 : c₂.nreg lD = c.nreg lD := keepc _ (by unfold lD sw; norm_num) (by unfold lD sw; norm_num)
    (by unfold lD RS sw; omega)
  have n2 : c₂.nreg lN = c.nreg lN := keepc _ (by unfold lN sw; norm_num) (by unfold lN sw; norm_num)
    (by unfold lN RS sw; omega)
  have hacc2 := hacc.transport fun j hj =>
      keepc _ (by unfold accA sw; omega) (by unfold accA sw; omega) (by unfold accA RS sw; omega)
  have hm2' : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun a ha => by
    grind
  have hctx2 : ChainCtx P W c₂ lCD C := hL.hctx.transport (keepc _ (by unfold lCD sw; norm_num) (by unfold lCD sw; norm_num)
        (by unfold lCD RS sw; omega)) hm2' (hA1 ▸ hA2)
  have k0₂ := (hK.fix hI₂).1
  -- the completeness of the shot
  have complete : C.FreeAt z σ → z.2 ≤ C.top.2 →
      rayPt z σ (C.hitParam z σ) ∈
        ShotList.loSet C.model P.sheared c.nmem (c.nreg gBase) K (ShotList.holeList c RS) →
      c₂.nreg 241320 = 1 ∧ ∀ t, FirstHit A z σ t → t = C.hitParam z σ := by
    intro hf hzt hlo'
    have hTA := hlo hlo'
    refine ⟨?_, fun t ht => firstHit_exit C (by grind [dirOf]) hzt hf (by
        intro w hw
        have_hhi
        exact Sweep.arcSet_subset_compl_dom C hP _ _ hj) ht hTA⟩
    by_contra hne
    obtain ⟨hT0, -⟩ := Merge.hit_of_freeAt C hzt (by grind [dirOf]) hf
    exact hno hne _ hT0 hTA
  unfold lhOffer
  have hfl' : c₂.nreg 241320 ≤ 1 := hfl
  by_cases hflag : c₂.nreg K0 < c₂.nreg 241320
  · rw [k0₂] at hflag
    obtain ⟨t, hFH, hpp2, he2, hpos2⟩ := hyes (show c₂.nreg 241320 = 1 by omega)
    have hroom2 : c₂.nreg ALLOC + offerFK ≤ W := by
      rw [c7, c2', hA1] at hAb; grind
    refine (IRS.ifT (by omega) (offerF_irs (L := L) (τ := t) (Mod := Mod) hI₂ hK hL.hG
      (by grind)
      ⟨by unfold accA sw; norm_num, by unfold accA sw; norm_num⟩
      ⟨by unfold lCD sw; norm_num, by unfold lCD sw; norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by unfold lT sw; norm_num, by unfold lT sw; norm_num, by unfold lD sw; norm_num,
        by unfold lD sw; norm_num, by unfold lN sw; norm_num, by unfold lN sw; norm_num,
        by unfold lO sw; norm_num, by unfold lO sw; norm_num⟩
      ⟨by norm_num, by unfold lO sw; norm_num, by unfold lO sw; norm_num, by unfold lO sw; norm_num,
        by unfold lO sw; norm_num, by unfold lO lT sw; norm_num, by unfold lO lD sw; norm_num,
        by unfold lO lN sw; norm_num, by unfold lT sw; norm_num, by unfold lD sw; norm_num,
        by unfold lN sw; norm_num, by unfold lO lCD sw; norm_num, by unfold lCD sw; norm_num,
        by unfold lO lT sw; norm_num, by unfold lO lD sw; norm_num, by unfold lO lN sw; norm_num,
        by unfold lO lCD sw; norm_num⟩
      ⟨by unfold lCD accA sw; omega, by unfold accA sw; omega, by unfold accA sw; omega,
        by unfold lT accA sw; omega, by unfold lD accA sw; omega, by unfold lO accA sw; omega⟩
      (by rw [d2]; omega) (by omega) (by grind)
      (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind)
      hroom2)).mono (by omega) ?_
    rintro c' ⟨⟨L', hacc', hL', hcomp⟩, k3, hA3, hm3⟩
    simp only [d2, t2, hMod] at hacc' hL' hcomp
    refine ⟨L', hacc', ?_, fun hf hzt hlo' => ?_, fun r hr hrs hra hro hro1 hrA => ?_,
      (hA1 ▸ hA2).trans hA3, fun a ha => by grind⟩
    · rcases hL' with h | ⟨h, hg⟩
      · grind
      · exact Or.inr ⟨t, h, hFH.1, hg⟩
    · obtain ⟨-, ht⟩ := complete hf hzt hlo'
      rw [hcomp hzt, ← ht t hFH]
      exact Set.mem_insert _ _
    · rw [k3 r hr hra (fun h => hrs (by grind)) hro hro1 hrA,
        k2 r hr hrA hrs]
      grind
  · refine (IRS.ifF hflag (IRS.skip (K := offerFK) hI₂ ⟨L, hacc2, Or.inl rfl, by grind,
      fun r hr hrs hra hro hro1 hrA => ?_, hA1 ▸ hA2, hm2'⟩)).mono (by omega) fun _ h => h
    all_goals grind
