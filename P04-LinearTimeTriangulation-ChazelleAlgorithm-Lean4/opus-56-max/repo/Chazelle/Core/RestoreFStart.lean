module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFInit

/-!
# WP-E, the search on the RAM (`FindOK`), part 29: the run facts after the initialisation

The walk data of a chain model (vertices `6 … 2m + 6` on the chain, edges `6 … 2m + 5` counted,
box points off the chain), and `FGood` for the configuration reached by `fInit`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

/-! ## The walk of a chain model -/

variable {v n e h W : ℕ} {Bs Bc Bo B : Finset ℕ}

section
variable (C : Chain) (Q : Polygon)

theorem chain_vtx_mem (h6 : 6 ≤ v) (hv : v ≤ 2 * C.m + 6) :
    C.model.pos Q ⟨v, 0⟩ ∈ C.set := by
  show (C.sideWalk C.sideBeta).sidePt v 0 ∈ C.set
  have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := v - 6) _ fun _ => rfl
  grind

theorem chain_vtx_six
    (hv : C.model.pos Q ⟨v, 0⟩ ∈ C.set) : 6 ≤ v := by
  by_contra h
  exact auto IOrc.box_pos_not_mem C _ le_rfl one_pos hv

theorem chain_edge_mem (h6 : 6 ≤ e) (he : e < 2 * C.m + 6)
    (hp : C.model.ProperPos Q n ⟨e, h⟩) : C.model.pos Q ⟨e, h⟩ ∈ C.set := by
  show (C.sideWalk C.sideBeta).sidePt e _ ∈ C.set
  have := auto C.sideWalk_tour_pt_mem C.sideBeta (i := e - 6) _ _ hp.1 hp.2.1
  grind

end

theorem chain_m_eq {C C' : Chain} (h : C.model = C'.model) : C.m = C'.m := by
  have := congrArg (fun M : Model => M.W.n) h
  simp only [chainModel_n] at this
  omega

theorem interiorWalk_n' (Q : Polygon) : Q.interiorWalk.n = Q.n := by
  grind [Polygon.n, Polygon.interiorWalk]

/-! ## The environment of a run -/

/-- The environment of the search started in `c` (model `M`, normal form `N`). -/
def fEnv (P : Polygon) (W : ℕ) (M : Model) (N : NF) (X : MemCtx) (Ok : Polygon → Model → Prop)
    (cu sT : Stmt) (Bc Bo : Finset ℕ) (F G H κt : ℕ → ℕ) (c : Config) : FEnv where
  P := P
  W := W
  M := M
  N := N
  X := X
  Ok := Ok
  cu := cu
  sT := sT
  Bc := Bc
  Bo := Bo
  F := F
  G := G
  H := H
  κt := κt
  A₀ := c.nreg ALLOC
  m₀ := c.nmem
  MD := c.nreg 81000
  NH := c.nreg 81001
  r := c.nreg 81002
  γ := c.nreg 81003
  g := c.nreg 81004
  d := c.nreg 81005
  D := c.nreg 81006


/-- **The start of the search**: the initialisation runs, and the run facts hold after it. -/
theorem find_start {P : Polygon} {c : Config} {M : Model} {N : NF} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {cu sh : Stmt} {F G H : ℕ → ℕ}
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ Bo) (hcu : CutterOK cu Bc G H X Ok)
    (hBc : Bc ⊆ Bo) (hBo : oracleBands ⊆ Bo) (hB8 : bRestore ∉ Bo) (hloc : X.CapLocal)
    (hhalf : X.Halves) (hOkM : ∀ P M, Ok P M → OkModel P M ∨ M = P.sheared.interiorModel)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hX : X.holds P c.nmem (c.nreg 81004) (c.nreg ALLOC))
    (hcap : c.nreg 81003 ≤ X.cap P c.nmem (c.nreg 81004))
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg 81000))
    (hreg : c.nmem (c.nreg 81000) = 0 → ∀ H C, ChainDescAt c.nmem (c.nreg 81000 + 1) P.sheared H C →
      HostRegular P.sheared.n H)
    (hsimp : c.nmem (c.nreg 81000) = 0 → ∀ H C, ChainDescAt c.nmem (c.nreg 81000 + 1) P.sheared H C →
      C.P.Simple)
    (hMD : ModelDescAt c.nmem (c.nreg 81000) P.sheared M) (hGM : M.GoodModel) (hOk : Ok P M)
    (hNW : NFWithin c.nmem (c.nreg 81001) (c.nreg ALLOC) N) (hNF : M.IsNF P.sheared N)
    (hdeg : M.DegLe (N.F M P.sheared) (c.nreg 81005))
    (hsg : M.Semigranular (N.F M P.sheared) (c.nreg 81003)) (hr : c.nreg 81002 < N.nRegions) :
    runs P W fInit c 30 c₀, c₀.nmem = c.nmem ∧ c₀.rreg = c.rreg ∧
      c₀.rmem = c.rmem ∧ c₀.output = c.output ∧
      (agreesOn q c₀ c, ¬ IniW q) ∧ c₀.nreg 81007 = 0 ∧
      FGood (fEnv P W M N X Ok cu (testS sh) Bc Bo F G H testκ c) c₀ := by
  have_hQn
  obtain ⟨c₀, k, ex, hk30, nm, rr, rm, ro, fr, v07, v11, v12, v13, v14, v15, v16, v24, v20, v23, v22, vch,
    vin⟩ := auto fInit_exec hw _ _
      hX hhalf hwf.1 fun h0 => by
      rcases hMD with ⟨-, H', C', hC, hM⟩ | ⟨h1, -⟩
      · have := walk_le_W (auto Or.inl) hwf hWh hM
        have hm := hC.2.2.2.1
        grind
      omega
  have fx : agreesOn q c₀ c, q < 81007 := by grind
  refine ⟨c₀, k, ex, hk30, nm, rr, rm, ro, fr, v07, ?_⟩
  -- the walk data, by the kind of the model
  have hdata : c₀.nreg 81017 = M.W.n ∧
      (∀ v, v < M.W.n → c₀.nreg 81021 ≤ v → v ≤ c₀.nreg 81019 →
        ∀ C : Chain, M = C.model → M.pos P.sheared ⟨v, 0⟩ ∈ C.set) ∧
      (∀ v, v < M.W.n → (∀ C : Chain, M = C.model → M.pos P.sheared ⟨v, 0⟩ ∈ C.set) →
        c₀.nreg 81021 ≤ v ∧ v ≤ c₀.nreg 81019) ∧
      (∀ C : Chain, M = C.model → 6 ≤ c₀.nreg 81021) ∧
      (∀ e h, e < M.W.n → c₀.nreg 81021 ≤ e → e < c₀.nreg 81025 →
        M.ProperPos P.sheared P.n ⟨e, h⟩ →
        ∀ C : Chain, M = C.model → M.pos P.sheared ⟨e, h⟩ ∈ C.set) ∧
      (∀ e, e < M.W.n → M.counted e → c₀.nreg 81021 ≤ e ∧ e < c₀.nreg 81025) := by
    rcases hMD with ⟨h0, H', C', hC, hM⟩ | ⟨h1, -, hM⟩
    · obtain ⟨d21, d19, d25, d17⟩ := vch h0
      have hm := hC.2.2.2.1
      rw [show c.nreg 81000 + 1 + 2 = c.nreg 81000 + 3 by omega] at hm
      rw [hm] at d19 d25 d17
      have hn : M.W.n = 2 * C'.m + 7 := by rw [hM]; exact chainModel_n C'
      refine ⟨by omega, fun v hv a b C hC' => ?_, fun v hv h => ?_, by omega,
        fun e h he a b hp C hC' => ?_, fun e he hc => ?_⟩
      all_goals grind [chain_vtx_six, chain_vtx_mem, chain_edge_mem, chain_m_eq, Chain.model]
    · obtain ⟨d21⟩ := auto vin
      have hn : M.W.n = P.n := by
        grind [interiorWalk_n', Polygon.interiorModel]
      refine ⟨by omega, fun v _ _ _ C hC => absurd (hC.symm.trans hM)
          (chainModel_ne_interior C _),
        by omega, fun C hC => absurd (hC.symm.trans hM) (chainModel_ne_interior C _),
        fun e h _ _ _ _ C hC => absurd (hC.symm.trans hM) (chainModel_ne_interior C _),
        by omega⟩
  obtain ⟨wn, hvr, hvc, vlo6, ehr, ehc⟩ := hdata
  exact {
    hT := testOK hsh hBs hloc hB8 hBo, hcu := hcu, hBc := hBc, hBo := hBo, hB8 := hB8,
    hloc := hloc, hhalf := hhalf, hOkM := hOkM, hG := hG, hWh := hWh, hX := hX, hcap := hcap,
    hwf := hwf, hreg := hreg, hsimp := hsimp, hMD := hMD, hGM := hGM, hOk := hOk, hNW := hNW,
    hNF := hNF, hdeg := hdeg, hsg := hsg, hr := hr, a0 := (show c₀.nreg ALLOC = c.nreg ALLOC by grind), m0 := nm,
    i0 := auto fx, i1 := auto fx, i2 := auto fx,
    i3 := auto fx, i4 := auto fx, i5 := auto fx,
    i6 := auto fx, k0 := v11, k1 := v12, k2 := v13, k3 := v14, k5 := v15, k7 := v16,
    pn := v20, nE := v22, hE2 := v23, wn := wn, k10 := v24, hvr := hvr, hvc := hvc,
    vlo6 := vlo6, ehr := ehr, ehc := ehc }


/-! ## The number of arcs -/

/-- The reads of the arc count `k` (`81032`) of region `r` (`0` if the region has no exit chord),
and `i = 0` (`81030`). -/
def aCntL : List Instr :=
  [.copyN 81134 81001, .copyN 81121 81002, .addN 81114 81134 81015, .loadN 81114 81114,
    .addN 81114 81114 81121, .addN 81114 81114 81121, .addN 81114 81114 81121,
    .addN 81114 81114 81121, .addN 81114 81114 81121, .loadN 81032 81114,
    .addN 81115 81114 81013, .loadN 81115 81115, .constN 81030 0]

/-- **The arc count.** -/
def aCntS : Stmt := Stmt.block aCntL ;; .ifLtN 81011 81115 .skip (Stmt.block [.constN 81032 0])

/-- The arc count of the search. -/
def kOf (E : FEnv) : ℕ :=
  if (E.N.region E.r).chords = [] then 0 else (E.N.region E.r).arcs.length

variable {E : FEnv} {c₀ c : Config}

theorem cnt_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c) :
    FRS B E.P E.W c₀ aCntS c 17 (fun c' => c'.nreg 81030 = 0 ∧ c'.nreg 81032 = kOf E ∧
      keeps c' c [81134, 81121, 81114, 81115, 81030, 81032]) := by
  have hN : NFWithin c.nmem E.NH (c₀.nreg ALLOC) E.N := by
    exact Robust.transport (by rw [hE.m0, hE.a0]; exact hE.hNW) (hI.hm)
  obtain ⟨hB7, -, -, hrb, -⟩ := nf_bounds hN
  have_hA0
  obtain ⟨hna, hnc, -⟩ := hN.nfAt.2.2.2.2.2.2.2.1 _ hE.hr
  have b1 := hrb _ hE.hr
  have e01 : c.nreg 81001 = E.NH := by rw [auto hI.hin, hE.i1]
  have e02 : c.nreg 81002 = E.r := by rw [auto hI.hin, hE.i2]
  have_k5
  have k2 : c.nreg 81013 = 2 := by rw [auto hI.hin, hE.k2]
  refine FRS.seq (K₂ := 4) (FRS.block hB _ hI (by
      simp only [aCntL, okB, okI, regI, upd]
      simp only [FScr, FOut, k5, k2, e01, e02]
      norm_num
      omega)) fun c₁ hI₁ _ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem aCntL c.nreg q := fun q => by rw [h₁]
  have v30 : c₁.nreg 81030 = 0 := by rw [e₁]; simp [aCntL, regB, regI, upd]
  have v15 : c₁.nreg 81115 = (E.N.region E.r).chords.length := by
    rw [e₁]; simp [aCntL, regB, regI, upd, k5, k2, e01, e02]; grind
  have f₁ : keeps c₁ c [81134, 81121, 81114, 81115, 81030, 81032] := fun q a b d e f g => by
    rw [e₁, regB_other _ _ _ fun i hi => ?_]
    simp only [aCntL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases_hi_3
  by_cases a : c₁.nreg 81011 < c₁.nreg 81115
  · refine (FRS.ifT a (FRS.skip (K := 0) hI₁ ⟨v30, ?_, f₁⟩)).mono (by omega) fun _ h => h
    rw [show c₁.nreg 81032 = (E.N.region E.r).arcs.length by
        rw [e₁]; simp [aCntL, regB, regI, upd, k5, e01, e02]; grind]; unfold kOf; rw [auto ite_eq_right]
  · refine_ifF
    have e' : ∀ q, c'.nreg q = regB c₁.nmem [.constN 81032 0] c₁.nreg q := fun q => by rw [h']
    refine ⟨by rw [e']; simp [regB, regI, upd, v30], by rw [e']; simp [regB, regI, upd, kOf, show (E.N.region E.r).chords = [] by
                                                                     rw [v15, k0_of hE hI₁] at a; grind],
      fun q a b d e f g => by rw [e']; simp [regB, regI, upd, g]; grind⟩
