module

public import Chazelle.Auto
public import Chazelle.Core.RestoreFRun
public import Chazelle.Core.RestoreDrvReg

/-!
# WP-E, the search on the RAM (`FindOK`), part 2: the fixed data and the test call

* `FEnv`, `FGood`: the fixed data of a run of the search (the precondition of `FindOK` at the
  start configuration `c₀`, and the contracts of the candidate test and the cutter).
* `CandOK`: the facts the test needs about a candidate (position, height vertex, direction bit).
* `tcall`: when the flag `81007` is `0`, copy the arguments to `83000 … 83009`, run the test and,
  on success, copy the chord triple to `81008 … 81010` and set the flag.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs

variable {W : ℕ}

/-- The fixed data of a run of the search. -/
structure FEnv where
  P : Polygon
  W : ℕ
  M : Model
  N : NF
  X : MemCtx
  Ok : Polygon → Model → Prop
  cu : Stmt
  sT : Stmt
  Bc : Finset ℕ
  Bo : Finset ℕ
  F : ℕ → ℕ
  G : ℕ → ℕ
  H : ℕ → ℕ
  κt : ℕ → ℕ
  A₀ : ℕ
  m₀ : ℕ → ℕ
  MD : ℕ
  NH : ℕ
  r : ℕ
  γ : ℕ
  g : ℕ
  d : ℕ
  D : ℕ

/-- The fixed facts of a run of the search started in `c₀`. -/
structure FGood (E : FEnv) (c₀ : Config) : Prop where
  hT : TestOK E.sT E.κt E.F E.X E.Ok E.Bo
  hcu : CutterOK E.cu E.Bc E.G E.H E.X E.Ok
  hBc : E.Bc ⊆ E.Bo
  hBo : oracleBands ⊆ E.Bo
  hB8 : bRestore ∉ E.Bo
  hloc : E.X.CapLocal
  hhalf : E.X.Halves
  hOkM : ∀ P M, E.Ok P M → OkModel P M ∨ M = P.sheared.interiorModel
  hG : E.P.GoodEnv
  hWh : hostWords E.P.n ≤ E.W
  hX : E.X.holds E.P E.m₀ E.g E.A₀
  hcap : E.γ ≤ E.X.cap E.P E.m₀ E.g
  hwf : ModelDescWF E.P E.A₀ E.m₀ E.MD
  hreg : E.m₀ E.MD = 0 → ∀ H C, ChainDescAt E.m₀ (E.MD + 1) E.P.sheared H C →
    HostRegular E.P.sheared.n H
  hsimp : E.m₀ E.MD = 0 → ∀ H C, ChainDescAt E.m₀ (E.MD + 1) E.P.sheared H C → C.P.Simple
  hMD : ModelDescAt E.m₀ E.MD E.P.sheared E.M
  hGM : E.M.GoodModel
  hOk : E.Ok E.P E.M
  hNW : NFWithin E.m₀ E.NH E.A₀ E.N
  hNF : E.M.IsNF E.P.sheared E.N
  hdeg : E.M.DegLe (E.N.F E.M E.P.sheared) E.d
  hsg : E.M.Semigranular (E.N.F E.M E.P.sheared) E.γ
  hr : E.r < E.N.nRegions
  a0 : c₀.nreg ALLOC = E.A₀
  m0 : c₀.nmem = E.m₀
  i0 : c₀.nreg 81000 = E.MD
  i1 : c₀.nreg 81001 = E.NH
  i2 : c₀.nreg 81002 = E.r
  i3 : c₀.nreg 81003 = E.γ
  i4 : c₀.nreg 81004 = E.g
  i5 : c₀.nreg 81005 = E.d
  i6 : c₀.nreg 81006 = E.D
  k0 : c₀.nreg 81011 = 0
  k1 : c₀.nreg 81012 = 1
  k2 : c₀.nreg 81013 = 2
  k3 : c₀.nreg 81014 = 3
  k5 : c₀.nreg 81015 = 5
  k7 : c₀.nreg 81016 = 7
  pn : c₀.nreg 81020 = E.P.n
  nE : c₀.nreg 81022 = 2 * (E.P.n / 2)
  hE2 : c₀.nreg 81023 = E.P.n / 2
  wn : c₀.nreg 81017 = E.M.W.n
  k10 : c₀.nreg 81024 = 10
  hvr : ∀ v, v < E.M.W.n → c₀.nreg 81021 ≤ v → v ≤ c₀.nreg 81019 →
    ∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared ⟨v, 0⟩ ∈ C.set
  hvc : ∀ v, v < E.M.W.n →
    (∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared ⟨v, 0⟩ ∈ C.set) →
    c₀.nreg 81021 ≤ v ∧ v ≤ c₀.nreg 81019
  vlo6 : ∀ C : Chain, E.M = C.model → 6 ≤ c₀.nreg 81021
  ehr : ∀ e h, e < E.M.W.n → c₀.nreg 81021 ≤ e → e < c₀.nreg 81025 →
    E.M.ProperPos E.P.sheared E.P.n ⟨e, h⟩ →
    ∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared ⟨e, h⟩ ∈ C.set
  ehc : ∀ e, e < E.M.W.n → E.M.counted e → c₀.nreg 81021 ≤ e ∧ e < c₀.nreg 81025

/-- **The facts the test needs about a candidate** `x`, its height vertex `hv` and the direction
bit `σb`. -/
def CandOK (E : FEnv) (x : WPos) (hv σb : ℕ) : Prop :=
  x.edge < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n x ∧ (x.hgt = 0 ∨ 0 < E.M.param E.P.sheared x) ∧
    (∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared x ∈ C.set) ∧ hv < E.P.n ∧
    (E.P.sheared.vtx hv).2 = (E.M.pos E.P.sheared x).2 ∧ σb ≤ 1

/-! ## The test call -/

/-- The arguments of the test (candidate in `81060 … 81063`). -/
def tArgs : Stmt := block [.copyN 83000 81000, .copyN 83001 81001, .copyN 83002 81002,
  .copyN 83003 81003, .copyN 83004 81004, .copyN 83005 81060, .copyN 83006 81061,
  .copyN 83007 81062, .copyN 83008 81063, .copyN 83009 81005]

/-- Record a success. -/
def tWin : Stmt := block [.copyN 81008 83015, .copyN 81009 83016, .copyN 81010 83017,
  .constN 81007 1]

/-- **The test call**: skipped once the flag is set. -/
def tcall (sT : Stmt) : Stmt :=
  .ifLtN 81007 81012 (tArgs ;; sT ;; .ifLtN 81011 83014 tWin .skip) .skip

/-! ## The precondition of the test -/

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀) (hI : FInv E.W c₀ c)
include hE hI

/-- The memory below the initial allocator is the initial memory. -/
theorem FInv.agree :
    ∀ a, a < E.A₀ → c.nmem a = E.m₀ a := fun a ha => by
  rw [hI.hm a (by grind [FGood.a0]), hE.m0]

theorem FInv.allocA : E.A₀ ≤ c.nreg ALLOC := by
  rw [← hE.a0]; exact hI.hA

/-- **The precondition of the test** in a configuration of the search whose test registers hold
the inputs and a candidate. -/
theorem test_pre (h0 : c.nreg 83000 = E.MD)
    (h1 : c.nreg 83001 = E.NH) (h2 : c.nreg 83002 = E.r) (h3 : c.nreg 83003 = E.γ)
    (h4 : c.nreg 83004 = E.g) (h9 : c.nreg 83009 = E.d)
    (hc : CandOK E ⟨c.nreg 83005, c.nreg 83006⟩ (c.nreg 83007) (c.nreg 83008)) :
    E.P.GoodEnv ∧ hostWords E.P.n ≤ E.W ∧
      E.X.holds E.P c.nmem (c.nreg 83004) (c.nreg ALLOC) ∧
      c.nreg 83003 ≤ E.X.cap E.P c.nmem (c.nreg 83004) ∧
      ModelDescWF E.P (c.nreg ALLOC) c.nmem (c.nreg 83000) ∧
      (c.nmem (c.nreg 83000) = 0 → ∀ H C, ChainDescAt c.nmem (c.nreg 83000 + 1) E.P.sheared H C →
        HostRegular E.P.sheared.n H) ∧
      (c.nmem (c.nreg 83000) = 0 → ∀ H C, ChainDescAt c.nmem (c.nreg 83000 + 1) E.P.sheared H C →
        C.P.Simple) ∧ c.nreg 83008 ≤ 1 ∧
      ∃ M N, ModelDescAt c.nmem (c.nreg 83000) E.P.sheared M ∧ M.GoodModel ∧ E.Ok E.P M ∧
        NFWithin c.nmem (c.nreg 83001) (c.nreg ALLOC) N ∧ M.IsNF E.P.sheared N ∧
        M.DegLe (N.F M E.P.sheared) (c.nreg 83009) ∧
        M.Semigranular (N.F M E.P.sheared) (c.nreg 83003) ∧ c.nreg 83002 < N.nRegions ∧
        c.nreg 83005 < M.W.n ∧ M.ProperPos E.P.sheared E.P.n ⟨c.nreg 83005, c.nreg 83006⟩ ∧
        (c.nreg 83006 = 0 ∨ 0 < M.param E.P.sheared ⟨c.nreg 83005, c.nreg 83006⟩) ∧
        (OkModel E.P M ∨ M = E.P.sheared.interiorModel) ∧
        (∀ C : Chain, M = C.model →
          M.pos E.P.sheared ⟨c.nreg 83005, c.nreg 83006⟩ ∈ C.set) ∧
        c.nreg 83007 < E.P.n ∧
        (E.P.sheared.vtx (c.nreg 83007)).2 = (M.pos E.P.sheared ⟨c.nreg 83005, c.nreg 83006⟩).2 := by
  have hag := hI.agree hE
  have hA := hI.allocA hE
  obtain ⟨hMD', hwf'⟩ := Gran.desc_agree' hE.hwf hE.hMD hag
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
  rw [h0, h1, h2, h3, h4, h9]
  refine ⟨hE.hG, hE.hWh, ?_, ?_, hwf'.mono hA, hregKeep hE.hwf hE.hMD hE.hreg hag,
    simpKeep hE.hwf hE.hMD hE.hsimp hag, c7, E.M, E.N, hMD', hE.hGM, hE.hOk,
    (hE.hNW.transport hag).mono hA, hE.hNF, hE.hdeg, hE.hsg, hE.hr, c1, c2, c3,
    hE.hOkM _ _ hE.hOk, c4, c5, c6⟩
  · exact E.X.mono _ _ _ _ _ hA (auto E.X.local_ _ _ _ _ _ _ hE.hX)
  · rw [hE.hloc E.P E.m₀ c.nmem E.g E.A₀ hag hE.hX]; exact hE.hcap

end

/-! ## The result of a test call -/

/-- The cost bound of a test call. -/
def tK (E : FEnv) : ℕ := E.κt E.d * (E.F E.γ + 1) + 20

/-- **What a test from a clear flag gives**: the contract of the test for the candidate of `c`,
read in `c'` (valid `83010`, hit `83011`, far `83012`, `83013`; the flag `81007` is the success
bit and the triple is in `81008 … 81010`). -/
def TOut (E : FEnv) (c c' : Config) : Prop :=
  c'.nreg 83010 ≤ 1 ∧ c'.nreg 83011 ≤ 1 ∧
  ∀ reg, E.M.NFRegs E.P.sheared E.N reg →
    let x : WPos := ⟨c.nreg 81060, c.nreg 81061⟩
    let z := E.M.pos E.P.sheared x
    let σ := dirOf (c.nreg 81063)
    let R := reg E.r
    let far : WPos := ⟨c'.nreg 83012, c'.nreg 83013⟩
    let tr := (c'.nreg 81008, c'.nreg 81009, c'.nreg 81010)
    (c'.nreg 81007 = 1 →
      (recOf tr).Attached E.M E.P.sheared ∧ tr.1 < E.P.sheared.n ∧
      (recOf tr).toSet E.M E.P.sheared ∈ E.M.Adm ∧
      SplitsWell E.M (E.N.F E.M E.P.sheared) R ((recOf tr).toSet E.M E.P.sheared)) ∧
    (c'.nreg 83010 = 1 → c'.nreg 83011 = 1 →
      ∃ T > 0, (∀ t, 0 < t → t < T → Chazelle.Visibility.rayPt z σ t ∈ R) ∧
        E.M.pos E.P.sheared far = Chazelle.Visibility.rayPt z σ T ∧ far.edge < E.M.W.n ∧
        E.M.ProperPos E.P.sheared E.P.n far ∧
        chordOf z σ T ∈ E.M.Adm ∧
        E.M.W.SideAttach (chordOf z σ T) x.edge (E.M.param E.P.sheared x) ∧
        E.M.W.SideAttach (chordOf z σ T) far.edge (E.M.param E.P.sheared far) ∧
        (c'.nreg 81007 = 1 ↔
          CountOK E.M (E.N.F E.M E.P.sheared) R (E.M.key E.P.sheared x) (E.M.key E.P.sheared far))) ∧
    (Chazelle.Chain.sideLeft E.M.W x.edge (E.M.param E.P.sheared x)
        (Chazelle.Visibility.rayPt z σ 1) →
      (E.N.region E.r).chords ≠ [] →
      (∀ T > 0, (∀ t, 0 < t → t < T → Chazelle.Visibility.rayPt z σ t ∈ E.M.D) →
        Chazelle.Visibility.rayPt z σ T ∉ E.M.D →
        chordOf z σ T ∈ E.M.Adm → chordOf z σ T ∉ E.N.F E.M E.P.sheared →
        chordOf z σ T ∩ E.M.D ⊆ R → c'.nreg 83010 = 1 ∧ c'.nreg 83011 = 1))

/-- The registers of the search a test call keeps: band `bRestore` from `81011` below
`83000`. -/
def TKeep (c c' : Config) : Prop := ∀ q, 81011 ≤ q → q < 83000 → c'.nreg q = c.nreg q

/-! ## The test call as a run step -/

/-- The instructions of `tArgs`. -/
def tArgsL : List Instr := [.copyN 83000 81000, .copyN 83001 81001, .copyN 83002 81002,
  .copyN 83003 81003, .copyN 83004 81004, .copyN 83005 81060, .copyN 83006 81061,
  .copyN 83007 81062, .copyN 83008 81063, .copyN 83009 81005]

section
variable (m f : ℕ → ℕ)

/-- The arguments of the test as a register effect. -/
theorem tArgs_eff :
    regB m tArgsL f 83000 = f 81000 ∧ regB m tArgsL f 83001 = f 81001 ∧
      regB m tArgsL f 83002 = f 81002 ∧ regB m tArgsL f 83003 = f 81003 ∧
      regB m tArgsL f 83004 = f 81004 ∧ regB m tArgsL f 83005 = f 81060 ∧
      regB m tArgsL f 83006 = f 81061 ∧ regB m tArgsL f 83007 = f 81062 ∧
      regB m tArgsL f 83008 = f 81063 ∧ regB m tArgsL f 83009 = f 81005 ∧
      ∀ q, (q < 83000 ∨ 83009 < q) → regB m tArgsL f q = f q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  all_goals try (simp [tArgsL, regB, regI, upd]; done)
  refine regB_other m _ f fun i hi => ?_
  simp only [tArgsL, List.mem_cons, List.not_mem_nil, or_false] at hi
  grind [dstI]

/-- The instructions of `tWin`. -/
def tWinL : List Instr := [.copyN 81008 83015, .copyN 81009 83016, .copyN 81010 83017,
  .constN 81007 1]

/-- The record of a success as a register effect. -/
theorem tWin_eff :
    regB m tWinL f 81008 = f 83015 ∧ regB m tWinL f 81009 = f 83016 ∧
      regB m tWinL f 81010 = f 83017 ∧ regB m tWinL f 81007 = 1 ∧
      ∀ q, (q < 81007 ∨ 81010 < q) → regB m tWinL f q = f q := by
  refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_⟩
  all_goals try (simp [tWinL, regB, regI, upd]; done)
  refine regB_other m _ f fun i hi => ?_
  grind [dstI, tWinL]

theorem okB_tArgs : okB W m tArgsL f := by
  simp only [tArgsL, okB, okI, FScr, FOut]; norm_num

end

theorem okB_tWin (hW : 1 ≤ W) (m f : ℕ → ℕ) : okB W m tWinL f := by
  simp only [tWinL, okB, okI, FScr, FOut]; grind

/-- **The test call** as a run step of the search. -/
theorem tcall_fs (hE : FGood E c₀) {B : Finset ℕ} (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hfl : c.nreg 81007 ≤ 1)
    (hcand : c.nreg 81007 = 0 →
      CandOK E ⟨c.nreg 81060, c.nreg 81061⟩ (c.nreg 81062) (c.nreg 81063))
    (hroom : c.nreg ALLOC + tK E ≤ E.W) :
    FRS B E.P E.W c₀ (tcall E.sT) c (tK E) (fun c' => TKeep c c' ∧ c'.nreg 81007 ≤ 1 ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1 ∧ c'.nreg 81008 = c.nreg 81008 ∧
        c'.nreg 81009 = c.nreg 81009 ∧ c'.nreg 81010 = c.nreg 81010) ∧
      (c.nreg 81007 = 0 → TOut E c c')) := by
  have fx : agreesOn q c c₀, FFix q := hI.hin
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hfl with h0 | h1
  · -- the test runs
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, afr⟩ := tArgs_eff c.nmem c.nreg
    refine (FRS.ifT (by grind [FGood.k1]) (FRS.seq (FRS.block hB tArgsL hI (okB_tArgs _ _))
      fun c₁ hI₁ _ h₁ => ?_)).mono (K := tArgsL.length + (E.κt E.d * (E.F E.γ + 1) + 6) + 2)
      (by simp only [tK, tArgsL, List.length_cons, List.length_nil]; omega) fun _ h => h
    subst h₁
    -- the registers after the arguments
    set c₁ := { c with nreg := regB c.nmem tArgsL c.nreg } with hc₁
    have r0 : c₁.nreg 83000 = E.MD := by grind [FGood.i0]
    have r1 : c₁.nreg 83001 = E.NH := by grind [FGood.i1]
    have r2 : c₁.nreg 83002 = E.r := by grind [FGood.i2]
    have r3 : c₁.nreg 83003 = E.γ := by grind [FGood.i3]
    have r9 : c₁.nreg 83009 = E.d := by grind [FGood.i5]
    have rfr : agreesOn q c₁ c, (q < 83000 ∨ 83009 < q) := by omega
    have hc' : CandOK E ⟨c₁.nreg 83005, c₁.nreg 83006⟩ (c₁.nreg 83007) (c₁.nreg 83008) := by
      grind
    have pre := test_pre hE hI₁ r0 r1 r2 r3 (by grind [FGood.i4]) r9 hc'
    have hcost : E.κt (c₁.nreg 83009) * (E.F (c₁.nreg 83003) + 1) =
        E.κt E.d * (E.F E.γ + 1) := by grind
    refine FRS.seq ((FRS.call hE.hT hBT hI₁ pre (by rw [hcost, show c₁.nreg ALLOC = c.nreg ALLOC by grind]; unfold tK at hroom; omega)
      fun c' hp q hq => hp.1 q (band8 (by unfold FFix at hq; omega) (by unfold FFix at hq; omega))
        (by unfold FFix at hq; omega)).mono (le_of_eq hcost) fun _ h => h)
      fun c₂ hI₂ _ hp => ?_
    obtain ⟨⟨hkeep, b10, b11, b14, hres⟩, -⟩ := hp
    have z₂ : c₂.nreg 81011 = 0 := by rw [hI₂.hin _ (by unfold FFix; omega), hE.k0]
    -- the record of a success
    refine (show FRS B E.P E.W c₀ (.ifLtN 81011 83014 tWin .skip) c₂ 6 (fun c₃ =>
        (agreesOn q c₃ c₂, (q < 81007 ∨ 81010 < q)) ∧
        (c₃.nreg 81007 = 1 ↔ c₂.nreg 83014 = 1) ∧ c₃.nreg 81007 ≤ 1 ∧
        (c₂.nreg 83014 = 1 → c₃.nreg 81008 = c₂.nreg 83015 ∧ c₃.nreg 81009 = c₂.nreg 83016 ∧
          c₃.nreg 81010 = c₂.nreg 83017)) by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 b14 with s0 | s1
        · refine (FRS.ifF (by omega) (FRS.skip hI₂ (K := 0) (Q := fun c' => c' = c₂) rfl)).mono
            (by omega) ?_
          intro c' hc'
          rw [hc']
          have e7 : c₂.nreg 81007 = 0 := by
            rwd [auto hkeep 81007 (auto band8), rfr, h0]
          exact ⟨by omega, by omega, by omega, by omega⟩
        · refine (FRS.ifT (by omega) (FRS.block hB tWinL hI₂ (okB_tWin (by grind [tK]) _ _))).mono
            (by simp [tWinL]) ?_
          intro c' hc'
          rw [hc']
          obtain ⟨w8, w9, w10, w7, wfr⟩ := tWin_eff c₂.nmem c₂.nreg
          exact ⟨wfr, by simp only []; omega, by simp only []; omega,
            fun _ => ⟨w8, w9, w10⟩⟩).mono le_rfl fun c₃ ⟨h3fr, h3s, h3le, h3t⟩ => ?_
    refine ⟨fun q h1 h2 => ?_, h3le, by omega, fun _ => ?_⟩
    · rwd [h3fr, show ∀ q, 80000 ≤ q → q < 83000 → c₂.nreg q = c₁.nreg q from fun q h1 h2 =>
          hkeep q (auto band8) h2, rfr]
    -- the contract of the test, for the candidate of `c`
    have e10 : c₃.nreg 83010 = c₂.nreg 83010 := auto h3fr
    have e11 : c₃.nreg 83011 = c₂.nreg 83011 := auto h3fr
    refine ⟨by omega, by omega, fun reg hregs => ?_⟩
    have hag := hI.agree hE
    obtain ⟨hMD', -⟩ := Gran.desc_agree' hE.hwf hE.hMD hag
    have hres' := hres E.M E.N reg (by rw [r0]; omega) (by rw [r1]; exact NFWithin.nfAt (hE.hNW.transport hag)) hE.hNF hregs
    simp only [r2, show c₁.nreg 83005 = c.nreg 81060 by omega, show c₁.nreg 83006 = c.nreg 81061 by omega, show c₁.nreg 83008 = c.nreg 81063 by omega] at hres'
    obtain ⟨p1, p2, p3⟩ := hres'
    simp only [e10, e11, show c₃.nreg 83012 = c₂.nreg 83012 from h3fr _ (by omega), show c₃.nreg 83013 = c₂.nreg 83013 from h3fr _ (by omega)]
    refine ⟨fun hs => ?_, fun hv hh => ?_, p3⟩
    · have hs' := h3s.1 hs
      obtain ⟨t8, t9, t10⟩ := h3t hs'
      rw [t8, t9, t10]; exact p1 hs'
    · obtain ⟨T, hT0, q1, q2, q3, q4, q5, q6, q7, q8⟩ := p2 hv hh
      exact ⟨T, hT0, q1, q2, q3, q4, q5, q6, q7, h3s.trans q8⟩
  · -- the flag is set: nothing happens
    refine (FRS.ifF (by grind [FGood.k1]) (FRS.skip hI (K := 0) rfl)).mono (by unfold tK; omega) ?_
    grind [TKeep]
