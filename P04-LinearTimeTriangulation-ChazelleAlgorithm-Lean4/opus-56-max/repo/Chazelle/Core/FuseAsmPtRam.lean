module

public import Chazelle.Auto
public import Chazelle.Core.FuseAsmGeo2
public import Chazelle.Core.FuseAsmCollQ
public import Chazelle.Core.SweepPrimJun

/-!
# WP-F fusion assembly, part 17: the point queries on the RAM

* `primRun`: a primitive of `SweepPrim` run from its contract, with the frame of its written
  registers (`FrameB Bprim`: the memory, the allocator and the registers outside `Bprim` are
  kept).
* `tposS`: `50201 := 6 + tpos C k` for the chain `C` of the descriptor at `50200` and `k` in
  `50110`.
* `ptQ`: `arrivalPos` at the position `(50201, 50202)` with direction code `50203`, and, if an
  arrival position `(e', h')` is found, the query `(e', 70124 + 1, 50203)` appended at the
  allocator (the query count in `70128`).
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs SignK SweepPrim

@[expose] public section

variable {K W k LB : ℕ} {P Q : Polygon} {H : Host} {C : Chain}

/-- **A primitive run from its contract.** -/
theorem primRun {s : Stmt} {Inp : Polygon → ℕ → Chain → Config → Prop}
    {Out : Polygon → Chain → Config → Config → Prop}
    (hM : Meets s primBands (PrimPre Inp) (PrimPost Out) fun _ _ => K) (hwr : wr Bprim s = true)
 (c : Config) (hw : WordsBounded W c) (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 50200))
 (hC : ChainDescAt c.nmem (c.nreg 50200) P.sheared H C) (hin : Inp P W C c)
    (hroom : c.nreg ALLOC + K ≤ W) :
    runs P W s c K c', Out P C c c' ∧ FrameB Bprim c c' := by
  obtain ⟨c', k, e, hk, hout, -⟩ := hM P W c hw ⟨hG, hHW, hwf, H, C, hC, hin⟩ hroom
  exact ⟨c', k, e, hk, hout H C hC, exec_frameB e hwr⟩

theorem frameB_alloc {c c' : Config} (h : FrameB Bprim c c') : c'.nreg ALLOC = c.nreg ALLOC :=
  by grind

/-! ## The tour offset of a chain vertex -/

/-- `50201 := 6 + tpos C k` (`k` in `50110`, the descriptor address in `50200`). -/
def tposS : Stmt :=
  block [.copyN 50100 50200] ;; readS ;; block [.subN 50103 50108 50102] ;;
    candR 50110 50102 50103 50111 ;; block [.constN 50112 6, .addN 50201 50111 50112]

/-- The registers written by `tposS`. -/
def Btp (r : ℕ) : Bool := decide (50100 ≤ r ∧ r ≤ 50112) || r == 50201

attribute [grind =] Btp

theorem wr_tposS : wr Btp tposS = true := by decide

section
variable (c : Config) (hw : WordsBounded W c)
include hw

theorem tposS_exec
    (hC : ChainDescAt c.nmem (c.nreg 50200) Q H C)
    (hk : c.nreg 50110 = k) (hkm : k ≤ C.m) (hXW : c.nreg 50200 + 5 ≤ W)
    (hmW : 2 * C.m + 7 ≤ W) :
    runs P W tposS c 30 c', c'.nreg 50201 = 6 + C.tpos k ∧
      FrameB Btp c c' := by
  have h1 := C.one_le
  have e₁ := Exec.copyN (P := P) hw 50100 50200
  set c₁ := { c with nreg := upd c.nreg 50100 (c.nreg 50200) } with hc₁
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto readS_exec (P := P) c₁ e₁.wb_right _ (by exact hC)
  have e₃ := Exec.subN (P := P) e₂.wb_right 50103 50108 50102
  set c₃ := { c₂ with nreg := upd c₂.nreg 50103 (c₂.nreg 50108 - c₂.nreg 50102) }
    with hc₃
  have v10 : c₃.nreg 50110 = k := by
    grind
  have v02 : c₃.nreg 50102 = C.sideS C.sideBeta := by
    grind
  have v03 : c₃.nreg 50103 = 2 * C.m - C.sideS C.sideBeta := by
    grind
  obtain ⟨c₄, k₄, e₄, hk₄, v11, r₄⟩ := auto candR_exec (P := P) c₃ e₃.wb_right (j := 50110) (s := 50102)
    (d := 50103) (dst := 50111)
  have w₄ := e₄.wb_right
  have hc : c₄.nreg 50111 = C.tpos k := by
    rwd [v11, v10, v02, v03, tpos_eq_cand]; rfl
  obtain ⟨c₅, k₅, e₅, hk₅, q01, -⟩ : runsEq P W (block [.constN 50112 6, .addN 50201 50111 50112]) c₄ 2 c₅,
    c₅.nreg 50201 = 6 + C.tpos k ∧
      keeps c₅ c₄ [50112, 50201] ∧ c₅.nmem = c₄.nmem ∧
      sameRest c₅ c₄ := by
    exec_block
    all_goals grind
  exact ⟨c₅, _, (e₁ ;; .skip e₁.wb_right) ;; e₂ ;; (e₃ ;; .skip e₃.wb_right) ;; e₄ ;; e₅, by omega, q01, exec_frameB ((e₁ ;; .skip e₁.wb_right) ;; e₂ ;; (e₃ ;; .skip e₃.wb_right) ;; e₄ ;; e₅) wr_tposS⟩

/-! ## One point query -/

/-- Append the query `(50211, 70124 + 1, 50203)`. -/
def ptApp : Stmt := block [.storeN ALLOC 50211, .addN ALLOC ALLOC 70105, .addN 70129 70124 70105,
  .storeN ALLOC 70129, .addN ALLOC ALLOC 70105, .storeN ALLOC 50203, .addN ALLOC ALLOC 70105,
  .addN 70128 70128 70105]

/-- **One point query.** -/
def ptQ : Stmt := arrivalPos ;; .ifLtN 70108 50210 ptApp .skip

/-- The outcome of a point query. -/
def PtRes (P : Polygon) (C : Chain) (e h ρ hv : ℕ) (l : List (ℕ × ℕ × ℕ)) : Prop :=
  (l = [] ∧ ∀ p t, ¬ Sweep.Arrival C.model.W (C.model.pos P.sheared ⟨e, h⟩)
    (-dirOf ρ) p t) ∨
  (∃ e' h', l = [(e', hv + 1, ρ)] ∧ Sweep.Arrival C.model.W
    (C.model.pos P.sheared ⟨e, h⟩) (-dirOf ρ) e' (C.model.param P.sheared ⟨e', h'⟩))

set_option maxHeartbeats 4000000 in
theorem ptQ_exec (hG : P.GoodEnv)
    (hHW : hostWords P.n ≤ W) (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 50200))
 (hC : ChainDescAt c.nmem (c.nreg 50200) P.sheared H C) (hin : ArrIn P W C c)
    (h05 : c.nreg 70105 = 1) (h08 : c.nreg 70108 = 0) {pre : List (ℕ × ℕ × ℕ)}
    (hA : c.nreg ALLOC = LB + 3 * pre.length) (h28 : c.nreg 70128 = pre.length)
    (hL : ChordListAt c.nmem LB pre) (hroom : c.nreg ALLOC + 35003 ≤ W)
    (hvW : c.nreg 70124 + 1 ≤ W) (hcW : pre.length + 1 ≤ W) :
    ∃ c' k l, Exec P W ptQ c c' k ∧ k ≤ 35011 ∧ 3 * l.length ≤ k ∧ l.length ≤ 1 ∧
      c'.nreg ALLOC = LB + 3 * (pre ++ l).length ∧ c'.nreg 70128 = (pre ++ l).length ∧
      ChordListAt c'.nmem LB (pre ++ l) ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bprim r = false → r ≠ 70128 → r ≠ 70129 → r ≠ ALLOC) ∧
      (∀ r, Bprim r = false → c'.rreg r = c.rreg r) ∧ c'.rmem = c.rmem ∧
      c'.output = c.output ∧
      PtRes P C (c.nreg 50201) (c.nreg 50202) (c.nreg 50203) (c.nreg 70124) l := by
  obtain ⟨c₁, k₁, e₁, hk₁, hout, F₁⟩ := auto primRun arrivalPos_meets wr_arrivalPos c
  have w₁ := e₁.wb_right
  have a₁ := frameB_alloc F₁
  have m₁ := F₁.2.2.1
  have g : agreesOn r c₁ c, (r < 10000 ∨ (10600 ≤ r ∧ r < 50000) ∨ (50200 ≤ r ∧ r < 50210) ∨ 51000 ≤ r) := by grind
  obtain ⟨hf1⟩ := hout
  by_cases hf : c₁.nreg 50210 = 1
  · have hlt : c₁.nreg 70108 < c₁.nreg 50210 := by grind
    set a := LB + 3 * pre.length with ha
    have hA₁ : c₁.nreg 9999 = a := by grind
    have r05 : c₁.nreg 70105 = 1 := by grind
    have r24 : c₁.nreg 70124 = c.nreg 70124 := by grind
    have r28 : c₁.nreg 70128 = pre.length := by grind
    have r03 : c₁.nreg 50203 = c.nreg 50203 := by grind
    obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runsEq P W ptApp c₁ 8 c₂,
      (c₂.nreg ALLOC = a + 3 ∧ c₂.nreg 70128 = pre.length + 1 ∧
        c₂.nmem a = c₁.nreg 50211 ∧ c₂.nmem (a + 1) = c.nreg 70124 + 1 ∧
        c₂.nmem (a + 2) = c.nreg 50203 ∧ (∀ x, (x < a ∨ a + 3 ≤ x) → c₂.nmem x = c₁.nmem x) ∧
        keeps c₂ c₁ [70128, 70129, ALLOC] ∧
        sameRest c₂ c₁) := by
      exec_block
      all_goals try (simp (disch := omega) only [Machine.upd_same, Machine.upd_other, hA₁, r05, r24, r28, ALLOC]; omega)
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, by grind, fun r a1 a2 a3 => ?_, rfl, rfl, rfl⟩
      all_goals try (simp (disch := omega) only [Machine.upd_same, Machine.upd_other, hA₁, r05, r24, r28, r03, ALLOC])
      · grind
    obtain ⟨q9⟩ := q
    refine ⟨c₂, _, [(c₁.nreg 50211, c.nreg 70124 + 1, c.nreg 50203)], e₁ ;; .ifLtN_true hlt e₂, by omega,
      by grind, by simp,
      by grind,
      by grind, ?_, by grind,
      by grind, by grind, by grind, by grind,
      auto Or.inr⟩
    all_goals grind [ChordListAt]
  · refine ⟨c₁, _, [], e₁ ;; auto .ifLtN_false _ (.skip w₁), by omega, by simp, by simp, by grind,
      by grind, by grind, by grind,
      (by grind), by grind, F₁.2.2.2.1, F₁.2.2.2.2,
      auto Or.inl⟩
