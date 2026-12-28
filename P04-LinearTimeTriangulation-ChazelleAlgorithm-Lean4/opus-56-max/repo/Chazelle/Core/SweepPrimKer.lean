module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimBool
public import Chazelle.Core.NFLocateChain

/-!
# Sweep RAM primitives (WP-D2), part 2: kernel bits and the walk vertices of a chain model

Building blocks shared by all primitives of `docs/design-merge-v2.md` §9.6.

* `copies_exec`: a block of register copies with disjoint sources and targets.
* `kbit a b d op dst`: one run of the sign kernel (`SignK.signProg`) on the symbolic points held in
  the slots `a`, `b`, `d` (three registers each, `SymPtIn` layout), test `op`; the answer bit goes
  to `dst` (`kbit_exec`).  Every geometric test of the primitives is a `kbit`.
* **The chain environment** `CEnv`: the chain descriptor at the address in register `50200` read
  into the registers of `NFLoc` (host handle `50060`, start `50052`, edges `50053`, top index
  `50054`, orientation bit `50055`, constants), and the number of host points in `50087`
  (`pHead`, `pHead_exec`).
* `tvLoad dst`: the symbolic point of the walk vertex `6 + i` of `chainModel C` (a vertex of the
  tour, `i ≤ 2m`, `i` in register `50120`) into the slot `dst` (`tvLoad_exec`).

Registers: all in the bands `bSign` (the kernel, `10000 … 10499`) and `bLocate` (`NFLoc`'s
`50030 … 50099`, and `50100 … 50999` for the primitives).
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideE)

@[expose] public section

/-! ## Copy blocks -/

variable {a b d op dst X m S i : ℕ}

/-- A block of copies `dst := src`. -/
def copies (l : List (ℕ × ℕ)) : List Instr := l.map fun p => .copyN p.1 p.2

/-- **A block of copies** with targets distinct from all sources and pairwise distinct. -/
theorem copies_exec {P : Polygon} {W : ℕ} : ∀ (l : List (ℕ × ℕ)) (c : Config), WordsBounded W c →
    (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) → (l.map Prod.fst).Nodup →
    ∃ c', Exec P W (block (copies l)) c c' l.length ∧ (∀ p ∈ l, c'.nreg p.1 = c.nreg p.2) ∧
      (agreesOn r c' c, r ∉ l.map Prod.fst) ∧ c'.rreg = c.rreg ∧ c'.nmem = c.nmem ∧
      c'.rmem = c.rmem ∧ c'.output = c.output
  | [], c, hw, _, _ => ⟨c, Exec.block_nil hw, by simp, by omega, rfl, rfl, rfl, rfl⟩
  | (a, b) :: l, c, hw, hd, hnd => by
    have e₁ := Exec.copyN (P := P) hw a b
    have hnd' : a ∉ l.map Prod.fst ∧ (l.map Prod.fst).Nodup := List.nodup_cons.1 hnd
    obtain ⟨c', e, h1, h2, h3, h4, h5, h6⟩ := copies_exec l _ e₁.wb_right
      (by grind)
      hnd'.2
    refine ⟨c', Exec.block_cons e₁ e, ?_, ?_, h3, h4, h5, h6⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · grind
      · have hne : a ≠ p.2 := hd (a, b) (by simp) p (List.mem_cons_of_mem _ hp)
        grind
    grind

/-! ## One kernel bit -/

/-- **One sign-kernel bit**: the points of the slots `a`, `b`, `d`, the test `op`; the answer bit
into `dst`. -/
def kbit (a b d op dst : ℕ) : Stmt :=
  block (copies [(10000, a), (10001, a + 1), (10002, a + 2), (10003, b), (10004, b + 1),
      (10005, b + 2), (10006, d), (10007, d + 1), (10008, d + 2)]) ;;
    .instr (.constN 10009 op) ;; signProg ;; .instr (.copyN dst 10010)

/-- The registers written by `kbit _ _ _ _ dst`. -/
def Bkb (dst r : ℕ) : Bool := Bk r || r == dst

attribute [grind =] Bkb

theorem wr_signProg : wr Bk signProg = true := by decide

theorem wr_kbit (a b d op dst : ℕ) : wr (Bkb dst) (kbit a b d op dst) = true := by
  simp only [kbit, copies, List.map_cons, List.map_nil, block_cons, block_nil, wr, wrOK, wr_mono wr_signProg (B' := Bkb dst) (by grind)]
  grind

/-- **Execution of one kernel bit** (at most `241` steps). -/
theorem kbit_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) (ha : 10500 ≤ a) (hb : 10500 ≤ b) (hd : 10500 ≤ d)
    (_hdst : 10500 ≤ dst) (hop : op ≤ 3) {sa sb sd : SymPt} (hla : sa.Lt P.n) (hlb : sb.Lt P.n)
    (hld : sd.Lt P.n) (hsa : c.SymPtIn a sa) (hsb : c.SymPtIn b sb) (hsd : c.SymPtIn d sd) :
    runs P W (kbit a b d op dst) c 241 c', FrameB (Bkb dst) c c' ∧
      c'.nreg dst ≤ 1 ∧
      (c'.nreg dst = 1 ↔ SignTest op (sa.eval P.sheared) (sb.eval P.sheared) (sd.eval P.sheared)) := by
  obtain ⟨c₁, e₁, h1, -⟩ := copies_exec (P := P)
    [(10000, a), (10001, a + 1), (10002, a + 2), (10003, b), (10004, b + 1),
      (10005, b + 2), (10006, d), (10007, d + 1), (10008, d + 2)] c hw
    (by intro p hp q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
    (by simp)
  have e₂ := auto Exec.constN (P := P) e₁.wb_right 10009 op
  set c₂ := { c₁ with nreg := upd c₁.nreg 10009 op } with hc₂
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto sig_exec c₂ e₂.wb_right hG hW _ hla hlb
    hld (auto symPtIn_copy (symPtIn_copy hsa (h1 (10000, a) (by simp))
        (h1 (10001, a + 1) (by simp)) (h1 (10002, a + 2) (by simp)))) (auto symPtIn_copy (symPtIn_copy hsb (h1 (10003, b) (by simp))
        (h1 (10004, b + 1) (by simp)) (h1 (10005, b + 2) (by simp)))) (auto symPtIn_copy (symPtIn_copy hsd (h1 (10006, d) (by simp))
        (h1 (10007, d + 1) (by simp)) (h1 (10008, d + 2) (by simp))))
  have ex : Exec P W (kbit a b d op dst) c _ (9 + (1 + (k₃ + 1))) :=
    e₁ ;; e₂ ;; e₃ ;; Exec.copyN (P := P) e₃.wb_right dst 10010
  refine ⟨_, _, ex, by omega, exec_frameB ex (wr_kbit a b d op dst), ?_, ?_⟩
  all_goals grind

/-! ## The chain environment -/

/-- The registers the chain environment keeps. -/
def envRegs : List ℕ :=
  [50032, 50052, 50053, 50054, 50055, 50060, 50061, 50067, 50068, 50069, 50081, 50082, 50083,
    50084, 50085, 50087]

/-- **The chain environment**: the chain `C` of the host `H` realised in `Qof P` is loaded in the
registers of `NFLoc` (see the module docstring); the host is well formed and addressable. -/
structure CEnv (P : Polygon) (W : ℕ) (H : Host) (C : Chain) (c : Config) : Prop where
  host : HostEnv W (c.nreg 50060) H.length c.nmem c
  hH : HostAt c.nmem (c.nreg 50060) H
  wf : HostWF P.n H
  aW : c.nreg 50060 + 3 * H.length + 4 ≤ W
  NW : 2 * (H.pts P.n).length ≤ W
  hP : C.P = H.poly P.sheared
  r32 : c.nreg 50032 = 1
  r52 : c.nreg 50052 = C.s
  r53 : c.nreg 50053 = C.m
  r54 : c.nreg 50054 = C.topIdx
  r55 : c.nreg 50055 = 1 ↔ C.sideBeta = true
  r81 : c.nreg 50081 = 6
  r82 : c.nreg 50082 = 2
  r83 : c.nreg 50083 = 3
  r84 : c.nreg 50084 = 4
  r85 : c.nreg 50085 = 5
  r87 : c.nreg 50087 = (H.pts P.n).length
  hs : C.s < (H.pts P.n).length
  hG : P.GoodEnv
  hW : P.n + 3 ≤ W
  hlen : H.length ≤ 64

namespace CEnv

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {c c' : Config}

theorem wb (h : CEnv P W H C c) : WordsBounded W c := h.host.wb

section
variable (h : CEnv P W H C c)
include h

/-- The number of points of the host polygon is the number of host points. -/
theorem n_eq : C.P.n = (H.pts P.n).length := by
  rw [h.hP]
  show ((H.pts P.sheared.n).map (SymPt.eval P.sheared)).length = _
  rw [List.length_map, show P.sheared.n = P.n from shear_n _ _]

/-- **The environment survives** a step that keeps its registers and the memory. -/
theorem keep (hw : WordsBounded W c') (hm : c'.nmem = c.nmem)
    (hr : ∀ r ∈ envRegs, c'.nreg r = c.nreg r) : CEnv P W H C c' := by
  have g := by omega
  have e60 : c'.nreg 50060 = c.nreg 50060 := auto g
  refine ⟨⟨hw, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, h.wf, ?_, h.NW, h.hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, h.hs, h.hG, h.hW, h.hlen⟩
  · rfl
  · rwd [g]; exact h.host.h61
  · rwd [g]; exact h.host.h67
  · rwd [g]; exact h.host.h68
  · rwd [g]; exact h.host.h69
  · grind [hH]
  · rw [e60]; exact h.aW
  · grind [envRegs, r32]
  · grind [r52, envRegs]
  · grind [r53, envRegs]
  · grind [envRegs, r54]
  · grind [envRegs, r55]
  · rwd [g]; exact h.r81
  · rwd [g]; exact h.r82
  · rwd [g]; exact h.r83
  · rwd [g]; exact h.r84
  · rwd [g]; exact h.r85
  · rwd [g]; exact h.r87

/-- The environment survives a register frame avoiding its registers. -/
theorem frame {B : ℕ → Bool} (hf : FrameB B c c') (hw : WordsBounded W c')
    (hB : ∀ r ∈ envRegs, B r = false) : CEnv P W H C c' :=
  auto h.keep hw hf.2.2.1

/-- The environment survives the host routines. -/
theorem of_host (E : HostEnv W (c.nreg 50060) H.length c.nmem c')
    (hf : FrameB Bhost c c') : CEnv P W H C c' := by
  refine h.keep E.wb hf.2.2.1 fun r hr => ?_
  simp_envRegs
  rcases_hr_2
  all_goals first
    | exact by grind
    | (rw [E.h61, h.host.h61])
    | (rw [E.h67, h.host.h67])
    | (rw [E.h68, h.host.h68])
    | (rw [E.h69, h.host.h69])

end

end CEnv

/-! ## Reading the descriptor -/

/-- Read the chain descriptor at the address in `50200` (see the module docstring), count the host
points into `50087`. -/
def pHead : Stmt :=
  block [.constN 50032 1, .loadN 50060 50200, .addN 50050 50200 50032, .loadN 50052 50050,
      .addN 50050 50050 50032, .loadN 50053 50050, .addN 50050 50050 50032, .loadN 50054 50050,
      .addN 50050 50050 50032, .loadN 50055 50050, .constN 50081 6, .constN 50082 2,
      .constN 50083 3, .constN 50084 4, .constN 50085 5] ;;
    cntStmt ;; .instr (.copyN 50087 50063)

/-- The registers written by `pHead`. -/
def Bhead (r : ℕ) : Bool := Bhost r || decide (50030 ≤ r ∧ r < 50100)

attribute [grind =] Bhead

theorem wr_pHead : wr Bhead pHead = true := by decide

/-- **Reading a well-formed chain descriptor** (at most `12 |H| + 28` steps). -/
theorem pHead_exec {P : Polygon} {W : ℕ} (hG : P.GoodEnv) (hW : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) (hX : c.nreg 50200 = X) {H : Host} {C : Chain}
    (hC : ChainDescAt c.nmem X P.sheared H C) (hX5 : X + 5 ≤ W) (hlen : H.length ≤ 64)
    (hwf : HostWF P.n H) (haW : c.nmem X + 3 * H.length + 4 ≤ W) (hs : C.s < C.P.n) :
    runs P W pHead c (12 * H.length + 28) c', FrameB Bhead c c' ∧
      CEnv P W H C c' := by
  obtain ⟨hHost, hP, hs'⟩ := hC
  have hNlen : C.P.n = (H.pts P.n).length := by
    rw [hP]
    show ((H.pts P.sheared.n).map (SymPt.eval P.sheared)).length = _
    rw [List.length_map, show P.sheared.n = P.n from shear_n _ _]
  have hN : (H.pts P.n).length ≤ 64 * P.n := by
    have := Host.pts_length_le hwf
    calc (H.pts P.n).length ≤ H.length * P.n := this
      _ ≤ 64 * P.n := Nat.mul_le_mul_right _ hlen
  have hNW : 2 * (H.pts P.n).length ≤ W := by grind
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.constN 50032 1, .loadN 50060 50200,
      .addN 50050 50200 50032, .loadN 50052 50050, .addN 50050 50050 50032, .loadN 50053 50050,
      .addN 50050 50050 50032, .loadN 50054 50050, .addN 50050 50050 50032, .loadN 50055 50050,
      .constN 50081 6, .constN 50082 2, .constN 50083 3, .constN 50084 4, .constN 50085 5]) c 15 c₁,
    (c₁.nreg 50032 = 1 ∧ c₁.nreg 50060 = c.nmem X ∧ c₁.nreg 50052 = C.s ∧
        c₁.nreg 50053 = C.m ∧ c₁.nreg 50054 = C.topIdx ∧ c₁.nreg 50055 = c.nmem (X + 4) ∧
        c₁.nreg 50081 = 6 ∧ c₁.nreg 50082 = 2 ∧ c₁.nreg 50083 = 3 ∧ c₁.nreg 50084 = 4 ∧
        c₁.nreg 50085 = 5 ∧ c₁.nmem = c.nmem) := by
    exec_block <;> config_simp <;> grind
  obtain ⟨q32, q60, q52⟩ := q
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, n63, E₂⟩ := auto cnt_exec (P := P) (n := P.n) c₁ e₁.wb_right
    _ q60 haW
  have e₃ := Exec.copyN (P := P) e₂.wb_right 50087 50063
  set c₃ := { c₂ with nreg := upd c₂.nreg 50087 (c₂.nreg 50063) } with hc₃
  have r3 : keeps c₃ c₂ [50087] := by grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, exec_frameB (e₁ ;; e₂ ;; e₃) wr_pHead, ?_⟩
  refine ⟨⟨e₃.wb_right, rfl, by exact E₂.h61,
    by exact E₂.h67, by exact E₂.h68,
    by exact E₂.h69, rfl⟩, ?_, hwf, ?_, hNW, hP,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by grind,
    by omega, hG, by grind, hlen⟩ <;> grind

/-! ## The walk vertices of the tour -/

/-- The tour position of step `i ≤ 2m` by one conditional subtraction. -/
theorem tour_idx (hm : 1 ≤ m) (hS : S ≤ 2 * m) (hi : i ≤ 2 * m) :
    sideE m (if i < 2 * m - S then S + i else i - (2 * m - S)) = sideE m ((S + i) % (2 * m)) := by
  split_ifs with h
  · rwd [Nat.mod_eq_of_lt]
  · by_cases h2 : i - (2 * m - S) < 2 * m
    · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
      grind
    · rw [show i - (2 * m - S) = 2 * m by omega, show S + i = 2 * m + 2 * m by omega, Nat.add_mod_right, Nat.mod_self]
      grind

/-- **The chain vertex index of tour step `i`** (in `50120`) into `50091`. -/
def tvIdx : Stmt :=
  .instr (.addN 50058 50053 50053) ;;
    .ifLtN 50055 50032 (.instr (.subN 50059 50058 50054))
        (.ifLtN 50032 50055 (.instr (.subN 50059 50058 50054)) (.instr (.copyN 50059 50054))) ;;
      .instr (.subN 50089 50058 50059) ;;
        .ifLtN 50120 50089 (.instr (.addN 50077 50059 50120))
            (.instr (.subN 50077 50120 50089)) ;;
          .ifLtN 50053 50077 (.instr (.subN 50091 50058 50077)) (.instr (.copyN 50091 50077))

/-- The registers written by `tvIdx`. -/
def Btvi (r : ℕ) : Bool := [50058, 50059, 50089, 50077, 50091].contains r

attribute [grind =] Btvi

theorem wr_tvIdx : wr Btvi tvIdx = true := by decide

set_option hygiene false

local macro "refine_spec_ifLtN_true_7" : tactic => `(tactic| (
    refine spec_ifLtN_true (by omega)
      (spec_instr (Exec.subN e₁.wb_right _ _ _) fun _ => ⟨by omega, ?_, by grind⟩)
    grind [Chain.sideS]))

/-- **The chain vertex index of a tour step** (at most `16` steps). -/
theorem tvIdx_exec {P : Polygon} {W : ℕ} {H : Host} {C : Chain} (c : Config)
    (hE : CEnv P W H C c) (h120 : c.nreg 50120 = i) (hi : i ≤ 2 * C.m) :
    runs P W tvIdx c 16 c', FrameB Btvi c c' ∧
      c'.nreg 50091 = C.sideIdx C.sideBeta i ∧ c'.nreg 50058 = 2 * C.m ∧
      c'.nreg 50059 = C.sideS C.sideBeta ∧ c'.nreg 50089 = 2 * C.m - C.sideS C.sideBeta ∧
      c'.nreg 50077 = (if i < 2 * C.m - C.sideS C.sideBeta then C.sideS C.sideBeta + i
        else i - (2 * C.m - C.sideS C.sideBeta)) := by
  have hm1 := C.one_le
  have hmN : C.m < (H.pts P.n).length := by rw [← hE.n_eq]; exact C.m_lt
  have hT := C.topIdx_le
  set m := C.m
  set T := C.topIdx
  set S := C.sideS C.sideBeta with hSdef
  have h53 := hE.r53
  have h54 := hE.r54
  have h32 := hE.r32
  have e₁ := Exec.addN (P := P) hE.wb 50058 50053 50053 (by rw [h53]; have := hE.NW; omega)
  set c₁ := { c with nreg := upd c.nreg 50058 (c.nreg 50053 + c.nreg 50053) } with hc₁
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 50055 50032
      (.instr (.subN 50059 50058 50054))
      (.ifLtN 50032 50055 (.instr (.subN 50059 50058 50054)) (.instr (.copyN 50059 50054)))) c₁ 5 c₂,
    c₂.nreg 50059 = S ∧ keeps c₂ c₁ [50059] := by
    have b32 : c₁.nreg 50032 = 1 := by grind
    have hb := hE.r55
    have b55 : c₁.nreg 50055 = c.nreg 50055 := by grind
    by_cases h0 : c.nreg 50055 < 1
    · refine_spec_ifLtN_true_7
    · refine spec_ifLtN_false (by omega) ?_
      by_cases h2 : 1 < c.nreg 50055
      · refine_spec_ifLtN_true_7
      · refine spec_ifLtN_false (by omega)
          (spec_instr (Exec.copyN e₁.wb_right _ _) fun _ => ⟨by omega, ?_, by grind⟩)
        grind [Chain.sideS]
  have_e₃_2
  have t120 : c₃.nreg 50120 = i := by
    grind
  have t59 : c₃.nreg 50059 = S := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, j4, r₄⟩ : runs P W (.ifLtN 50120 50089
      (.instr (.addN 50077 50059 50120)) (.instr (.subN 50077 50120 50089))) c₃ 3 c₄,
    c₄.nreg 50077 = (if i < 2 * m - S then S + i else i - (2 * m - S)) ∧
      keeps c₄ c₃ [50077] := by
    by_cases hc : i < 2 * m - S
    · refine spec_ifLtN_true (by omega) (spec_instr (Exec.addN e₃.wb_right _ _ _
        (by rw [t59, t120]; have := hE.NW; omega)) fun _ =>
          ⟨by omega, ?_, fun r hr => by simp [hr]⟩)
      config_simp; rw [t59, t120, ite_eq_left hc]
    · refine_spec_ifLtN_false_4
      config_simp; rw [t89, t120, ite_eq_right hc]
  set j := (if i < 2 * m - S then S + i else i - (2 * m - S)) with hj
  have u53 : c₄.nreg 50053 = m := by
    grind
  obtain ⟨c₅, k₅, e₅, hk₅, k91, r₅⟩ : runs P W (.ifLtN 50053 50077
      (.instr (.subN 50091 50058 50077)) (.instr (.copyN 50091 50077))) c₄ 3 c₅,
    c₅.nreg 50091 = sideE m j ∧ keeps c₅ c₄ [50091] := by
    rw [sideE_eq]
    by_cases hc : m < j
    · refine_spec_ifLtN_true_5
      config_simp; rw [show c₄.nreg 50058 = 2 * m by
                       grind, j4, ite_eq_left hc]
    · refine_spec_ifLtN_false_3
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅) wr_tvIdx, ?_, by grind⟩
  rw [k91, hj, tour_idx hm1 (C.sideS_lt _) hi, C.sideIdx_eq]

/-- **Load the walk vertex `6 + i`** (`i` in `50120`) into the slot `dst`. -/
def tvLoad (dst : ℕ) : Stmt :=
  tvIdx ;; hostPt ;; block (copies [(dst, 50046), (dst + 1, 50047), (dst + 2, 50048)])

/-- The registers written by `tvLoad dst`. -/
def Btv (dst r : ℕ) : Bool := Btvi r || Bhost r || decide (dst ≤ r ∧ r < dst + 3)

attribute [grind =] Btv

theorem wr_tvLoad (dst : ℕ) : wr (Btv dst) (tvLoad dst) = true := by
  simp only [tvLoad, copies, List.map_cons, List.map_nil, block_cons, block_nil, wr, wrOK, wr_mono wr_tvIdx (B' := Btv dst) (by grind),
    wr_mono wr_hostPt (B' := Btv dst) (by grind)]
  grind

/-- The walk vertex `6 + i` of the chain model is the chain vertex of tour step `i`. -/
theorem walk_vtx_tour (C : Chain) (hi : i ≤ 2 * C.m) :
    C.model.W.vtx (i + 6) = C.vertex (C.sideIdx C.sideBeta i) :=
  C.sideWalk_vtx_tour _ hi

/-- **Loading a walk vertex of the tour** (at most `27 |H| + 40` steps): the slot `dst` receives a
symbolic point in range whose point is the walk vertex `6 + i`. -/
theorem tvLoad_exec {P : Polygon} {W : ℕ} {H : Host} {C : Chain} (c : Config)
    (hE : CEnv P W H C c) (h120 : c.nreg 50120 = i) (hi : i ≤ 2 * C.m)
    (hdst : 50100 ≤ dst) :
    runs P W (tvLoad dst) c (27 * H.length + 40) c', FrameB (Btv dst) c c' ∧
      CEnv P W H C c' ∧ ∃ sp, c'.SymPtIn dst sp ∧ sp.Lt P.n ∧
        sp.eval P.sheared = C.model.W.vtx (i + 6) ∧
        (H.pts P.n)[(C.s + C.sideIdx C.sideBeta i) % (H.pts P.n).length]? = some sp := by
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, k91, -⟩ := auto tvIdx_exec c
  have hE₁ := auto hE.frame f₁ e₁.wb_right
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, E₂, sp, hsp, hin⟩ := hostPt_exec c₁ hE₁.host hE₁.hH
    hE₁.wf (by have := hE₁.hW; omega) hE₁.aW hE₁.NW hE₁.r52 hE₁.r87 k91 hE₁.hs (lt_of_le_of_lt (C.sideIdx_le _ _) (by rw [← hE.n_eq]; exact C.m_lt))
  obtain ⟨c₃, e₃, h3, h3', -, h3m, -⟩ := copies_exec (P := P)
    [(dst, 50046), (dst + 1, 50047), (dst + 2, 50048)] c₂ e₂.wb_right
    (by intro p hp q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl | rfl <;> grind <;> simp <;> omega)
    (by simp)
  have ex : Exec P W (tvLoad dst) c c₃ (k₁ + (k₂ + 3)) := e₁ ;; e₂ ;; e₃
  refine ⟨c₃, _, ex, by omega, exec_frameB ex (wr_tvLoad dst), ?_, sp, ?_, ?_, ?_, ?_⟩
  · refine (hE₁.of_host E₂ f₂).keep e₃.wb_right h3m fun r hr => h3' r ?_
    simp_envRegs
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    omega
  · exact_symPtIn_copy
  · exact hostWF_pts hE.wf (by have := hE.hG.1.1; omega) _ (List.mem_of_getElem? hsp)
  · rw [walk_vtx_tour C hi, chain_vertex_host C hE.hP _]
    rw [show P.sheared.n = P.n from shear_n _ _, hE.n_eq]
    omega
  omega
