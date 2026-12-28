module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteRam3

/-!
# WP-K on the RAM, part 4: the far-end scan

For the vertex `v_k` (index `qk = a + k` in `180035`) and the direction of code `d` (`0` east,
`1` west), `scanS d` runs over the chain edges `j < m` (`180050`) and keeps the nearest candidate
(`found` in `180051`, `best` in `180052`), exactly as `Brute.scan` (`scanS_exec`).
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

/-! ## Geometry of the tests -/

variable {P : Polygon} {C : Chain} {j k qk d t W b : ℕ} {c c' : Config}

section
variable (hC : C.P = P.sheared)
include hC

theorem vtxQ (_hsn : C.s + C.m + 1 ≤ P.n)
    (_hj : j ≤ C.m + 1) (hjn : C.s + j < P.n) : P.sheared.vtx (C.s + j) = C.vertex j := by
  have_hn_4
  rwd [vertex_eq, hC]

theorem edgeXQ (hsn : C.s + C.m + 1 ≤ P.n)
    (hj : j < C.m) (hk : k ≤ C.m) :
    edgeXAt P.sheared (C.s + j) (C.s + k) = edgeXk C j k := by
  have_hQn
  unfold edgeXAt edgeXk Polygon.edgeX
  rwd [Nat.mod_eq_of_lt, vtxQ,
    show C.s + j + 1 = C.s + (j + 1) by ring, vtxQ,
    vtxQ]

end

/-- The encoding of the scan state: `found = 0`, or `found = 1` and `best`. -/
def Enc (found best : ℕ) : Option ℕ → Prop
  | none => found = 0
  | some b => found = 1 ∧ best = b

/-! ## The statements -/

/-- The side test of candidate `j` (into `180077`). -/
def sideS (d : ℕ) : Stmt :=
  if d = 0 then testS 0 (.v 180035) (.e 180053 180035) (.v 180053) 180077
  else testS 0 (.e 180053 180035) (.v 180035) (.v 180053) 180077

/-- The nearer test (into `180078`). -/
def nearS (d : ℕ) : Stmt :=
  if d = 0 then testS 0 (.e 180053 180035) (.e 180055 180035) (.v 180053) 180078
  else testS 0 (.e 180055 180035) (.e 180053 180035) (.v 180053) 180078

/-- A candidate: take it if none was found, else if it is nearer. -/
def candS (d : ℕ) : Stmt :=
  .ifLtN 180051 180011 (block [.copyN 180052 180050, .constN 180051 1])
    (.instr (.addN 180055 180000 180052) ;;
      nearS d ;; .ifLtN 180078 180011 .skip (.instr (.copyN 180052 180050)))

/-- One step of the scan. -/
def scanBody (d : ℕ) : Stmt :=
  block [.addN 180053 180000 180050, .addN 180054 180053 180011] ;;
  testS 1 (.v 180053) (.v 180035) (.v 180053) 180056 ;;
  testS 1 (.v 180035) (.v 180054) (.v 180053) 180057 ;;
  testS 1 (.v 180054) (.v 180035) (.v 180053) 180058 ;;
  testS 1 (.v 180035) (.v 180053) (.v 180053) 180059 ;;
  andS 180056 180056 180057 ;; andS 180058 180058 180059 ;;
  orS 180076 180056 180058 180079 ;; sideS d ;; andS 180076 180076 180077 ;;
  .ifLtN 180076 180011 .skip (candS d) ;; .instr (.addN 180050 180050 180011)

/-- The scan. -/
def scanS (d : ℕ) : Stmt :=
  block [.constN 180050 0, .constN 180051 0, .constN 180052 0] ;;
    .whileLtN 180050 180001 (scanBody d)

/-- The write set of the scan: the kernel and `180050 … 180089`. -/
def Bsc (r : ℕ) : Bool := Bk r || decide (180050 ≤ r ∧ r < 180090)

attribute [grind =] Bsc

/-- The registers the scan reads. -/
def SI (C : Chain) (qk : ℕ) (c : Config) : Prop :=
  c.nreg 180000 = C.s ∧ c.nreg 180001 = C.m ∧ c.nreg 180011 = 1 ∧ c.nreg 180035 = qk

theorem SI.keep (h : SI C qk c) (F : FrameB Bsc c c') :
    SI C qk c' := by
  grind [SI]

section
variable (hd : 180050 ≤ d ∧ d < 180090)
include hd

theorem sc_of_bt (F : FrameB (Bt d) c c') :
    FrameB Bsc c c' :=
  by grind

theorem sc_of_one
    (F : FrameB (fun r => decide (r = d)) c c') : FrameB Bsc c c' :=
  by grind

theorem sc_of_two (ht : 180050 ≤ t ∧ t < 180090)
 (F : FrameB (fun r => decide (r = d ∨ r = t)) c c') : FrameB Bsc c c' :=
  by grind

end

/-! ## The tests of a scan step -/

theorem sig_zero : sig 0 = 1 := rfl

theorem sig_one (hd : d ≠ 0) : sig d = -1 := by grind [sig]

section
variable (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n)
  (hj : j < C.m)
include hG hW hC hsn hj

theorem sideS_exec
    (hk : k ≤ C.m)
    (c : Config) (hw : WordsBounded W c) (h35 : c.nreg 180035 = C.s + k)
    (h53 : c.nreg 180053 = C.s + j) :
    runs P W (sideS d) c 245 c', FrameB (Bt 180077) c c' ∧
      c'.nreg 180077 ≤ 1 ∧
      (c'.nreg 180077 = 1 ↔ 0 < sig d * (edgeXk C j k - (C.vertex k).1)) := by
  have lk : C.s + k < P.n := by omega
  by_cases hd : d = 0
  · subst hd
    obtain ⟨c', k', e, hk', F, b, hb⟩ := auto testS_exec hG hW (op := 0) _
      (x := .v 180035) (y := .e 180053 180035) (z := .v 180053) (d := 180077) (auto Or.inr)
      ⟨by omega, by omega⟩ (auto Or.inr) c hw
      (by grind [SymPt.Lt, Src.pt]) (by grind [SymPt.Lt, Src.pt])
      (by grind [SymPt.Lt, Src.pt])
    simp only [Src.pt, SymPt.eval, SignTest, h35, h53] at hb
    rwd [auto edgeXQ, vtxQ] at hb
    refine ⟨c', k', e, hk', F, b, ?_⟩
    rw [hb, sig_zero, one_mul, sub_pos]
  · obtain ⟨c', k', e, hk', F, b, hb⟩ := auto testS_exec hG hW (op := 0) _
      (x := .e 180053 180035) (y := .v 180035) (z := .v 180053) (d := 180077)
      ⟨by omega, by omega⟩ (auto Or.inr) (auto Or.inr) c hw
      (by grind [SymPt.Lt, Src.pt]) (by grind [SymPt.Lt, Src.pt])
      (by grind [SymPt.Lt, Src.pt])
    simp only [Src.pt, SymPt.eval, SignTest, h35, h53] at hb
    rwd [auto edgeXQ, vtxQ] at hb
    refine ⟨c', k', by unfold sideS; rw [ite_eq_right hd]; omega, hk', F, b, ?_⟩
    rw [hb, sig_one hd]
    grind

theorem nearS_exec
    (hb : b < C.m)
    (hk : k ≤ C.m) (c : Config) (hw : WordsBounded W c) (h35 : c.nreg 180035 = C.s + k)
    (h53 : c.nreg 180053 = C.s + j) (h55 : c.nreg 180055 = C.s + b) :
    runs P W (nearS d) c 245 c', FrameB (Bt 180078) c c' ∧
      c'.nreg 180078 ≤ 1 ∧
      (c'.nreg 180078 = 1 ↔ sig d * edgeXk C j k < sig d * edgeXk C b k) := by
  by_cases hd : d = 0
  · subst hd
    obtain ⟨c', k', e, hk', F, b', hb'⟩ := auto testS_exec hG hW (op := 0) _
      (x := .e 180053 180035) (y := .e 180055 180035) (z := .v 180053) (d := 180078)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (auto Or.inr) c hw
      (by grind [SymPt.Lt, Src.pt]) (by grind [SymPt.Lt, Src.pt])
      (by grind [SymPt.Lt, Src.pt])
    simp only [Src.pt, SymPt.eval, SignTest, h35, h53, h55] at hb'
    rw [auto edgeXQ, auto edgeXQ] at hb'
    refine ⟨c', k', e, hk', F, b', ?_⟩
    rw [hb', sig_zero, one_mul, one_mul]
  · obtain ⟨c', k', e, hk', F, b', hb'⟩ := auto testS_exec hG hW (op := 0) _
      (x := .e 180055 180035) (y := .e 180053 180035) (z := .v 180053) (d := 180078)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (auto Or.inr) c hw
      (by grind [SymPt.Lt, Src.pt]) (by grind [SymPt.Lt, Src.pt])
      (by grind [SymPt.Lt, Src.pt])
    simp only [Src.pt, SymPt.eval, SignTest, h35, h53, h55] at hb'
    rw [auto edgeXQ, auto edgeXQ] at hb'
    refine ⟨c', k', by unfold nearS; rw [ite_eq_right hd]; omega, hk', F, b', ?_⟩
    rw [hb', sig_one hd]
    grind

end

/-! ## A candidate -/

/-- The update of the scan state by a candidate `j`. -/
noncomputable def upd1 (C : Chain) (k : ℕ) (σ : ℝ) (j : ℕ) : Option ℕ → Option ℕ := by
  classical
  exact fun o => match o with
    | none => some j
    | some b => if σ * edgeXk C j k < σ * edgeXk C b k then some j else some b

theorem scan_succ_cand {σ : ℝ} (h : Cand C k σ j) :
    scan C k σ (j + 1) = upd1 C k σ j (scan C k σ j) := by
  grind [upd1, scan]

section
variable (hG : P.GoodEnv)
include hG

theorem candS_exec (hW : P.n + 3 ≤ W)
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hj : j < C.m) (hk : k ≤ C.m)
    (c : Config) (hw : WordsBounded W c) (hS : SI C (C.s + k) c) (h50 : c.nreg 180050 = j)
    (h53 : c.nreg 180053 = C.s + j) (hE : Enc (c.nreg 180051) (c.nreg 180052) (scan C k (sig d) j))
    (hsc : ∀ b, scan C k (sig d) j = some b → b < C.m) :
    runs P W (candS d) c 260 c', FrameB Bsc c c' ∧ c'.nreg 180050 = j ∧
      Enc (c'.nreg 180051) (c'.nreg 180052) (upd1 C k (sig d) j (scan C k (sig d) j)) := by
  obtain ⟨h0⟩ := hS
  rcases hsj : scan C k (sig d) j with _ | b
  · rw [hsj] at hE
    simp only [Enc] at hE
    obtain ⟨c', k', e, hk'⟩ : runsEq P W (block [.copyN 180052 180050, .constN 180051 1]) c 2 c',
      c'.nreg 180052 = j ∧ c'.nreg 180051 = 1 ∧
        FrameB (fun r => decide (r = 180052 ∨ r = 180051)) c c' := by
      exec_block
      all_goals grind
    refine ⟨c', _, auto .ifLtN_true, by omega, by grind, by grind, ?_⟩
    grind [Enc, upd1]
  · rw [hsj] at hE
    obtain ⟨hf⟩ := hE
    have hbm := hsc b hsj
    have e₁ := auto Exec.addN (P := P) hw 180055 180000 180052
    set c₁ := { c with nreg := upd c.nreg 180055 (c.nreg 180000 + c.nreg 180052) }
      with hc₁
    have R₁ : keeps c₁ c [180055] := by grind
    obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto nearS_exec (d := d) hG hW hC hsn hj hbm hk
      c₁ e₁.wb_right
    have k11 : c₂.nreg 180011 = 1 := by grind
    have F₁ : FrameB Bsc c c₁ := by grind
    by_cases hn : sig d * edgeXk C j k < sig d * edgeXk C b k
    · refine ⟨_, _, auto .ifLtN_false _ (e₁ ;; e₂ ;;
        auto .ifLtN_false _ (Exec.copyN e₂.wb_right 180052 180050)), by omega,
        by grind,
        ?_, ?_⟩
      all_goals grind [Enc, upd1]
    · have h0' : c₂.nreg 180078 = 0 := by grind
      refine ⟨_, _, auto .ifLtN_false _ (e₁ ;; e₂ ;;
        auto .ifLtN_true _ (.skip e₂.wb_right)), by omega,
        by grind, by grind, ?_⟩
      grind [Enc, upd1]

/-! ## One step of the scan -/

set_option maxHeartbeats 1000000 in
theorem scanBody_exec (hW : P.n + 8 ≤ W)
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hj : j < C.m) (hk : k ≤ C.m)
    (c : Config) (hw : WordsBounded W c) (hS : SI C (C.s + k) c) (h50 : c.nreg 180050 = j)
    (hE : Enc (c.nreg 180051) (c.nreg 180052) (scan C k (sig d) j))
    (hsc : ∀ b, scan C k (sig d) j = some b → b < C.m) :
    runs P W (scanBody d) c 1600 c', FrameB Bsc c c' ∧
      c'.nreg 180050 = j + 1 ∧
      Enc (c'.nreg 180051) (c'.nreg 180052) (scan C k (sig d) (j + 1)) := by
  have hS0 := hS
  obtain ⟨h0⟩ := hS
  have lj : C.s + j < P.n := by omega
  have lk : C.s + k < P.n := by omega
  -- indices
  obtain ⟨c₁, k₁, e₁, hk₁, q53, q54, R₁⟩ : runsEq P W (block [.addN 180053 180000 180050, .addN 180054 180053 180011]) c 2 c₁,
    c₁.nreg 180053 = C.s + j ∧ c₁.nreg 180054 = C.s + j + 1 ∧
      FrameB (fun r => decide (r = 180053 ∨ r = 180054)) c c₁ := by
    exec_block
    all_goals grind
  have G₁ := auto sc_of_two _ _ R₁
  have S₁ := hS0.keep G₁
  -- the four height tests
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, b56, t56⟩ := auto testV_exec hG _ (op := 1) _ (d := 180056) _
    _ _ c₁ e₁.wb_right q53 S₁.2.2.2 q53 lj lk lj
  have S₂ := S₁.keep (auto sc_of_bt _ F₂)
  have q53₂ : c₂.nreg 180053 = C.s + j := by grind
  have q54₂ : c₂.nreg 180054 = C.s + j + 1 := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, F₃, b57, t57⟩ := auto testV_exec hG _ (op := 1) _ (d := 180057) _
    _ _ c₂ e₂.wb_right S₂.2.2.2 q54₂ q53₂ lk _ lj
  have S₃ := S₂.keep (auto sc_of_bt _ F₃)
  have q53₃ : c₃.nreg 180053 = C.s + j := by grind
  have q54₃ : c₃.nreg 180054 = C.s + j + 1 := by grind
  obtain ⟨c₄, k₄, e₄, hk₄, F₄, b58, t58⟩ := testV_exec hG (by omega) (op := 1) (by omega) (d := 180058) (by omega)
    (by omega) (by omega) c₃ e₃.wb_right q54₃ S₃.2.2.2 q53₃ (by omega) lk lj
  have S₄ := S₃.keep (sc_of_bt (by omega) F₄)
  have q53₄ : c₄.nreg 180053 = C.s + j := by grind
  obtain ⟨c₅, k₅, e₅, hk₅, F₅, b59, t59⟩ := testV_exec hG (by omega) (op := 1) (by omega) (d := 180059) (by omega)
    (by omega) (by omega) c₄ e₄.wb_right S₄.2.2.2 q53₄ q53₄ lk lj lj
  have S₅ := S₄.keep (sc_of_bt (by omega) F₅)
  simp only [SignTest] at t56 t57 t58 t59
  rwd [vtxQ, vtxQ] at t56 t59
  rw [vtxQ hC hsn (by omega) lk, show C.s + j + 1 = C.s + (j + 1) by ring,
    vtxQ hC hsn (by omega) (by omega)] at t57 t58
  -- the bits in `c₅`
  have r57 : c₅.nreg 180057 = c₃.nreg 180057 := by grind
  have r58 : c₅.nreg 180058 = c₄.nreg 180058 := by grind
  rw [← show c₅.nreg 180056 = c₂.nreg 180056 by
      grind] at b56 t56
  rw [← r57] at b57 t57
  rw [← r58] at b58 t58
  have W2 : 2 ≤ W := by omega
  obtain ⟨c₆, k₆, e₆, hk₆, v₆, F₆⟩ := andS_exec (P := P) W2 c₅ e₅.wb_right (d := 180056) (by decide) S₅.2.2.1 b56 b57
  have S₆ := S₅.keep (sc_of_one (by omega) F₆)
  obtain ⟨c₇, k₇, e₇, hk₇, v₇, F₇⟩ := andS_exec (P := P) W2 c₆ e₆.wb_right (d := 180058)
    (x := 180058) (y := 180059) (by decide) S₆.2.2.1 (by grind)
    (by grind)
  have A₇ := and_bit (show c₆.nreg 180058 ≤ 1 by rwa [fr1 F₆ (by decide)])
    (show c₆.nreg 180059 ≤ 1 by rwa [fr1 F₆ (by decide)])
  rw [← v₇, fr1 F₆ (by decide), fr1 F₆ (by decide), t58, t59] at A₇
  have S₇ := S₆.keep (auto sc_of_one _ F₇)
  have x56 : c₇.nreg 180056 = c₆.nreg 180056 := by grind
  obtain ⟨c₈, k₈, e₈, hk₈, v₈, F₈⟩ := auto orS_exec (P := P) W2 c₇ e₇.wb_right (d := 180076)
    (x := 180056) (t := 180079) _ _ _ S₇.2.2.1
    _ A₇.1
  have S₈ := S₇.keep (auto sc_of_two _ _ F₈)
  obtain ⟨c₉, k₉, e₉, hk₉, F₉, b77, t77⟩ := auto sideS_exec (d := d) hG _ hC hsn hj
    hk c₈ e₈.wb_right S₈.2.2.2
  have S₉ := S₈.keep (auto sc_of_bt _ F₉)
  have x76 : c₉.nreg 180076 = c₈.nreg 180076 := F₉.1 _ (by decide)
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, v₁₀, F₁₀⟩ := auto andS_exec (P := P) W2 c₉ e₉.wb_right (d := 180076)
    (x := 180076) _ S₉.2.2.1
  have S₁₀ := S₉.keep (auto sc_of_one _ F₁₀)
  have hcand : c₁₀.nreg 180076 = 1 ↔ Cand C k (sig d) j := by
    grind [Strad, Cand]
  -- the scan registers are unchanged so far
  have G₁₀ := (((((((((auto sc_of_bt _ F₂).trans (auto sc_of_bt _ F₃)).trans
    (auto sc_of_bt _ F₄)).trans (auto sc_of_bt _ F₅)).trans (auto sc_of_one _ F₆)).trans
    (auto sc_of_one _ F₇)).trans (auto sc_of_two _ _ F₈)).trans
    (auto sc_of_bt _ F₉)).trans (auto sc_of_one _ F₁₀))
  have keepS : agreesOn r c₁₀ c₁, r = 180050 ∨ r = 180051 ∨ r = 180052 ∨ r = 180053 := by
    rintro r (rfl | rfl | rfl | rfl) <;>
    grind
  obtain ⟨c₁₁, k₁₁, e₁₁, hk₁₁, F₁₁, p50', hE'⟩ : runs P W (.ifLtN 180076 180011 .skip (candS d)) c₁₀ 262 c₁₁,
    FrameB Bsc c₁₀ c₁₁ ∧
      c₁₁.nreg 180050 = j ∧
      Enc (c₁₁.nreg 180051) (c₁₁.nreg 180052) (scan C k (sig d) (j + 1)) := by
    by_cases hc : Cand C k (sig d) j
    · obtain ⟨c', k', e', hk', F', q50', hE''⟩ := auto candS_exec hG _ hC
        hsn hj hk c₁₀ e₁₀.wb_right S₁₀ _ _ _ hsc
      refine ⟨c', _, .ifLtN_false (by rw [hcand.2 hc, S₁₀.2.2.1]; omega) e', by omega, F', q50',
        ?_⟩
      grind [scan_succ_cand]
    · refine ⟨c₁₀, _, .ifLtN_true (by rw [show c₁₀.nreg 180076 = 0 by grind, S₁₀.2.2.1]; omega) (.skip e₁₀.wb_right), by omega,
        FrameB.refl _ _, by grind, ?_⟩
      grind [scan]
  refine ⟨_, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉ ;;
    e₁₀ ;; e₁₁ ;; auto Exec.addN e₁₁.wb_right 180050 180050 180011, by omega, ?_, ?_, ?_⟩
  · refine ((G₁.trans G₁₀).trans F₁₁).trans ⟨fun r hr => ?_, by grind, rfl, rfl, rfl⟩
    have : r ≠ 180050 := by
      grind
    grind
  all_goals grind

/-- **The scan**: registers `180051, 180052` encode `scan C k σ m` (at most `1602 m + 5`
steps). -/
theorem scanS_exec (hW : P.n + 8 ≤ W)
    (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n) (hk : k ≤ C.m)
    (c : Config) (hw : WordsBounded W c) (hS : SI C (C.s + k) c) :
    runs P W (scanS d) c (1602 * C.m + 5) c', FrameB Bsc c c' ∧
      Enc (c'.nreg 180051) (c'.nreg 180052) (scan C k (sig d) C.m) := by
  obtain ⟨c₁, k₁, e₁, hk₁, q50, q51, q52, R₁⟩ : runsEq P W (block [.constN 180050 0, .constN 180051 0, .constN 180052 0]) c 3 c₁,
    c₁.nreg 180050 = 0 ∧ c₁.nreg 180051 = 0 ∧ c₁.nreg 180052 = 0 ∧ FrameB Bsc c c₁ := by
    exec_block
    all_goals grind
  let I : Config → Prop := fun e => WordsBounded W e ∧ FrameB Bsc c e ∧ SI C (C.s + k) e ∧
    e.nreg 180050 ≤ C.m ∧ Enc (e.nreg 180051) (e.nreg 180052) (scan C k (sig d) (e.nreg 180050))
  obtain ⟨c₂, k₂, e₂, ⟨w₂, F₂, S₂, l₂, E₂⟩, hex, hk₂⟩ :=
    auto Exec.whileLtN_bounded (W := W) (a := 180050) I
      (fun e => C.m - e.nreg 180050) 1600 _
      (by
        intro e ⟨we, Fe, Se, le, Ee⟩ hlt
        rw [Se.2.1] at hlt
        obtain ⟨e', k', ex, hk', F', q50'⟩ := scanBody_exec hG hW hC hsn
          hlt hk e we Se rfl Ee fun b hb => by
            have := (scan_some hb).1; omega
        refine ⟨e', k', ex, ⟨ex.wb_right, Fe.trans F', Se.keep F', by grind⟩,
          hk', by omega⟩)
      ⟨e₁.wb_right, R₁, hS.keep R₁, by omega, by grind [Enc, scan]⟩
  rw [S₂.2.1] at hex
  rw [show c₂.nreg 180050 = C.m by omega] at E₂
  refine ⟨c₂, _, e₁ ;; e₂, ?_, F₂, E₂⟩
  omega
