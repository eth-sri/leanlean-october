module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.WalkKey
public import Chazelle.Core.BruteOK

/-!
# WP-K: sign tests on symbolic points held in registers

A thin layer over the sign kernel (`WalkKey.sig_exec`): the three points of a test are described
by *sources* (`Src`): a vertex whose index is in a register, or an edge point whose edge and
height vertex are in two registers.  `testS op x y z d` loads the three points into the kernel's
input registers, runs the kernel and copies the answer bit into register `d`
(`testS_exec`: at most `245` steps, only the kernel's registers `10000 … 10499` and `d` change).
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {P : Polygon} {W op d : ℕ}

/-- A symbolic point in registers: a vertex (index register) or an edge point (edge and height
registers). -/
inductive Src where
  | v (r : ℕ)
  | e (r₁ r₂ : ℕ)

/-- Load a source into the three kernel registers from `s`. -/
def Src.load (s : ℕ) : Src → Stmt
  | .v r => block [.constN s 0, .copyN (s + 1) r]
  | .e r₁ r₂ => block [.constN s 1, .copyN (s + 1) r₁, .copyN (s + 2) r₂]

/-- The symbolic point of a source in a configuration. -/
def Src.pt (c : Config) : Src → SymPt
  | .v r => .vtx (c.nreg r)
  | .e r₁ r₂ => .onEdge (c.nreg r₁) (c.nreg r₂)

/-- The registers of a source are outside the kernel's registers. -/
def Src.Out : Src → Prop
  | .v r => r < 10000 ∨ 10500 ≤ r
  | .e r₁ r₂ => (r₁ < 10000 ∨ 10500 ≤ r₁) ∧ (r₂ < 10000 ∨ 10500 ≤ r₂)

/-- A sign test with its answer bit copied to register `d`. -/
def testS (op : ℕ) (x y z : Src) (d : ℕ) : Stmt :=
  x.load 10000 ;; y.load 10003 ;; z.load 10006 ;;
    .instr (.constN 10009 op) ;; signProg ;; .instr (.copyN d 10010)

theorem load_exec (hW : 1 ≤ W) (s : ℕ) (hs : 10000 ≤ s ∧ s + 3 ≤ 10500)
    (x : Src) (hx : x.Out) (c : Config) (hw : WordsBounded W c) :
    runs P W (x.load s) c 3 c', c'.SymPtIn s (x.pt c) ∧
      (agreesOn r c' c, (r < s ∨ s + 3 ≤ r)) ∧ c'.rreg = c.rreg ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output := by
  cases x with
  | v r =>
    simp only [Src.Out] at hx
    exec_block
    all_goals grind [Src.pt, Config.SymPtIn]
  | e r₁ r₂ =>
    simp only [Src.Out] at hx
    exec_block
    all_goals grind [Src.pt, Config.SymPtIn]

theorem src_pt_eq {x : Src} (hx : x.Out) {c c' : Config}
    (h : agreesOn r c' c, (r < 10000 ∨ 10500 ≤ r)) : x.pt c' = x.pt c := by
  cases x with
  | v r => simp only [Src.pt, Src.Out] at hx ⊢; grind
  | e r₁ r₂ => simp only [Src.pt, Src.Out] at hx ⊢; grind

/-- The write set of a test: the kernel's registers and the destination. -/
def Bt (d : ℕ) (r : ℕ) : Bool := Bk r || decide (r = d)

attribute [grind =] Bt

/-- **A sign test into register `d`** (at most `245` steps). -/
theorem testS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (hop : op ≤ 3) {x y z : Src} (hx : x.Out) (hy : y.Out) (hz : z.Out)
    (c : Config) (hw : WordsBounded W c) (hlx : (x.pt c).Lt P.n) (hly : (y.pt c).Lt P.n)
    (hlz : (z.pt c).Lt P.n) :
    runs P W (testS op x y z d) c 245 c', FrameB (Bt d) c c' ∧
      c'.nreg d ≤ 1 ∧
      (c'.nreg d = 1 ↔ SignTest op ((x.pt c).eval P.sheared) ((y.pt c).eval P.sheared)
        ((z.pt c).eval P.sheared)) := by
  have_hW1
  obtain ⟨c₁, k₁, e₁, hk₁, s₁, r₁⟩ :=
    auto load_exec (P := P) hW1 10000 _ x hx c
  obtain ⟨c₂, k₂, e₂, hk₂, s₂, r₂⟩ :=
    auto load_exec (P := P) hW1 10003 _ y hy c₁ e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, s₃, r₃⟩ :=
    auto load_exec (P := P) hW1 10006 _ z hz c₂ e₂.wb_right
  have e₄ := auto Exec.constN (P := P) e₃.wb_right 10009 op
  set c₄ := { c₃ with nreg := upd c₃.nreg 10009 op }
  have q₄ : keeps c₄ c₃ [10009] := by grind
  -- the points survive
  have hop₄ : c₄.nreg 10009 = op := by grind
  obtain ⟨c₅, k₅, e₅, hk₅⟩ := auto sig_exec c₄ e₄.wb_right hG hW
    _ hlx hly hlz (auto symPtIn_of_eq) (by
      rw [← show y.pt c₁ = y.pt c from auto src_pt_eq]
      exact auto symPtIn_of_eq) (by
      rw [← show z.pt c₂ = z.pt c by
          grind [src_pt_eq]]
      exact auto symPtIn_of_eq)
  have e₆ := Exec.copyN (P := P) e₅.wb_right d 10010
  set c₆ := { c₅ with nreg := upd c₅.nreg d (c₅.nreg 10010) }
  have ex : Exec P W (testS op x y z d) c c₆ (k₁ + (k₂ + (k₃ + (1 + (k₅ + 1))))) :=
    e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆
  grind
