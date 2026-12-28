module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.WalkKey

/-!
# Lemma 3.6 (WP-H), RAM part 1: calling the sign kernel on registers

`sgnS op s₁ s₂ s₃` loads three symbolic points from registers (`SymSrc`: a vertex index, an edge
point `(e, h)`, or three consecutive registers in the `SymPtIn` layout) into the input slots of
the sign kernel (`10000`, `10003`, `10006`), sets the test `op`, and runs the kernel.
`sgnS_exec`: at most `245` steps, only the registers `10000 … 10499` written (`WalkKey.Bk`), the
answer bit in `10010`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

variable {c c' : Config} {p p₁ p₂ p₃ : SymPt} {P : Polygon} {W : ℕ}

/-- **A source of a symbolic point** in registers. -/
inductive SymSrc where
  /-- The vertex whose index is in register `r`. -/
  | vtx (r : ℕ)
  /-- The point of the edge in register `re` at the height of the vertex in register `rh`. -/
  | edge (re rh : ℕ)
  /-- Three registers `r, r + 1, r + 2` in the `SymPtIn` layout. -/
  | regs (r : ℕ)

/-- The instructions loading a source into the slot `t`. -/
def SymSrc.load (t : ℕ) : SymSrc → List Instr
  | .vtx r => [.constN t 0, .copyN (t + 1) r]
  | .edge re rh => [.constN t 1, .copyN (t + 1) re, .copyN (t + 2) rh]
  | .regs r => [.copyN t r, .copyN (t + 1) (r + 1), .copyN (t + 2) (r + 2)]

/-- The source holds the symbolic point `p` in `c`. -/
def SymSrc.Holds (c : Config) : SymSrc → SymPt → Prop
  | .vtx r, p => p = .vtx (c.nreg r)
  | .edge re rh, p => p = .onEdge (c.nreg re) (c.nreg rh)
  | .regs r, p => c.SymPtIn r p

/-- The registers read by a source avoid the kernel's registers. -/
def SymSrc.Out : SymSrc → Prop
  | .vtx r => Bk r = false
  | .edge re rh => Bk re = false ∧ Bk rh = false
  | .regs r => Bk r = false ∧ Bk (r + 1) = false ∧ Bk (r + 2) = false

/-- A frame for fewer registers is a frame for more. -/
theorem FrameB.mono {B B' : ℕ → Bool} (h : FrameB B c c')
    (hB : ∀ r, B r = true → B' r = true) : FrameB B' c c' := by
  grind

instance (s : SymSrc) : Decidable s.Out := by
  cases s <;> unfold SymSrc.Out <;> infer_instance

/-- **Calling the sign kernel** on three sources with the test `op`. -/
def sgnS (op : ℕ) (s₁ s₂ s₃ : SymSrc) : Stmt :=
  block (s₁.load 10000) ;; block (s₂.load 10003) ;; block (s₃.load 10006) ;;
    .instr (.constN 10009 op) ;; signProg

theorem wr_load (t : ℕ) (ht : 10000 ≤ t ∧ t + 2 < 10500) (s : SymSrc) :
    wr Bk (block (s.load t)) = true := by
  cases s <;> simp [SymSrc.load, block, wr, wrOK, Bk] <;> omega

/-- Two sources agree on configurations that agree on their registers. -/
theorem holds_congr {s : SymSrc} (hs : s.Out)
    (hc : agreesOn r c' c, Bk r = false) (h : s.Holds c p) : s.Holds c' p := by
  cases s with
  | vtx r => simp only [SymSrc.Holds] at h ⊢; rw [hc r hs]; omega
  | edge re rh =>
    simp only [SymSrc.Holds] at h ⊢; rw [hc re hs.1, hc rh hs.2]; omega
  | regs r =>
    simp only [SymSrc.Holds] at h ⊢
    cases p with
    | vtx i =>
      simp only [Config.SymPtIn] at h ⊢
      rw [hc r hs.1, hc (r + 1) hs.2.1]; omega
    | onEdge e h' =>
      simp only [Config.SymPtIn] at h ⊢
      rw [hc r hs.1, hc (r + 1) hs.2.1, hc (r + 2) hs.2.2]; omega

/-- Close a goal about explicit register updates by case analysis. -/
macro "upd_solve" : tactic =>
  `(tactic| (simp only [Machine.upd_apply]; (repeat' split_ifs) <;> first | rfl | omega | simp_all))

/-- **Loading a source** into the slot `t`. -/
theorem load_exec (t : ℕ) (hW : 1 ≤ W) (s : SymSrc) (c : Config)
    (hw : WordsBounded W c) (hs : s.Out) (hts : ∀ r, Bk r = false → r ≠ t ∧ r ≠ t + 1 ∧ r ≠ t + 2)
 (hp : s.Holds c p) :
    runs P W (block (s.load t)) c 3 c', c'.SymPtIn t p ∧
      (agreesOn r c' c, r ≠ t → r ≠ t + 1 → r ≠ t + 2) := by
  cases s with
  | vtx r =>
    subst hp
    have h1 := hts r hs
    exec_block
    all_goals grind [Config.SymPtIn]
  | edge re rh =>
    subst hp
    have h1 := hts re hs.1
    have h2 := hts rh hs.2
    exec_block
    · omega
    · refine ⟨by omega, ?_, by grind⟩
      all_goals grind [Config.SymPtIn]
  | regs r =>
    simp only [SymSrc.Holds] at hp
    have h3 := hts (r + 2) hs.2.2
    exec_block
    refine ⟨by omega, ?_, fun r' h1' h2' h3' => ?_⟩
    · cases p with
      | vtx i =>
        grind [Config.SymPtIn]
      | onEdge e h =>
        grind [Config.SymPtIn]
    · upd_solve

/-- **The sign kernel on three sources.** -/
theorem sgnS_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (op : ℕ)
    (hop : op ≤ 3) (s₁ s₂ s₃ : SymSrc) (c : Config) (hw : WordsBounded W c) (o₁ : s₁.Out)
    (o₂ : s₂.Out) (o₃ : s₃.Out) (h₁ : s₁.Holds c p₁) (h₂ : s₂.Holds c p₂)
    (h₃ : s₃.Holds c p₃) (l₁ : p₁.Lt P.n) (l₂ : p₂.Lt P.n) (l₃ : p₃.Lt P.n) :
    runs P W (sgnS op s₁ s₂ s₃) c 245 c', FrameB Bk c c' ∧
      c'.nreg 10010 ≤ 1 ∧
      (c'.nreg 10010 = 1 ↔ SignTest op (p₁.eval P.sheared) (p₂.eval P.sheared) (p₃.eval P.sheared)) := by
  have_hW1
  obtain ⟨c₁, k₁, e₁, hk₁⟩ := auto load_exec (P := P) 10000 hW1 s₁ c
  have f₁ := exec_frameB e₁ (auto wr_load 10000 _ s₁)
  obtain ⟨c₂, k₂, e₂, hk₂⟩ := auto load_exec (P := P) 10003 hW1 s₂ c₁ e₁.wb_right o₂
    _ (holds_congr o₂ f₁.1 h₂)
  have f₂ := exec_frameB e₂ (auto wr_load 10003 _ s₂)
  obtain ⟨c₃, k₃, e₃, hk₃⟩ := auto load_exec (P := P) 10006 hW1 s₃ c₂ e₂.wb_right o₃
    _
    (holds_congr o₃ ((by grind)) h₃)
  have f₃ := exec_frameB e₃ (auto wr_load 10006 _ s₃)
  have w₄ := WordsBounded.upd_nreg e₃.wb_right (show op ≤ W by omega) c₃.pc (r := 10009)
  have e₄ := auto Exec.constN e₃.wb_right 10009 op (P := P)
  set c₄ := { c₃ with nreg := upd c₃.nreg 10009 op } with hc₄
  -- the slots survive the later loads
  have keep : ∀ (d : Config) t q, d.SymPtIn t q →
      ∀ d' : Config, (agreesOn r d' d, r = t ∨ r = t + 1 ∨ r = t + 2) →
        d'.SymPtIn t q := by
    intro d t q hq d' hd
    cases q with
    | vtx i =>
      grind [Config.SymPtIn]
    | onEdge e h =>
      grind [Config.SymPtIn]
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, bit₅, sig₅⟩ := auto sig_exec c₄ w₄ hG hW
    _ l₁ l₂ l₃
  rw [show c₄.nreg 10009 = op by grind] at sig₅
  refine ⟨c₅, k₁ + (k₂ + (k₃ + (1 + k₅))), e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega,
    by grind, bit₅, sig₅⟩
