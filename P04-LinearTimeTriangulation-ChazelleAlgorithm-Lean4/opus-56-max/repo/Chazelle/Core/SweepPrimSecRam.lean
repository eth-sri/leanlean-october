module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepPrimSec

/-!
# Sweep RAM primitives (WP-D2), part 4: the left sector at a tour vertex on the RAM

`secAt` decides, for the vertex `6 + i` (`i ≤ 2m`, register `50121`) of the walk of the chain
model `chainModel C` and the direction code `σ` (register `50203`, `dirOf σ = ±1`), whether the
point `rayPt v (dirOf σ) 1` lies in the open left sector of the walk at the vertex
(`secAt_exec`); the answer bit goes to `50110`.

The neighbours of the vertex are tour vertices (`secGen`, `1 ≤ i < 2m`), or the top of the slit
(`secFirst`, `i = 0`, before the vertex; `secLast`, `i = 2m`, after it).  The top of the slit is
not a symbolic point; it lies straight above the vertex (the top of the chain), so its comparison
bits are constants and the orientation bits are comparison bits of the other neighbour.  The ten
sign bits and the direction bit are combined by the compiled formula `secBF`
(`SweepPrimBool`, `SweepPrimSec`).

Registers: slots `50130` (before), `50133` (vertex), `50136` (after); bits `50140 … 50150`
(direction, the four comparison bits of the next vertex, of the previous vertex, orientation);
the formula at `50300 …`.
-/

namespace Chazelle.Core.SweepPrim

open Machine Machine.Stmt Programs SignK WalkKey NFLoc
open Chazelle.Chain (sideCcw sideCross sideDot sideLeft sideLeftOf)

@[expose] public section

/-! ## Bits -/

variable {c c' : Config} {r r' W v x base i : ℕ} {p q : Prop} {P : Polygon} {sv sx s : SymPt}
  {B : ℕ → Bool} {H : Host} {C : Chain}

/-- Register `r` holds the bit of `p`. -/
def BitIs (c : Config) (r : ℕ) (p : Prop) : Prop := c.nreg r ≤ 1 ∧ (c.nreg r = 1 ↔ p)

section
variable (h : BitIs c r p)
include h

theorem BitIs.of_eq
    (he : c'.nreg r' = c.nreg r) : BitIs c' r' p := by
  grind [BitIs]

theorem BitIs.congr (hpq : p ↔ q) :
    BitIs c r q := by grind

theorem BitIs.dec :
    decide (c.nreg r = 1) = true ↔ p := by rw [decide_eq_true_iff]; exact h.2

end

theorem BitIs.const_one (h : c.nreg r = 1) (hp : p) :
    BitIs c r p := ⟨by omega, fun _ => hp, fun _ => h⟩

theorem BitIs.const_zero (h : c.nreg r = 0) (hp : ¬ p) :
    BitIs c r p := ⟨by omega, by omega, by grind⟩

/-! ## Four comparison bits -/

/-- The four comparison bits of the point of slot `x` with the point of slot `v`: heights
`v < x`, `x < v`, abscissae `v < x`, `x < v`, into `base … base + 3`. -/
def cmp4 (v x base : ℕ) : Stmt :=
  kbit v x v 1 base ;; kbit x v x 1 (base + 1) ;;
    kbit v x v 0 (base + 2) ;; kbit x v x 0 (base + 3)

/-- The registers written by `cmp4 _ _ base`. -/
def B4 (base r : ℕ) : Bool := Bk r || decide (base ≤ r ∧ r < base + 4)

attribute [grind =] B4

theorem wr_cmp4 (v x base : ℕ) : wr (B4 base) (cmp4 v x base) = true := by
  have h := fun (a b d op dst : ℕ) (hd : base ≤ dst ∧ dst < base + 4) =>
    auto wr_mono (wr_kbit a b d op dst) (B' := B4 base)
  grind [cmp4, wr]

/-- The height of a symbolic point of `Qof P`. -/
noncomputable abbrev Ys (P : Polygon) (s : SymPt) : ℝ := (s.eval P.sheared).2
/-- The abscissa of a symbolic point of `Qof P`. -/
noncomputable abbrev Xs (P : Polygon) (s : SymPt) : ℝ := (s.eval P.sheared).1

/-- **Four comparison bits** (at most `964` steps). -/
theorem cmp4_exec (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (c : Config)
    (hw : WordsBounded W c) (hv : 10500 ≤ v) (hx : 10500 ≤ x)
    (hvb : v + 3 ≤ base) (hxb : x + 3 ≤ base) (hlv : sv.Lt P.n)
    (hlx : sx.Lt P.n) (hsv : c.SymPtIn v sv) (hsx : c.SymPtIn x sx) :
    runs P W (cmp4 v x base) c 964 c', FrameB (B4 base) c c' ∧
      BitIs c' base (Ys P sv < Ys P sx) ∧ BitIs c' (base + 1) (Ys P sx < Ys P sv) ∧
      BitIs c' (base + 2) (Xs P sv < Xs P sx) ∧ BitIs c' (base + 3) (Xs P sx < Xs P sv) := by
  have keep : ∀ {c₁ c₂ : Config} {dst : ℕ}, FrameB (Bkb dst) c₁ c₂ → base ≤ dst →
      ∀ {r : ℕ} {s : SymPt}, 10500 ≤ r → r + 3 ≤ base → c₁.SymPtIn r s → c₂.SymPtIn r s :=
    fun hf hd r s hr hrb hs => symPtIn_of_eq hs (by grind)
  obtain ⟨c₁, k₁, e₁, hk₁, f₁, b₁, t₁⟩ := kbit_exec (op := 1) (dst := base) hG hW c hw hv hx hv (by omega) (by norm_num)
    hlv hlx hlv hsv hsx hsv
  have sv₁ := keep f₁ le_rfl hv hvb hsv
  have sx₁ := keep f₁ le_rfl hx hxb hsx
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, b₂, t₂⟩ := kbit_exec (op := 1) (dst := base + 1) hG hW c₁ e₁.wb_right hx hv hx (by omega)
    (by norm_num) hlx hlv hlx sx₁ sv₁ sx₁
  have sv₂ := keep f₂ (by omega) hv hvb sv₁
  have sx₂ := keep f₂ (by omega) hx hxb sx₁
  obtain ⟨c₃, k₃, e₃, hk₃, f₃, b₃, t₃⟩ := kbit_exec (op := 0) (dst := base + 2) hG hW c₂ e₂.wb_right hv hx hv (by omega)
    (by norm_num) hlv hlx hlv sv₂ sx₂ sv₂
  have sx₃ := auto keep
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, b₄, t₄⟩ := auto kbit_exec (op := 0) (dst := base + 3) hG hW c₃ e₃.wb_right hx hv hx _
    _ hlx hlv hlx sx₃ (auto keep)
  have kp : ∀ {c₁ c₂ : Config} {dst : ℕ}, FrameB (Bkb dst) c₁ c₂ → ∀ {r : ℕ}, 10500 ≤ r →
      r ≠ dst → c₂.nreg r = c₁.nreg r := by grind
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄) (wr_cmp4 v x base), ?_, ?_, ?_, ⟨b₄, t₄⟩⟩
  · refine BitIs.of_eq ⟨b₁, t₁⟩ ?_
    grind
  · refine BitIs.of_eq ⟨b₂, t₂⟩ ?_
    rw [auto kp, auto kp]
  · exact BitIs.of_eq ⟨b₃, t₃⟩ ((by grind))


/-! ## Frames and preservation -/

theorem symPtIn_keep (hs : c.SymPtIn r s)
    (hf : FrameB B c c') (hB : ∀ j, r ≤ j → j < r + 3 → B j = false) : c'.SymPtIn r s :=
  auto symPtIn_of_eq

theorem BitIs.keep (h : BitIs c r p)
    (hf : FrameB B c c') (hB : B r = false) : BitIs c' r p := h.of_eq (hf.1 r hB)

/-- The registers the sector procedure may write. -/
def Bsec (r : ℕ) : Bool :=
  Bk r || Bhost r || Btvi r || decide (50100 ≤ r ∧ r < 50200 ∧ r ≠ 50121) ||
    decide (50300 ≤ r ∧ r < 51000)

attribute [grind =] Bsec

/-- **The ten sign bits of a corner** `a → v → b` in `50141 … 50150`. -/
def BitsOK (c : Config) (a v b : Point) : Prop :=
  BitIs c 50141 (v.2 < b.2) ∧ BitIs c 50142 (b.2 < v.2) ∧ BitIs c 50143 (v.1 < b.1) ∧
    BitIs c 50144 (b.1 < v.1) ∧ BitIs c 50145 (v.2 < a.2) ∧ BitIs c 50146 (a.2 < v.2) ∧
    BitIs c 50147 (v.1 < a.1) ∧ BitIs c 50148 (a.1 < v.1) ∧ BitIs c 50149 (0 < det a v b) ∧
    BitIs c 50150 (det a v b = 0)

/-- One index instruction keeps the environment. -/
theorem CEnv.step (hE : CEnv P W H C c)
    {i : Instr} (e : Exec P W (.instr i) c c' 1)
    (hi : wr (fun r => r == 50120) (.instr i) = true) : CEnv P W H C c' :=
  auto hE.frame (exec_frameB e hi) e.wb_right

/-! ## The general corner -/

/-- Three tour vertices `i - 1, i, i + 1` and their ten sign bits. -/
def secGen : Stmt :=
  .instr (.subN 50120 50121 50032) ;; tvLoad 50130 ;;
    .instr (.copyN 50120 50121) ;; tvLoad 50133 ;;
      .instr (.addN 50120 50121 50032) ;; tvLoad 50136 ;;
        cmp4 50133 50136 50141 ;; cmp4 50133 50130 50145 ;;
          kbit 50130 50133 50136 2 50149 ;; kbit 50130 50133 50136 3 50150

theorem wr_secGen : wr Bsec secGen = true := by decide

/-- **The ten bits at an inner tour vertex** (`1 ≤ i < 2m`). -/
theorem secGen_exec (c : Config)
    (hE : CEnv P W H C c) (h121 : c.nreg 50121 = i) (hi1 : 1 ≤ i) (hi : i < 2 * C.m) :
    runs P W secGen c (81 * H.length + 2600) c', FrameB Bsec c c' ∧
      CEnv P W H C c' ∧ BitsOK c' (C.model.W.vtx ((i - 1) + 6))
        (C.model.W.vtx (i + 6)) (C.model.W.vtx ((i + 1) + 6)) := by
  have hG := hE.hG
  have hW := hE.hW
  -- previous vertex
  have e₁ := Exec.subN (P := P) hE.wb 50120 50121 50032
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sa, ia, la, va, -⟩ := tvLoad_exec _ (hE.step e₁ (by decide))
    (i := i - 1) (by simp [h121, hE.r32]) (by omega) (dst := 50130) (by norm_num)
  have r121₂ : c₂.nreg 50121 = i := by rwd [f₂.1]; grind
  -- the vertex
  have e₃ := Exec.copyN (P := P) e₂.wb_right 50120 50121
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, sv, iv, lv, vv, -⟩ := tvLoad_exec _ (hE₂.step e₃ (by decide))
    (i := i) (by grind) (by omega) (dst := 50133) (by norm_num)
  have r121₄ : c₄.nreg 50121 = i := by rwd [f₄.1]; grind
  -- the next vertex
  have e₅ := Exec.addN (P := P) e₄.wb_right 50120 50121 50032
    (by rw [r121₄, hE₄.r32]; have := hE₄.NW; have := C.m_lt; have := hE₄.n_eq; omega)
  obtain ⟨c₆, k₆, e₆, hk₆, f₆, hE₆, sb, ib, lb, vb, -⟩ := tvLoad_exec _ (hE₄.step e₅ (by decide))
    (i := i + 1) (by simp [r121₄, hE₄.r32]) (by omega) (dst := 50136) (by norm_num)
  have iv₆ := symPtIn_keep (symPtIn_of_eq iv (by grind)) f₆ (by intro j h1 h2; interval_cases j <;> decide)
  -- the bits
  obtain ⟨c₇, k₇, e₇, hk₇, f₇, b1⟩ := cmp4_exec (base := 50141) hG hW c₆
    e₆.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) lv lb iv₆ ib
  have ia₇ := symPtIn_keep (symPtIn_keep (symPtIn_of_eq (symPtIn_keep (symPtIn_of_eq ia (by grind)) f₄ (by grind)) (by grind)) f₆ (by intro j h1 h2; interval_cases j <;> decide)) f₇ (by grind)
  have iv₇ := symPtIn_keep iv₆ f₇ (by grind)
  obtain ⟨c₈, k₈, e₈, hk₈, f₈, b5⟩ := cmp4_exec (base := 50145) hG hW c₇
    e₇.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) lv la iv₇ ia₇
  have ia₈ := symPtIn_keep ia₇ f₈ (by grind)
  have iv₈ := symPtIn_keep iv₇ f₈ (by grind)
  have ib₈ := symPtIn_keep (symPtIn_keep ib f₇ (by grind)) f₈ (by grind)
  obtain ⟨c₉, k₉, e₉, hk₉, f₉, b9⟩ := kbit_exec (op := 2) (dst := 50149) hG hW c₈
    e₈.wb_right (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) la lv lb
    ia₈ iv₈ ib₈
  obtain ⟨c₁₀, k₁₀, e₁₀, hk₁₀, f₁₀, b10⟩ := auto kbit_exec (op := 3) (dst := 50150) hG hW c₉
    e₉.wb_right _ _ _ _ _ la lv lb
    (auto symPtIn_keep) (auto symPtIn_keep) (auto symPtIn_keep)
  refine ⟨c₁₀, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉ ;; e₁₀, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇ ;; e₈ ;; e₉ ;; e₁₀) wr_secGen, auto (auto (auto (auto hE₆.frame f₇ e₇.wb_right).frame f₈ e₈.wb_right).frame f₉ e₉.wb_right).frame f₁₀ e₁₀.wb_right, ?_⟩
  grind [BitsOK, SignTest, BitIs]


/-! ## The corners at the top of the chain -/

theorem BitIs.of_bf {f : BF} {v : ℕ → Bool}
    (h : c.nreg r = (f.eval v).toNat) (hv : f.eval v = true ↔ p) : BitIs c r p := by
  grind [BitIs]

/-- The orientation at the first top corner (`slitTop → top → b`). -/
theorem det_slitTop_first (C : Chain) (b : Point) :
    det C.slitTop C.top b = (C.radius - C.top.2) * (b.1 - C.top.1) := by
  grind [Chain.slitTop]

/-- The orientation at the last top corner (`a → top → slitTop`). -/
theorem det_slitTop_last (C : Chain) (a : Point) :
    det a C.top C.slitTop = (C.radius - C.top.2) * (C.top.1 - a.1) := by
  grind [Chain.slitTop]

theorem walk_vtx_six (C : Chain) : C.model.W.vtx 6 = C.top := C.sideWalk_vtx_six _

theorem walk_vtx_last (C : Chain) : C.model.W.vtx (2 * C.m + 6) = C.top := by
  rw [walk_vtx_tour C le_rfl, ← Chain.sideTour, C.sideTour_two_m]

/-- The tour vertices `0` (the top) and `1`, the slit top before them. -/
def secFirst : Stmt :=
  .instr (.copyN 50120 50121) ;; tvLoad 50133 ;;
    .instr (.addN 50120 50121 50032) ;; tvLoad 50136 ;;
      cmp4 50133 50136 50141 ;;
        block [.constN 50145 1, .constN 50146 0, .constN 50147 0, .constN 50148 0,
            .copyN 50149 50143] ;;
          (BF.and (.not (.var 50143)) (.not (.var 50144))).compile 50150

theorem wr_secFirst : wr Bsec secFirst = true := by decide

/-- **The ten bits at the first visit of the top** (`i = 0`). -/
theorem secFirst_exec (c : Config)
    (hE : CEnv P W H C c) (h121 : c.nreg 50121 = 0) :
    runs P W secFirst c (54 * H.length + 1100) c', FrameB Bsec c c' ∧
      CEnv P W H C c' ∧ BitsOK c' C.slitTop C.top (C.model.W.vtx (1 + 6)) := by
  have hW := hE.hW
  have hm1 := C.one_le
  have e₁ := Exec.copyN (P := P) hE.wb 50120 50121
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sv, iv, lv, vv, -⟩ := auto tvLoad_exec _ (hE.step e₁ (by decide))
    (i := 0) _ _ (dst := 50133)
  have r121₂ : c₂.nreg 50121 = 0 := by rwd [f₂.1]; grind
  have e₃ := Exec.addN (P := P) e₂.wb_right 50120 50121 50032
    (by rw [r121₂, hE₂.r32]; omega)
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, sb, ib, lb, vb, -⟩ := auto tvLoad_exec _ (hE₂.step e₃ (by decide))
    (i := 1) (by simp [r121₂, hE₂.r32]) _ (dst := 50136)
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, b1, b2, b3, b4⟩ := auto cmp4_exec (base := 50141) hE.hG hW c₄
    e₄.wb_right _ _ _ _ lv lb (symPtIn_keep (auto symPtIn_of_eq) f₄ (by intro j h1 h2; interval_cases j <;> decide)) ib
  have w₅ := e₅.wb_right
  obtain ⟨c₆, k₆, e₆, hk₆, q⟩ : runsEq P W (block [.constN 50145 1, .constN 50146 0,
      .constN 50147 0, .constN 50148 0, .copyN 50149 50143]) c₅ 5 c₆,
    (c₆.nreg 50145 = 1 ∧ c₆.nreg 50146 = 0 ∧ c₆.nreg 50147 = 0 ∧ c₆.nreg 50148 = 0 ∧
        c₆.nreg 50149 = c₅.nreg 50143 ∧
        keeps c₆ c₅ [50145, 50146, 50147, 50148, 50149]) := by
    exec_block
    all_goals grind
  obtain ⟨q45, q46, q47, q48, q49, qr⟩ := q
  obtain ⟨c₇, k₇, e₇, hk₇, v₇, f₇⟩ := auto BF.compile_exec (P := P) _
    (BF.and (.not (.var 50143)) (.not (.var 50144))) 50150 c₆ e₆.wb_right
    (by refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
        · rwd [qr]; exact b3.1
        · rwd [qr]; exact b4.1)
  have hsz : (BF.and (.not (.var 50143)) (.not (.var 50144))).size = 5 := rfl
  refine ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇) wr_secFirst, auto (auto (auto hE₄.frame f₅ e₅.wb_right).frame (auto exec_frameB e₆ (B := fun r => decide (50145 ≤ r ∧ r < 50150))) e₆.wb_right).frame f₇ e₇.wb_right, ?_⟩
  simp only [Ys, Xs, vv, walk_vtx_six C, vb] at b1 b2 b3 b4
  have hR := C.top_snd_lt_radius
  have k₆₇ : agreesOn r c₇ c₆, r < 50150 := by grind
  have hb3 := b3.dec
  have hb4 := b4.dec
  refine ⟨auto b1.of_eq, auto b2.of_eq,
    auto b3.of_eq, auto b4.of_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · grind [Chain.slitTop, BitIs.const_one]
  · grind [BitIs.const_zero, Chain.slitTop]
  · grind [BitIs.const_zero, Chain.slitTop]
  · grind [BitIs.const_zero, Chain.slitTop]
  · refine (b3.of_eq (by grind)).congr ?_
    rw [det_slitTop_first]
    have hd : 0 < C.radius - C.top.2 := by linarith
    set x := (C.model.W.vtx (1 + 6)).1
    constructor
    · intro h; exact mul_pos hd (by linarith)
    · intro h; by_contra h'; push Not at h'
      have : (C.radius - C.top.2) * (x - C.top.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
      linarith
  · refine BitIs.of_bf v₇ ?_
    simp only [BF.eval, Bool.and_eq_true, Bool.not_eq_true']
    rw [det_slitTop_first]
    set x := (C.model.W.vtx (1 + 6)).1
    rw [show (decide (c₆.nreg 50143 = 1)) = false ↔ ¬ (C.top.1 < x) by
        grind, show (decide (c₆.nreg 50144 = 1)) = false ↔ ¬ (x < C.top.1) by
        grind]
    constructor
    · grind
    · intro h
      rcases mul_eq_zero.1 h with h | h
      all_goals grind


/-- The tour vertices `2m - 1` and `2m` (the top), the slit top after them. -/
def secLast : Stmt :=
  .instr (.subN 50120 50121 50032) ;; tvLoad 50130 ;;
    .instr (.copyN 50120 50121) ;; tvLoad 50133 ;;
      cmp4 50133 50130 50145 ;;
        block [.constN 50141 1, .constN 50142 0, .constN 50143 0, .constN 50144 0,
            .copyN 50149 50148] ;;
          (BF.and (.not (.var 50147)) (.not (.var 50148))).compile 50150

theorem wr_secLast : wr Bsec secLast = true := by decide

/-- **The ten bits at the last visit of the top** (`i = 2m`). -/
theorem secLast_exec (c : Config)
    (hE : CEnv P W H C c) (h121 : c.nreg 50121 = 2 * C.m) :
    runs P W secLast c (54 * H.length + 1100) c', FrameB Bsec c c' ∧
      CEnv P W H C c' ∧ BitsOK c' (C.model.W.vtx ((2 * C.m - 1) + 6)) C.top C.slitTop := by
  have hW := hE.hW
  have e₁ := Exec.subN (P := P) hE.wb 50120 50121 50032
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, sa, ia, la, va, -⟩ := auto tvLoad_exec _ (hE.step e₁ (by decide))
    (i := 2 * C.m - 1) (by simp [h121, hE.r32]) _ (dst := 50130)
  have r121₂ : c₂.nreg 50121 = 2 * C.m := by rwd [f₂.1]; grind
  have e₃ := Exec.copyN (P := P) e₂.wb_right 50120 50121
  obtain ⟨c₄, k₄, e₄, hk₄, f₄, hE₄, sv, iv, lv, vv, -⟩ := auto tvLoad_exec _ (hE₂.step e₃ (by decide)) _ le_rfl (dst := 50133)
  obtain ⟨c₅, k₅, e₅, hk₅, f₅, b5, b6, b7, b8⟩ := auto cmp4_exec (base := 50145) hE.hG hW c₄
    e₄.wb_right _ _ _ _ lv la iv (auto symPtIn_keep (auto symPtIn_of_eq) f₄)
  have w₅ := e₅.wb_right
  obtain ⟨c₆, k₆, e₆, hk₆, q⟩ : runsEq P W (block [.constN 50141 1, .constN 50142 0,
      .constN 50143 0, .constN 50144 0, .copyN 50149 50148]) c₅ 5 c₆,
    (c₆.nreg 50141 = 1 ∧ c₆.nreg 50142 = 0 ∧ c₆.nreg 50143 = 0 ∧ c₆.nreg 50144 = 0 ∧
        c₆.nreg 50149 = c₅.nreg 50148 ∧
        keeps c₆ c₅ [50141, 50142, 50143, 50144, 50149]) := by
    exec_block
    all_goals grind
  obtain ⟨q41, q42, q43, q44, q49, qr⟩ := q
  obtain ⟨c₇, k₇, e₇, hk₇, v₇, f₇⟩ := auto BF.compile_exec (P := P) _
    (BF.and (.not (.var 50147)) (.not (.var 50148))) 50150 c₆ e₆.wb_right
    (by refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
        · rwd [qr]; exact b7.1
        · rwd [qr]; exact b8.1)
  have hsz : (BF.and (.not (.var 50147)) (.not (.var 50148))).size = 5 := rfl
  refine ⟨c₇, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇, by omega, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; e₆ ;; e₇) wr_secLast, auto (auto (auto hE₄.frame f₅ e₅.wb_right).frame (auto exec_frameB e₆ (B := fun r => decide (50141 ≤ r ∧ r < 50150))) e₆.wb_right).frame f₇ e₇.wb_right, ?_⟩
  simp only [Ys, Xs, vv, walk_vtx_last C, va] at b5 b6 b7 b8
  have hR := C.top_snd_lt_radius
  have k₆₇ : agreesOn r c₇ c₆, r < 50150 := by grind
  have hb7 := b7.dec
  have hb8 := b8.dec
  refine ⟨?_, ?_, ?_, ?_, by grind [BitIs.of_eq], by grind [BitIs.of_eq], by grind [BitIs.of_eq], by grind [BitIs.of_eq],
    ?_, ?_⟩
  · grind [Chain.slitTop, BitIs.const_one]
  · grind [BitIs.const_zero, Chain.slitTop]
  · grind [BitIs.const_zero, Chain.slitTop]
  · grind [BitIs.const_zero, Chain.slitTop]
  · refine (b8.of_eq (by grind)).congr ?_
    rw [det_slitTop_last]
    have hd : 0 < C.radius - C.top.2 := by linarith
    set x := (C.model.W.vtx ((2 * C.m - 1) + 6)).1
    constructor
    · intro h; exact mul_pos hd (by linarith)
    · intro h; by_contra h'; push Not at h'
      have : (C.radius - C.top.2) * (C.top.1 - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
      linarith
  · refine BitIs.of_bf v₇ ?_
    simp only [BF.eval, Bool.and_eq_true, Bool.not_eq_true']
    rw [det_slitTop_last]
    set x := (C.model.W.vtx ((2 * C.m - 1) + 6)).1
    rw [show (decide (c₆.nreg 50147 = 1)) = false ↔ ¬ (C.top.1 < x) by
        grind, show (decide (c₆.nreg 50148 = 1)) = false ↔ ¬ (x < C.top.1) by
        grind]
    constructor
    · grind
    · intro h
      rcases mul_eq_zero.1 h with h | h
      all_goals grind


/-! ## The sector procedure -/

/-- The direction bit: `50140 := [σ = 1]`. -/
def spBit : Stmt :=
  .instr (.constN 50140 0) ;;
    .ifLtN 50203 50032 .skip (.ifLtN 50032 50203 .skip (.instr (.constN 50140 1)))

/-- The sector formula over the bit registers. -/
def secF : BF := secBF 50140 50149 50150 50141 50142 50143 50144 50145 50146 50147 50148

/-- **The left sector at the tour vertex `6 + i`** (`i` in `50121`, direction code in `50203`;
answer bit in `50110`). -/
def secAt : Stmt :=
  .instr (.addN 50123 50053 50053) ;;
    .ifLtN 50121 50032 secFirst (.ifLtN 50121 50123 secGen secLast) ;;
      spBit ;; secF.compile 50300 ;; .instr (.copyN 50110 50300)

theorem wr_secAt : wr Bsec secAt = true := by decide

/-- The neighbours of the tour vertex `6 + i` on the walk. -/
theorem sideLeft_tour_iff (C : Chain) (hi : i ≤ 2 * C.m) (x : Point) :
    sideLeft C.model.W (i + 6) 0 x ↔
      sideLeftOf (if i = 0 then C.slitTop else C.model.W.vtx ((i - 1) + 6))
        (C.model.W.vtx (i + 6))
        (if i = 2 * C.m then C.slitTop else C.model.W.vtx ((i + 1) + 6)) x := by
  have hm := C.one_le
  rw [Chazelle.Chain.sideLeft_zero]
  have_hW_4
  by_cases h0 : i = 0
  · subst h0
    rwd [ite_eq_left rfl, ite_eq_right, hW, C.sideWalk_prev_six, C.sideWalk_next_tour,
      C.sideWalk_vtx_five]
  · rw [ite_eq_right h0]
    by_cases h2 : i = 2 * C.m
    · rwd [ite_eq_left h2, hW, C.sideWalk_prev_tour]
      subst h2
      rw [C.sideWalk_next_last, C.sideWalk_vtx_zero]
    · rwd [ite_eq_right h2, hW, C.sideWalk_prev_tour, C.sideWalk_next_tour]

theorem dirOf_cases (σ : ℕ) : dirOf σ = 1 ∨ dirOf σ = -1 := by
  grind [dirOf]

theorem dirOf_eq_one_iff (σ : ℕ) : dirOf σ = 1 ↔ σ = 1 := by
  grind [dirOf]

/-- **The left sector at a tour vertex** (at most `81 |H| + 3200` steps): the answer bit is the
truth of `rayPt v (dirOf σ) 1 ∈` the open left sector of the walk at the vertex `v = 6 + i`. -/
theorem secAt_exec (c : Config)
    (hE : CEnv P W H C c) (h121 : c.nreg 50121 = i) (hi : i ≤ 2 * C.m) :
    runs P W secAt c (81 * H.length + 3200) c', FrameB Bsec c c' ∧
      CEnv P W H C c' ∧ BitIs c' 50110 (sideLeft C.model.W (i + 6) 0
        (Visibility.rayPt (C.model.W.vtx (i + 6)) (dirOf (c.nreg 50203)) 1)) := by
  have hm1 := C.one_le
  have hW := hE.hW
  set σ := c.nreg 50203 with hσ
  have e₁ := Exec.addN (P := P) hE.wb 50123 50053 50053
    (by rw [hE.r53]; have := hE.NW; have := C.m_lt; have := hE.n_eq; omega)
  set c₁ := { c with nreg := upd c.nreg 50123 (c.nreg 50053 + c.nreg 50053) } with hc₁
  have hE₁ := auto hE.frame (exec_frameB e₁ (B := fun r => r == 50123)
    (by decide)) e₁.wb_right
  have q121 : c₁.nreg 50121 = i := by grind
  have q123 : c₁.nreg 50123 = 2 * C.m := by rw [hc₁]; simp [hE.r53]; ring
  have q32 := hE₁.r32
  -- the ten bits
  obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, a, b, hab, hbits⟩ : runs P W (.ifLtN 50121 50032 secFirst (.ifLtN 50121 50123 secGen secLast)) c₁ (81 * H.length + 2610) c₂,
    FrameB Bsec c₁ c₂ ∧ CEnv P W H C c₂ ∧
      ∃ a b : Point, (∀ x, sideLeft C.model.W (i + 6) 0 x ↔
        sideLeftOf a (C.model.W.vtx (i + 6)) b x) ∧
        BitsOK c₂ a (C.model.W.vtx (i + 6)) b := by
    by_cases h0 : i = 0
    · subst h0
      obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, hb⟩ := secFirst_exec c₁ hE₁ q121
      refine ⟨c₂, _, auto .ifLtN_true, by omega, f₂, hE₂, C.slitTop,
        C.model.W.vtx (1 + 6), fun x => ?_, by grind [walk_vtx_six]⟩
      grind [sideLeft_tour_iff]
    · by_cases h2 : i < 2 * C.m
      · obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, hb⟩ := auto secGen_exec c₁
        refine ⟨c₂, _, auto .ifLtN_false _
          (auto .ifLtN_true), by omega, f₂, hE₂, _, _,
          fun x => ?_, hb⟩
        grind [sideLeft_tour_iff]
      · obtain ⟨c₂, k₂, e₂, hk₂, f₂, hE₂, hb⟩ := auto secLast_exec c₁
        refine ⟨c₂, _, auto .ifLtN_false _
          (auto .ifLtN_false), by omega, f₂, hE₂,
          C.model.W.vtx ((2 * C.m - 1) + 6), C.slitTop, fun x => ?_,
          by grind [walk_vtx_last]⟩
        grind [sideLeft_tour_iff]
  have s₂ : c₂.nreg 50203 = σ := by
    rwd [f₂.1, hc₁]; grind
  have p₂ := hE₂.r32
  -- the direction bit
  obtain ⟨c₃, k₃, e₃, hk₃, b₃, r₃⟩ : runs P W spBit c₂ 6 c₃,
    BitIs c₃ 50140 (σ = 1) ∧ keeps c₃ c₂ [50140] := by
    have e := auto Exec.constN (P := P) e₂.wb_right 50140 0
    refine spec_seq ⟨_, 1, e, ?_⟩
    by_cases hl : σ < 1
    · refine spec_ifLtN_true (by grind) (spec_skip e.wb_right ⟨by omega, ?_, ?_⟩)
      all_goals grind [BitIs.const_zero]
    · refine spec_ifLtN_false (by grind) ?_
      by_cases hg : 1 < σ
      · refine spec_ifLtN_true (by grind) (spec_skip e.wb_right ⟨by omega, ?_, ?_⟩)
        all_goals grind [BitIs.const_zero]
      · refine spec_ifLtN_false (by grind)
          (spec_instr (auto Exec.constN e.wb_right) fun _ => ⟨by omega, ?_, ?_⟩)
        all_goals grind [BitIs.const_one]
  obtain ⟨h41, h42, h43, h44, h45, h46, h47, h48, h49, h50⟩ := hbits
  have k3 : ∀ {r : ℕ} {p : Prop}, r ≠ 50140 → BitIs c₂ r p → BitIs c₃ r p :=
    fun hr h => h.of_eq (r₃ _ hr)
  -- the formula
  obtain ⟨c₄, k₄, e₄, hk₄, v₄, f₄⟩ := auto BF.compile_exec (P := P) _ secF
    50300 c₃ e₃.wb_right (secBF_vars (by
      intro r hr
      simp_mem_cons_5
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, b₃.1⟩
      · exact ⟨by norm_num, (auto k3 _ h49).1⟩
      · exact ⟨by norm_num, (auto k3 _ h50).1⟩
      · exact ⟨by norm_num, (auto k3 _ h41).1⟩
      · exact ⟨by norm_num, (auto k3 _ h42).1⟩
      · exact ⟨by norm_num, (auto k3 _ h43).1⟩
      · exact ⟨by norm_num, (auto k3 _ h44).1⟩
      · exact ⟨by norm_num, (auto k3 _ h45).1⟩
      · exact ⟨by norm_num, (auto k3 _ h46).1⟩
      · exact ⟨by norm_num, (auto k3 _ h47).1⟩
      · exact ⟨by norm_num, (auto k3 _ h48).1⟩))
  have e₅ := Exec.copyN (P := P) e₄.wb_right 50110 50300
  have ex : Exec P W secAt c _ (1 + (k₂ + (k₃ + (k₄ + 1)))) := e₁ ;; e₂ ;; e₃ ;;
    e₄ ;; e₅
  have hszF : secF.size = 101 := rfl
  refine ⟨_, _, ex, by omega, exec_frameB ex wr_secAt,
    (auto (hE₂.keep e₃.wb_right (by
        have := exec_frameB e₃ (B := fun r => r == 50140) (by decide); grind)
        fun r hr => r₃ r (by intro h; subst h; revert hr; decide)).frame f₄ e₄.wb_right).keep e₅.wb_right rfl fun r hr => by
      simp only [upd]; rw [ite_eq_right]; intro h; subst h; revert hr; decide, ?_⟩
  refine BitIs.of_bf (f := secF) (v := fun r => decide (c₃.nreg r = 1)) (by grind) ?_
  rw [secF, secBF_eval, hab, sideLeftOf_horiz_iff _ _ _ (dirOf_cases σ)]
  grind [BitIs.dec, dirOf_eq_one_iff]
