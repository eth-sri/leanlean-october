module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.BruteRam7

/-!
# WP-K on the RAM, part 8: the loop body and the loop

`bodyS = idxS ; cornerS ; emitB 0 ; emitB 1 ; advS` and `loopS` (`loopS_exec`): from the
set-up state, the loop over the tour positions writes the list `bruteList C` at `A₀ + 10`.
-/

namespace Chazelle.Core.Brute

open Machine Machine.Stmt Programs SignK WalkKey

@[expose] public section

open Classical

variable {P : Polygon} {C : Chain} {γ A₀ W a b : ℕ} {c c' c₀ : Config}

/-- The loop body. -/
def bodyS : Stmt := idxS ;; cornerS ;; emitB 0 ;; emitB 1 ;; advS

/-- The loop. -/
def loopS : Stmt :=
  block [.constN 180030 0, .constN 180033 0, .copyN 180031 180015] ;;
    .ifLtN 180031 180012 .skip (.instr (.constN 180031 0)) ;;
      .whileLtN 180030 180025 bodyS

/-- The write set of the body: the kernel, `180030 … 180089`, `180019`, `180024`. -/
def Bbd (r : ℕ) : Bool := Bk r || decide (180030 ≤ r ∧ r < 180090) || decide (r = 180019 ∨ r = 180024)

attribute [grind =] Bbd

theorem ctx_of_bbd (h : Ctx P C γ A₀ c)
    (hk : agreesOn r c' c, Bbd r = false) : Ctx P C γ A₀ c' :=
  auto h.keep

/-- **The loop invariant** at the head of the loop. -/
def LI (P : Polygon) (C : Chain) (γ A₀ : ℕ) (M : ℕ → ℕ) (c₀ d : Config) : Prop :=
  Ctx P C γ A₀ d ∧ d.nreg 180030 ≤ 2 * C.m + 1 ∧
    (d.nreg 180030 ≤ 2 * C.m → d.nreg 180031 = (tS C + d.nreg 180030) % (2 * C.m)) ∧
    d.nreg 180033 ≤ C.m ∧
    (0 < d.nreg 180030 → d.nreg 180033 = C.sideIdx C.sideBeta (d.nreg 180030 - 1)) ∧
    d.nreg 180019 = (pre C (d.nreg 180030)).length ∧
    d.nreg 180024 = A₀ + 10 + 3 * (pre C (d.nreg 180030)).length ∧
    ChordListAt d.nmem (A₀ + 10) (pre C (d.nreg 180030)) ∧
    sameBelow (A₀ + 10) d.nmem M ∧
    (agreesOn r d c₀, Bbd r = false) ∧ (∀ r, Bbd r = false → d.rreg r = c₀.rreg r) ∧
    d.rmem = c₀.rmem ∧ d.output = c₀.output

theorem bbd_of_lp (F : FrameB Blp c c') : agreesOn r c' c, Bbd r = false :=
  by grind

theorem bbd_of_co (F : FrameB Bco c c') : agreesOn r c' c, Bbd r = false :=
  by grind

theorem bbd_of_em (h : agreesOn r c' c, Bem r = false) :
    agreesOn r c' c, Bbd r = false :=
  by grind

set_option maxHeartbeats 4000000 in
/-- **One iteration of the loop.** -/
theorem bodyS_exec (hG : P.GoodEnv) (hW : P.n + 2 * C.m + 8 ≤ W)
    (hW4 : 4 * P.n ≤ W) (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n)
 {M : ℕ → ℕ} (hroom : A₀ + 10 + 6 * (2 * C.m + 1) + 3 ≤ W)
    (c : Config) (hw : WordsBounded W c) (hI : LI P C γ A₀ M c₀ c) (hlt : c.nreg 180030 < 2 * C.m + 1) :
    ∃ c' k, Exec P W bodyS c c' k ∧ k ≤ 3300 * C.m + 1400 ∧
      3 * (pre C (c.nreg 180030 + 1)).length ≤ 3 * (pre C (c.nreg 180030)).length + k ∧
      LI P C γ A₀ M c₀ c' ∧
      c'.nreg 180030 = c.nreg 180030 + 1 := by
  obtain ⟨hX, -, h31, h33b, h33, h19, h24, hL⟩ := hI
  obtain ⟨x0, x1, x2, x10, x11, x12, x13, x15, x16, x17, x18, x23, x25, x26, x27, x28⟩ := hX
  set i := c.nreg 180030 with hid
  have hi : i ≤ 2 * C.m := by omega
  have hk := C.sideIdx_le C.sideBeta i
  -- indices
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, q32, q33, q35, q36, q37, q44, q30, q31⟩ := idxS_exec c hw
    hsn hW hi x0 x1 x11 x12 x27 rfl (h31 hi) rfl h33b
  have K₁ := bbd_of_lp F₁
  have X₁ := ctx_of_bbd ⟨x0, x1, x2, x10, x11, x12, x13, x15, x16, x17, x18, x23,
    x25, x26, x27, x28⟩ K₁
  -- the corner
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, b41, b42, t41, t42⟩ := auto cornerS_exec hG _ hC hsn hi
    c₁ e₁.wb_right X₁.2.2.2.2.1 X₁.2.2.2.2.2.1 X₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q30 q35
    _ fun _ => q37
  have K₂ := bbd_of_co F₂
  have X₂ := ctx_of_bbd X₁ K₂
  have c35 : c₂.nreg 180035 = C.s + C.sideIdx C.sideBeta i := by rwd [F₂.1, q35]
  have c44 : c₂.nreg 180044 = i + 6 := by rwd [F₂.1, q44]
  have hlen := pre_length_le C i
  -- east
  obtain ⟨c₃, k₃, e₃, hk₃, lb₃, p24, p19, pL, pM, R₃, RR₃⟩ := auto emitB_exec (d := 0) hG
    _ hW4 hC hsn _ c₂ e₂.wb_right
    ⟨X₂.1, X₂.2.1, X₂.2.2.2.2.1, c35⟩ ⟨X₂.2.2.2.2.2.1, X₂.2.2.2.2.2.2.2.1, X₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    b41 t41 c44 (M := M) (by rwd [F₂.1, F₁.1, h24]) (by rwd [F₂.1, F₁.1, h19])
  have K₃ := bbd_of_em R₃
  have X₃ := ctx_of_bbd X₂ K₃
  have d44 : c₃.nreg 180044 = i + 6 := by rwd [R₃, c44]
  have d42 : c₃.nreg 180042 = c₂.nreg 180042 := R₃ _ (by decide)
  set l₁ := pre C i ++ (if Emit C i 0 then [trip C i 0] else []) with hl₁
  have hl₁len : l₁.length ≤ 2 * i + 1 := by
    rw [hl₁, List.length_append]; have : (if Emit C i 0 then [trip C i 0] else []).length ≤ 1 := by
      split_ifs <;> simp
    omega
  -- west
  obtain ⟨c₄, k₄, e₄, hk₄, lb₄, r24, r19, rL, rM, R₄, RR₄⟩ := auto emitB_exec (d := 1) hG
    _ hW4 hC hsn _ c₃ e₃.wb_right
    ⟨X₃.1, X₃.2.1, X₃.2.2.2.2.1, by rwd [R₃, c35]⟩ ⟨X₃.2.2.2.2.2.1, X₃.2.2.2.2.2.2.2.1, X₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have K₄ := bbd_of_em R₄
  have X₄ := ctx_of_bbd X₃ K₄
  -- advance
  have e32 : c₄.nreg 180032 = C.sideIdx C.sideBeta i := by
    rwd [R₄, R₃, F₂.1, q32]
  obtain ⟨c₅, k₅, e₅, hk₅, F₅, s33, s30, s31⟩ := auto advS_exec (P := P) c₄ e₄.wb_right
    _ hi X₄.2.2.2.2.1 X₄.2.2.2.2.2.1 (by rwd [R₄, R₃, F₂.1, q30])
  have K₅ := bbd_of_lp F₅
  have hpre : pre C (i + 1) = l₁ ++ (if Emit C i 1 then [trip C i 1] else []) := by
    rw [pre_succ, hl₁, List.append_assoc]
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by omega, by
      grind, ⟨ctx_of_bbd X₄ K₅, by omega, fun h => by rw [s30]; omega,
    by omega, fun _ => by rw [s33, e32, s30]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    s30⟩ <;> grind

/-- A loop rule with a bounded body, a decreasing measure and a lower bound on the cost in
terms of a potential `g` (each iteration costs at least the growth of `g`). -/
theorem whileLtN_lb {body : Stmt} (I : Config → Prop)
    (μ : Config → ℕ) (B : ℕ) (g : Config → ℕ) (hI : ∀ c, I c → WordsBounded W c)
    (hbody : ∀ c, I c → c.nreg a < c.nreg b →
      ∃ c' k, Exec P W body c c' k ∧ I c' ∧ k ≤ B ∧ μ c' < μ c ∧ g c' ≤ g c + k) :
    ∀ n c, μ c = n → I c → ∃ c' k, Exec P W (.whileLtN a b body) c c' k ∧ I c' ∧
      ¬ c'.nreg a < c'.nreg b ∧ k ≤ (B + 2) * μ c + 2 ∧ g c' ≤ g c + k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hn hc
    by_cases_ht
    · obtain ⟨c₁, k₁, e₁, hI₁, hk₁, hμ, hg⟩ := hbody c hc ht
      obtain ⟨c', k₂, e₂, hI', hex, hk₂⟩ := auto ih (μ c₁) _ c₁ rfl
      refine ⟨c', _, auto .whileLtN_true, hI', hex, ?_, by omega⟩
      have : (B + 2) * (μ c₁ + 1) ≤ (B + 2) * μ c := Nat.mul_le_mul_left _ hμ
      grind
    · exact ⟨c, 2, .whileLtN_false ht (hI c hc), hc, ht, by grind⟩

/-- **The main loop**: from the set-up state, the list `bruteList C` is written at `A₀ + 10`. -/
theorem loopS_exec (hG : P.GoodEnv) (hW : P.n + 2 * C.m + 8 ≤ W)
    (hW4 : 4 * P.n ≤ W) (hC : C.P = P.sheared) (hsn : C.s + C.m + 1 ≤ P.n)
    (hroom : A₀ + 10 + 6 * (2 * C.m + 1) + 3 ≤ W) (c : Config) (hw : WordsBounded W c)
    (hX : Ctx P C γ A₀ c) (h19 : c.nreg 180019 = 0) (h24 : c.nreg 180024 = A₀ + 10) :
    ∃ c' k, Exec P W loopS c c' k ∧ k ≤ (3300 * C.m + 1402) * (2 * C.m + 1) + 10 ∧
      3 * C.bruteList.length ≤ k ∧
      Ctx P C γ A₀ c' ∧ c'.nreg 180019 = C.bruteList.length ∧
      c'.nreg 180024 = A₀ + 10 + 3 * C.bruteList.length ∧
      ChordListAt c'.nmem (A₀ + 10) C.bruteList ∧ sameBelow (A₀ + 10) c'.nmem c.nmem ∧
      (agreesOn r c' c, Bbd r = false) ∧ (∀ r, Bbd r = false → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  have hm := C.two_m_pos
  obtain ⟨c₁, k₁, e₁, hk₁, q30, q33, q31, R₁⟩ : runsEq P W (block [.constN 180030 0, .constN 180033 0, .copyN 180031 180015]) c 3 c₁,
    c₁.nreg 180030 = 0 ∧ c₁.nreg 180033 = 0 ∧ c₁.nreg 180031 = tS C ∧
      FrameB Blp c c₁ := by
    exec_block
    · omega
    · omega
    · refine ⟨rfl, by config_simp, by config_simp, ?_, ⟨fun r hr => ?_, fun r _ => rfl, rfl, rfl, rfl⟩⟩
      · exact hX.2.2.2.2.2.2.2.1
      · grind
  have X₁ := ctx_of_bbd hX (bbd_of_lp R₁)
  obtain ⟨c₂, k₂, e₂, hk₂⟩ : runs P W (.ifLtN 180031 180012 .skip (.instr (.constN 180031 0))) c₁ 3 c₂,
    c₂.nreg 180031 = (tS C + 0) % (2 * C.m) ∧ FrameB (fun r => decide (r = 180031)) c₁ c₂ := by
    have hts : tS C ≤ 2 * C.m := C.sideS_lt C.sideBeta
    by_cases hlt : tS C < 2 * C.m
    · exact ⟨c₁, _, .ifLtN_true (by rw [q31, X₁.2.2.2.2.2.1]; omega) (.skip e₁.wb_right), by omega,
        by rw [q31, add_zero, Nat.mod_eq_of_lt hlt], FrameB.refl _ _⟩
    · refine ⟨_, _, .ifLtN_false (by rw [q31, X₁.2.2.2.2.2.1]; omega)
        (auto Exec.constN e₁.wb_right 180031 0), le_refl _, ?_, ⟨fun r hr => ?_, fun _ _ => rfl,
        rfl, rfl, rfl⟩⟩
      · simp only [Config.nreg_mk, upd_same]
        rw [add_zero, show tS C = 2 * C.m by omega, Nat.mod_self]
      · simp only [decide_eq_false_iff_not] at hr; simp [hr]
  obtain ⟨c₃, k₃, e₃, ⟨w₃, hI₃⟩, hex, hk₃, hg₃⟩ :=
    auto whileLtN_lb (W := W) (a := 180030)
      (fun d => WordsBounded W d ∧ LI P C γ A₀ c.nmem c d)
      (fun d => 2 * C.m + 1 - d.nreg 180030) (3300 * C.m + 1400)
      (fun d => 3 * (pre C (d.nreg 180030)).length) _
      (by
        intro d ⟨wd, Id⟩ hlt
        rw [Id.1.2.2.2.2.2.2.2.2.2.2.2.2.1] at hlt
        obtain ⟨d', k', e', hk', lb', I', q'⟩ := auto bodyS_exec hG hW hW4 hC hsn hroom d
        exact ⟨d', k', e', ⟨e'.wb_right, I'⟩, hk', by grind⟩)
      _ c₂ rfl ⟨e₂.wb_right, by
      have e30 : c₂.nreg 180030 = 0 := by grind
      refine ⟨ctx_of_bbd X₁ (show ∀ r, Bbd r = false → c₂.nreg r = c₁.nreg r by grind), by omega, by grind, by grind,
        by omega, by grind [pre], ?_, ?_, ?_, by grind, by grind, ?_, ?_⟩
      all_goals grind [ChordListAt, pre]⟩
  obtain ⟨X₃, l30, -, -, -, s19, s24, sL, sM, sR, sRR, sRM, sO⟩ := hI₃
  rw [X₃.2.2.2.2.2.2.2.2.2.2.2.2.1] at hex
  have e30 : c₃.nreg 180030 = 2 * C.m + 1 := by omega
  rw [e30, pre_full] at s19 s24 sL
  have hg' := hg₃
  rw [show c₂.nreg 180030 = 0 by grind, e30, pre_full, show (pre C 0).length = 0 by simp [pre]] at hg'
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, ?_, by omega, X₃, s19, s24, sL, sM, sR,
    sRR, sRM, sO⟩
  grind
