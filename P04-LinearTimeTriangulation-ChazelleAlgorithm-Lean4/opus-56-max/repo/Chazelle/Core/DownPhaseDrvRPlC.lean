module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRPlB

/-!
# Down-phase driver (RAM side): the leaf planner, part 3 (the item loop)

**`plS`**: for the host `H` at the handle `r219000` (`HostAt`) and the chunk size `C = r219002`,
the table of the leaves `hostLeaves n C 0 H` (three words each) at the entry allocator (handle
`r219003`, count `r219004`); the allocator ends past the table (`plS_exec`).
-/

namespace Chazelle.Core.DrvR

open Machine Machine.Stmt Programs BuildRam

@[expose] public section

variable {i n C p k ptr addr : ℕ}

/-- One host item at the address `r219008`. -/
def plItem : Stmt :=
  block [.loadN 219009 219008, .addN 219021 219008 219018, .loadN 219010 219021,
      .addN 219021 219021 219018, .loadN 219011 219021] ;;
    .ifLtN 219009 219018
        (plRun ;; block [.addN 219007 219007 219011, .addN 219007 219007 219018])
        (block [.addN 219007 219007 219018]) ;;
      block [.addN 219008 219008 219020, .addN 219005 219005 219018]

/-- The constants and the loop state. -/
def plInit : Stmt :=
  block [.inputSize 219001, .constN 219017 0, .constN 219018 1, .constN 219019 2,
    .constN 219020 3, .subN 219026 219001 219018, .constN 219004 0, .copyN 219003 9999,
    .copyN 219016 9999, .constN 219005 0, .loadN 219006 219000, .addN 219008 219000 219018,
    .constN 219007 0]

/-- **The leaf planner.** -/
def plS : Stmt := plInit ;; .whileLtN 219005 219006 plItem ;; .instr (.copyN 9999 219016)

/-- The registers `plItem` writes. -/
def Bitem (r : ℕ) : Bool := Brun r || decide (r = 219005) || decide (219007 ≤ r ∧ r ≤ 219011)

/-- The words of a host item at `addr` (`HostAt`'s encoding). -/
def ItemWords (m : ℕ → ℕ) (addr : ℕ) : HostItem → Prop
  | .run a ℓ => m addr = 0 ∧ m (addr + 1) = a ∧ m (addr + 2) = ℓ
  | .pt (.vtx _) => m addr = 1
  | .pt (.onEdge _ _) => m addr = 2

/-- The run items are in range. -/
def ItemOK (n : ℕ) : HostItem → Prop
  | .run a ℓ => a < n ∧ ℓ < n
  | .pt _ => True

/-- The registers `plS` writes. -/
def Bpl (r : ℕ) : Bool := decide (219001 ≤ r ∧ r ≤ 219029) || decide (r = 9999)

attribute [grind =] Bitem Bpl

theorem wrM2_plS : wrM2 Bpl (fun _ => false) plS = true := by decide

theorem hostLeaves_take_succ (n C : ℕ) (H : Host) (hi : i < H.length) :
    hostLeaves n C 0 (H.take (i + 1)) = hostLeaves n C 0 (H.take i) ++
      itemLeaves n C (Host.pts n (H.take i)).length (H.getD i (.run 0 0)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, hostLeaves_append,
    hostLeaves_single, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem pts_take_succ (n : ℕ) (H : Host) (hi : i < H.length) :
    (Host.pts n (H.take (i + 1))).length = (Host.pts n (H.take i)).length +
      ((H.getD i (.run 0 0)).pts n).length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, DownMath.pts_append,
    List.length_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]
  simp [Host.pts]

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **One host item.** -/
theorem plItem_exec (hC : 1 ≤ C) (hn : 2 ≤ n) (d : Config) (hw : WordsBounded W d)
    (hK : PlConst n C d) {it : HostItem} (h05 : d.nreg 219005 = i)
    (h08 : d.nreg 219008 = addr) (h07 : d.nreg 219007 = p) (h16 : d.nreg 219016 = ptr)
    (h04 : d.nreg 219004 = k)
    (hit : ItemWords d.nmem addr it) (hwf : ItemOK n it)
    (hWa : addr + 3 ≤ W) (hWi : i + 1 ≤ W) (hWp : p + n + n + 1 ≤ W)
    (hWt : ptr + 3 * (itemLeaves n C p it).length ≤ W)
    (hWk : k + (itemLeaves n C p it).length ≤ W) :
    runs P W plItem d (15 * (itemLeaves n C p it).length + 60) d',
      d'.nreg 219005 = i + 1 ∧ d'.nreg 219008 = addr + 3 ∧
      d'.nreg 219007 = p + (it.pts n).length ∧
      d'.nreg 219016 = ptr + 3 * (itemLeaves n C p it).length ∧
      d'.nreg 219004 = k + (itemLeaves n C p it).length ∧
      ChordListAt d'.nmem ptr (itemLeaves n C p it) ∧
      (∀ x, (x < ptr ∨ ptr + 3 * (itemLeaves n C p it).length ≤ x) → d'.nmem x = d.nmem x) ∧
      FrameM Bitem d d' := by
  -- the item's words
  obtain ⟨d₁, j₁, e₁, hj₁, v09, v10, v11, m₁⟩ : runsEq P W (block [.loadN 219009 219008, .addN 219021 219008 219018, .loadN 219010 219021,
        .addN 219021 219021 219018, .loadN 219011 219021]) d 5 d₁,
    d₁.nreg 219009 = d.nmem addr ∧ d₁.nreg 219010 = d.nmem (addr + 1) ∧
      d₁.nreg 219011 = d.nmem (addr + 2) ∧ d₁.nmem = d.nmem := by
    have q18 := hK.r18
    exec_block
    all_goals grind
  have fr₁ := exec_frameM e₁ (by decide : wrM (fun r => decide (219009 ≤ r ∧ r ≤ 219011) ||
    decide (r = 219021)) (block [.loadN 219009 219008, .addN 219021 219008 219018,
      .loadN 219010 219021, .addN 219021 219021 219018, .loadN 219011 219021]) = true)
  have g₁ : agreesOn r d₁ d, ¬ (219009 ≤ r ∧ r ≤ 219011) → r ≠ 219021 :=
    by grind
  have w₁ := e₁.wb_right
  have kK : PlConst n C d₁ := auto hK.keep
  have_k07
  have hf₁ : FrameM Bitem d d₁ := by grind
  -- the tail: next address and index
  have tail : ∀ d₂ j₂, Exec P W
      (.ifLtN 219009 219018
        (plRun ;; block [.addN 219007 219007 219011, .addN 219007 219007 219018])
        (block [.addN 219007 219007 219018])) d₁ d₂ j₂ →
      d₂.nreg 219005 = i → d₂.nreg 219008 = addr → d₂.nreg 219018 = 1 → d₂.nreg 219020 = 3 →
      ∃ d₃, Exec P W (block [.addN 219008 219008 219020, .addN 219005 219005 219018]) d₂ d₃ 2 ∧
        d₃.nreg 219005 = i + 1 ∧ d₃.nreg 219008 = addr + 3 ∧
        keeps d₃ d₂ [219005, 219008] ∧ d₃.nmem = d₂.nmem ∧
        FrameM Bitem d₂ d₃ := by
    intro d₂ j₂ e₂ a05 a08 a18 a20
    have w₂ := e₂.wb_right
    obtain ⟨d₃, j₃, e₃, hj₃, b05, b08, gb, mb⟩ : runsEq P W (block [.addN 219008 219008 219020, .addN 219005 219005 219018]) d₂ 2 d₃,
      d₃.nreg 219005 = i + 1 ∧ d₃.nreg 219008 = addr + 3 ∧
        keeps d₃ d₂ [219005, 219008] ∧ d₃.nmem = d₂.nmem := by
      exec_block
      all_goals grind
    subst hj₃
    exact ⟨d₃, e₃, b05, b08, gb, mb, auto exec_frameM⟩
  cases it with
  | run a ℓ =>
    obtain ⟨hk0, ha⟩ := hit
    obtain ⟨han, hln⟩ := hwf
    simp only [itemLeaves] at hWt hWk ⊢
    obtain ⟨d₂, j₂, e₂, hj₂, c16, c04, cL, cm, cf⟩ := auto plRun_exec (P := P) hC hn d₁ w₁ kK _
      _ k07 k16 k04 han hln _ hWt hWk
    have g₂ := cf.1
    have kK₂ : PlConst n C d₂ := auto kK.keep
    obtain ⟨d₃, j₃, e₃, hj₃, s07, gs, ms⟩ : runsEq P W (block [.addN 219007 219007 219011, .addN 219007 219007 219018]) d₂ 2 d₃,
      d₃.nreg 219007 = p + (ℓ + 1) ∧ keeps d₃ d₂ [219007] ∧
        d₃.nmem = d₂.nmem := by
      have q18 := kK₂.r18
      have e := e₂.wb_right
      exec_block
      all_goals grind
    obtain ⟨d₄, e₄, b05, b08, gb, mb, fb⟩ := auto tail d₃ _ (.ifLtN_true (by rw [v09, hk0, kK.r18]; omega) (e₂ ;; e₃))
      _
      _
      (by rwd [gs, kK₂.r18]) (by rwd [gs, kK₂.r20])
    refine ⟨d₄, j₁ + ((j₂ + j₃ + 1) + 2), e₁ ;; .ifLtN_true (by rw [v09, hk0, kK.r18]; omega) (e₂ ;; e₃) ;; e₄, by omega, b05, b08, ?_, ?_, ?_, ?_,
      fun x hx => ?_, ?_⟩
    · grind [HostItem.pts]
    · grind
    · grind
    · grind
    · rw [mb, ms, cm x hx, m₁]
    · have f₃ : FrameM Bitem d₂ d₃ := auto exec_frameM
      grind
  | pt x =>
    have hk1 : ¬ d₁.nreg 219009 < d₁.nreg 219018 := by
      rw [v09, kK.r18]
      cases x with
      | vtx j => have h1 : d.nmem addr = 1 := hit; omega
      | onEdge e h => have h1 : d.nmem addr = 2 := hit; omega
    simp only [itemLeaves, List.length_nil, Nat.mul_zero, Nat.add_zero] at hWt hWk ⊢
    obtain ⟨d₂, j₂, e₂, hj₂, s07, gs, ms⟩ : runsEq P W (block [.addN 219007 219007 219018]) d₁ 1 d₂,
      d₂.nreg 219007 = p + 1 ∧ keeps d₂ d₁ [219007] ∧
        d₂.nmem = d₁.nmem := by
      have q18 := kK.r18
      exec_block
      all_goals grind
    obtain ⟨d₄, e₄, b05, b08, gb, mb, fb⟩ := auto tail d₂ _ (.ifLtN_false hk1 e₂)
      _ _
      (by rwd [gs, kK.r18]) (by rwd [gs, kK.r20])
    refine ⟨d₄, j₁ + ((j₂ + 2) + 2), e₁ ;; .ifLtN_false hk1 e₂ ;; e₄, by omega, b05, b08, by grind [HostItem.pts], by grind, by grind,
      fun i hi => by grind, by grind, hf₁.trans ((exec_frameM e₂ (by decide)).trans fb)⟩
