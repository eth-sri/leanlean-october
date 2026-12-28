module

public import Chazelle.Auto
public import Chazelle.Core.SortRam

/-!
# Binary search on the RAM (WP-C, the core of double identification)

`searchStmt cmp` finds the **partition point** of an array of `n` items for a monotone predicate
`pr` (true on a prefix, false on the rest), decided by a procedure `cmp` with contract `PredOK`
(it reads one item in `lr 100` and writes the bit `pr item` into `lr 102`).  The machine has no
halving instruction, so the search is a binary lifting over a table of the powers `2 ^ j ≤ n`,
built first in fresh memory (the allocator grows by the table length, at most the cost).  Only
additions, subtractions and comparisons of naturals are used, and every computed value is at most
`n + 1`, an address below the new allocator, or a power `≤ n` (so no overflow of the word bound
even when `2 n` exceeds it).

Registers (band `bLocate`, `lr i = bandReg bLocate i = 50000 + i`): `lr 103` array base `A`,
`lr 104` length `n`, output `lr 105` the partition point; scratch `lr 106 … lr 116`.

Main result (`searchStmt_exec`): cost `≤ searchCost κ n = (κ + 37) (⌈log₂ n⌉ + 1)`; the output
`t ≤ n` satisfies `pr (A[j])` for `j < t` and `¬ pr (A[t])` if `t < n`; frame
`Frame (insert bLocate Bc)`.
-/

namespace Chazelle.Core.SearchR

open Machine Machine.Stmt Programs SortR

@[expose] public section

/-! ## The program -/

variable {c c' : Config} {r κ : ℕ}

/-- Register `i` of the band of double identification. -/
def lr (i : ℕ) : ℕ := 50000 + i

/-- Constants: `one`, `p := 1`, `L := 0`, table base `T := ALLOC`, `pos := 0`, `n + 1`, `0`. -/
def srchInit : Stmt := block [.constN 50106 1, .constN 50107 1, .constN 50108 0, .copyN 50109 9999,
  .constN 50105 0, .addN 50114 50104 50106, .constN 50115 0]

/-- `T[L] := p`, `L := L + 1`, `ALLOC := ALLOC + 1`; `p := 2 p` if `2 p ≤ n`, else `p := n + 1`. -/
def tabBody : Stmt :=
  block [.addN 50110 50109 50108, .storeN 50110 50107, .addN 50108 50108 50106,
      .addN 9999 9999 50106, .subN 50116 50104 50107] ;;
    .ifLtN 50116 50107 (.instr (.copyN 50107 50114)) (.instr (.addN 50107 50107 50107))

/-- The table of the powers `2 ^ j ≤ n`. -/
def tabLoop : Stmt := .whileLtN 50107 50114 tabBody

/-- Probe `A[pos + step - 1]`; move `pos` to `pos + step` if the predicate holds there. -/
def probe (cmp : Stmt) : Stmt :=
  block [.addN 50113 50105 50111, .subN 50110 50113 50106, .addN 50110 50103 50110,
      .loadN 50100 50110] ;;
    cmp ;; .ifLtN 50102 50106 .skip (.instr (.copyN 50105 50113))

/-- `i := i - 1`, `step := T[i]`; probe if `pos + step ≤ n`. -/
def liftBody (cmp : Stmt) : Stmt :=
  block [.subN 50112 50112 50106, .addN 50110 50109 50112, .loadN 50111 50110,
      .subN 50116 50104 50105] ;;
    .ifLtN 50116 50111 .skip (probe cmp)

/-- The binary lifting, `i = L, …, 1`. -/
def liftLoop (cmp : Stmt) : Stmt := .whileLtN 50115 50112 (liftBody cmp)

/-- **The search.** -/
def searchStmt (cmp : Stmt) : Stmt :=
  srchInit ;; tabLoop ;; .instr (.copyN 50112 50108) ;; liftLoop cmp

/-- The cost bound of the search for a predicate procedure of cost `≤ κ`. -/
def searchCost (κ n : ℕ) : ℕ := (κ + 37) * (Nat.clog 2 n + 1)

attribute [grind =] lr searchCost

/-! ## Contracts and frames -/

/-- **Contract of a predicate procedure**: from every word-bounded configuration satisfying `J`,
`cmp` runs in at most `κ` steps, keeps `J`, writes into `lr 102` the bit `pr (lr 100)`, and changes
no natural register except `lr 100 … lr 102` and those of the bands `Bc` (never `ALLOC`), no real
register outside `Bc`, no memory and no output. -/
def PredOK (P : Polygon) (W : ℕ) (cmp : Stmt) (Bc : Finset ℕ) (J : Config → Prop)
    (pr : ℕ → Bool) (κ : ℕ) : Prop :=
  ∀ c, WordsBounded W c → J c →
    runs P W cmp c κ c', J c' ∧
      c'.nreg 50102 = (if pr (c.nreg 50100) then 1 else 0) ∧
      (agreesOn r c' c, r ≠ 50100 → r ≠ 50101 → r ≠ 50102 → (bandOf r ∉ Bc ∨ r = ALLOC)) ∧
      (∀ r, bandOf r ∉ Bc → c'.rreg r = c.rreg r) ∧
      c'.nmem = c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output

/-- `J` is insensitive to the writes of the search itself (registers of band `bLocate`, the
allocator, memory from `A₀` on). -/
def JStableL (J : Config → Prop) (A₀ : ℕ) : Prop :=
  ∀ c c', J c → (agreesOn r c' c, bandOf r ≠ bLocate → r ≠ ALLOC) →
    c'.rreg = c.rreg → (sameBelow A₀ c'.nmem c.nmem) → c'.rmem = c.rmem →
      c'.output = c.output → J c'

/-- A step of the search itself. -/
def SLL (A₀ : ℕ) (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ≠ bLocate → r ≠ ALLOC) ∧ c'.rreg = c.rreg ∧
    sameBelow A₀ c'.nmem c.nmem ∧ c'.rmem = c.rmem ∧ c'.output = c.output

/-- The global frame of the search relative to its entry configuration `c₀`. -/
def LocL (Bc : Finset ℕ) (A₀ : ℕ) (c₀ c : Config) : Prop :=
  (agreesOn r c c₀, bandOf r ∉ Bc → bandOf r ≠ bLocate → r ≠ ALLOC) ∧
    (∀ r, bandOf r ∉ Bc → c.rreg r = c₀.rreg r) ∧ sameBelow A₀ c.nmem c₀.nmem ∧
    c.rmem = c₀.rmem ∧ c.output = c₀.output

/-- The entry configuration is within the frame. -/
theorem LocL.refl (Bc : Finset ℕ) (A₀ : ℕ) (c : Config) : LocL Bc A₀ c c :=
  ⟨by omega, by grind, by omega, rfl, rfl⟩

/-- A step of the search keeps the global frame. -/
theorem LocL.sl {Bc : Finset ℕ} {A₀ : ℕ} {c₀ : Config} (h : LocL Bc A₀ c₀ c)
    (h' : SLL A₀ c c') : LocL Bc A₀ c₀ c' :=
  ⟨fun r h1 h2 h3 => (h'.1 r h2 h3).trans (auto h.1 r),
    fun r h1 => by rw [h'.2.1]; exact h.2.1 r h1,
    fun a ha => (h'.2.2.1 a ha).trans (h.2.2.1 a ha), h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

/-- The band of a register outside the band `bLocate`. -/
theorem bandOf_loc (h : bandOf r ≠ bLocate) : r < 50000 ∨ 60000 ≤ r := by
  grind

/-- The predicate procedure keeps the global frame. -/
theorem LocL.cmp {Bc : Finset ℕ} {A₀ : ℕ} {c₀ : Config} (h : LocL Bc A₀ c₀ c)
    (hr : agreesOn r c' c, r ≠ 50100 → r ≠ 50101 → r ≠ 50102 → (bandOf r ∉ Bc ∨ r = ALLOC))
    (hrr : ∀ r, bandOf r ∉ Bc → c'.rreg r = c.rreg r) (hm : c'.nmem = c.nmem)
    (hrm : c'.rmem = c.rmem) (ho : c'.output = c.output) : LocL Bc A₀ c₀ c' := by
  grind [LocL]

/-! ## The table of powers -/

section tab
variable {P : Polygon} {W : ℕ} {J : Config → Prop} {Bc : Finset ℕ} {A₀ : ℕ}

/-- **The invariant of the table loop**, relative to the entry configuration `c₀`. -/
structure TabInv (W : ℕ) (J : Config → Prop) (Bc : Finset ℕ) (A₀ : ℕ) (c₀ : Config) (A n : ℕ)
    (c : Config) : Prop where
  wb : WordsBounded W c
  hJ : J c
  loc : LocL Bc A₀ c₀ c
  rA : c.nreg 50103 = A
  rn : c.nreg 50104 = n
  pos0 : c.nreg 50105 = 0
  one : c.nreg 50106 = 1
  rT : c.nreg 50109 = A₀
  rn1 : c.nreg 50114 = n + 1
  zero : c.nreg 50115 = 0
  alloc : c.nreg ALLOC = A₀ + c.nreg 50108
  tab : ∀ j, j < c.nreg 50108 → c.nmem (A₀ + j) = 2 ^ j
  pow : c.nreg 50107 ≤ n → c.nreg 50107 = 2 ^ c.nreg 50108
  big : n < c.nreg 50107 → n < 2 ^ c.nreg 50108
  pn1 : c.nreg 50107 ≤ n + 1
  lb : c.nreg 50108 = 0 ∨ 2 ^ (c.nreg 50108 - 1) ≤ n
  bW : A₀ + Nat.clog 2 n + 2 ≤ W
  bn : n + 1 ≤ W

variable {c₀ : Config} {A n : ℕ}

/-- The length of the table is at most `⌈log₂ n⌉ + 1`. -/
theorem tab_len_le {L : ℕ} (h : L = 0 ∨ 2 ^ (L - 1) ≤ n) : L ≤ Nat.clog 2 n + 1 := by
  rcases h with h | h
  · omega
  · have h1 := Nat.le_log_of_pow_le (by norm_num) h
    have h2 := Nat.log_le_clog 2 n
    omega

/-- **The table loop**: the table of the powers `2 ^ j < 2 n` (`j < L`), `n < 2 ^ L`; cost
`≤ 10 (⌈log₂ n⌉ + 1) + 2`; the allocator grows by at most the cost. -/
theorem tabLoop_inv (hJs : JStableL J A₀) (h : TabInv W J Bc A₀ c₀ A n c)
    (hL0 : c.nreg 50108 = 0) :
    ∃ c' k, Exec P W tabLoop c c' k ∧ TabInv W J Bc A₀ c₀ A n c' ∧ n < 2 ^ c'.nreg 50108 ∧
      k ≤ 10 * (Nat.clog 2 n + 1) + 2 ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k := by
  obtain ⟨c', k, e, I', hex, hk, hψ⟩ := whileLtN_potential_lb (P := P) (a := 50107) (b := 50114)
    (TabInv W J Bc A₀ c₀ A n) (fun d => 10 * (Nat.clog 2 n + 1 - d.nreg 50108))
    (fun d => d.nreg ALLOC) (fun _ h => h.wb) (fun d hd ht => by
      have hn1 := hd.rn1
      rw [hn1] at ht
      have hp := auto hd.pow
      have hlog : d.nreg 50108 ≤ Nat.clog 2 n := by
        have h1 := auto Nat.le_log_of_pow_le _ (show 2 ^ d.nreg 50108 ≤ n by omega)
        have h2 := Nat.log_le_clog 2 n
        omega
      have hbW := hd.bW
      have hbn := hd.bn
      have hal := hd.alloc
      obtain ⟨d₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.addN 50110 50109 50108,
          .storeN 50110 50107, .addN 50108 50108 50106, .addN 9999 9999 50106,
          .subN 50116 50104 50107]) d 5 d₁,
        (d₁.nmem = upd d.nmem (A₀ + d.nreg 50108) (d.nreg 50107) ∧
            d₁.nreg 50108 = d.nreg 50108 + 1 ∧ d₁.nreg 9999 = d.nreg 9999 + 1 ∧
            d₁.nreg 50116 = n - d.nreg 50107 ∧
            keeps d₁ d [50110, 50108, 9999, 50116] ∧
            sameRest d₁ d) := by
        have hw := hd.wb
        exec_block
        all_goals grind [TabInv.one, TabInv.rn, TabInv.rT]
      obtain ⟨m₁, l₁, a₁, s₁, r₁, rr₁, rm₁, o₁⟩ := q
      have w₁ := e₁.wb_right
      have p₁ : d₁.nreg 50107 = d.nreg 50107 := by grind
      have n1₁ : d₁.nreg 50114 = n + 1 := by grind
      -- the doubling or the exit
      obtain ⟨d₂, k₂, e₂, hk₂, hp₂, r₂, m₂, rr₂, rm₂, o₂⟩ : runs P W (.ifLtN 50116 50107 (.instr (.copyN 50107 50114))
            (.instr (.addN 50107 50107 50107))) d₁ 3 d₂,
        (d₂.nreg 50107 = if n - d.nreg 50107 < d.nreg 50107 then n + 1
            else d.nreg 50107 + d.nreg 50107) ∧
          keeps d₂ d₁ [50107] ∧ d₂.nmem = d₁.nmem ∧ sameRest d₂ d₁ := by
        by_cases hc : n - d.nreg 50107 < d.nreg 50107
        · obtain ⟨d₂, e₂, n₂, m₂, rr₂, rm₂, o₂⟩ := copyN_char w₁ 50107 50114
          refine ⟨d₂, _, auto .ifLtN_true, by omega, ?_,
            fun r hr => by rw [n₂, auto Machine.upd_other], m₂, rr₂, rm₂, o₂⟩
          rw [n₂, Machine.upd_same, n1₁, ite_eq_left hc]
        · obtain ⟨d₂, e₂, n₂, m₂, rr₂, rm₂, o₂⟩ := addN_char w₁ 50107 50107 50107
            (by omega)
          refine ⟨d₂, _, auto .ifLtN_false, by omega, ?_,
            fun r hr => by rw [n₂, auto Machine.upd_other], m₂, rr₂, rm₂, o₂⟩
          rw [n₂, Machine.upd_same, p₁, ite_eq_right hc]
      have R : keeps d₂ d [50107, 50110, 50108, 9999, 50116] := by grind
      have L₂ : d₂.nreg 50108 = d.nreg 50108 + 1 := by grind
      have hsl : SLL A₀ d d₂ := ⟨by grind, rr₂.trans rr₁,
        fun x hx => by
          rwd [m₂, m₁, Machine.upd_other], rm₂.trans rm₁, o₂.trans o₁⟩
      refine ⟨d₂, _, e₁ ;; e₂, ?_, by omega, by
        grind⟩
      exact
      { wb := e₂.wb_right, hJ := hJs d d₂ hd.hJ hsl.1 hsl.2.1 hsl.2.2.1 hsl.2.2.2.1 hsl.2.2.2.2,
        loc := hd.loc.sl hsl,
        rA := by grind [TabInv.rA],
        rn := by grind [TabInv.rn],
        pos0 := by grind [TabInv.pos0],
        one := by grind [TabInv.one],
        rT := by grind [TabInv.rT],
        rn1 := by grind,
        zero := by grind [TabInv.zero],
        alloc := by
          grind,
        tab := fun j hj => by
          rw [m₂, m₁, Machine.upd_apply]
          grind [TabInv.tab],
        pow := by grind,
        big := by grind,
        pn1 := by
          grind,
        lb := by grind,
        bW := hbW, bn := hbn }) h
  have hL := tab_len_le I'.lb
  rw [I'.rn1] at hex
  refine ⟨c', k, e, I', auto I'.big, by omega, hψ⟩

end tab

/-! ## The binary lifting -/

section lift
variable {P : Polygon} {W : ℕ} {J : Config → Prop} {Bc : Finset ℕ} {A₀ : ℕ}

/-- **The invariant of the lifting loop**, relative to the entry configuration `c₀` and the
configuration `cT` after the table: the predicate holds below `pos`, fails at
`pos + 2 ^ i - 1` (if in range). -/
structure LiftInv (W : ℕ) (J : Config → Prop) (Bc : Finset ℕ) (A₀ : ℕ) (c₀ cT : Config)
    (pr : ℕ → Bool) (A n L : ℕ) (c : Config) : Prop where
  wb : WordsBounded W c
  hJ : J c
  loc : LocL Bc A₀ c₀ c
  rA : c.nreg 50103 = A
  rn : c.nreg 50104 = n
  one : c.nreg 50106 = 1
  rT : c.nreg 50109 = A₀
  zero : c.nreg 50115 = 0
  mem : c.nmem = cT.nmem
  alloc : c.nreg ALLOC = cT.nreg ALLOC
  iL : c.nreg 50112 ≤ L
  posn : c.nreg 50105 ≤ n
  tab : ∀ j, j < L → cT.nmem (A₀ + j) = 2 ^ j
  bA : A + n ≤ A₀
  bT : A₀ + L ≤ W
  pre : ∀ j, j < c.nreg 50105 → pr (c₀.nmem (A + j)) = true
  post : c.nreg 50105 + 2 ^ c.nreg 50112 ≤ n →
    pr (c₀.nmem (A + (c.nreg 50105 + 2 ^ c.nreg 50112 - 1))) = false

variable {c₀ cT : Config} {pr : ℕ → Bool} {A n L : ℕ}

/-- **One lifting step** (cost `≤ κ + 13`). -/
theorem liftBody_inv {cmp : Stmt} (hcmp : PredOK P W cmp Bc J pr κ)
    (hJs : JStableL J A₀) (hB : bLocate ∉ Bc)
    (hmono : ∀ i j, i ≤ j → j < n → pr (c₀.nmem (A + j)) = true → pr (c₀.nmem (A + i)) = true)
 (h : LiftInv W J Bc A₀ c₀ cT pr A n L c) (ht : c.nreg 50115 < c.nreg 50112) :
    ∃ c' k, Exec P W (liftBody cmp) c c' k ∧ LiftInv W J Bc A₀ c₀ cT pr A n L c' ∧
      k ≤ κ + 13 ∧ c'.nreg 50112 < c.nreg 50112 := by
  rw [h.zero] at ht
  have hiL := h.iL
  have hbT := h.bT
  have hbA := h.bA
  have hpn := h.posn
  set i := c.nreg 50112 with hi
  set pos := c.nreg 50105 with hpos
  have hstep : c.nmem (A₀ + (i - 1)) = 2 ^ (i - 1) := by rw [h.mem]; grind [LiftInv.tab]
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W (block [.subN 50112 50112 50106,
      .addN 50110 50109 50112, .loadN 50111 50110, .subN 50116 50104 50105]) c 4 c₁,
    (c₁.nreg 50112 = i - 1 ∧ c₁.nreg 50111 = 2 ^ (i - 1) ∧ c₁.nreg 50116 = n - pos ∧
        keeps c₁ c [50112, 50110, 50111, 50116] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    have hw := h.wb
    exec_block
    all_goals grind [LiftInv.rT, LiftInv.one, LiftInv.rn]
  obtain ⟨i₁, s₁, m₁, r₁, mm₁, rr₁, rm₁, o₁⟩ := q
  have w₁ := e₁.wb_right
  have sl₁ : SLL A₀ c c₁ := ⟨by grind, rr₁,
    by grind, rm₁, o₁⟩
  have hJ₁ := hJs c c₁ h.hJ sl₁.1 sl₁.2.1 sl₁.2.2.1 sl₁.2.2.2.1 sl₁.2.2.2.2
  have pos₁ : c₁.nreg 50105 = pos := by grind
  -- the common part of the new invariant
  have h2p : 0 < 2 ^ (i - 1) := Nat.two_pow_pos _
  have hpow : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
    rw [← two_mul, ← pow_succ']; grind
  by_cases hc : n - pos < 2 ^ (i - 1)
  · -- no probe
    refine ⟨c₁, _, e₁ ;; auto .ifLtN_true _ (.skip w₁), ?_, by grind⟩
    exact
    { wb := w₁, hJ := hJ₁, loc := h.loc.sl sl₁,
      rA := (r₁ _ (by omega) (by omega) (by omega) (by omega)).trans h.rA,
      rn := (r₁ _ (by omega) (by omega) (by omega) (by omega)).trans h.rn,
      one := (r₁ _ (by omega) (by omega) (by omega) (by omega)).trans h.one,
      rT := (r₁ _ (by omega) (by omega) (by omega) (by omega)).trans h.rT,
      zero := (r₁ _ (by omega) (by omega) (by omega) (by omega)).trans h.zero,
      mem := mm₁.trans h.mem,
      alloc := (r₁ _ (by decide) (by decide) (by decide) (by decide)).trans h.alloc,
      iL := by omega, posn := by omega, tab := h.tab, bA := hbA, bT := hbT,
      pre := by grind [LiftInv.pre],
      post := by grind }
  · -- the probe
    have hle : pos + 2 ^ (i - 1) ≤ n := by omega
    obtain ⟨c₂, k₂, e₂, hk₂, q⟩ : runsEq P W (block [.addN 50113 50105 50111,
        .subN 50110 50113 50106, .addN 50110 50103 50110, .loadN 50100 50110]) c₁ 4 c₂,
      (c₂.nreg 50113 = pos + 2 ^ (i - 1) ∧
          c₂.nreg 50100 = c.nmem (A + (pos + 2 ^ (i - 1) - 1)) ∧
          keeps c₂ c₁ [50113, 50110, 50100] ∧
          c₂.nmem = c₁.nmem ∧ sameRest c₂ c₁) := by
      exec_block
      all_goals grind [LiftInv.one, LiftInv.rA]
    obtain ⟨t₂, x₂, r₂, mm₂, rr₂, rm₂, o₂⟩ := q
    have sl₂ : SLL A₀ c₁ c₂ := ⟨by grind, rr₂,
      by grind, rm₂, o₂⟩
    obtain ⟨c₃, k₃, e₃, hk₃, hJ₃, bit₃, r₃, rr₃, m₃, rm₃, o₃⟩ := hcmp c₂ e₂.wb_right (hJs c₁ c₂ hJ₁ sl₂.1 sl₂.2.1 sl₂.2.2.1 sl₂.2.2.2.1 sl₂.2.2.2.2)
    rwd [x₂, h.loc.2.2.1] at bit₃
    have R₃ : agreesOn r c₃ c₂, bandOf r = bLocate → r ≠ 50100 → r ≠ 50101 → r ≠ 50102 := by grind
    have bl : ∀ r, 50000 ≤ r → r < 60000 → bandOf r = bLocate := by grind
    have loc₃ := auto ((h.loc.sl sl₁).sl sl₂).cmp
    -- registers after the comparator, in terms of `c`
    have K₃ : agreesOn r c₃ c, 50000 ≤ r → r < 60000 → r ≠ 50100 → r ≠ 50101 → r ≠ 50102 → r ≠ 50110 →
        r ≠ 50111 → r ≠ 50112 → r ≠ 50113 → r ≠ 50116 :=
      by grind
    have i₃ : c₃.nreg 50112 = i - 1 := by
      grind
    have t₃ : c₃.nreg 50113 = pos + 2 ^ (i - 1) := by
      grind
    have al₃ : c₃.nreg ALLOC = c.nreg ALLOC := by
      grind
    have mem₃ : c₃.nmem = cT.nmem := by grind [LiftInv.mem]
    have one₃ : c₃.nreg 50106 = 1 :=
      by grind [LiftInv.one]
    -- the common fields
    have base : ∀ c' : Config, WordsBounded W c' → J c' → LocL Bc A₀ c₀ c' →
        c'.nmem = cT.nmem → c'.nreg ALLOC = c.nreg ALLOC →
        (agreesOn r c' c, 50000 ≤ r → r < 60000 → r ≠ 50100 → r ≠ 50101 → r ≠ 50102 → r ≠ 50105 →
          r ≠ 50110 → r ≠ 50111 → r ≠ 50112 → r ≠ 50113 → r ≠ 50116) →
        c'.nreg 50112 = i - 1 → c'.nreg 50105 ≤ n →
        (∀ j, j < c'.nreg 50105 → pr (c₀.nmem (A + j)) = true) →
        (c'.nreg 50105 + 2 ^ c'.nreg 50112 ≤ n →
          pr (c₀.nmem (A + (c'.nreg 50105 + 2 ^ c'.nreg 50112 - 1))) = false) →
        LiftInv W J Bc A₀ c₀ cT pr A n L c' :=
      fun c' hw hJ hl hm ha hr hi' hp hpre hpost =>
        { wb := hw, hJ := hJ, loc := hl,
          rA := by grind [LiftInv.rA],
          rn := by grind [LiftInv.rn],
          one := by grind,
          rT := by grind [LiftInv.rT],
          zero := by grind [LiftInv.zero],
          mem := hm, alloc := ha.trans h.alloc, iL := by omega, posn := hp,
          tab := h.tab, bA := hbA, bT := hbT, pre := hpre, post := hpost }
    by_cases hp : pr (c₀.nmem (A + (pos + 2 ^ (i - 1) - 1))) = true
    · -- move
      rw [ite_eq_left hp] at bit₃
      obtain ⟨c₄, e₄, n₄, m₄, rr₄, rm₄, o₄⟩ := copyN_char (P := P) e₃.wb_right 50105 50113
      have R₄ : keeps c₄ c₃ [50105] := fun r hr => by
        rw [n₄, auto Machine.upd_other]
      have p₄ : c₄.nreg 50105 = pos + 2 ^ (i - 1) := by rw [n₄, Machine.upd_same, t₃]
      have sl₄ : SLL A₀ c₃ c₄ := ⟨fun r hb _ => by
          grind, rr₄, by grind, rm₄, o₄⟩
      refine ⟨c₄, _, e₁ ;; auto .ifLtN_false _ (e₂ ;; e₃ ;;
        auto .ifLtN_false), ?_, by grind⟩
      refine base c₄ e₄.wb_right (hJs c₃ c₄ hJ₃ sl₄.1 sl₄.2.1 sl₄.2.2.1 sl₄.2.2.2.1 sl₄.2.2.2.2)
        (loc₃.sl sl₄) (by grind) (by grind)
        (by grind)
        (by grind) (by omega) ?_ ?_
      · rw [p₄]
        intro j hj
        by_cases hj' : j < pos
        · exact h.pre j hj'
        · exact auto hmono j _ _ _ hp
      · grind [LiftInv.post]
    · -- stay
      rw [ite_eq_right hp] at bit₃
      refine ⟨c₃, _, e₁ ;; auto .ifLtN_false _ (e₂ ;; e₃ ;;
        auto .ifLtN_true _ (.skip e₃.wb_right)), ?_, by grind⟩
      have p₃ : c₃.nreg 50105 = pos :=
        (by grind)
      refine base c₃ e₃.wb_right hJ₃ loc₃ mem₃ al₃
        (by grind)
        i₃ (by omega) (by grind [LiftInv.pre]) ?_
      grind

/-- **The lifting loop**: at the end `pos` is the partition point; cost `≤ (κ + 15) i + 2`. -/
theorem liftLoop_inv {cmp : Stmt} (hcmp : PredOK P W cmp Bc J pr κ)
    (hJs : JStableL J A₀) (hB : bLocate ∉ Bc)
    (hmono : ∀ i j, i ≤ j → j < n → pr (c₀.nmem (A + j)) = true → pr (c₀.nmem (A + i)) = true)
 (h : LiftInv W J Bc A₀ c₀ cT pr A n L c) :
    ∃ c' k, Exec P W (liftLoop cmp) c c' k ∧ LiftInv W J Bc A₀ c₀ cT pr A n L c' ∧
      k ≤ (κ + 15) * c.nreg 50112 + 2 ∧
      (c'.nreg 50105 < n → pr (c₀.nmem (A + c'.nreg 50105)) = false) := by
  obtain ⟨c', k, e, I', hex, hk⟩ := Exec.whileLtN_bounded
    (LiftInv W J Bc A₀ c₀ cT pr A n L) (fun d => d.nreg 50112) (κ + 13) (fun _ h => h.wb)
    (fun d hd ht => by
      obtain ⟨d', k, e, I, hk, hi⟩ := auto liftBody_inv
      exact ⟨d', k, e, I, hk, hi⟩) h
  refine ⟨c', k, e, I', hk, fun hlt => ?_⟩
  rw [I'.zero] at hex
  have := auto I'.post
  grind

end lift

/-! ## The search -/

/-- The cost bound dominates the cost of the phases. -/
theorem searchCost_ge (κ n : ℕ) :
    7 + (10 * (Nat.clog 2 n + 1) + 2) + 1 + ((κ + 15) * (Nat.clog 2 n + 1) + 2) ≤
      searchCost κ n := by
  grind

/-- **The search meets its specification** (at the level of executions).  From a word-bounded
configuration `c` satisfying `J`, with an array of `n = lr 104` items at `A = lr 103` below the
allocator, on which `pr` is monotone (true on a prefix), and room for `searchCost κ n` cells,
`searchStmt cmp` runs in at most `searchCost κ n` steps and leaves in `lr 105` the partition point
`t ≤ n`: `pr` holds at `A[j]` for `j < t` and fails at `A[t]` if `t < n`.  It keeps `J` and
respects `Frame (insert bLocate Bc)`. -/
theorem searchStmt_exec {P : Polygon} {W : ℕ} {cmp : Stmt} {Bc : Finset ℕ} {J : Config → Prop}
    {pr : ℕ → Bool} (hcmp : PredOK P W cmp Bc J pr κ) (hB : bLocate ∉ Bc)
 (hw : WordsBounded W c) (hJ : J c) (hJs : JStableL J (c.nreg ALLOC))
    (hA : c.nreg 50103 + c.nreg 50104 ≤ c.nreg ALLOC)
    (hmono : ∀ i j, i ≤ j → j < c.nreg 50104 → pr (c.nmem (c.nreg 50103 + j)) = true →
      pr (c.nmem (c.nreg 50103 + i)) = true)
    (hroom : c.nreg ALLOC + searchCost κ (c.nreg 50104) ≤ W) :
    ∃ c' k, Exec P W (searchStmt cmp) c c' k ∧ k ≤ searchCost κ (c.nreg 50104) ∧ J c' ∧
      Frame (insert bLocate Bc) c c' k ∧ c'.nreg 50105 ≤ c.nreg 50104 ∧
      (∀ j, j < c'.nreg 50105 → pr (c.nmem (c.nreg 50103 + j)) = true) ∧
      (c'.nreg 50105 < c.nreg 50104 → pr (c.nmem (c.nreg 50103 + c'.nreg 50105)) = false) := by
  set A₀ := c.nreg ALLOC with hA₀
  set A := c.nreg 50103 with hAdef
  set n := c.nreg 50104 with hndef
  have hcost := searchCost_ge κ n
  -- initialisation
  obtain ⟨c₁, k₁, e₁, hk₁, q⟩ : runsEq P W srchInit c 7 c₁,
    (c₁.nreg 50106 = 1 ∧ c₁.nreg 50107 = 1 ∧ c₁.nreg 50108 = 0 ∧ c₁.nreg 50109 = A₀ ∧
        c₁.nreg 50105 = 0 ∧ c₁.nreg 50114 = n + 1 ∧ c₁.nreg 50115 = 0 ∧
        keeps c₁ c [50106, 50107, 50108, 50109, 50105, 50114, 50115] ∧
        c₁.nmem = c.nmem ∧ sameRest c₁ c) := by
    exec_block <;> grind
  obtain ⟨o₁, p₁, l₁, t₁, s₁, n₁, z₁, r₁, m₁, rr₁, rm₁, out₁⟩ := q
  have sl₁ : SLL A₀ c c₁ := ⟨by grind,
    rr₁, by grind, rm₁, out₁⟩
  have T₁ : TabInv W J Bc A₀ c A n c₁ :=
    { wb := e₁.wb_right, hJ := hJs c c₁ hJ sl₁.1 sl₁.2.1 sl₁.2.2.1 sl₁.2.2.2.1 sl₁.2.2.2.2,
      loc := (LocL.refl Bc A₀ c).sl sl₁,
      rA := by grind,
      rn := by grind,
      pos0 := s₁, one := o₁, rT := t₁, rn1 := n₁, zero := z₁,
      alloc := by
        grind,
      tab := by omega,
      pow := by grind, big := by grind,
      pn1 := by omega, lb := Or.inl l₁, bW := by omega, bn := by omega }
  -- the table
  obtain ⟨c₂, k₂, e₂, T₂, hbig⟩ := tabLoop_inv (P := P) (hJs := hJs) T₁ l₁
  have hL := tab_len_le T₂.lb
  -- `i := L`
  obtain ⟨c₃, e₃, n₃, m₃, rr₃, rm₃, out₃⟩ := copyN_char (P := P) T₂.wb 50112 50108
  have R₃ : keeps c₃ c₂ [50112] := fun r hr => by
    rw [n₃, auto Machine.upd_other]
  have sl₃ : SLL A₀ c₂ c₃ := ⟨by grind, rr₃, by grind, rm₃, out₃⟩
  have i₃ : c₃.nreg 50112 = c₂.nreg 50108 := by rw [n₃, Machine.upd_same]
  have I₃ : LiftInv W J Bc A₀ c c₃ pr A n (c₂.nreg 50108) c₃ :=
    { wb := e₃.wb_right, hJ := hJs c₂ c₃ T₂.hJ sl₃.1 sl₃.2.1 sl₃.2.2.1 sl₃.2.2.2.1 sl₃.2.2.2.2,
      loc := T₂.loc.sl sl₃, rA := (R₃ _ (by omega)).trans T₂.rA,
      rn := (R₃ _ (by omega)).trans T₂.rn, one := (R₃ _ (by omega)).trans T₂.one,
      rT := (R₃ _ (by omega)).trans T₂.rT, zero := (R₃ _ (by omega)).trans T₂.zero, mem := rfl,
      alloc := rfl, iL := by omega, posn := by grind [TabInv.pos0],
      tab := fun j hj => by rw [m₃]; exact T₂.tab j hj, bA := hA, bT := by omega,
      pre := fun j hj => by grind [TabInv.pos0],
      post := (by grind) }
  -- the lifting
  obtain ⟨c₄, k₄, e₄, I₄, hk₄, hfin⟩ := auto liftLoop_inv
  rw [i₃] at hk₄
  have loc₄ := I₄.loc
  have al₄ : c₄.nreg ALLOC = c₂.nreg ALLOC := by grind [LiftInv.alloc]
  have al₂ := T₂.alloc
  refine ⟨c₄, _, e₁ ;; e₂ ;; e₃ ;; e₄, ?_, I₄.hJ, ?_, I₄.posn, I₄.pre, hfin⟩
  · have : (κ + 15) * c₂.nreg 50108 ≤ (κ + 15) * (Nat.clog 2 n + 1) :=
      Nat.mul_le_mul_left _ hL
    omega
  · refine ⟨fun r hr ha => ?_, fun r hr => ?_, loc₄.2.2.1,
      fun a _ => by rw [loc₄.2.2.2.1], loc₄.2.2.2.2, by omega, ?_⟩
    · rw [Finset.mem_insert, not_or] at hr
      exact loc₄.1 r hr.2 hr.1 ha
    · rw [Finset.mem_insert, not_or] at hr
      exact loc₄.2.1 r hr.2
    grind
