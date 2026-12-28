module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBPLoop
public import Chazelle.Core.DownPhaseDrvBPieces
public import Chazelle.Core.DownPhaseDrvGLeaf

/-!
# Down-phase base (D9), RAM: the straight-line pieces of a region

* `rdS`: the region record (`p = r216031 = RB + 5 r + 2`): the number of ranges `r212034`
  (`mem[p - 2]` arcs, or `1` when `K = 0`) and the arc list `r212033 = LB + mem[p - 1]`;
* `host0`: the host `[.run 0 (n - 1)]` of the whole walk (`K = 0`), four fresh words;
* `mxS`: `MX := max MX NP`;
* `resPS`: the point array, `3 NP` fresh words;
* `incS`: the next region.
-/

namespace Chazelle.Core.DrvB

open Machine Machine.Stmt Programs SignK
open BuildRam (FrameM FrameM.mono FrameM.trans FrameB.toM)

@[expose] public section

variable {p LB K k n NP r : ℕ}

/-- The region record. -/
def rdS : Stmt :=
  block [.subN 212032 216031 212002, .loadN 212034 212032, .addN 212032 212032 212000,
    .loadN 212033 212032, .addN 212033 212033 216016] ;;
    .ifLtN 212001 212012 .skip (.instr (.constN 212034 1))

/-- The host of the whole walk (`K = 0`). -/
def host0 : Stmt :=
  block [.copyN 212022 9999, .addN 9999 9999 212000, .addN 9999 9999 212000,
    .addN 9999 9999 212000, .addN 9999 9999 212000, .storeN 212022 212000,
    .addN 212032 212022 212000, .storeN 212032 212001, .addN 212032 212032 212000,
    .storeN 212032 212001, .addN 212032 212032 212000, .subN 212035 212010 212000,
    .storeN 212032 212035, .copyN 212016 212010, .copyN 212021 212000]

/-- `MX := max MX NP`. -/
def mxS : Stmt := .ifLtN 212018 212016 (.instr (.copyN 212018 212016)) .skip

/-- One step of the reservation of the point array. -/
def resPB : Stmt :=
  block [.addN 9999 9999 212000, .addN 9999 9999 212000, .addN 9999 9999 212000,
    .addN 212035 212035 212000]

/-- The reservation of the point array (`PA = r212015`, `3 NP` words). -/
def resPS : Stmt :=
  block [.copyN 212015 9999, .constN 212035 0] ;; .whileLtN 212035 212016 resPB

/-- The next region. -/
def incS : Stmt := block [.addN 212014 212014 212000, .addN 216031 216031 216006]

theorem host_len_le (n : ℕ) (H : Host) : H.length ≤ (H.pts n).length := by
  induction H with
  | nil => simp
  | cons it H ih =>
    have : 1 ≤ (it.pts n).length := by
      cases it with
      | run a l => simp [HostItem.pts]
      | pt x => simp [HostItem.pts]
    grind [Host.pts]

section exec

variable {P : Polygon} {W : ℕ}

/-- **The region record.** -/
theorem rdS_exec (c : Config) (hw : WordsBounded W c)
    (h31 : c.nreg 216031 = p) (h16 : c.nreg 216016 = LB) (hK : c.nreg 212012 = K) (hp : 2 ≤ p)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0) (c2 : c.nreg 212002 = 2)
    (hLB : LB + c.nmem (p - 1) ≤ W) :
    runs P W rdS c 8 c', c'.nreg 212034 = (if K = 0 then 1 else c.nmem (p - 2)) ∧
      c'.nreg 212033 = LB + c.nmem (p - 1) ∧
      FrameB (fun r => decide (212032 ≤ r ∧ r ≤ 212034)) c c' := by
  obtain ⟨c₁, k₁, e₁, hk₁, v34, v33, g⟩ : runsEq P W (block [.subN 212032 216031 212002,
      .loadN 212034 212032, .addN 212032 212032 212000, .loadN 212033 212032,
      .addN 212033 212033 216016]) c 5 c₁,
    c₁.nreg 212034 = c.nmem (p - 2) ∧
      c₁.nreg 212033 = LB + c.nmem (p - 1) ∧ c₁.nreg 212001 = 0 ∧ c₁.nreg 212012 = K := by
    have hpW := hw.1 216031
    exec_block
    all_goals grind
  by_cases h0 : K = 0
  · have ex : Exec P W rdS c _ (k₁ + (1 + 2)) := e₁ ;; auto .ifLtN_false _ (Exec.constN e₁.wb_right 212034 1 (by have := hw.1 212000; omega))
    refine ⟨_, _, ex, by omega, by grind, ?_, exec_frameB ex (by decide)⟩
    grind
  · have ex : Exec P W rdS c c₁ (k₁ + (0 + 1)) :=
      e₁ ;; auto .ifLtN_true _ (.skip e₁.wb_right)
    exact ⟨c₁, _, ex, by omega, by grind, v33, exec_frameB ex (by decide)⟩


/-- A frame of band `bDownDrv` from a register frame within the band and the allocator. -/
theorem frame21 {B : ℕ → Bool} {c c' : Config}
    (hB : ∀ r, B r = true → bandOf r = bDownDrv ∨ r = ALLOC) (hf : FrameM B c c')
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (hrr : c'.rreg = c.rreg)
    (hA1 : c.nreg ALLOC ≤ c'.nreg ALLOC) (hA2 : c'.nreg ALLOC ≤ c.nreg ALLOC + k) :
    Frame {bDownDrv} c c' k := by
  grind

section
variable (c : Config) (hw : WordsBounded W c)
include hw

/-- **The host of the whole walk** (`K = 0`). -/
theorem host0_exec (hn : c.nreg 212010 = n)
    (c0 : c.nreg 212000 = 1) (c1 : c.nreg 212001 = 0)
    (hA : c.nreg ALLOC + 4 ≤ W) :
    ∃ c' k, Exec P W host0 c c' k ∧ k = 15 ∧ c'.nreg 212022 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 4 ∧
      HostAt c'.nmem (c.nreg ALLOC) [HostItem.run 0 (n - 1)] ∧
      c'.nreg 212016 = n ∧ c'.nreg 212021 = 1 ∧
      (∀ a, (a < c.nreg ALLOC ∨ c.nreg ALLOC + 4 ≤ a) → c'.nmem a = c.nmem a) ∧
      FrameM (fun r => decide (r = 212016 ∨ r = 212021 ∨ r = 212022 ∨ r = 212032 ∨
        r = 212035 ∨ r = 9999)) c c' ∧ Frame {bDownDrv} c c' k := by
  set A := c.nreg ALLOC with hAd
  have hA' : c.nreg 9999 = A := rfl
  obtain ⟨c', k, ex, hk⟩ : runsEq P W host0 c 15 c', c'.nreg 212022 = A ∧ c'.nreg 9999 = A + 4 ∧
      c'.nmem A = 1 ∧ c'.nmem (A + 1) = 0 ∧ c'.nmem (A + 2) = 0 ∧ c'.nmem (A + 3) = n - 1 ∧
      c'.nreg 212016 = n ∧ c'.nreg 212021 = 1 ∧
      (∀ a, (a < A ∨ A + 4 ≤ a) → c'.nmem a = c.nmem a) ∧ c'.rreg = c.rreg := by
    exec_block
    all_goals try (config_simp; simp only [hA', c0, c1, hn]; omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by grind, rfl⟩
    all_goals simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, hA', c0, c1, hn]
  have FM : FrameM (fun r => decide (r = 212016 ∨ r = 212021 ∨ r = 212022 ∨ r = 212032 ∨
      r = 212035 ∨ r = 9999)) c c' := auto BuildRam.exec_frameM
  grind [HostAt]

/-- **`MX := max MX NP`.** -/
theorem mxS_exec :
    runs P W mxS c 2 c', c'.nreg 212018 = max (c.nreg 212018) (c.nreg 212016) ∧
      FrameB (fun r => decide (r = 212018)) c c' := by
  by_cases h : c.nreg 212018 < c.nreg 212016
  · have ex : Exec P W mxS c _ _ := .ifLtN_true h (Exec.copyN hw 212018 212016)
    grind
  · have ex : Exec P W mxS c c _ := .ifLtN_false h (.skip hw)
    grind

/-- **The reservation of the point array.** -/
theorem resPS_exec (h16 : c.nreg 212016 = NP)
    (c0 : c.nreg 212000 = 1) (hA : c.nreg ALLOC + 3 * NP ≤ W) :
    ∃ c' k, Exec P W resPS c c' k ∧ k ≤ 6 * NP + 4 ∧ c'.nreg 212015 = c.nreg ALLOC ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * NP ∧
      FrameB (fun r => decide (r = 212015 ∨ r = 212035 ∨ r = 9999)) c c' ∧
      Frame {bDownDrv} c c' k := by
  set A := c.nreg ALLOC with hAd
  have hA' : c.nreg 9999 = A := rfl
  obtain ⟨c₁, k₁, e₁, hk₁, v15, v35, g₁⟩ : runsEq P W (block [.copyN 212015 9999,
      .constN 212035 0]) c 2 c₁,
    c₁.nreg 212015 = A ∧ c₁.nreg 212035 = 0 ∧
      keeps c₁ c [212015, 212035] := by
    exec_block
    all_goals grind
  have B₁ : FrameB (fun r => decide (r = 212015 ∨ r = 212035 ∨ r = 9999)) c c₁ :=
    auto exec_frameB
  have F₁ : Frame {bDownDrv} c c₁ k₁ := auto frame21 _ (FrameB.toM B₁) ((by grind))
    (funext fun r => auto WalkKey.exec_rframe e₁ (B := fun _ => false) _ r rfl)
  let Inv : ℕ → Config → Prop := fun j e => WordsBounded W e ∧ e.nreg 212035 = j ∧
    e.nreg 212016 = NP ∧ e.nreg 9999 = A + 3 * j ∧
    FrameB (fun r => decide (r = 212015 ∨ r = 212035 ∨ r = 9999)) c e ∧ e.nreg 212015 = A
  obtain ⟨c', k, ex, ⟨w', j35, j16, jA, fr, j15⟩, hk, F⟩ := auto DrvG.forLoopF (W := W)
    (ir := 212035) (nr := 212016) Inv 4 NP
    _
    (fun j e hj ⟨hw, h1, h2, h3, fr, h15⟩ => by
      obtain ⟨e', k', ex, hk', v35, vA⟩ : runsEq P W resPB e 4 e',
        e'.nreg 212035 = j + 1 ∧ e'.nreg 9999 = A + 3 * (j + 1) := by
        exec_block
        all_goals grind
      have fb : FrameB (fun r => decide (r = 212035 ∨ r = 9999)) e e' := auto exec_frameB
      refine ⟨e', k', ex, ⟨ex.wb_right, v35, by grind, vA,
        by grind⟩,
        by omega, frame21 (fun r h => ?_) (FrameB.toM fb) (by grind)
          (funext fun r => auto WalkKey.exec_rframe ex (B := fun _ => false) _ r rfl)
          (by grind)
          (by grind)⟩
      simp only [decide_eq_true_eq] at h
      rcases h with h | h <;> subst h
      · left; decide
      · right; rfl)
    ⟨e₁.wb_right, v35, by grind,
      by grind, B₁, v15⟩ (Nat.zero_le _)
  refine ⟨c', _, e₁ ;; ex, by omega, j15, jA, fr, F₁.trans F⟩

/-- **The next region.** -/
theorem incS_exec (h14 : c.nreg 212014 = r)
    (h31 : c.nreg 216031 = p) (c0 : c.nreg 212000 = 1) (c6 : c.nreg 216006 = 5)
    (hr : r + 1 ≤ W) (hp : p + 5 ≤ W) :
    runsEq P W incS c 2 c', c'.nreg 212014 = r + 1 ∧ c'.nreg 216031 = p + 5 ∧
      FrameB (fun q => decide (q = 212014 ∨ q = 216031)) c c' := by
  obtain ⟨c', k, ex, hk, v1, v2⟩ : runsEq P W incS c 2 c',
    c'.nreg 212014 = r + 1 ∧ c'.nreg 216031 = p + 5 := by
    exec_block
    all_goals grind
  exact ⟨c', k, ex, hk, v1, v2, auto exec_frameB⟩
