module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseAsmSort

/-!
# WP-F fusion assembly, part 6: removing duplicate triples

The collected triples may repeat.  They are sorted (`SortR.sortStmt cmp3` on the indices
`0 … K - 1`, written by `ixLoop`), and the scan `dsLoop` keeps an entry iff it is the first one or
differs from its predecessor (`dd`).  For a sorted list this removes all repetitions
(`dd_nodup`) and keeps every element (`mem_dd`).

Registers (band `bFuse`): `70200` index, `70201` bound `K`, `70105` the constant `1`,
`70220 …` the scan.
-/

namespace Chazelle.Core.FuseAsm

open Machine Machine.Stmt Programs

@[expose] public section

/-! ## The list function -/

variable {α : Type*} [DecidableEq α]

/-- The entries kept by the scan: the first one and those differing from their predecessor. -/
def keep (l : List α) (d : α) (j : ℕ) : Bool := j = 0 ∨ l.getD j d ≠ l.getD (j - 1) d

attribute [grind =] keep

/-- The scan applied to the first `n` entries. -/
def ddp (l : List α) (d : α) (n : ℕ) : List α :=
  ((List.range n).filter (keep l d)).map fun j => l.getD j d

/-- The scan. -/
def dd (l : List α) (d : α) : List α := ddp l d l.length

section
variable (l : List α) (d : α)

theorem ddp_succ (n : ℕ) :
    ddp l d (n + 1) = ddp l d n ++ (if keep l d n then [l.getD n d] else []) := by
  unfold ddp
  rw [List.range_succ, List.filter_append, List.map_append]
  grind

theorem mem_dd (x : α) : x ∈ dd l d ↔ x ∈ l := by
  unfold dd ddp
  simp only [List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · grind
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    -- the first occurrence
    classical
    let P : ℕ → Prop := fun i => i < l.length ∧ l.getD i d = l[j]
    have hP : ∃ i, P i := ⟨j, hj, by grind⟩
    let i := Nat.find hP
    have hi : P i := Nat.find_spec hP
    refine ⟨i, ⟨hi.1, ?_⟩, hi.2⟩
    unfold keep
    by_cases h0 : i = 0
    · grind
    · have hmin := Nat.find_min hP (show i - 1 < i by omega)
      grind

end

/-- **The scan of a sorted list has no repetitions.** -/
theorem dd_nodup {r : α → α → Prop} (hanti : ∀ x y, r x y → r y x → x = y) {l : List α}
    (hs : l.Pairwise r) (d : α) : (dd l d).Nodup := by
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj hij
  simp only [List.mem_filter, List.mem_range] at hi hj
  by_contra hne
  -- wlog `i < j`
  have key : ∀ a b, a < b → b < l.length → keep l d b = true → l.getD a d = l.getD b d → False := by
    intro a b hab hb hk heq
    unfold keep at hk
    simp only [show b ≠ 0 by omega, false_or, decide_eq_true_eq, decide_eq_true_eq] at hk
    apply hk
    -- `l[a] = l[b]` and `a ≤ b - 1 < b`: sorted, so `l[b - 1] = l[b]`
    rw [show l.getD b d = l[b] by
        grind, show l.getD (b - 1) d = l[b - 1] by
        grind]
    rcases Nat.lt_or_ge a (b - 1) with h | h
    · have h1 := List.pairwise_iff_getElem.1 hs _ _ (by omega) (by omega) h
      have h2 : r l[b - 1] l[b] := List.pairwise_iff_getElem.1 hs _ _ (by omega) hb (by omega)
      grind
    grind
  grind

/-! ## The index loop -/

/-- Write the index and advance. -/
def ixBody : Stmt := block [.storeN ALLOC 70200, .addN ALLOC ALLOC 70105, .addN 70200 70200 70105]

/-- Write the indices `0 … K - 1` at the allocator. -/
def ixLoop : Stmt := .whileLtN 70200 70201 ixBody

/-- The invariant of the index loop. -/
structure IXI (W K S : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 70200 ≤ K
  alloc : c.nreg ALLOC = S + c.nreg 70200
  regs : ∀ r, r ≠ 70200 → r ≠ ALLOC → c.nreg r = c₀.nreg r
  low : ∀ a, a < S → c.nmem a = c₀.nmem a
  done : ∀ j, j < c.nreg 70200 → c.nmem (S + j) = j
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

theorem ixLoop_exec {P : Polygon} {W K S : ℕ} {c₀ : Config} (h05 : c₀.nreg 70105 = 1)
    (h01 : c₀.nreg 70201 = K) (hW : S + K + 1 ≤ W) :
    ∀ (n : ℕ) (c : Config), IXI W K S c₀ c → c.nreg 70200 + n = K →
      ∃ c' k, Exec P W ixLoop c c' k ∧ k ≤ 5 * n + 2 ∧ n ≤ k ∧ IXI W K S c₀ c' ∧ c'.nreg 70200 = K
  | 0, c, hI, hn => by
    have h01' : c.nreg 70201 = K := by grind [IXI.regs]
    exact_c_11
  | n + 1, c, hI, hn => by
    have h01' : c.nreg 70201 = K := by grind [IXI.regs]
    have h05' : c.nreg 70105 = 1 := by grind [IXI.regs]
    obtain ⟨i, hi⟩ : ∃ i, c.nreg 70200 = i := by grind
    have hA : c.nreg 9999 = S + i := by grind [IXI.alloc]
    have hw := hI.wb
    obtain ⟨c', k, e, hk, q⟩ : runsEq P W ixBody c 3 c',
      (c'.nreg 70200 = i + 1 ∧ c'.nreg ALLOC = S + (i + 1) ∧
        keeps c' c [70200, ALLOC] ∧
        c'.nmem = upd c.nmem (S + i) i ∧ sameRest c' c) := by
      exec_block
      all_goals grind
    obtain ⟨q0, qA, qr, qm, qrr⟩ := q
    have hI' : IXI W K S c₀ c' := by
      refine ⟨e.wb_right, by omega, by omega, fun r a1 a2 => by grind [IXI.regs], fun a ha => by rwd [qm, upd_other, hI.low a ha],
        fun j hj => ?_, by grind [IXI.rr], by grind [IXI.rm], by grind [IXI.out]⟩
      rw [qm]
      grind [IXI.done]
    obtain ⟨c'', k₂, e₂, hk₂, hk₂', hI'', hK⟩ := ixLoop_exec h05 h01 hW n c' hI' (by omega)
    exact ⟨c'', k + 2 + k₂, auto .whileLtN_true, by omega, by omega, hI'', hK⟩

theorem seg_range {m : ℕ → ℕ} {S K : ℕ} (h : ∀ j, j < K → m (S + j) = j) :
    SortL.seg m S K = List.range K := by
  apply List.ext_getElem (by simp [SortL.seg])
  grind [SortL.seg]
